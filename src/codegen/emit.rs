//! Writes the LLVM IR of one module.
//!
//! Every variable has a place in memory, and values larger than a register are passed as pointers.
//! LLVM moves what it can into registers. Code only deals with sizes and offsets, not with LLVM's
//! own aggregate types.

use super::build::{self, Built, Interned};
use super::constants::Writing;
use super::debug::{self, Held};
use super::layout::{Kind as LayoutKind, Layout, Layouts};
use super::{Ending, Generated, Graph, Program, Start};
use crate::ast::BinaryOp;
use crate::checker::foreign::{self, Cross, Gives};
use crate::checker::permissions::{is_mut, passing, Passing};
use crate::checker::types::*;
use crate::diagnostics::{Diagnostic, Span};
use crate::ir::{self, LocalDef, LocalKind};
use crate::mir::{self, Arg, At, Constant, Index, Input, Op, Shape, Step, Type, TypeId};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Write;
use std::rc::Rc;

/// Before the contents of a box comes the number of its owners.
pub const BOX_HEADER: u64 = 8;

/// In a `Vec`, counting from its start: the number of elements, and the elements.
/// After the count and the length.
/// Where the address of the bytes is.
const STRING_BYTES: u64 = 16;
const VEC_LENGTH: u64 = 8;
const VEC_CAPACITY: u64 = 16;
pub const VEC_ELEMENTS: u64 = 24;

/// Stands for the file of all constants, which is no module.
pub const CONSTANTS: usize = usize::MAX;

/// Functions of the runtime that keep something of their own, such as a channel. So there can be more owners afterwards, or fewer.
const KEEPING: [&str; 5] = ["channelPut", "channelGet", "channelGetWithin", "taskResult", "shouldStop"];
/// Those that never return.
const UNCHECKED: [&str; 2] = ["panic", "exit"];

/// A function value points at an object with, after the header, the code, the function that releases
/// what it captured, and those values as a tuple. The code gets the object as its last argument.
pub const CLOSURE_CODE: u64 = BOX_HEADER;
const CLOSURE_RELEASE: u64 = BOX_HEADER + 8;
pub const CLOSURE_CAPTURES: u64 = BOX_HEADER + 16;

/// The size of `end_nowhere` in the runtime.
const NOWHERE: u64 = 4096;

/// An odd number with bits everywhere.
const HASH_FACTOR: i64 = 0x9e3779b97f4a7c15u64 as i64;

/// One version of a function to generate.
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Instance {
    Func(FuncId, Vec<Ty>),
    /// The function as a value. All parameters are borrowed, because the type does not tell.
    Borrowing(FuncId, Vec<Ty>),
    /// The `next` of what a function with a `yield` gives.
    Next(FuncId, Vec<Ty>),
    /// A function without a name.
    Closure(ClosureId, Vec<Ty>),
    /// One that has a type of its own, as a function whose first parameter is a value of that type.
    Direct(Box<OwnFunc>),
    Const(ConstId),
    /// A method of a trait for an `A | B`, which calls the one of the type that the value has.
    Choose(TraitRef, usize, Ty, Vec<Ty>),
    /// Adds an owner to everything in a value. Gets a pointer to it.
    Retain(Ty),
    Release(Ty),
    /// For what is in a box.
    RetainContents(Ty),
    ReleaseContents(Ty),
    /// What is needed for a type `dyn Show`, which comes first, and in most cases also the type of a value that becomes one.
    Dyn(DynPart, Vec<Ty>),
    /// Tells the runtime about every owner in a value, to check its functions.
    Visit(Ty),
    VisitContents(Ty),
}

/// The functions behind a `dyn`. To whoever uses one, it is a handle that only the runtime looks into. In fact, it is the address of a `DynBox`. `Box` and
/// `Method` know that type, so they are checked like all other functions. `Make` and `Call` are the border between the two, and have to be believed.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum DynPart {
    Make,
    Box,
    /// Gives the address of a table, with a function that releases what is in the box, and the methods in the order of `Env::dyn_methods`.
    Table,
    Method(usize),
    /// Calls the method in the table at this position.
    Call(usize),
}

/// A definition with a graph.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Definition {
    Func(FuncId),
    Const(ConstId),
}

/// Where a function without a name is: the definition, and its position in each function around it.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct ClosureId {
    pub definition: Definition,
    /// If the function around it is written once for all tuples or records.
    pub shape: Option<PartsShape>,
    pub path: Vec<usize>,
}

impl ClosureId {
    /// The one that has this type.
    pub fn of(program: &Program, own: &OwnFunc) -> ClosureId {
        let (definition, graph) = match own.home {
            Home::Func(id) => (Definition::Func(id), program.func(id)),
            Home::Const(id) => (Definition::Const(id), program.const_(id)),
        };
        ClosureId { definition, shape: None, path: graph.find(own.number).expect("its type comes from there") }
    }

    fn module(&self) -> usize {
        match self.definition {
            Definition::Func(id) => id.module,
            Definition::Const(id) => id.module,
        }
    }

    /// The graph of the definition. `inside` finds the one of this function in there.
    fn whole<'a>(&self, program: &'a Program) -> Graph<'a> {
        match self.definition {
            Definition::Func(id) => program.graph(id, self.shape.as_ref()),
            Definition::Const(id) => Graph::Written(program.const_(id)),
        }
    }

    fn inside<'a>(&self, whole: &'a ir::Function) -> &'a ir::Function {
        // Those of a generator are in its `next`.
        let whole = whole.generator.as_ref().map_or(whole, |generator| &generator.next);
        self.path.iter().fold(whole, |graph, index| &graph.closures[*index])
    }
}

/// A generic function that needs itself for ever larger types cannot be compiled.
pub const MAX_TYPE_SIZE: usize = 500;
/// A `next` with at most this many steps is always a part of the loop that calls it. There is one call for each loop, and most have fewer than 40.
const SMALL_NEXT: usize = 40;
/// The same for a function of the library that is no generator, and that LLVM can make a part of others.
const SMALL_FUNCTION: usize = 24;
/// Of one function, for different sizes. `f(a.with(x))` in an `f` for an `Array[T, N]` would need one for each number.
const MAX_SIZES: usize = 1000;

/// The variables of a function that passes its parameters on to another one.
pub fn passed_on(signature: &Signature) -> Vec<LocalDef> {
    let param = |((ty, passing), is_lent): (&(Ty, Passing), &bool)| {
        let kind = match passing {
            Passing::Mut => LocalKind::Pointer,
            Passing::Own => LocalKind::Owned,
            Passing::Borrow => LocalKind::Borrowed,
        };
        // The signature has types without it.
        let ty = if *is_lent { Ty::held(Hold::Mut, ty.clone()) } else { ty.clone() };
        LocalDef::new(ty, kind)
    };
    let kind = if signature.gives_mut { LocalKind::Pointer } else { LocalKind::Owned };
    let result = LocalDef::new(signature.result.clone(), kind);
    signature.params.iter().zip(&signature.lent).map(param).chain([result]).collect()
}

pub struct ModuleWriter<'a> {
    pub program: &'a Program<'a>,
    pub module: usize,
    pub layouts: Layouts<'a>,
    pub interned: Interned,
    /// A type that contains ever larger ones, for the error.
    pub endless: Option<crate::checker::types::TypeId>,
    /// Functions that are being put into their callers right now.
    /// The last form of all functions as text, if somebody wants to see it, and the signatures of those that are not here.
    shown: Option<String>,
    declared: BTreeMap<String, String>,
    /// Constants and function definitions.
    text: String,
    pub declarations: BTreeSet<String>,
    strings: HashMap<Vec<u8>, String>,
    queue: VecDeque<Instance>,
    queued: HashSet<Instance>,
    /// How many versions of each function there are for different sizes.
    sized: HashMap<FuncId, usize>,
    generated: Generated,
    /// While functions only run, these are the ones that others mention, with their symbols. Nothing of them is written then.
    pub instances: Option<Vec<(String, Instance)>>,
    /// The constants that this file has.
    pub constants: Writing,
    /// What debuggers have to know.
    pub nodes: debug::Nodes,
}

pub fn const_symbol(env: &Env, id: ConstId) -> String {
    format!("{}:{}", env.modules[id.module].path, env.const_(id).name)
}

pub fn module<'a>(program: &'a Program<'a>, module: usize, start: Option<Start>) -> Generated {
    let mut writer = ModuleWriter::new(program, module);
    if let Some(computed) = &program.inlined {
        writer.constants = Writing::new(computed.clone());
    }
    let interface = &program.env.modules[module];
    for (index, def) in interface.funcs.iter().enumerate() {
        if def.generics.is_empty() && (!def.is_test || program.has_tests) {
            let id = FuncId { module, index };
            writer.request(Instance::Func(id, Vec::new()));
            if program.func(id).generator.is_some() {
                writer.request(Instance::Next(id, Vec::new()));
            }
        }
    }
    // First, because it can need another function.
    if let Err((id, message)) = start.map_or(Ok(()), |start| writer.start(start)) {
        writer.generated.errors.push((id.module, Diagnostic::new(message, program.env.func(id).span.clone())));
    }
    writer.write().0
}

impl ModuleWriter<'_> {
    /// Everything that was requested, and what that needs.
    /// Also gives what was found out about constants on the way.
    pub fn write(mut self) -> (Generated, Writing) {
        let writer = &mut self;
        let program = writer.program;
        while let Some(instance) = writer.queue.pop_front() {
            if let Err(message) = writer.instance(&instance) {
                let env = program.env;
                let (module, span) = match &instance {
                    _ if writer.endless.is_some() => {
                        let id = writer.endless.take().expect("that was asked");
                        (id.module, env.type_(id).span.clone())
                    }
                    Instance::Func(id, _) | Instance::Borrowing(id, _) | Instance::Next(id, _) => {
                        (id.module, env.func(*id).span.clone())
                    }
                    Instance::Const(id) => (id.module, env.const_(*id).span.clone()),
                    Instance::Closure(id, _) => match id.definition {
                        Definition::Func(id) => (id.module, env.func(id).span.clone()),
                        Definition::Const(id) => (id.module, env.const_(id).span.clone()),
                    },
                    Instance::Direct(own) => match own.home {
                        Home::Func(id) => (id.module, env.func(id).span.clone()),
                        Home::Const(id) => (id.module, env.const_(id).span.clone()),
                    },
                    Instance::Dyn(..) => (writer.module, 0..0),
                    Instance::Choose(trait_, ..) => (trait_.id.module, 0..0),
                    Instance::Retain(ty)
                    | Instance::Release(ty)
                    | Instance::RetainContents(ty)
                    | Instance::ReleaseContents(ty)
                    | Instance::Visit(ty)
                    | Instance::VisitContents(ty) => match ty {
                        Ty::Named(id, _) => (id.module, env.type_(*id).span.clone()),
                        _ => unreachable!("{}: {}", env.show(ty), message),
                    },
                };
                writer.generated.errors.push((module, Diagnostic::new(message, span)));
            }
        }
        let module = self.module;
        let ModuleWriter { text, declarations, mut generated, shown, declared, interned, constants, nodes, .. } = self;
        if let Some(shown) = shown {
            let path = if module == CONSTANTS { "-constants" } else { &program.env.modules[module].path };
            let declared: String = declared.into_values().collect();
            generated.shown = format!("module \"{}\"\n{}\n{}\n{}", path, mir::text::types(&interned.types), declared, shown);
        }
        for declaration in declarations {
            generated.text += &declaration;
            generated.text.push('\n');
        }
        generated.text += &text;
        generated.text += &nodes.write();
        (generated, constants)
    }
}

/// The LLVM types of a function: its result, and parameters. A result in memory is written
/// through a first parameter.
#[derive(Debug)]
pub struct Signature {
    pub params: Vec<(Ty, Passing)>,
    /// Which of them are functions that can change variables of the caller.
    pub lent: Vec<bool>,
    pub result: Ty,
    /// The result is a pointer to something that can be changed.
    pub gives_mut: bool,
    /// The last parameter is the function value itself.
    pub is_value: bool,
    /// The last parameter says where the function was called, for messages. For functions of the library.
    pub is_placed: bool,
}

impl<'a> ModuleWriter<'a> {
    pub fn new(program: &'a Program<'a>, module: usize) -> Self {
        ModuleWriter {
            program,
            module,
            layouts: Layouts::new(program),
            interned: Interned::default(),
            endless: None,
            shown: program.shows_functions.then(String::new),
            declared: BTreeMap::new(),
            text: String::new(),
            declarations: BTreeSet::new(),
            strings: HashMap::new(),
            queue: VecDeque::new(),
            queued: HashSet::new(),
            sized: HashMap::new(),
            generated: Generated::default(),
            instances: None,
            constants: Writing::default(),
            nodes: debug::Nodes::default(),
        }
    }

    /// A function of the library with only a few lines. Each module that calls it knows what it does, only so that LLVM can make that a part of its own code. What a
    /// module is compiled to may depend on that, since the library belongs to the compiler.
    fn is_small(&self, instance: &Instance) -> bool {
        let Instance::Func(id, args) = instance else { return false };
        let env = self.program.env;
        if !args.is_empty() || self.module == CONSTANTS || !env.is_library(id.module) || env.func(*id).is_lazy() {
            return false;
        }
        let graph = self.program.func(*id);
        let is_known = !graph.builtin && graph.generator.is_none() && graph.closures.is_empty();
        is_known && graph.blocks.iter().map(|block| block.statements.len() + 1).sum::<usize>() <= SMALL_FUNCTION
    }

    pub fn request(&mut self, instance: Instance) {
        if self.queued.insert(instance.clone()) {
            self.queue.push_back(instance);
        }
    }

    // Symbols

    fn type_symbol(&self, ty: &Ty) -> String {
        self.program.env.symbol(ty)
    }

    /// Always contains a `:`, so it never collides with names from C.
    pub fn symbol(&self, instance: &Instance) -> String {
        let env = self.program.env;
        match instance {
            Instance::Const(id) => const_symbol(env, *id),
            Instance::Func(id, args) => {
                let args: Vec<_> = args.iter().map(|ty| self.type_symbol(ty)).collect();
                let args = if args.is_empty() { args.concat() } else { format!("[{}]", args.join(",")) };
                format!("{}:{}{}", env.modules[id.module].path, env.full_name(*id), args)
            }
            Instance::Borrowing(id, args) => {
                format!("borrowing {}", self.symbol(&Instance::Func(*id, args.clone())))
            }
            Instance::Next(id, args) => format!("next {}", self.symbol(&Instance::Func(*id, args.clone()))),
            Instance::Direct(own) => format!("direct {}", self.program.env.symbol(&Ty::Own(own.clone()))),
            Instance::Closure(id, args) => {
                let definition = match id.definition {
                    // With the tuple or record again, whose names belong to the symbol.
                    Definition::Func(func) => Instance::Func(func, match (&id.shape, env.any_shape(func)) {
                        (Some(shape), Some(whole)) => {
                            let (before, rest) = args.split_at(whole);
                            let (inside, after) = rest.split_at(shape.len());
                            [before, &[shape.with(inside.to_vec())], after].concat()
                        }
                        _ => args.clone(),
                    }),
                    Definition::Const(id) => Instance::Const(id),
                };
                let path: Vec<_> = id.path.iter().map(|index| index.to_string()).collect();
                format!("fn {} in {}", path.join("."), self.symbol(&definition))
            }
            Instance::Choose(trait_, member, ty, own) => {
                let def = env.trait_(trait_.id);
                let path = &env.modules[trait_.id.module].path;
                let args = trait_.args.iter().map(|ty| self.type_symbol(ty)).collect::<Vec<_>>().join(",");
                let args = if args.is_empty() { args } else { format!("[{}]", args) };
                let own = own.iter().map(|ty| self.type_symbol(ty)).collect::<Vec<_>>().join(",");
                let own = if own.is_empty() { own } else { format!("[{}]", own) };
                format!("choose:{}.{}{}.{}{} for {}", path, def.name, args, def.members[*member].name, own, self.type_symbol(ty))
            }
            Instance::Dyn(part, types) => {
                let what = match part {
                    DynPart::Make => "make".to_string(),
                    DynPart::Box => "box".to_string(),
                    DynPart::Table => "table".to_string(),
                    DynPart::Method(index) => format!("method {}", index),
                    DynPart::Call(index) => format!("call {}", index),
                };
                format!("dyn {}:{}", what, types.iter().map(|ty| self.type_symbol(ty)).collect::<Vec<_>>().join(" for "))
            }
            Instance::Retain(ty) => format!("retain:{}", self.type_symbol(ty)),
            Instance::Release(ty) => format!("release:{}", self.type_symbol(ty)),
            Instance::RetainContents(ty) => format!("retain contents:{}", self.type_symbol(ty)),
            Instance::ReleaseContents(ty) => format!("release contents:{}", self.type_symbol(ty)),
            Instance::Visit(ty) => format!("visit:{}", self.type_symbol(ty)),
            Instance::VisitContents(ty) => format!("visit contents:{}", self.type_symbol(ty)),
        }
    }

    pub fn signature(&self, instance: &Instance) -> Signature {
        let env = self.program.env;
        match instance {
            Instance::Const(id) => {
                let result = self.program.known(&env.const_(*id).ty, &[]);
                Signature { params: Vec::new(), lent: Vec::new(), result, gives_mut: false, is_value: false, is_placed: false }
            }
            Instance::Func(id, args) => {
                let def = env.func(*id);
                let params = def.params.iter();
                let params = params.map(|param| (self.program.known(&param.ty, args), passing(param)));
                Signature {
                    params: params.collect(),
                    lent: def.params.iter().map(|param| param.ty.subst(args).is_changing()).collect(),
                    result: self.program.known(&def.result, args),
                    gives_mut: is_mut(&def.result_permission),
                    is_value: false,
                    is_placed: self.program.placed.contains(id),
                }
            }
            Instance::Choose(trait_, member, ty, own) => {
                let member = &env.trait_(trait_.id).members[*member];
                let args = &[&trait_.with(ty)[..], own].concat()[..];
                let params = member.params.iter();
                let params = params.map(|param| (param.ty.subst(args).erased(), passing(param)));
                Signature {
                    params: params.collect(),
                    lent: member.params.iter().map(|param| param.ty.subst(args).is_changing()).collect(),
                    result: member.result.subst(args).erased(),
                    gives_mut: is_mut(&member.result_permission),
                    is_value: false,
                    is_placed: false,
                }
            }
            Instance::Borrowing(id, args) => {
                let mut signature = self.signature(&Instance::Func(*id, args.clone()));
                signature.params.iter_mut().for_each(|(_, passing)| {
                    // It still changes what it changes.
                    if *passing == Passing::Own {
                        *passing = Passing::Borrow;
                    }
                });
                signature.is_value = true;
                signature.is_placed = false;
                signature
            }
            Instance::Next(id, args) => {
                let graph = self.program.func(*id);
                let next = &graph.generator.as_ref().expect("it is a generator").next;
                let result = self.program.known(&next.locals[next.result()].ty, args);
                let state = Ty::Hidden(HiddenId { of: Giver::Func(*id), part: 0 }, args.clone());
                Signature { params: vec![(state, Passing::Mut)], lent: vec![false], result, gives_mut: false, is_value: false, is_placed: false }
            }
            Instance::Direct(own) => {
                let mut signature = self.signature(&Instance::Closure(ClosureId::of(self.program, own), own.args.clone()));
                signature.params.insert(0, (Ty::Own(own.clone()), Passing::Borrow));
                signature.lent.insert(0, false);
                signature.is_value = false;
                signature
            }
            Instance::Closure(id, args) => {
                let whole = id.whole(self.program);
                let graph = id.inside(&whole);
                let ty = |local: &LocalDef| self.program.known(&local.ty, args);
                let passing = |local: &LocalDef| match local.kind {
                    LocalKind::Pointer => Passing::Mut,
                    _ => Passing::Borrow,
                };
                let params = graph.locals[..graph.params].iter();
                Signature {
                    params: params.map(|local| (ty(local), passing(local))).collect(),
                    lent: graph.locals[..graph.params].iter().map(|local| local.ty.subst(args).is_changing()).collect(),
                    result: ty(&graph.locals[graph.result()]),
                    gives_mut: false,
                    is_value: true,
                    is_placed: false,
                }
            }
            Instance::Dyn(part, types) => {
                let boxed = || Ty::Named(env.prelude_type(DYN_BOX).expect("the prelude has it"), vec![types[1].clone()]);
                let plain = |params: Vec<(Ty, Passing)>, result: Ty| Signature { lent: vec![false; params.len()], params, result, gives_mut: false, is_value: false, is_placed: false };
                match part {
                    DynPart::Make => plain(vec![(types[1].clone(), Passing::Own)], types[0].clone()),
                    DynPart::Box => plain(vec![(types[1].clone(), Passing::Own)], boxed()),
                    DynPart::Table => plain(Vec::new(), Ty::Prim(Prim::Int(64, false))),
                    DynPart::Method(index) | DynPart::Call(index) => {
                        let Ty::Dyn(own) = &types[0] else { unreachable!("{:?}", types) };
                        let (trait_, member) = env.dyn_methods(own).swap_remove(*index);
                        let member = &env.trait_(trait_.id).members[member];
                        let args = trait_.with(&types[0]);
                        let mut params: Vec<_> = member.params.iter().map(|param| (param.ty.subst(&args).erased(), passing(param))).collect();
                        if let DynPart::Method(_) = part {
                            params[0].0 = boxed();
                        }
                        Signature { lent: member.params.iter().map(|param| param.ty.subst(&args).is_changing()).collect(), ..plain(params, member.result.subst(&args).erased()) }
                    }
                }
            }
            _ => unreachable!("only of functions and constants"),
        }
    }

    /// The type of the result, and the types of the parameters that are really passed.
    fn llvm_signature(&mut self, signature: &Signature) -> Result<(&'static str, Vec<&'static str>), String> {
        let mut params = Vec::new();
        let result = self.layouts.of(&signature.result)?;
        let result = match result.scalar() {
            _ if signature.gives_mut => "ptr",
            Some(ty) => ty,
            None => {
                if result.size > 0 {
                    params.push("ptr");
                }
                "void"
            }
        };
        for (ty, passing) in &signature.params {
            let layout = self.layouts.of(ty)?;
            if *passing == Passing::Mut {
                params.push("ptr");
            } else if layout.size > 0 {
                params.push(layout.scalar().unwrap_or("ptr"));
            }
        }
        if signature.is_value || signature.is_placed {
            params.push("ptr");
        }
        Ok((result, params))
    }

    /// Make sure that a function exists, here or in its own module. Returns its name in LLVM.
    pub fn reference(&mut self, instance: Instance) -> Result<String, String> {
        let env = self.program.env;
        let name = self.symbol(&instance);
        let symbol = quote(&name);
        let (types, home): (&[Ty], usize) = match &instance {
            Instance::Func(id, args) | Instance::Borrowing(id, args) | Instance::Next(id, args) => (args, id.module),
            Instance::Const(id) => (&[], if self.program.is_inlined(*id) { self.module } else { CONSTANTS }),
            Instance::Direct(own) => (&own.args, self.module),
            Instance::Closure(id, args) => (args, if let Definition::Const(_) = id.definition { CONSTANTS } else { id.module() }),
            Instance::Dyn(_, types) => (types, self.module),
            Instance::Choose(_, _, ty, _)
            | Instance::Retain(ty)
            | Instance::Release(ty)
            | Instance::RetainContents(ty)
            | Instance::ReleaseContents(ty)
            | Instance::Visit(ty)
            | Instance::VisitContents(ty) => (std::slice::from_ref(ty), self.module),
        };
        if types.iter().map(size).sum::<usize>() > MAX_TYPE_SIZE {
            let what = match &instance {
                Instance::Func(id, _) | Instance::Borrowing(id, _) | Instance::Next(id, _) => {
                    let has_function = types.iter().any(|ty| ty.any(&mut |ty| matches!(ty, Ty::Own(_))));
                    let advice = if has_function { ". If it calls itself with another function each time, let it take a `dyn (A) -> B`, and pass on a `.dyn`" } else { "" };
                    format!("this needs versions of `{}` for infinitely many types{}", env.func(*id).name, advice)
                }
                Instance::Closure(..) | Instance::Direct(_) => "this needs versions of a function for infinitely many types".to_string(),
                _ => "this type contains infinitely many other types".to_string(),
            };
            return Err(what);
        }
        if let Some(instances) = &mut self.instances {
            instances.push((name, instance));
            return Ok(symbol);
        }
        if let Instance::Func(id, args) | Instance::Borrowing(id, args) = &instance {
            let has_size = args.iter().any(|ty| ty.any(&mut |ty| matches!(ty, Ty::Size(_))));
            if has_size && !self.queued.contains(&instance) {
                let count = self.sized.entry(*id).or_default();
                *count += 1;
                if *count > MAX_SIZES {
                    let name = &env.func(*id).name;
                    return Err(format!("this needs versions of `{}` for more than {} sizes. It cannot call itself with another size each time", name, MAX_SIZES));
                }
            }
        }
        // Every module has its own copy of these, and the linker keeps one.
        // Functions without a name are only known in their own module. If something that is copied has one, it is copied with that, and so it is for a constant, which `read` knows of.
        // What a generator does is known to others, as its state is. They have a copy, so that LLVM can make it a part of their loops.
        let is_copied = !types.is_empty() || matches!(instance, Instance::Borrowing(..) | Instance::Direct(_) | Instance::Closure(..) | Instance::Next(..));
        if is_copied || home == self.module || self.is_small(&instance) {
            self.request(instance);
        } else {
            let signature = self.signature(&instance);
            let (result, params) = self.llvm_signature(&signature)?;
            self.declarations.insert(format!("declare {} {}({})", result, symbol, params.join(", ")));
            self.show_declaration(&name, &signature)?;
        }
        Ok(symbol)
    }

    /// A function of the runtime, declared like `ptr @end_string_add(ptr, ptr)`.
    fn runtime(&mut self, declaration: &str) {
        self.declarations.insert(format!("declare {}", declaration));
    }

    /// Counting is done inline. Constants have a count of zero and may not be written to.
    fn counting(&mut self) {
        // While there is only one thread, counts are changed in the ordinary way, which is faster.
        let start = |name: &str| {
            format!(
                "%count = load atomic i64, ptr %object unordered, align 8\n  %constant = icmp eq i64 %count, 0\n  \
                 br i1 %constant, label %{}, label %counted\ncounted:\n  %threads = load i8, ptr @end_threads\n  \
                 %alone = icmp eq i8 %threads, 0\n  br i1 %alone, label %plain, label %atomic",
                name
            )
        };
        self.declarations.insert(format!(
            "@end_threads = external global i8\n\
             define linkonce_odr void @\"-retain\"(ptr %object) nounwind {{\n  {}\nplain:\n  \
             %more = add i64 %count, 1\n  store i64 %more, ptr %object, align 8\n  br label %done\natomic:\n  \
             atomicrmw add ptr %object, i64 1 monotonic, align 8\n  br label %done\n\
             done:\n  ret void\n}}\n\
             ; Whether that was the last owner.\n\
             define linkonce_odr i1 @\"-release\"(ptr %object) nounwind {{\n  {}\nplain:\n  \
             %less = sub i64 %count, 1\n  store i64 %less, ptr %object, align 8\n  \
             %last = icmp eq i64 %less, 0\n  ret i1 %last\natomic:\n  \
             %before = atomicrmw sub ptr %object, i64 1 acq_rel, align 8\n  \
             %final = icmp eq i64 %before, 1\n  ret i1 %final\nkeep:\n  ret i1 false\n}}",
            start("done"),
            start("keep")
        ));
    }

    // Constants

    /// A `String` that is part of the program.
    pub fn string(&mut self, text: &str) -> String {
        let key = [b"s", text.as_bytes()].concat();
        if let Some(name) = self.strings.get(&key) {
            return name.clone();
        }
        let name = format!("@string.{}", self.strings.len());
        let length = text.len();
        let _ = writeln!(
            self.text,
            "{} = private unnamed_addr constant {{ i64, i64, ptr, [{} x i8] }} {{ i64 0, i64 {}, ptr getelementptr (i8, ptr {0}, i64 24), [{1} x i8] c\"{}\\00\" }}, align 8",
            name,
            length + 1,
            length,
            escape(text.as_bytes())
        );
        self.strings.insert(key, name.clone());
        name
    }

    /// A variant without values needs no space on the heap.
    fn constant_box(&mut self, tag: &str, index: usize, size: u64, align: u64) -> String {
        let key = format!("b{} {} {} {}", tag, index, size, align).into_bytes();
        if let Some(name) = self.strings.get(&key) {
            return name.clone();
        }
        let name = format!("@box.{}", self.strings.len());
        let tag_size = if tag == "i8" { 1 } else { 4 };
        let _ = writeln!(
            self.text,
            "{} = private unnamed_addr constant <{{ i64, {}, [{} x i8] }}> <{{ i64 0, {1} {}, [{2} x i8] zeroinitializer }}>, align 8",
            name,
            tag,
            size - tag_size,
            index
        );
        self.strings.insert(key, name.clone());
        name
    }

    /// The value for a function that captures nothing.
    fn constant_closure(&mut self, code: &str) -> String {
        let key = [b"f", code.as_bytes()].concat();
        if let Some(name) = self.strings.get(&key) {
            return name.clone();
        }
        let name = format!("@function.{}", self.strings.len());
        let _ = writeln!(
            self.text,
            "{} = private unnamed_addr constant {{ i64, ptr, ptr }} {{ i64 0, ptr {}, ptr null }}, align 8",
            name, code
        );
        self.strings.insert(key, name.clone());
        name
    }

    /// A number for each function that is checked, which starts at zero.
    fn counter(&mut self, name: &str) -> String {
        let counter = format!("@calls.{}", self.strings.len());
        self.strings.insert(format!("c{} {}", self.strings.len(), name).into_bytes(), counter.clone());
        let _ = writeln!(self.text, "{} = internal global i64 0", counter);
        counter
    }

    fn message(&mut self, text: &str) -> String {
        let bytes = [text.as_bytes(), b"\0"].concat();
        let key = [b"m", &bytes[..]].concat();
        if let Some(name) = self.strings.get(&key) {
            return name.clone();
        }
        let name = format!("@message.{}", self.strings.len());
        let _ = writeln!(
            self.text,
            "{} = private unnamed_addr constant [{} x i8] c\"{}\"",
            name,
            bytes.len(),
            escape(&bytes)
        );
        self.strings.insert(key, name.clone());
        name
    }

    // Functions

    fn instance(&mut self, instance: &Instance) -> Result<(), String> {
        let program = self.program;
        let symbol = self.symbol(instance);
        match instance {
            Instance::Func(id, args) => {
                let graph = program.func(*id);
                let signature = self.signature(instance);
                let code = if graph.builtin {
                    self.show_declaration(&symbol, &signature)?;
                    let mut writer = FunctionWriter::new(self, id.module);
                    match program.env.is_library(id.module) && !program.env.modules[id.module].has_c {
                        true => writer.builtin(&program.env.func(*id).name, &signature)?,
                        false => writer.foreign(*id, &signature)?,
                    }
                    let code = writer.finish();
                    let name = &program.env.func(*id).name;
                    if program.checks_promises && !UNCHECKED.contains(&&name[..]) {
                        let plain = format!("plain {}", symbol);
                        self.define("internal ", &plain, &symbol, &signature, code)?;
                        let mut writer = FunctionWriter::new(self, id.module);
                        writer.promise(name, &quote(&plain), &signature)?;
                        writer.finish()
                    } else {
                        code
                    }
                } else {
                    self.compile(instance, &symbol, &signature)?
                };
                let linkage = match args.is_empty() {
                    true if id.module != self.module => "available_externally ",
                    true => "",
                    false => "linkonce_odr ",
                };
                if program.env.func(*id).is_lazy() {
                    self.define(linkage, &format!("{}.value", symbol), &symbol, &signature, code)?;
                    return self.constant(&symbol, &signature.result, linkage);
                }
                self.define(linkage, &symbol, &symbol, &signature, code)
            }
            Instance::Const(id) => {
                let signature = self.signature(instance);
                if self.write_known(*id, &symbol, &signature)? {
                    self.generated.calls.push((symbol, Vec::new()));
                    return Ok(());
                }
                self.show_declaration(&symbol, &signature)?;
                // What computes it is a function of its own.
                let name = format!("{}.value", symbol);
                let code = self.compile(instance, &name, &signature)?;
                self.define("internal ", &name, &symbol, &signature, code)?;
                self.constant(&symbol, &signature.result, "")
            }
            Instance::Next(..) => {
                let signature = self.signature(instance);
                let code = self.compile(instance, &symbol, &signature)?;
                self.define("linkonce_odr ", &symbol, &symbol, &signature, code)
            }
            Instance::Closure(_, args) => {
                let signature = self.signature(instance);
                let code = self.compile(instance, &symbol, &signature)?;
                let linkage = if args.is_empty() { "internal " } else { "linkonce_odr " };
                self.define(linkage, &symbol, &symbol, &signature, code)
            }
            Instance::Choose(..) | Instance::Borrowing(..) | Instance::Direct(_) => {
                let signature = self.signature(instance);
                let code = self.compile(instance, &symbol, &signature)?;
                self.define("linkonce_odr ", &symbol, &symbol, &signature, code)
            }
            Instance::Dyn(part, types) => {
                let signature = self.signature(instance);
                let code = match part {
                    DynPart::Box | DynPart::Method(_) => self.compile(instance, &symbol, &signature)?,
                    _ => {
                        self.show_declaration(&symbol, &signature)?;
                        self.dyn_border(*part, types, &symbol, &signature)?
                    }
                };
                self.define("linkonce_odr ", &symbol, &symbol, &signature, code)
            }
            Instance::Retain(ty) => self.counting_function(&symbol, ty, Count::Retain, false),
            Instance::Release(ty) => self.counting_function(&symbol, ty, Count::Release, false),
            Instance::RetainContents(ty) => self.counting_function(&symbol, ty, Count::Retain, true),
            Instance::ReleaseContents(ty) => self.counting_function(&symbol, ty, Count::Release, true),
            Instance::Visit(ty) => self.counting_function(&symbol, ty, Count::Visit, false),
            Instance::VisitContents(ty) => self.counting_function(&symbol, ty, Count::Visit, true),
        }
    }

    /// The last form of a function with these types, before anything has checked it. That is all that somebody needs who only wants to run it.
    pub fn form(&mut self, instance: &Instance, symbol: &str, signature: &Signature) -> Result<Built, String> {
        let program = self.program;
        let whole = |definition: Definition, shape: Option<PartsShape>| ClosureId { definition, shape, path: Vec::new() };
        let made;
        let own;
        let inside;
        let found: Graph;
        let (graph, definition, args): (&ir::Function, Option<ClosureId>, &[Ty]) = match instance {
            Instance::Func(id, args) => {
                let (shape, flat) = program.shape_of(*id, args).unzip();
                own = flat.unwrap_or_else(|| args.clone());
                found = program.graph(*id, shape.as_ref());
                (&found, Some(whole(Definition::Func(*id), shape)), &own)
            }
            Instance::Next(id, args) => {
                let graph = program.func(*id).generator.as_ref().expect("it is a generator");
                (&graph.next, Some(whole(Definition::Func(*id), None)), args)
            }
            Instance::Const(id) => (program.const_(*id), Some(whole(Definition::Const(*id), None)), &[]),
            Instance::Closure(id, args) => {
                found = id.whole(program);
                (id.inside(&found), Some(id.clone()), args)
            }
            Instance::Direct(own) => {
                let id = ClosureId::of(program, own);
                found = id.whole(program);
                // The functions inside of this one are found by where it is written.
                inside = id.inside(&found);
                made = inside.with_captured(Ty::Own(own.clone()));
                return build::build(self, &made, Some(&id), &own.args, symbol.to_string(), signature, Some(inside));
            }
            Instance::Choose(trait_, member, ty, own) => {
                made = build::choosing(signature, trait_, *member, ty, own);
                (&made, None, &[])
            }
            // Calls the real function with values of its own.
            Instance::Borrowing(id, args) => {
                let owning = self.signature(&Instance::Func(*id, args.clone()));
                made = build::borrowing(signature, &owning, *id, args);
                (&made, None, &[])
            }
            Instance::Dyn(DynPart::Box, types) => {
                made = build::boxing(signature, &types[0], &types[1]);
                (&made, None, &[])
            }
            Instance::Dyn(DynPart::Method(index), types) => {
                let Ty::Dyn(own) = &types[0] else { unreachable!("{:?}", types) };
                let (trait_, member) = program.env.dyn_methods(own).swap_remove(*index);
                made = build::unboxing(signature, trait_, member, &types[1]);
                (&made, None, &[])
            }
            _ => unreachable!("only the compiler knows what these do"),
        };
        build::build(self, graph, definition.as_ref(), args, symbol.to_string(), signature, None)
    }

    /// The name of the table that a `DynPart::Table` gives.
    pub fn dyn_table(&self, instance: &Instance) -> String {
        quote(&format!("{}.methods", self.symbol(instance)))
    }

    /// The parts of a `dyn` where a handle becomes a box, or the other way around.
    fn dyn_border(&mut self, part: DynPart, types: &[Ty], symbol: &str, signature: &Signature) -> Result<Code, String> {
        let (result, params) = self.llvm_signature(signature)?;
        let args = params.iter().enumerate().map(|(index, ty)| format!("{} %p{}", ty, index)).collect::<Vec<_>>().join(", ");
        let mut called = Vec::new();
        let text = match part {
            DynPart::Make => {
                let instance = Instance::Dyn(DynPart::Box, types.to_vec());
                called.push(self.symbol(&instance));
                format!("  %made = call ptr {}({})\n  ret ptr %made\n", self.reference(instance)?, args)
            }
            DynPart::Table => {
                let Ty::Dyn(own) = &types[0] else { unreachable!("{:?}", types) };
                let boxed = Ty::Named(self.program.env.prelude_type(DYN_BOX).expect("the prelude has it"), vec![types[1].clone()]);
                let methods = (0..self.program.env.dyn_methods(own).len()).map(|index| Instance::Dyn(DynPart::Method(index), types.to_vec()));
                let mut all = Vec::new();
                for instance in std::iter::once(Instance::ReleaseContents(boxed)).chain(methods) {
                    called.push(self.symbol(&instance));
                    all.push(format!("ptr {}", self.reference(instance)?));
                }
                let table = quote(&format!("{}.methods", symbol));
                debug_assert_eq!(table, self.dyn_table(&Instance::Dyn(part, types.to_vec())));
                let _ = writeln!(self.text, "{} = linkonce_odr constant [{} x ptr] [{}], align 8", table, all.len(), all.join(", "));
                format!("  ret i64 ptrtoint (ptr {} to i64)\n", table)
            }
            DynPart::Call(index) => {
                // The address for a result in the memory comes first.
                let own = (result == "void" && params.len() > 0 && self.layouts.of(&signature.result)?.size > 0) as usize;
                let object = match signature.params[0].1 {
                    Passing::Mut => format!("  %object = load ptr, ptr %p{}, align 8\n", own),
                    _ => format!("  %object = getelementptr i8, ptr %p{}, i64 0\n", own),
                };
                let call = format!("call {} %method({})", result, args);
                let end = if result == "void" { format!("  {}\n  ret void\n", call) } else { format!("  %result = {}\n  ret {} %result\n", call, result) };
                format!(
                    "{}  %inside = getelementptr i8, ptr %object, i64 {}\n  %methods = load ptr, ptr %inside, align 8\n  \
                     %place = getelementptr ptr, ptr %methods, i64 {}\n  %method = load ptr, ptr %place, align 8\n{}",
                    object, BOX_HEADER, index + 1, end
                )
            }
            _ => unreachable!("these have a graph"),
        };
        Ok(Code { text, calls: called, next_steps: None, subprogram: None })
    }

    /// The module of the source code of a function.
    pub fn home(&self, instance: &Instance) -> usize {
        let env = self.program.env;
        let constant = |id: &ConstId| env.const_(*id).nameless.unwrap_or(id.module);
        match instance {
            Instance::Func(id, _) | Instance::Borrowing(id, _) | Instance::Next(id, _) => env.written(*id).module,
            Instance::Const(id) => constant(id),
            Instance::Closure(id, _) => match id.definition {
                Definition::Func(id) => env.written(id).module,
                Definition::Const(id) => constant(&id),
            },
            Instance::Direct(own) => match own.home {
                Home::Func(id) => env.written(id).module,
                Home::Const(id) => constant(&id),
            },
            _ => self.module,
        }
    }

    /// The last form of a function as LLVM code, once it is checked.
    fn compile(&mut self, instance: &Instance, symbol: &str, signature: &Signature) -> Result<Code, String> {
        let home = self.home(instance);
        let mut built = self.form(instance, symbol, signature)?;
        let Built { function, names, .. } = &mut built;
        let types = &self.interned.types;
        mir::optimize::lend(types, function);
        let found = mir::check::annotate(types, function)
            .and_then(|()| mir::optimize::simplify(types, function))
            // Whatever was done before that, only what passes this becomes a program.
            .and_then(|()| mir::check::check(types, function));
        if let Some(shown) = &mut self.shown {
            *shown += &mir::text::function(types, function, names);
            shown.push('\n');
        }
        if let Err(error) = found {
            let text = mir::text::function(types, function, names);
            panic!("`{}` could use memory wrongly: {}\n{}", symbol, error, text);
        }
        #[cfg(test)]
        mir::tests::plant_mistakes(types, function);
        let (debug, variables) = self.debug_function(instance, &built).unzip();
        let Built { function, calls, .. } = built;
        let mut writer = FunctionWriter::new(self, home);
        writer.debug = debug;
        writer.function(&function, signature, &variables.unwrap_or_default())?;
        let mut code = writer.finish();
        code.calls.extend(calls);
        if let Instance::Next(..) = instance {
            let ends = function.blocks.iter().filter(|block| block.end.targets().len() > 1).count();
            code.next_steps = Some(function.blocks.iter().map(|block| block.statements.len()).sum::<usize>() + ends);
        }
        Ok(code)
    }

    /// For those that read the last form: what another function expects and gives.
    pub fn show_declaration(&mut self, symbol: &str, signature: &Signature) -> Result<(), String> {
        if self.shown.is_some() && !self.declared.contains_key(symbol) {
            let found = self.concrete(signature)?;
            let text = mir::text::declaration(&self.interned.types, symbol, &found);
            self.declared.insert(symbol.to_string(), text);
        }
        Ok(())
    }

    /// Retains or releases all elements of a `Vec`. Gets a pointer to what follows the count.
    fn counting_elements(&mut self, symbol: &str, element: &Ty, count: Count) -> Result<(), String> {
        let layout = self.layouts.of(element)?;
        let mut code = "  ret void\n".to_string();
        if layout.counted {
            let function = self.reference(match count {
                Count::Retain => Instance::Retain(element.clone()),
                Count::Release => Instance::Release(element.clone()),
                Count::Visit => Instance::Visit(element.clone()),
            })?;
            code = format!(
                "  %length = load i64, ptr %p0, align 8\n  \
                 %elements = getelementptr inbounds i8, ptr %p0, i64 {}\n  br label %start\nstart:\n  \
                 %index = phi i64 [ 0, %entry ], [ %next, %again ]\n  \
                 %more = icmp ult i64 %index, %length\n  br i1 %more, label %again, label %done\nagain:\n  \
                 %offset = mul i64 %index, {}\n  \
                 %element = getelementptr inbounds i8, ptr %elements, i64 %offset\n  \
                 call void {}(ptr %element)\n  %next = add i64 %index, 1\n  br label %start\ndone:\n  ret void\n",
                VEC_ELEMENTS - BOX_HEADER,
                layout.size,
                function
            );
        }
        let name = quote(symbol);
        let _ = write!(self.text, "\ndefine linkonce_odr void {}(ptr %p0) nounwind \"probe-stack\"=\"inline-asm\" {{\nentry:\n{}}}\n", name, code);
        Ok(())
    }

    fn define(
        &mut self,
        linkage: &str,
        name: &str,
        symbol: &str,
        signature: &Signature,
        code: Code,
    ) -> Result<(), String> {
        let (result, params) = self.llvm_signature(signature)?;
        let numbered: Vec<_> =
            params.iter().enumerate().map(|(i, ty)| format!("{} %p{}", ty, i)).collect();
        // A function that gets another one, such as `map`, calls it for each element. That is only a part of the loop if both are inlined.
        let gets_function = signature.params.iter().any(|(ty, _)| matches!(ty.unheld(), Ty::Func(..) | Ty::Own(_)));
        // One that gives a `mut` is usually a few lines that find a place, such as `map.mut.at(key)`.
        let hint = match code.next_steps {
            _ if signature.gives_mut => " alwaysinline",
            // A generator is only as fast as a loop if whoever asks for its values can see all of its state, which LLVM does not expect.
            Some(steps) if steps <= SMALL_NEXT => " alwaysinline",
            _ if gets_function || code.next_steps.is_some() => " inlinehint",
            _ => "",
        };
        // Without a pointer to the frame, `gdb` stops before the parameters of a recursive call are there.
        let keeps_frame = self.program.debug.as_ref().map_or(false, |info| !info.is_optimized);
        let frame = if keeps_frame { " \"frame-pointer\"=\"all\"" } else { "" };
        let debug = code.subprogram.map_or(String::new(), |node| format!("{} !dbg !{}", frame, node));
        let _ = write!(
            self.text,
            "\ndefine {}{} {}({}) nounwind{} \"probe-stack\"=\"inline-asm\"{} {{\nentry:\n{}}}\n",
            linkage,
            result,
            quote(name),
            numbered.join(", "),
            hint,
            debug,
            code.text
        );
        self.generated.calls.push((symbol.to_string(), code.calls));
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    /// What C calls for a function that it got as an argument. It turns what C gives into values of the program, and releases them.
    fn bridge(
        &mut self,
        id: FuncId,
        param: usize,
        home: usize,
        params: &[(Cross, Ty)],
        result: Option<Prim>,
        is_given: bool,
    ) -> Result<(), String> {
        let env = self.program.env;
        let def = env.func(id);
        let name = self.message(&format!("`{}`", def.name));
        let mut writer = FunctionWriter::new(self, home);
        let mut args = Vec::new();
        let mut given = Vec::new();
        if is_given {
            // It can come from a thread that the program does not know.
            writer.module.runtime("void @end_enter()");
            writer.module.runtime("void @end_leave()");
            writer.line("call void @end_enter()".to_string());
        }
        for (index, (cross, ty)) in params.iter().enumerate() {
            let param = format!("%p{}", index + 1);
            match cross {
                Cross::Prim(prim) => args.push(format!("{} {}", in_register(*prim), param)),
                Cross::MaybeHandle(_) => {
                    let layout = writer.layout(ty)?;
                    let space = writer.space(layout.size, layout.align);
                    writer.store_given(*cross, &param, &space, ty, &name)?;
                    args.push(format!("ptr {}", space));
                }
                _ => {
                    writer.expect_given(&param, &name);
                    args.push(format!("ptr {}", param));
                    // The handles stay with C.
                    if let Cross::Text | Cross::List(_) = cross {
                        let layout = writer.layout(ty)?;
                        let space = writer.space(layout.size, layout.align);
                        writer.store_as(&param, &space, &layout);
                        given.push((space, ty.clone()));
                    }
                }
            }
        }
        args.push("ptr %p0".to_string());
        let code = writer.offset("%p0", CLOSURE_CODE);
        let code = writer.value(format!("load ptr, ptr {}, align 8", code));
        let call = format!("call {} {}({})", result.map_or("void", in_register), code, args.join(", "));
        let value = match result {
            Some(_) => writer.value(call),
            None => {
                writer.line(call);
                String::new()
            }
        };
        for (space, ty) in given {
            writer.count(&space, &ty, Count::Release)?;
        }
        if is_given {
            writer.line("call void @end_leave()".to_string());
        }
        writer.line(result.map_or("ret void".to_string(), |prim| format!("ret {} {}", in_register(prim), value)));
        let code = writer.finish();
        let types = params.iter().map(|(cross, _)| match cross {
            Cross::Prim(prim) => c_type(*prim),
            _ => "ptr",
        });
        let types: Vec<_> = ["ptr"].into_iter().chain(types).enumerate().map(|(index, ty)| format!("{} %p{}", ty, index)).collect();
        let _ = write!(
            self.text,
            "\ndefine {} @{}({}) nounwind \"probe-stack\"=\"inline-asm\" {{\nentry:\n{}}}\n",
            result.map_or("void".to_string(), |prim| reversed(c_type(prim))),
            foreign::bridge_symbol(env, id, param),
            types.join(", "),
            code.text
        );
        Ok(())
    }

    /// Retains or releases all parts of a value.
    fn counting_function(&mut self, symbol: &str, ty: &Ty, count: Count, contents: bool) -> Result<(), String> {
        let layout = if contents { self.layouts.contents(ty)? } else { self.layouts.of(ty)? };
        if let (LayoutKind::Vec(element), true) = (&layout.kind, contents) {
            return self.counting_elements(symbol, element, count);
        }
        let module = self.module;
        let mut writer = FunctionWriter::new(self, module);
        match layout.scalar() {
            Some(_) => writer.count("%p0", ty, count)?,
            None => writer.count_parts("%p0", &layout, count)?,
        }
        let code = writer.finish();
        let _ = write!(
            self.text,
            "\ndefine linkonce_odr void {}(ptr %p0) nounwind \"probe-stack\"=\"inline-asm\" {{\nentry:\n{}  ret void\n}}\n",
            quote(symbol),
            code.text
        );
        Ok(())
    }

    /// Something that never changes, with this type and value in LLVM.
    pub fn global(&mut self, ty: &str, value: &str) -> String {
        let name = format!("@data.{}", self.strings.len());
        self.strings.insert(name.clone().into_bytes(), name.clone());
        let _ = writeln!(self.text, "{} = private unnamed_addr constant {} {}, align 8", name, ty, value);
        name
    }

    /// The function for a constant whose value is known.
    pub fn define_constant(&mut self, symbol: &str, result: &str, param: &str, code: &str) {
        let name = quote(symbol);
        let linkage = if self.module == CONSTANTS { "" } else { "linkonce_odr " };
        let _ = write!(self.text, "\ndefine {}{} {}({}) nounwind \"probe-stack\"=\"inline-asm\" {{\n{}}}\n", linkage, result, name, param, code);
    }

    /// A constant is computed when it is first used. With a `linkage`, several modules can have it, and share one value.
    fn constant(&mut self, symbol: &str, ty: &Ty, linkage: &str) -> Result<(), String> {
        let layout = self.layouts.of(ty)?;
        let part = |part: &str| quote(&format!("{}.{}", symbol, part));
        let (compute, stored, ready) = (part("value"), part("stored"), part("ready"));
        let retain = match layout.counted {
            true => format!("  call void {}(ptr {})\n", self.reference(Instance::Retain(ty.clone()))?, stored),
            false => String::new(),
        };
        // Only one thread computes it.
        self.runtime("i1 @end_enter_constant(ptr)");
        self.runtime("void @end_leave_constant(ptr)");
        let align = layout.align;
        let (result, params, call, give) = match layout.scalar() {
            Some(ty) => (
                ty,
                "",
                format!("  %new = call {ty} {compute}()\n  store {ty} %new, ptr {stored}, align {align}\n"),
                format!("  %value = load {ty}, ptr {stored}, align {align}\n  ret {ty} %value\n"),
            ),
            None if layout.size == 0 => {
                ("void", "", format!("  call void {compute}()\n"), "  ret void\n".to_string())
            }
            None => (
                "void",
                "ptr %p0",
                format!("  call void {compute}(ptr {stored})\n"),
                format!("  {}\n  ret void\n", self.copy("%p0", &stored, layout.size, layout.align)),
            ),
        };
        let _ = write!(
            self.text,
            "{stored} = {shared}global [{size} x i8] zeroinitializer, align {align}\n\
             {ready} = {shared}global i8 0\n\
             define {linkage}{result} {name}({params}) nounwind \"probe-stack\"=\"inline-asm\" {{\n  %ready = load atomic i8, ptr {ready} acquire, align 1\n  \
             %is_ready = icmp eq i8 %ready, 1\n  br i1 %is_ready, label %use, label %enter\nenter:\n  \
             %is_first = call i1 @end_enter_constant(ptr {ready})\n  br i1 %is_first, label %compute, label %use\ncompute:\n{call}  \
             call void @end_leave_constant(ptr {ready})\n  br label %use\nuse:\n{retain}{give}}}\n",
            size = layout.size,
            name = quote(symbol),
            shared = if linkage.is_empty() { "internal " } else { linkage },
        );
        Ok(())
    }

    pub fn copy(&mut self, to: &str, from: &str, size: u64, align: u64) -> String {
        self.runtime("void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)");
        format!(
            "call void @llvm.memcpy.p0.p0.i64(ptr align {0} {1}, ptr align {0} {2}, i64 {3}, i1 false)",
            align, to, from, size
        )
    }

    /// What the operating system calls.
    fn start(&mut self, start: Start) -> Result<(), (FuncId, String)> {
        let code = match &start {
            Start::Main(main, ending) => {
                self.ending(*main, ending, "").map_err(|message| (*main, message))? + "  ret i32 %end\n"
            }
            Start::Tests(tests) => {
                self.runtime("i32 @end_test_number()");
                self.runtime("i32 @end_test_done(i32)");
                let cases: Vec<_> = (0..tests.len()).map(|index| format!("i32 {0}, label %t{0}", index)).collect();
                let mut code = format!(
                    "  %number = call i32 @end_test_number()\n  switch i32 %number, label %none [{}]\nnone:\n  ret i32 2\n",
                    cases.join(" ")
                );
                for (index, (test, ending)) in tests.iter().enumerate() {
                    let name = format!("t{}.", index);
                    let call = self.ending(*test, ending, &name).map_err(|message| (*test, message))?;
                    code += &format!(
                        "t{index}:\n{call}  %{name}done = call i32 @end_test_done(i32 %{name}end)\n  ret i32 %{name}done\n"
                    );
                }
                code
            }
        };
        self.runtime("void @end_start(i32, ptr)");
        self.runtime("void @end_finish()");
        self.runtime("i32 @end_code(i32)");
        let _ = write!(
            self.text,
            "\ndefine i32 @main(i32 %count, ptr %values) {{\n  call void @end_start(i32 %count, ptr %values)\n{}}}\n",
            code
        );
        Ok(())
    }

    /// Calls `main` or a test, and puts the exit code into `%code`, with something in front of the names.
    fn ending(&mut self, id: FuncId, ending: &Ending, prefix: &str) -> Result<String, String> {
        let name = self.reference(Instance::Func(id, Vec::new()))?;
        let code = match ending {
            Ending::Success => format!("  call void {}()\n  %{}code = add i32 0, 0\n", name, prefix),
            Ending::Code => format!("  %{}code = call i32 {}()\n", prefix, name),
            Ending::Report(report, error) => {
                let layout = self.layouts.of(&self.program.env.func(id).result.erased())?;
                let report = self.reference(Instance::Func(*report, vec![error.clone()]))?;
                match layout.scalar() {
                    Some(ty) => {
                        format!("  %{0}result = call {1} {2}()\n  %{0}code = call i32 {3}({1} %{0}result)\n", prefix, ty, name, report)
                    }
                    None => format!(
                        "  %{0}result = alloca [{1} x i8], align {2}\n  call void {3}(ptr %{0}result)\n  \
                         %{0}code = call i32 {4}(ptr %{0}result)\n",
                        prefix, layout.size, layout.align, name, report
                    ),
                }
            }
        };
        Ok(code + &format!("  call void @end_finish()\n  %{0}end = call i32 @end_code(i32 %{0}code)\n", prefix))
    }
}

pub fn size(ty: &Ty) -> usize {
    let mut count = 0;
    ty.any(&mut |_| {
        count += 1;
        false
    });
    count
}

/// A name for use in LLVM, where quotes allow any character.
fn quote(symbol: &str) -> String {
    format!("@\"{}\"", escape(symbol.as_bytes()))
}

/// The type of an argument for C, which can expect that small numbers fill the whole register.
fn c_type(prim: Prim) -> &'static str {
    match prim {
        Prim::Bool => "i1 zeroext",
        Prim::Int(8, true) => "i8 signext",
        Prim::Int(8, false) => "i8 zeroext",
        Prim::Int(16, true) => "i16 signext",
        Prim::Int(16, false) => "i16 zeroext",
        Prim::Int(32, _) | Prim::Char => "i32",
        Prim::Int(..) => "i64",
        Prim::Float(64) => "double",
        Prim::Float(_) => "float",
        Prim::String => unreachable!("a text is a `Cross::Text`"),
    }
}

fn in_register(prim: Prim) -> &'static str {
    c_type(prim).split(' ').next().unwrap_or_default()
}

/// `signext i8`, as it is written for a result.
fn reversed(ty: &str) -> String {
    ty.split(' ').rev().collect::<Vec<_>>().join(" ")
}

/// In a struct of C.
fn in_struct(cross: Cross) -> &'static str {
    match cross {
        Cross::Prim(Prim::Bool) => "i8",
        Cross::Prim(prim) => in_register(prim),
        _ => "ptr",
    }
}

/// An `Option` with a pointer: the type of its tag, the tag of `Some`, and where the pointer is.
fn maybe(layout: &Layout) -> (&'static str, i64, u64) {
    let LayoutKind::Enum { tag, variants, .. } = &layout.kind else { unreachable!("{:?}", layout) };
    let some = variants.iter().position(|values| !values.is_empty()).expect("an `Option` has a `Some`");
    (tag, some as i64, variants[some][0].0)
}

pub fn escape(bytes: &[u8]) -> String {
    let mut text = String::new();
    for byte in bytes {
        match byte {
            b'"' | b'\\' | 0..=0x1f | 0x7f.. => {
                let _ = write!(text, "\\{:02X}", byte);
            }
            _ => text.push(*byte as char),
        }
    }
    text
}

struct FunctionWriter<'m, 'a> {
    module: &'m mut ModuleWriter<'a>,
    /// The module of the source code, for positions.
    home: usize,
    /// Where the function was called, if it gets that.
    place: Option<String>,
    /// Space for variables, which must be made before anything else.
    entry: String,
    body: String,
    /// The address of each variable. For a pointer that is a variable, it is where that is.
    locals: Vec<String>,
    /// For debuggers, addresses that are not on the stack are kept there, as they would belong to no line where LLVM looks them up again.
    kept: HashMap<mir::LocalId, String>,
    next: usize,
    calls: Vec<String>,
    /// If somebody has written this function, and a debugger may show it.
    debug: Option<debug::Function>,
}

/// The variables that say where others are, as long as those have a value. For debuggers.
#[derive(Default)]
struct Shadows {
    places: BTreeMap<mir::LocalId, (String, TypeId)>,
    /// From `mir::check::values`.
    values: Vec<Vec<mir::check::Bits>>,
    /// The blocks that lead to each block.
    before: Vec<Vec<mir::BlockId>>,
}

/// The finished code of a function.
struct Code {
    text: String,
    calls: Vec<String>,
    /// If it is the `next` of a generator: how many things it does, apart from going somewhere.
    next_steps: Option<usize>,
    /// What debuggers know it as.
    subprogram: Option<usize>,
}

#[derive(Copy, Clone, Debug, PartialEq)]
enum Count {
    Retain,
    Release,
    Visit,
}

impl<'m, 'a> FunctionWriter<'m, 'a> {
    fn new(module: &'m mut ModuleWriter<'a>, home: usize) -> Self {
        FunctionWriter {
            module,
            home,
            place: None,
            entry: String::new(),
            body: String::new(),
            locals: Vec::new(),
            kept: HashMap::new(),
            next: 0,
            calls: Vec::new(),
            debug: None,
        }
    }

    fn finish(self) -> Code {
        Code { text: self.entry + &self.body, calls: self.calls, next_steps: None, subprogram: self.debug.map(|debug| debug.subprogram) }
    }

    fn layout(&mut self, ty: &Ty) -> Result<Rc<Layout>, String> {
        self.module.layouts.of(ty)
    }

    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("%t{}", self.next)
    }

    fn line(&mut self, text: impl AsRef<str>) {
        self.body.push_str("  ");
        self.body.push_str(text.as_ref());
        self.body.push('\n');
    }

    /// An instruction that gives a value.
    fn value(&mut self, instruction: impl AsRef<str>) -> String {
        let name = self.fresh();
        self.line(format!("{} = {}", name, instruction.as_ref()));
        name
    }

    fn space(&mut self, size: u64, align: u64) -> String {
        let name = self.fresh();
        let _ = writeln!(self.entry, "  {} = alloca [{} x i8], align {}", name, size, align);
        name
    }

    fn ty(&self, id: TypeId) -> Rc<Type> {
        self.module.interned.types.get(id).clone()
    }

    /// Everything about memory is a statement already, so this only has to write each of them down.
    fn function(&mut self, function: &mir::Function, signature: &Signature, variables: &[debug::Variable]) -> Result<(), String> {
        let result = self.ty(function.signature.result);
        let mut passed = 0;
        let mut next_param = || {
            passed += 1;
            format!("%p{}", passed - 1)
        };
        let in_memory = result.scalar().is_none() && result.size > 0 && !signature.gives_mut;
        let result_pointer = in_memory.then(&mut next_param);
        // The function value, or the position of the call.
        let last_param = format!("%p{}", (self.module.llvm_signature(signature)?.1.len()).saturating_sub(1));
        if signature.is_placed {
            self.place = Some(last_param.clone());
        }
        let captured: Vec<_> = function.captures.iter().map(|id| (function.locals[*id].kind, function.locals[*id].ty)).collect();
        let captured = self.captured(captured.into_iter())?;
        let mut held = Vec::new();
        for (index, local) in function.locals.iter().enumerate() {
            let ty = self.ty(local.ty);
            let is_pointer = local.kind == mir::Kind::Pointer && !local.is_lent;
            let is_param = index < function.params();
            if let Some(position) = function.captures.iter().position(|id| *id == index) {
                let LayoutKind::Tuple(slots) = &captured.kind else { unreachable!("{:?}", captured) };
                // They stay where they are.
                let address = self.offset(&last_param, CLOSURE_CAPTURES + slots[position].0);
                self.locals.push(address);
                held.push(Held::Register);
                continue;
            }
            held.push(Held::Here);
            let last = held.len() - 1;
            let address = if is_pointer && is_param {
                held[last] = Held::Register;
                next_param()
            } else if is_pointer {
                held[last] = Held::Behind;
                let space = self.fresh();
                let _ = writeln!(self.entry, "  {} = alloca ptr, align 8", space);
                space
            } else if index == function.result && result_pointer.is_some() {
                held[last] = Held::Register;
                result_pointer.clone().unwrap_or_default()
            } else if is_param && ty.scalar().is_none() && ty.size > 0 {
                // Either made for this call, or never changed.
                held[last] = Held::Register;
                next_param()
            } else {
                let space = self.space(ty.size, ty.align);
                if let (true, Some(llvm)) = (is_param, ty.scalar()) {
                    let param = next_param();
                    self.line(format!("store {} {}, ptr {}, align {}", llvm, param, space, ty.align));
                }
                space
            };
            self.locals.push(address);
        }
        if self.debug.is_some() && !self.module.program.debug.as_ref().map_or(false, |info| info.is_optimized) {
            for (id, held) in held.iter_mut().enumerate().filter(|(_, held)| **held == Held::Register) {
                let space = self.fresh();
                let _ = writeln!(self.entry, "  {} = alloca ptr, align 8", space);
                self.line(format!("store ptr {}, ptr {}, align 8", self.locals[id], space));
                self.kept.insert(id, space);
                *held = Held::Behind;
            }
        }
        let shadows = self.declare(function, variables, &held)?;
        self.line("br label %b0");
        for (index, block) in function.blocks.iter().enumerate() {
            let _ = writeln!(self.body, "b{}:", index);
            self.enter(index, &shadows);
            for (position, statement) in block.statements.iter().enumerate() {
                let start = self.body.len();
                if let Some(debug) = &mut self.debug {
                    self.module.debug_at(debug, Some(&statement.op), &statement.span);
                }
                self.forget(&shadows, index, position);
                self.statement(function, statement)?;
                self.remember(function, &shadows, index, position)?;
                self.mark(start);
            }
            let start = self.body.len();
            if let Some(debug) = &mut self.debug {
                self.module.debug_at(debug, None, &block.span);
            }
            match &block.end {
                mir::End::Goto(block) => self.line(format!("br label %b{}", block)),
                mir::End::Unreachable => self.line("unreachable"),
                mir::End::Stop => {
                    self.module.runtime("void @end_cannot_happen() cold noreturn");
                    self.line("call void @end_cannot_happen()");
                    self.line("unreachable");
                }
                mir::End::Branch(condition, yes, no) => {
                    let condition = self.input(function, condition)?.0;
                    self.line(format!("br i1 {}, label %b{}, label %b{}", condition, yes, no));
                }
                mir::End::IsCase(place, wanted, yes, no) => {
                    let (address, ty) = self.address(function, place)?;
                    let Shape::Enum(cases) = &ty.shape else { unreachable!("{:?} is not an enum", ty.name) };
                    let value = self.value(format!("load {}, ptr {}, align {}", ty.tag, address, ty.align));
                    let mut found = String::new();
                    for (index, case) in wanted.iter().enumerate() {
                        let same = self.value(format!("icmp eq {} {}, {}", ty.tag, value, cases[*case].number));
                        found = if index == 0 { same } else { self.value(format!("or i1 {}, {}", found, same)) };
                    }
                    let found = if wanted.is_empty() { "false".to_string() } else { found };
                    self.line(format!("br i1 {}, label %b{}, label %b{}", found, yes, no));
                }
                mir::End::Return if signature.gives_mut => {
                    let address = self.local(function.result);
                    let value = self.value(format!("load ptr, ptr {}, align 8", address));
                    self.line(format!("ret ptr {}", value));
                }
                mir::End::Return => match result.scalar() {
                    Some(llvm) => {
                        let address = self.local(function.result);
                        let value = self.value(format!("load {}, ptr {}, align {}", llvm, address, result.align));
                        self.line(format!("ret {} {}", llvm, value));
                    }
                    None => self.line("ret void"),
                },
            }
            self.mark(start);
            if let Some(debug) = &mut self.debug {
                debug.leave(index);
            }
        }
        Ok(())
    }

    // For debuggers

    /// All instructions since then are from the line that comes now.
    fn mark(&mut self, start: usize) {
        if let Some(debug) = &self.debug {
            let marked = debug.mark(&self.body[start..]);
            self.body.truncate(start);
            self.body += &marked;
        }
    }

    /// Say where variables are. Those that need it get a second one, with their address as long as they have a value.
    fn declare(&mut self, function: &mir::Function, variables: &[debug::Variable], held: &[Held]) -> Result<Shadows, String> {
        let mut shadows = Shadows::default();
        let Some(info) = self.module.program.debug.as_ref().filter(|_| !variables.is_empty()) else { return Ok(shadows) };
        for variable in variables {
            let (id, held) = (variable.local, held[variable.local]);
            let ty = self.ty(function.locals[id].ty);
            // A function that has captured a pointer has that in its value, which is one more step.
            let is_captured = function.captures.contains(&id) && function.locals[id].kind == mir::Kind::Pointer;
            if info.is_optimized || !ty.counted && !is_captured {
                let address = self.kept.get(&id).unwrap_or(&self.locals[id]).clone();
                self.line(variable.declare(&address, held == Held::Behind || is_captured));
                continue;
            }
            let shadow = match shadows.places.get(&id) {
                // Of a generator, whose variables are all in its state.
                Some((known, _)) => known.clone(),
                None => {
                    let shadow = self.fresh();
                    let _ = writeln!(self.entry, "  {} = alloca ptr, align 8", shadow);
                    let address = if function.is_given(id) { self.address(function, &mir::Place::local(id))?.0 } else { self.nowhere(ty.size) };
                    self.line(format!("store ptr {}, ptr {}, align 8", address, shadow));
                    shadows.places.insert(id, (shadow.clone(), function.locals[id].ty));
                    shadow
                }
            };
            self.line(variable.declare(&shadow, true));
        }
        shadows.places.retain(|_, (_, ty)| self.module.interned.types.get(*ty).counted);
        if !shadows.places.is_empty() {
            shadows.values = mir::check::values(&self.module.interned.types, function)?;
        }
        shadows.before = vec![Vec::new(); function.blocks.len()];
        for (index, block) in function.blocks.iter().enumerate() {
            block.end.targets().into_iter().for_each(|target| shadows.before[target].push(index));
        }
        Ok(shadows)
    }

    /// Where a variable of this size is while it has no value. The scripts for debuggers know this address, and it has nothing in it that looks like a value.
    fn nowhere(&mut self, size: u64) -> String {
        if size > NOWHERE {
            return "null".to_string();
        }
        self.module.declarations.insert("@end_nowhere = external global i8".to_string());
        "@end_nowhere".to_string()
    }

    /// At the start of a block, some variables can have lost their value on the way.
    fn enter(&mut self, block: mir::BlockId, shadows: &Shadows) {
        let Some(debug) = &mut self.debug else { return };
        let before = shadows.before.get(block).map_or(&[][..], |before| before);
        debug.enter(before);
        if shadows.values.is_empty() {
            return;
        }
        let start = self.body.len();
        let can_have = |id: usize| before.iter().any(|block| shadows.values[*block].last().map_or(false, |live| live.has(id)));
        for (id, (shadow, ty)) in &shadows.places {
            if !shadows.values[block][0].has(*id) && can_have(*id) {
                let nowhere = self.nowhere(self.ty(*ty).size);
                self.line(format!("store ptr {}, ptr {}, align 8", nowhere, shadow));
            }
        }
        self.mark(start);
    }

    /// Before a statement takes the value of a variable, nobody can see it any more.
    fn forget(&mut self, shadows: &Shadows, block: mir::BlockId, position: usize) {
        let Some(values) = shadows.values.get(block) else { return };
        for (id, (shadow, ty)) in &shadows.places {
            if values[position].has(*id) && !values[position + 1].has(*id) {
                let nowhere = self.nowhere(self.ty(*ty).size);
                self.line(format!("store ptr {}, ptr {}, align 8", nowhere, shadow));
            }
        }
    }

    /// The value that it gave to one is there.
    fn remember(&mut self, function: &mir::Function, shadows: &Shadows, block: mir::BlockId, position: usize) -> Result<(), String> {
        let Some(values) = shadows.values.get(block) else { return Ok(()) };
        let Op::Assign(id, _) = function.blocks[block].statements[position].op else { return Ok(()) };
        if let Some((shadow, _)) = shadows.places.get(&id).filter(|_| values[position + 1].has(id)) {
            let address = self.address(function, &mir::Place::local(id))?.0;
            self.line(format!("store ptr {}, ptr {}, align 8", address, shadow));
        }
        Ok(())
    }

    /// How a function without a name stores what it captured.
    fn captured(&mut self, captured: impl Iterator<Item = (mir::Kind, TypeId)>) -> Result<Rc<Layout>, String> {
        let ty = self.captured_type(captured);
        self.layout(&ty)
    }

    fn captured_type(&self, captured: impl Iterator<Item = (mir::Kind, TypeId)>) -> Ty {
        let types = captured.map(|(kind, ty)| match kind {
            // Only where it is, which nobody counts.
            mir::Kind::Pointer => Ty::Prim(Prim::Int(64, false)),
            _ => self.module.interned.types.get(ty).ty.clone(),
        });
        Ty::Tuple(types.collect())
    }

    // Places and operands

    /// The address of a variable. For a pointer that is a variable, it is where that is.
    fn local(&mut self, id: mir::LocalId) -> String {
        match self.kept.get(&id).cloned() {
            Some(space) => self.value(format!("load ptr, ptr {}, align 8", space)),
            None => self.locals[id].clone(),
        }
    }

    fn offset(&mut self, address: &str, offset: u64) -> String {
        match offset {
            0 => address.to_string(),
            _ => self.value(format!("getelementptr inbounds i8, ptr {}, i64 {}", address, offset)),
        }
    }

    /// Where a place is, and its type.
    fn address(&mut self, function: &mir::Function, place: &mir::Place) -> Result<(String, Rc<Type>), String> {
        let mut address = self.local(place.local);
        let local = &function.locals[place.local];
        if local.kind == mir::Kind::Pointer && !local.is_lent && place.local >= function.params() {
            address = self.value(format!("load ptr, ptr {}, align 8", address));
        }
        let mut ty = self.ty(local.ty);
        for step in &place.path {
            let next = match (step, &ty.shape) {
                (Step::Inside, Shape::Box(contents)) => {
                    let pointer = self.value(format!("load ptr, ptr {}, align 8", address));
                    address = self.offset(&pointer, BOX_HEADER);
                    *contents
                }
                (Step::Field(index), Shape::Record(fields)) => {
                    address = self.offset(&address, fields[*index].offset);
                    fields[*index].ty
                }
                (Step::Value(case, value), Shape::Enum(cases)) => {
                    let field = &cases[*case].values[*value];
                    address = self.offset(&address, field.offset);
                    field.ty
                }
                // It can be read as one where it is.
                (Step::Part(part), _) => *part,
                (Step::Element(index, At(span)), Shape::Vec(element) | Shape::Array(element, _)) => {
                    let index = match index {
                        Index::Constant(index) => index.to_string(),
                        Index::Local(id) => {
                            let ty = self.ty(function.locals[*id].ty);
                            let Ty::Prim(Prim::Int(bits, signed)) = ty.ty else { unreachable!("{:?} is not an index", ty.name) };
                            let value = self.value(format!("load i{}, ptr {}, align {}", bits, self.locals[*id], ty.align));
                            match (bits, signed) {
                                (64, _) => value,
                                (_, true) => self.value(format!("sext i{} {} to i64", bits, value)),
                                (_, false) => self.value(format!("zext i{} {} to i64", bits, value)),
                            }
                        }
                    };
                    let (elements, length) = match ty.shape {
                        // The elements are the value itself.
                        Shape::Array(_, count) => (address.clone(), count.to_string()),
                        _ => {
                            let pointer = self.value(format!("load ptr, ptr {}, align 8", address));
                            let length = self.length(&pointer);
                            (self.offset(&pointer, VEC_ELEMENTS), length)
                        }
                    };
                    // Negative ones are very large without a sign.
                    let outside = self.value(format!("icmp uge i64 {}, {}", index, length));
                    let position = self.position(span);
                    self.module.runtime("void @end_bad_index(ptr, i64, i64) cold noreturn");
                    self.stop_if(&outside, &format!("call void @end_bad_index(ptr {}, i64 {}, i64 {})", position, index, length));
                    let offset = self.value(format!("mul i64 {}, {}", index, self.ty(*element).size));
                    address = self.value(format!("getelementptr inbounds i8, ptr {}, i64 {}", elements, offset));
                    *element
                }
                _ => unreachable!("{:?} in a {}", step, ty.name),
            };
            ty = self.ty(next);
        }
        Ok((address, ty))
    }

    /// The number of elements of a `Vec`, given a pointer to its start.
    fn length(&mut self, pointer: &str) -> String {
        let length = self.offset(pointer, VEC_LENGTH);
        self.value(format!("load i64, ptr {}, align 8", length))
    }

    /// The function that adds an owner to an element, for the runtime.
    fn retain_function(&mut self, element: &Ty) -> Result<String, String> {
        match self.layout(element)?.counted {
            true => self.reference(Instance::Retain(element.clone())),
            false => Ok("null".to_string()),
        }
    }

    /// The function that releases all elements of a `Vec`, for the runtime.
    fn release_function(&mut self, element: &Ty) -> Result<String, String> {
        let vec = self.module.program.env.vec.expect("the prelude has a `Vec`");
        self.reference(Instance::ReleaseContents(Ty::Named(vec, vec![element.clone()])))
    }

    /// The number of owners. Another thread can change it, unless it is one.
    /// Whoever sees that nobody else has a value also has to see that all others are done with it, before changing it.
    fn owners(&mut self, pointer: &str) -> String {
        self.value(format!("load atomic i64, ptr {} acquire, align 8", pointer))
    }

    /// Before changing a `Vec`, make sure that nobody else sees it.
    fn own_vec(&mut self, address: &str, element: &Ty) -> Result<(), String> {
        let size = self.layout(element)?.size;
        let retain = self.retain_function(element)?;
        let release = self.release_function(element)?;
        let pointer = self.value(format!("load ptr, ptr {}, align 8", address));
        let count = self.owners(&pointer);
        let single = self.value(format!("icmp eq i64 {}, 1", count));
        let label = self.fresh()[1..].to_string();
        self.line(format!("br i1 {}, label %{}.owned, label %{1}.copy", single, label));
        let _ = writeln!(self.body, "{}.copy:", label);
        self.module.runtime("void @end_vec_own(ptr, i64, ptr, ptr)");
        self.line(format!(
            "call void @end_vec_own(ptr {}, i64 {}, ptr {}, ptr {})",
            address, size, retain, release
        ));
        self.line(format!("br label %{}.owned", label));
        let _ = writeln!(self.body, "{}.owned:", label);
        Ok(())
    }

    /// Before changing what is in a box, make sure that nobody else sees it.
    fn own_box(&mut self, address: &str, ty: &Ty) -> Result<(), String> {
        let layout = self.layout(ty)?;
        let LayoutKind::Boxed = layout.kind else { return Ok(()) };
        let contents = self.module.layouts.contents(ty)?;
        let label = self.fresh()[1..].to_string();
        let old = self.value(format!("load ptr, ptr {}, align 8", address));
        let count = self.owners(&old);
        let single = self.value(format!("icmp eq i64 {}, 1", count));
        self.line(format!("br i1 {}, label %{}.owned, label %{1}.copy", single, label));
        let _ = writeln!(self.body, "{}.copy:", label);
        let new = self.new_box(contents.size);
        let (from, to) = (self.offset(&old, BOX_HEADER), self.offset(&new, BOX_HEADER));
        let copy = self.module.copy(&to, &from, contents.size, contents.align);
        self.line(copy);
        if contents.counted {
            let retain = self.reference(Instance::RetainContents(ty.clone()))?;
            self.line(format!("call void {}(ptr {})", retain, to));
        }
        self.line(format!("store ptr {}, ptr {}, align 8", new, address));
        // The other owners can be threads that gave it up in the meantime.
        self.module.counting();
        let last = self.value(format!("call i1 @\"-release\"(ptr {})", old));
        self.line(format!("br i1 {}, label %{}.free, label %{1}.owned", last, label));
        let _ = writeln!(self.body, "{}.free:", label);
        let release = self.reference(Instance::ReleaseContents(ty.clone()))?;
        self.module.runtime("void @end_free_box(ptr, ptr)");
        self.line(format!("call void @end_free_box(ptr {}, ptr {})", old, release));
        self.line(format!("br label %{}.owned", label));
        let _ = writeln!(self.body, "{}.owned:", label);
        Ok(())
    }

    fn new_box(&mut self, size: u64) -> String {
        self.module.runtime("noalias ptr @end_box(i64)");
        self.value(format!("call ptr @end_box(i64 {})", size))
    }

    // Counting

    /// Retain or release a value.
    fn count(&mut self, address: &str, ty: &Ty, count: Count) -> Result<(), String> {
        let layout = self.layout(ty)?;
        if !layout.counted {
            return Ok(());
        }
        if layout.scalar().is_none() {
            let instance = match count {
                Count::Retain => Instance::Retain(ty.clone()),
                Count::Release => Instance::Release(ty.clone()),
                Count::Visit => Instance::Visit(ty.clone()),
            };
            let function = self.reference(instance)?;
            self.line(format!("call void {}(ptr {})", function, address));
            return Ok(());
        }
        let object = self.value(format!("load ptr, ptr {}, align 8", address));
        if count == Count::Visit {
            return self.visit(&object, ty, &layout);
        }
        self.module.counting();
        if count == Count::Retain {
            self.line(format!("call void @\"-retain\"(ptr {})", object));
            return Ok(());
        }
        let last = self.value(format!("call i1 @\"-release\"(ptr {})", object));
        let label = self.fresh()[1..].to_string();
        self.line(format!("br i1 {}, label %{}.free, label %{1}.next", last, label));
        let _ = writeln!(self.body, "{}.free:", label);
        if let Ty::Dyn(_) = ty {
            // The first function in the table.
            let inside = self.offset(&object, BOX_HEADER);
            let methods = self.value(format!("load ptr, ptr {}, align 8", inside));
            let release = self.value(format!("load ptr, ptr {}, align 8", methods));
            self.module.runtime("void @end_free_box(ptr, ptr)");
            self.line(format!("call void @end_free_box(ptr {}, ptr {})", object, release));
        } else if let LayoutKind::Handle = layout.kind {
            self.module.runtime("void @end_release_handle(ptr)");
            self.line(format!("call void @end_release_handle(ptr {})", object));
        } else if let LayoutKind::Func = layout.kind {
            self.module.runtime("void @end_free_box(ptr, ptr)");
            self.module.runtime("void @end_release_closure(ptr)");
            self.line(format!("call void @end_free_box(ptr {}, ptr @end_release_closure)", object));
        } else if let LayoutKind::Boxed | LayoutKind::Vec(_) = layout.kind {
            let release = self.reference(Instance::ReleaseContents(ty.clone()))?;
            self.module.runtime("void @end_free_box(ptr, ptr)");
            self.line(format!("call void @end_free_box(ptr {}, ptr {})", object, release));
        } else {
            self.module.runtime("void @end_free_text(ptr)");
            self.line(format!("call void @end_free_text(ptr {})", object));
        }
        self.line(format!("br label %{}.next", label));
        let _ = writeln!(self.body, "{}.next:", label);
        Ok(())
    }

    /// Tell the runtime about an object, for `promises.c`.
    fn visit(&mut self, object: &str, ty: &Ty, layout: &Layout) -> Result<(), String> {
        let (kind, size) = match &layout.kind {
            LayoutKind::Boxed => (1, self.module.layouts.contents(ty)?.size),
            LayoutKind::Vec(element) => (2, self.layout(element)?.size),
            LayoutKind::Handle | LayoutKind::Func => (3, 0),
            _ => (0, 0),
        };
        let contents = match kind {
            1 | 2 => self.reference(Instance::VisitContents(ty.clone()))?,
            _ => "null".to_string(),
        };
        self.module.runtime("void @end_visit(ptr, i32, i64, ptr)");
        self.line(format!("call void @end_visit(ptr {}, i32 {}, i64 {}, ptr {})", object, kind, size, contents));
        Ok(())
    }

    /// Does something that the proof takes for granted, and checks it. `before` are places with values, and if they are given away.
    fn checked_promise(
        &mut self,
        name: &str,
        before: &[(String, Ty, bool)],
        call: impl FnOnce(&mut Self) -> Result<Vec<(String, Ty)>, String>,
    ) -> Result<(), String> {
        for declaration in ["ptr @end_check_start(ptr, ptr, i1)", "void @end_check_before(ptr, ptr, ptr, i1)", "void @end_check_ready(ptr)", "void @end_check_after(ptr, ptr, ptr)", "void @end_check_end(ptr)"] {
            self.module.runtime(declaration);
        }
        let shown = self.module.message(name);
        let calls = self.module.counter(name);
        let check = self.value(format!("call ptr @end_check_start(ptr {}, ptr {}, i1 {})", shown, calls, KEEPING.contains(&name)));
        for (address, ty, is_owner) in before {
            if self.layout(ty)?.counted {
                let visit = self.reference(Instance::Visit(ty.clone()))?;
                self.line(format!("call void @end_check_before(ptr {}, ptr {}, ptr {}, i1 {})", check, address, visit, is_owner));
            }
        }
        self.line(format!("call void @end_check_ready(ptr {})", check));
        for (address, ty) in call(self)? {
            if self.layout(&ty)?.counted {
                let visit = self.reference(Instance::Visit(ty.clone()))?;
                self.line(format!("call void @end_check_after(ptr {}, ptr {}, ptr {})", check, address, visit));
            }
        }
        self.line(format!("call void @end_check_end(ptr {})", check));
        Ok(())
    }

    /// Calls a function of the runtime with the same parameters, and checks if it keeps its promise.
    fn promise(&mut self, name: &str, plain: &str, signature: &Signature) -> Result<(), String> {
        let (result, params) = self.module.llvm_signature(signature)?;
        let layout = self.layout(&signature.result)?;
        let is_in_memory = layout.scalar().is_none() && layout.size > 0;
        let (mut before, mut after) = (Vec::new(), Vec::new());
        let mut next = usize::from(is_in_memory);
        for (ty, passing) in &signature.params {
            let layout = self.layout(ty)?;
            if *passing != Passing::Mut && layout.size == 0 {
                continue;
            }
            let mut address = format!("%p{}", next);
            next += 1;
            if *passing == Passing::Mut {
                after.push((address.clone(), ty.clone()));
            } else if layout.scalar().is_some() {
                let space = self.space(layout.size, layout.align);
                self.store_as(&address, &space, &layout);
                address = space;
            }
            before.push((address, ty.clone(), *passing != Passing::Borrow));
        }
        let args: Vec<_> = params.iter().enumerate().map(|(i, ty)| format!("{} %p{}", ty, i)).collect();
        let call = format!("call {} {}({})", result, plain, args.join(", "));
        let mut value = None;
        self.checked_promise(name, &before, |writer| {
            if result == "void" {
                writer.line(call);
                if is_in_memory {
                    after.push(("%p0".to_string(), signature.result.clone()));
                }
            } else {
                let found = writer.value(call);
                let space = writer.space(layout.size, layout.align);
                writer.store_as(&found, &space, &layout);
                after.push((space, signature.result.clone()));
                value = Some(found);
            }
            Ok(after)
        })?;
        self.line(value.map_or("ret void".to_string(), |value| format!("ret {} {}", result, value)));
        Ok(())
    }

    /// Do something for every number below `times`.
    fn repeat(
        &mut self,
        times: impl std::fmt::Display,
        each: impl FnOnce(&mut Self, &str) -> Result<(), String>,
    ) -> Result<(), String> {
        let (counter, label) = (self.fresh(), self.fresh()[1..].to_string());
        let _ = writeln!(self.entry, "  {} = alloca i64, align 8", counter);
        self.line(format!("store i64 0, ptr {}, align 8", counter));
        self.line(format!("br label %{}.start", label));
        let _ = writeln!(self.body, "{}.start:", label);
        let index = self.value(format!("load i64, ptr {}, align 8", counter));
        let more = self.value(format!("icmp ult i64 {}, {}", index, times));
        self.line(format!("br i1 {}, label %{}.again, label %{1}.done", more, label));
        let _ = writeln!(self.body, "{}.again:", label);
        each(self, &index)?;
        let next = self.value(format!("add nuw i64 {}, 1", index));
        self.line(format!("store i64 {}, ptr {}, align 8", next, counter));
        self.line(format!("br label %{}.start", label));
        let _ = writeln!(self.body, "{}.done:", label);
        Ok(())
    }

    /// Retain or release everything in a value, given its layout.
    fn count_parts(&mut self, address: &str, layout: &Layout, count: Count) -> Result<(), String> {
        let parts = |writer: &mut Self, parts: &mut dyn Iterator<Item = &(u64, Ty)>| {
            for (offset, ty) in parts {
                if writer.layout(ty)?.counted {
                    let address = writer.offset(address, *offset);
                    writer.count(&address, ty, count)?;
                }
            }
            Ok::<(), String>(())
        };
        match &layout.kind {
            LayoutKind::Array(element, size) => {
                let (stride, element) = (self.layout(element)?.size, element.clone());
                self.repeat(*size, |writer, index| {
                    let offset = writer.value(format!("mul i64 {}, {}", index, stride));
                    let address = writer.value(format!("getelementptr inbounds i8, ptr {}, i64 {}", address, offset));
                    writer.count(&address, &element, count)
                })
            }
            LayoutKind::Tuple(items) => parts(self, &mut items.iter()),
            LayoutKind::Record(fields) => parts(self, &mut fields.values()),
            LayoutKind::Enum { tag, numbers, variants } => {
                let value = self.value(format!("load {}, ptr {}, align {}", tag, address, layout.align));
                let label = self.fresh()[1..].to_string();
                let mut cases = String::new();
                let mut counted = Vec::new();
                for (index, values) in variants.iter().enumerate() {
                    let mut any = false;
                    for (_, ty) in values {
                        any |= self.layout(ty)?.counted;
                    }
                    if any {
                        let _ = write!(cases, " {} {}, label %{}.v{}", tag, numbers[index], label, index);
                        counted.push(index);
                    }
                }
                self.line(format!("switch {} {}, label %{}.done [{} ]", tag, value, label, cases));
                for index in counted {
                    let _ = writeln!(self.body, "{}.v{}:", label, index);
                    parts(self, &mut variants[index].iter())?;
                    self.line(format!("br label %{}.done", label));
                }
                let _ = writeln!(self.body, "{}.done:", label);
                Ok(())
            }
            other => unreachable!("{:?} has no parts", other),
        }
    }

    fn constant(&mut self, constant: &Constant, ty: TypeId) -> String {
        match constant {
            Constant::Int(value) => value.to_string(),
            Constant::Float(value) => {
                // LLVM writes both sizes as the bits of a double.
                let value = match self.ty(ty).scalar() {
                    Some("float") => *value as f32 as f64,
                    _ => *value,
                };
                format!("0x{:016X}", value.to_bits())
            }
            Constant::Bool(value) => value.to_string(),
            Constant::Char(value) => (*value as u32).to_string(),
            Constant::Str(text) => self.module.string(text),
        }
    }

    /// A value that fits in a register.
    fn input(&mut self, function: &mir::Function, input: &Input) -> Result<(String, Rc<Type>), String> {
        Ok(match input {
            Input::Constant(constant, ty) => (self.constant(constant, *ty), self.ty(*ty)),
            Input::Place(place) => {
                let (address, ty) = self.address(function, place)?;
                let Some(llvm) = ty.scalar() else { unreachable!("{:?} is not a scalar", ty.name) };
                (self.value(format!("load {}, ptr {}, align {}", llvm, address, ty.align)), ty)
            }
        })
    }

    fn store(&mut self, value: &str, address: &str, ty: &Type) {
        let llvm = ty.scalar().expect("only scalars are stored in one go");
        self.line(format!("store {} {}, ptr {}, align {}", llvm, value, address, ty.align));
    }

    /// The same for functions of the library that the compiler writes itself.
    fn store_as(&mut self, value: &str, address: &str, layout: &Layout) {
        let llvm = layout.scalar().expect("only scalars are stored in one go");
        self.line(format!("store {} {}, ptr {}, align {}", llvm, value, address, layout.align));
    }

    /// The bits of a value, without counting anything.
    fn copy_bits(&mut self, from: &str, to: &str, ty: &Type) {
        if ty.size == 0 || from == to {
            return;
        }
        if let Some(llvm) = ty.scalar() {
            let value = self.value(format!("load {}, ptr {}, align {}", llvm, from, ty.align));
            self.store(&value, to, ty);
        } else {
            let copy = self.module.copy(to, from, ty.size, ty.align);
            self.line(copy);
        }
    }

    fn count_type(&mut self, address: &str, ty: &Type, count: Count) -> Result<(), String> {
        if !ty.counted {
            return Ok(());
        }
        if ty.is_contents {
            let instance = match count {
                Count::Retain => Instance::RetainContents(ty.ty.clone()),
                Count::Release => Instance::ReleaseContents(ty.ty.clone()),
                Count::Visit => Instance::VisitContents(ty.ty.clone()),
            };
            let function = self.reference(instance)?;
            self.line(format!("call void {}(ptr {})", function, address));
            return Ok(());
        }
        self.count(address, &ty.ty, count)
    }

    /// Put a value of its own in a place.
    fn store_operand(&mut self, function: &mir::Function, operand: &mir::Operand, address: &str) -> Result<(), String> {
        match operand {
            mir::Operand::Constant(constant, ty) => {
                let value = self.constant(constant, *ty);
                let ty = self.ty(*ty);
                self.store(&value, address, &ty);
            }
            mir::Operand::Copy(place) => {
                let (from, ty) = self.address(function, place)?;
                self.copy_bits(&from, address, &ty);
                self.count_type(address, &ty, Count::Retain)?;
            }
            mir::Operand::Move(id) => {
                let ty = self.ty(function.locals[*id].ty);
                let from = self.local(*id);
                self.copy_bits(&from, address, &ty);
            }
        }
        Ok(())
    }

    // Statements

    fn statement(&mut self, function: &mir::Function, statement: &mir::Statement) -> Result<(), String> {
        let span = &statement.span;
        match &statement.op {
            Op::Assign(target, value) => self.assign(function, *target, value, span),
            Op::Unique(place) => {
                let (address, ty) = self.address(function, place)?;
                let own = |writer: &mut Self| match &ty.shape {
                    Shape::Vec(element) => {
                        let element = writer.ty(*element).ty.clone();
                        writer.own_vec(&address, &element)
                    }
                    _ => writer.own_box(&address, &ty.ty),
                };
                if !self.module.program.checks_promises || ty.is_contents {
                    return own(self);
                }
                let place = (address.clone(), ty.ty.clone());
                self.checked_promise("unique", &[(place.0.clone(), place.1.clone(), true)], |writer| own(writer).map(|()| vec![place]))
            }
            Op::Release(id) if function.locals[*id].is_lent => {
                // The function itself is in the variable, and only what it has captured can be somewhere else.
                let object = self.value(format!("load ptr, ptr {}, align 8", self.locals[*id]));
                let (slot, captured) = (self.offset(&object, CLOSURE_RELEASE), self.offset(&object, CLOSURE_CAPTURES));
                let release = self.value(format!("load ptr, ptr {}, align 8", slot));
                let is_nothing = self.value(format!("icmp eq ptr {}, null", release));
                let label = self.fresh()[1..].to_string();
                self.line(format!("br i1 {}, label %{}.released, label %{1}.release", is_nothing, label));
                let _ = writeln!(self.body, "{}.release:", label);
                self.line(format!("call void {}(ptr {})", release, captured));
                self.line(format!("br label %{}.released", label));
                let _ = writeln!(self.body, "{}.released:", label);
                Ok(())
            }
            Op::Release(id) => {
                let ty = self.ty(function.locals[*id].ty);
                let address = self.local(*id);
                if !self.module.program.checks_promises || !ty.counted || ty.is_contents {
                    return self.count_type(&address, &ty, Count::Release);
                }
                let before = [(address.clone(), ty.ty.clone(), true)];
                self.checked_promise("release", &before, |writer| writer.count_type(&address, &ty, Count::Release).map(|()| Vec::new()))
            }
            Op::Replace(place, value) => {
                let (address, ty) = self.address(function, place)?;
                if !ty.counted {
                    return self.store_operand(function, value, &address);
                }
                let old = self.space(ty.size, ty.align);
                self.copy_bits(&address, &old, &ty);
                self.store_operand(function, value, &address)?;
                self.count_type(&old, &ty, Count::Release)
            }
        }
    }

    fn assign(&mut self, function: &mir::Function, target: mir::LocalId, value: &mir::Value, span: &Span) -> Result<(), String> {
        let address = self.local(target);
        let ty = self.ty(function.locals[target].ty);
        match value {
            mir::Value::Use(operand) | mir::Value::Widen(operand) => self.store_operand(function, operand, &address)?,
            mir::Value::Borrow(place) => {
                let (from, ty) = self.address(function, place)?;
                self.copy_bits(&from, &address, &ty);
            }
            mir::Value::Address(place) => {
                let place = self.address(function, place)?.0;
                self.line(format!("store ptr {}, ptr {}, align 8", place, address));
            }
            mir::Value::Boxed(operand) => {
                let Shape::Box(contents) = &ty.shape else { unreachable!("{} is no box", ty.name) };
                let new = self.new_box(self.ty(*contents).size);
                let inside = self.offset(&new, BOX_HEADER);
                self.store_operand(function, operand, &inside)?;
                self.store(&new, &address, &ty);
            }
            mir::Value::Record(_) | mir::Value::Case(..) => {
                let Shape::Box(contents) = &ty.shape else { return self.build(function, value, &address, &ty) };
                // New values are built inside their box.
                let contents = self.ty(*contents);
                if let mir::Value::Case(case, items) = value {
                    if items.is_empty() {
                        let constant = self.module.constant_box(contents.tag, *case, contents.size, contents.align);
                        self.store(&constant, &address, &ty);
                        return Ok(());
                    }
                }
                let new = self.new_box(contents.size);
                let inside = self.offset(&new, BOX_HEADER);
                self.build(function, value, &inside, &contents)?;
                self.store(&new, &address, &ty);
            }
            mir::Value::List(items) => {
                let (Shape::Vec(element) | Shape::Array(element, _)) = &ty.shape else { unreachable!("{} has no elements", ty.name) };
                let size = self.ty(*element).size;
                if let Shape::Array(..) = ty.shape {
                    for (index, item) in items.iter().enumerate() {
                        let place = self.offset(&address, index as u64 * size);
                        self.store_operand(function, item, &place)?;
                    }
                    return Ok(());
                }
                self.module.runtime("ptr @end_vec_new(i64, i64)");
                let new = self.value(format!("call ptr @end_vec_new(i64 {}, i64 {})", items.len(), size));
                for (index, item) in items.iter().enumerate() {
                    let place = self.offset(&new, VEC_ELEMENTS + index as u64 * size);
                    self.store_operand(function, item, &place)?;
                }
                self.store(&new, &address, &ty);
            }
            mir::Value::Length(place) => {
                let place = self.address(function, place)?.0;
                let pointer = self.value(format!("load ptr, ptr {}, align 8", place));
                let length = self.length(&pointer);
                let length = self.value(format!("trunc i64 {} to i32", length));
                self.store(&length, &address, &ty);
            }
            mir::Value::Convert(input) => {
                let (value, from) = self.input(function, input)?;
                let (Ty::Prim(from), Ty::Prim(to)) = (&from.ty, &ty.ty) else { unreachable!("{} to {}", from.name, ty.name) };
                let value = self.number(&value, *from, *to, span);
                self.store(&value, &address, &ty);
            }
            mir::Value::Count(input) => {
                let value = self.input(function, input)?.0;
                let Ty::Prim(Prim::Int(bits, _)) = ty.ty else { unreachable!("{:?}", ty.name) };
                let is_too_far = self.value(format!("icmp uge i32 {}, {}", value, bits));
                self.panic_if(&is_too_far, super::numbers::SHIFT_TOO_FAR, span);
                let value = match bits {
                    64 => self.value(format!("zext i32 {} to i64", value)),
                    32 => value,
                    _ => self.value(format!("trunc i32 {} to i{}", value, bits)),
                };
                self.store(&value, &address, &ty);
            }
            mir::Value::Not(input) => {
                let value = self.input(function, input)?.0;
                let value = self.value(format!("xor i1 {}, true", value));
                self.store(&value, &address, &ty);
            }
            mir::Value::Negate(input) => {
                let Ty::Prim(prim) = ty.ty else { unreachable!("{:?}", ty.name) };
                let value = self.input(function, input)?.0;
                let value = match prim {
                    Prim::Float(_) => {
                        let llvm = ty.scalar().unwrap_or_default();
                        self.value(format!("fneg {} {}", llvm, value))
                    }
                    _ => self.checked("sub", prim, "0", &value, span),
                };
                self.store(&value, &address, &ty);
            }
            mir::Value::Binary(left, op, right) => {
                let (left, operand) = self.input(function, left)?;
                let right = self.input(function, right)?.0;
                let Ty::Prim(prim) = operand.ty else { unreachable!("{:?}", operand.name) };
                let value = self.binary(prim, &left, *op, &right, span)?;
                self.store(&value, &address, &ty);
            }
            mir::Value::Func(symbol) => {
                let object = self.module.constant_closure(&quote(symbol));
                self.store(&object, &address, &ty);
            }
            mir::Value::Closure(symbol, params, args) => {
                if args.is_empty() {
                    let object = self.module.constant_closure(&quote(symbol));
                    self.store(&object, &address, &ty);
                    return Ok(());
                }
                let captured_type = self.captured_type(params.iter().map(|param| (param.kind, param.ty)));
                let captured = self.layout(&captured_type)?;
                let release = match captured.counted {
                    true => self.reference(Instance::Release(captured_type))?,
                    false => "null".to_string(),
                };
                let size = CLOSURE_CAPTURES - BOX_HEADER + captured.size;
                let changes = args.iter().any(|arg| matches!(arg, Arg::Mut(_) | Arg::Lend(_)));
                let object = if function.locals[target].is_lent || changes && !captured.counted {
                    // It cannot outlive its variable, or those that it changes, so it does not need the heap. The checker makes sure of that.
                    let object = self.fresh();
                    let _ = writeln!(self.entry, "  {} = alloca [{} x i8], align 8", object, BOX_HEADER + size);
                    self.line(format!("store i64 0, ptr {}, align 8", object));
                    object
                } else {
                    self.new_box(size)
                };
                for (offset, function) in [(CLOSURE_CODE, quote(symbol)), (CLOSURE_RELEASE, release)] {
                    let slot = self.offset(&object, offset);
                    self.line(format!("store ptr {}, ptr {}, align 8", function, slot));
                }
                let LayoutKind::Tuple(slots) = &captured.kind else { unreachable!("{:?}", captured) };
                for (arg, (offset, _)) in args.iter().zip(slots) {
                    let slot = self.offset(&object, CLOSURE_CAPTURES + offset);
                    match arg {
                        Arg::Own(operand) => self.store_operand(function, operand, &slot)?,
                        Arg::Mut(place) => {
                            let address = self.address(function, place)?.0;
                            self.line(format!("store ptr {}, ptr {}, align 8", address, slot));
                        }
                        // It stays with whoever has lent it.
                        Arg::Lend(place) => {
                            let address = self.address(function, place)?.0;
                            let value = self.value(format!("load ptr, ptr {}, align 8", address));
                            self.line(format!("store ptr {}, ptr {}, align 8", value, slot));
                        }
                        Arg::Borrow(_) => unreachable!("{:?} is not captured", arg),
                    }
                }
                self.store(&object, &address, &ty);
            }
            mir::Value::Call(callee, signature, args) => self.call(function, callee, signature, args, &address, span)?,
        }
        Ok(())
    }

    /// Fill in the parts of a new value.
    fn build(&mut self, function: &mir::Function, value: &mir::Value, address: &str, ty: &Type) -> Result<(), String> {
        let (items, fields) = match (value, &ty.shape) {
            (mir::Value::Record(items), Shape::Record(fields)) => (items, fields),
            (mir::Value::Case(case, items), Shape::Enum(cases)) => {
                self.line(format!("store {} {}, ptr {}, align {}", ty.tag, cases[*case].number, address, ty.align));
                (items, &cases[*case].values)
            }
            _ => unreachable!("{:?} as {}", value, ty.name),
        };
        for (item, field) in items.iter().zip(fields) {
            let address = self.offset(address, field.offset);
            self.store_operand(function, item, &address)?;
        }
        Ok(())
    }

    fn reference(&mut self, instance: Instance) -> Result<String, String> {
        self.calls.push(self.module.symbol(&instance));
        self.module.reference(instance)
    }

    fn call(
        &mut self,
        function: &mir::Function,
        callee: &mir::Callee,
        signature: &mir::Signature,
        args: &[Arg],
        target: &str,
        span: &Span,
    ) -> Result<(), String> {
        if let mir::Callee::Panic = callee {
            let [Arg::Borrow(message)] = args else { unreachable!("{:?}", args) };
            let message = self.input(function, message)?.0;
            let position = self.position(span);
            self.module.runtime("void @end_stop(ptr, ptr) cold noreturn");
            self.line(format!("call void @end_stop(ptr {}, ptr {})", position, message));
            return Ok(());
        }
        // The value is there before the arguments, which cannot change it. It comes last in LLVM.
        let (value, args) = match (callee, args) {
            (mir::Callee::Value, [Arg::Lend(place), args @ ..]) => {
                let address = self.address(function, place)?.0;
                (Some(self.value(format!("load ptr, ptr {}, align 8", address))), args)
            }
            _ => (None, args),
        };
        let result = self.ty(signature.result);
        let mut passed = Vec::new();
        if result.scalar().is_none() && result.size > 0 && !signature.gives_mut {
            passed.push(format!("ptr {}", target));
        }
        for (arg, param) in args.iter().zip(&signature.params) {
            let ty = self.ty(param.ty);
            let address = match arg {
                Arg::Mut(place) => {
                    let address = self.address(function, place)?.0;
                    passed.push(format!("ptr {}", address));
                    continue;
                }
                _ if ty.size == 0 => continue,
                Arg::Own(mir::Operand::Constant(constant, id)) | Arg::Borrow(Input::Constant(constant, id)) => {
                    let value = self.constant(constant, *id);
                    passed.push(format!("{} {}", ty.scalar().unwrap_or_default(), value));
                    continue;
                }
                Arg::Borrow(Input::Place(place)) | Arg::Lend(place) => self.address(function, place)?.0,
                Arg::Own(mir::Operand::Move(id)) => self.local(*id),
                Arg::Own(operand) => {
                    let space = self.space(ty.size, ty.align);
                    self.store_operand(function, operand, &space)?;
                    space
                }
            };
            passed.push(match ty.scalar() {
                None => format!("ptr {}", address),
                Some(llvm) => {
                    let value = self.value(format!("load {}, ptr {}, align {}", llvm, address, ty.align));
                    format!("{} {}", llvm, value)
                }
            });
        }
        let name = match (callee, value) {
            (mir::Callee::Func(symbol, is_placed), _) => {
                if *is_placed {
                    let position = self.position(span);
                    passed.push(format!("ptr {}", position));
                }
                quote(symbol)
            }
            (_, value) => {
                let value = value.expect("it is a function value");
                passed.push(format!("ptr {}", value));
                let code = self.offset(&value, CLOSURE_CODE);
                self.value(format!("load ptr, ptr {}, align 8", code))
            }
        };
        let passed = passed.join(", ");
        match result.scalar() {
            _ if signature.gives_mut => {
                let pointer = self.value(format!("call ptr {}({})", name, passed));
                self.line(format!("store ptr {}, ptr {}, align 8", pointer, target));
            }
            None => self.line(format!("call void {}({})", name, passed)),
            Some(llvm) => {
                let value = self.value(format!("call {} {}({})", llvm, name, passed));
                self.store(&value, target, &result);
            }
        }
        Ok(())
    }

    // Operators

    /// Where in the source code something is, for messages.
    fn position(&mut self, span: &Span) -> String {
        if let Some(place) = &self.place {
            return place.clone();
        }
        let position = self.module.program.files[self.home].position(span.start);
        self.module.message(&position)
    }

    /// Stop the program with a message if the condition holds.
    fn panic_if(&mut self, condition: &str, message: &str, span: &Span) {
        let (position, message) = (self.position(span), self.module.message(message));
        self.module.runtime("void @end_panic_at(ptr, ptr) cold noreturn");
        self.stop_if(condition, &format!("call void @end_panic_at(ptr {}, ptr {})", position, message));
    }

    /// Make a call that never returns if the condition holds.
    fn stop_if(&mut self, condition: &str, call: &str) {
        let label = self.fresh()[1..].to_string();
        self.line(format!("br i1 {}, label %{}.panic, label %{1}.next", condition, label));
        let _ = write!(self.body, "{0}.panic:\n  {1}\n  unreachable\n{0}.next:\n", label, call);
    }

    /// Convert between numbers. Stops the program if the result does not fit.
    fn number(&mut self, value: &str, from: Prim, to: Prim, span: &Span) -> String {
        let llvm = |prim: Prim| match prim {
            Prim::Int(bits, _) => format!("i{}", bits),
            Prim::Float(32) => "float".to_string(),
            Prim::Float(_) => "double".to_string(),
            _ => "i32".to_string(),
        };
        let (source, target) = (llvm(from), llvm(to));
        // Characters are numbers without a sign.
        let is_signed = |prim: Prim| matches!(prim, Prim::Int(_, true));
        let bits = |prim: Prim| if let Prim::Int(bits, _) = prim { bits } else { 32 };
        match (from, to) {
            _ if from == to => value.to_string(),
            (Prim::Float(a), Prim::Float(b)) => {
                let op = if a < b { "fpext" } else { "fptrunc" };
                self.value(format!("{} {} {} to {}", op, source, value, target))
            }
            (_, Prim::Float(_)) => {
                let op = if is_signed(from) { "sitofp" } else { "uitofp" };
                self.value(format!("{} {} {} to {}", op, source, value, target))
            }
            (Prim::Float(_), _) => {
                self.module.runtime("double @llvm.trunc.f64(double)");
                let wide = match from {
                    Prim::Float(32) => self.value(format!("fpext float {} to double", value)),
                    _ => value.to_string(),
                };
                let whole = self.value(format!("call double @llvm.trunc.f64(double {})", wide));
                // Powers of two, which a `double` has exactly. Nothing compares with not a number.
                let limit = 2f64.powi(bits(to) as i32 - is_signed(to) as i32);
                let lowest = if is_signed(to) { -limit } else { 0.0 };
                let above = self.value(format!("fcmp oge double {}, 0x{:016X}", whole, lowest.to_bits()));
                let below = self.value(format!("fcmp olt double {}, 0x{:016X}", whole, limit.to_bits()));
                let fits = self.value(format!("and i1 {}, {}", above, below));
                self.must_fit(&fits, to, span);
                let op = if is_signed(to) { "fptosi" } else { "fptoui" };
                self.value(format!("{} double {} to {}", op, whole, target))
            }
            _ => {
                let extend = if is_signed(from) { "sext" } else { "zext" };
                let wide = self.value(format!("{} {} {} to i128", extend, source, value));
                let (lowest, highest) = match to {
                    Prim::Char => (0, char::MAX as i128),
                    _ if is_signed(to) => (-(1i128 << (bits(to) - 1)), (1i128 << (bits(to) - 1)) - 1),
                    _ => (0, (1i128 << bits(to)) - 1),
                };
                let above = self.value(format!("icmp sge i128 {}, {}", wide, lowest));
                let below = self.value(format!("icmp sle i128 {}, {}", wide, highest));
                let mut fits = self.value(format!("and i1 {}, {}", above, below));
                if to == Prim::Char {
                    // These numbers are not characters.
                    let low = self.value(format!("icmp slt i128 {}, {}", wide, 0xD800));
                    let high = self.value(format!("icmp sgt i128 {}, {}", wide, 0xDFFF));
                    let real = self.value(format!("or i1 {}, {}", low, high));
                    fits = self.value(format!("and i1 {}, {}", fits, real));
                }
                self.must_fit(&fits, to, span);
                self.value(format!("trunc i128 {} to {}", wide, target))
            }
        }
    }

    fn must_fit(&mut self, fits: &str, to: Prim, span: &Span) {
        let outside = self.value(format!("xor i1 {}, true", fits));
        let to = self.module.program.env.show(&Ty::Prim(to));
        self.panic_if(&outside, &format!("the value does not fit in `{}`", to), span);
    }

    /// Integer arithmetic that stops the program when the result does not fit.
    fn checked(&mut self, op: &str, prim: Prim, left: &str, right: &str, span: &Span) -> String {
        let (value, overflow) = self.with_overflow(op, prim, left, right);
        self.panic_if(&overflow, "integer overflow", span);
        value
    }

    /// The bits of the result that there is a place for, and if that is not all of it.
    fn with_overflow(&mut self, op: &str, prim: Prim, left: &str, right: &str) -> (String, String) {
        let Prim::Int(bits, signed) = prim else { unreachable!("{:?}", prim) };
        let sign = if signed { "s" } else { "u" };
        let function = format!("@llvm.{}{}.with.overflow.i{}", sign, op, bits);
        self.module.runtime(&format!("{{ i{0}, i1 }} {1}(i{0}, i{0})", bits, function));
        let both = self.value(format!("call {{ i{0}, i1 }} {1}(i{0} {2}, i{0} {3})", bits, function, left, right));
        let value = self.value(format!("extractvalue {{ i{}, i1 }} {}, 0", bits, both));
        let overflow = self.value(format!("extractvalue {{ i{}, i1 }} {}, 1", bits, both));
        (value, overflow)
    }

    fn binary(&mut self, prim: Prim, a: &str, op: BinaryOp, b: &str, span: &Span) -> Result<String, String> {
        let ty = self.layout(&Ty::Prim(prim))?.scalar().unwrap_or_default();
        let comparison = |ordered: &'static str, float: &'static str| match prim {
            Prim::Float(_) => format!("fcmp {} {}", float, ty),
            Prim::Int(_, true) if !matches!(op, BinaryOp::Eq | BinaryOp::NotEq) => {
                format!("icmp s{} {}", ordered, ty)
            }
            _ if matches!(op, BinaryOp::Eq | BinaryOp::NotEq) => format!("icmp {} {}", ordered, ty),
            _ => format!("icmp u{} {}", ordered, ty),
        };
        let compare = match op {
            BinaryOp::Eq => comparison("eq", "oeq"),
            BinaryOp::NotEq => comparison("ne", "une"),
            BinaryOp::Less => comparison("lt", "olt"),
            BinaryOp::LessEq => comparison("le", "ole"),
            BinaryOp::Greater => comparison("gt", "ogt"),
            BinaryOp::GreaterEq => comparison("ge", "oge"),
            BinaryOp::And | BinaryOp::Or => unreachable!("lowered to branches"),
            BinaryOp::WrappingAdd => return Ok(self.value(format!("add {} {}, {}", ty, a, b))),
            BinaryOp::WrappingSub => return Ok(self.value(format!("sub {} {}, {}", ty, a, b))),
            BinaryOp::WrappingMul => return Ok(self.value(format!("mul {} {}, {}", ty, a, b))),
            BinaryOp::AddOverflows => return Ok(self.with_overflow("add", prim, a, b).1),
            BinaryOp::SubOverflows => return Ok(self.with_overflow("sub", prim, a, b).1),
            BinaryOp::MulOverflows => return Ok(self.with_overflow("mul", prim, a, b).1),
            BinaryOp::BitAnd => return Ok(self.value(format!("and {} {}, {}", ty, a, b))),
            BinaryOp::BitOr => return Ok(self.value(format!("or {} {}, {}", ty, a, b))),
            BinaryOp::BitXor => return Ok(self.value(format!("xor {} {}, {}", ty, a, b))),
            BinaryOp::ShiftLeft | BinaryOp::ShiftRight => {
                let Prim::Int(bits, signed) = prim else { unreachable!("{:?}", prim) };
                // Also if it is negative
                let is_too_far = self.value(format!("icmp uge {} {}, {}", ty, b, bits));
                self.panic_if(&is_too_far, super::numbers::SHIFT_TOO_FAR, span);
                let op = match op {
                    BinaryOp::ShiftLeft => "shl",
                    _ if signed => "ashr",
                    _ => "lshr",
                };
                return Ok(self.value(format!("{} {} {}, {}", op, ty, a, b)));
            }
            BinaryOp::Add if prim == Prim::String => {
                self.module.runtime("ptr @end_string_add(ptr, ptr)");
                return Ok(self.value(format!("call ptr @end_string_add(ptr {}, ptr {})", a, b)));
            }
            _ if matches!(prim, Prim::Float(_)) => {
                let op = match op {
                    BinaryOp::Add => "fadd",
                    BinaryOp::Sub => "fsub",
                    BinaryOp::Mul => "fmul",
                    BinaryOp::Div => "fdiv",
                    _ => "frem",
                };
                return Ok(self.value(format!("{} {} {}, {}", op, ty, a, b)));
            }
            BinaryOp::Add => return Ok(self.checked("add", prim, a, b, span)),
            BinaryOp::Sub => return Ok(self.checked("sub", prim, a, b, span)),
            BinaryOp::Mul => return Ok(self.checked("mul", prim, a, b, span)),
            BinaryOp::Div | BinaryOp::Rem => {
                let Prim::Int(bits, signed) = prim else { unreachable!("{:?}", prim) };
                let zero = self.value(format!("icmp eq {} {}, 0", ty, b));
                self.panic_if(&zero, "division by zero", span);
                if signed {
                    // The one division whose result does not fit.
                    let smallest = -(1i128 << (bits - 1));
                    let left = self.value(format!("icmp eq {} {}, {}", ty, a, smallest));
                    let right = self.value(format!("icmp eq {} {}, -1", ty, b));
                    let both = self.value(format!("and i1 {}, {}", left, right));
                    self.panic_if(&both, "integer overflow", span);
                }
                let sign = if signed { "s" } else { "u" };
                let op = if op == BinaryOp::Div { "div" } else { "rem" };
                return Ok(self.value(format!("{}{} {} {}, {}", sign, op, ty, a, b)));
            }
        };
        if prim == Prim::String {
            self.module.runtime("i32 @end_string_compare(ptr, ptr)");
            let order = self.value(format!("call i32 @end_string_compare(ptr {}, ptr {})", a, b));
            let compare = match op {
                BinaryOp::Eq => "eq",
                BinaryOp::NotEq => "ne",
                BinaryOp::Less => "slt",
                BinaryOp::LessEq => "sle",
                BinaryOp::Greater => "sgt",
                _ => "sge",
            };
            return Ok(self.value(format!("icmp {} i32 {}, 0", compare, order)));
        }
        Ok(self.value(format!("{} {}, {}", compare, a, b)))
    }

    /// Spreads every bit of a number over all others.
    fn mixed(&mut self, value: &str) -> String {
        let mut hash = value.to_string();
        for factor in [HASH_FACTOR, 0xc4ceb9fe1a85ec53u64 as i64] {
            let upper = self.value(format!("lshr i64 {}, 32", hash));
            hash = self.value(format!("xor i64 {}, {}", hash, upper));
            hash = self.value(format!("mul i64 {}, {}", hash, factor));
        }
        let upper = self.value(format!("lshr i64 {}, 32", hash));
        self.value(format!("xor i64 {}, {}", hash, upper))
    }

    /// Functions of the prelude without a body of their own.
    /// Calls a function that is written in C. `foreign::header` declares it for C.
    fn foreign(&mut self, id: FuncId, signature: &Signature) -> Result<(), String> {
        let env = self.module.program.env;
        let name = self.module.message(&format!("`{}`", env.func(id).name));
        let gives = foreign::gives(env, &signature.result).expect("the checker allows nothing else");
        let result = self.layout(&signature.result)?;
        let is_in_memory = result.scalar().is_none() && result.size > 0;
        let mut args = Vec::new();
        let mut handles = Vec::new();
        let mut owned = Vec::new();
        let mut texts = Vec::new();
        for (index, (ty, passing)) in signature.params.iter().enumerate() {
            let param = format!("%p{}", index + is_in_memory as usize);
            match foreign::cross(env, ty).expect("the checker allows nothing else") {
                Cross::Prim(prim) => args.push(format!("{} {}", c_type(prim), param)),
                cross @ (Cross::Text | Cross::List(_)) => {
                    let view = self.fresh();
                    let _ = writeln!(self.entry, "  {} = alloca {{ ptr, i64 }}, align 8", view);
                    let bytes = if cross == Cross::Text {
                        self.module.runtime("ptr @end_text_for_c(ptr)");
                        let used = self.value(format!("call ptr @end_text_for_c(ptr {})", param));
                        let place = self.offset(&used, STRING_BYTES);
                        texts.push((param.clone(), used));
                        self.value(format!("load ptr, ptr {}, align 8", place))
                    } else {
                        self.offset(&param, VEC_ELEMENTS)
                    };
                    let length = self.length(&param);
                    self.line(format!("store ptr {}, ptr {}, align 8", bytes, view));
                    let place = self.offset(&view, 8);
                    self.line(format!("store i64 {}, ptr {}, align 8", length, place));
                    args.push(format!("ptr {}", view));
                }
                Cross::Function => {
                    args.push(format!("ptr {}", param));
                    let (params, result) = foreign::lent(env, ty).expect("the checker allows nothing else");
                    let is_given = *passing == Passing::Own;
                    self.module.bridge(id, index, self.home, &params, result, is_given)?;
                    if is_given {
                        let layout = self.layout(ty)?;
                        let space = self.space(layout.size, layout.align);
                        self.store_as(&param, &space, &layout);
                        owned.push((space, ty.clone()));
                    }
                }
                Cross::Handle(_) => {
                    handles.push(param.clone());
                    args.push(format!("ptr {}", param));
                }
                Cross::MaybeHandle(_) => {
                    let layout = self.layout(ty)?;
                    let (tag, some, offset) = maybe(&layout);
                    let value = self.value(format!("load {}, ptr {}, align {}", tag, param, layout.align));
                    let is_some = self.value(format!("icmp eq {} {}, {}", tag, value, some));
                    let place = self.offset(&param, offset);
                    let handle = self.value(format!("load ptr, ptr {}, align 8", place));
                    let handle = self.value(format!("select i1 {}, ptr {}, ptr null", is_some, handle));
                    handles.push(handle.clone());
                    args.push(format!("ptr {}", handle));
                }
            }
        }
        let struct_ = match &gives {
            Gives::Record(fields) => {
                let types: Vec<_> = fields.iter().map(|(_, cross)| in_struct(*cross)).collect();
                let ty = format!("{{ {} }}", types.join(", "));
                let space = self.fresh();
                let _ = writeln!(self.entry, "  {} = alloca {}, align 8", space, ty);
                self.line(format!("store {} zeroinitializer, ptr {}, align 8", ty, space));
                args.push(format!("ptr {}", space));
                Some((ty, space))
            }
            _ => None,
        };
        let lock = (!handles.is_empty()).then(|| {
            let list = self.fresh();
            let _ = writeln!(self.entry, "  {} = alloca [{} x ptr], align 8", list, handles.len());
            for (index, handle) in handles.iter().enumerate() {
                let place = self.offset(&list, 8 * index as u64);
                self.line(format!("store ptr {}, ptr {}, align 8", handle, place));
            }
            format!("(ptr {}, i32 {})", list, handles.len())
        });
        if let Some(lock) = &lock {
            self.module.runtime("void @end_lock_handles(ptr, i32)");
            self.module.runtime("void @end_unlock_handles(ptr, i32)");
            self.line(format!("call void @end_lock_handles{}", lock));
        }
        let given = match &gives {
            Gives::One(Cross::Prim(prim)) => c_type(*prim),
            Gives::One(_) => "ptr",
            _ => "void",
        };
        let symbol = foreign::symbol(env, id);
        let types: Vec<_> = args.iter().map(|arg| arg.rsplit_once(' ').map_or("", |(ty, _)| ty)).collect();
        self.module.runtime(&format!("{} @{}({})", reversed(given), symbol, types.join(", ")));
        let call = format!("call {} @{}({})", reversed(given), symbol, args.join(", "));
        let value = if given == "void" {
            self.line(call);
            String::new()
        } else {
            self.value(call)
        };
        if let Some(lock) = &lock {
            self.line(format!("call void @end_unlock_handles{}", lock));
        }
        for (text, used) in texts {
            self.module.runtime("void @end_text_after_c(ptr, ptr)");
            self.line(format!("call void @end_text_after_c(ptr {}, ptr {})", text, used));
        }
        // C has made itself another owner if it keeps them.
        for (space, ty) in owned {
            self.count(&space, &ty, Count::Release)?;
        }

        match gives {
            Gives::Nothing => self.line("ret void"),
            Gives::One(cross @ Cross::MaybeHandle(_)) => {
                self.store_given(cross, &value, "%p0", &signature.result, &name)?;
                self.line("ret void");
            }
            Gives::One(cross) => {
                if !matches!(cross, Cross::Prim(_)) {
                    self.expect_given(&value, &name);
                }
                self.line(format!("ret {} {}", result.scalar().expect("it is in a register"), value));
            }
            Gives::Record(fields) => {
                let (ty, space) = struct_.expect("it was made above");
                let LayoutKind::Record(places) = &result.kind else { unreachable!("{:?}", result) };
                for (index, (field, cross)) in fields.iter().enumerate() {
                    let place = self.value(format!("getelementptr inbounds {}, ptr {}, i32 0, i32 {}", ty, space, index));
                    let mut value = self.value(format!("load {}, ptr {}", in_struct(*cross), place));
                    if *cross == Cross::Prim(Prim::Bool) {
                        value = self.value(format!("icmp ne i8 {}, 0", value));
                    }
                    let (offset, ty) = &places[field];
                    let target = self.offset("%p0", *offset);
                    let name = self.module.message(&format!("`{}` of the result of `{}`", field, env.func(id).name));
                    self.store_given(*cross, &value, &target, ty, &name)?;
                }
                self.line("ret void");
            }
        }
        Ok(())
    }

    /// Stops the program if C gave a null pointer.
    fn expect_given(&mut self, value: &str, name: &str) {
        self.module.runtime("ptr @end_from_c(ptr, ptr)");
        self.line(format!("call ptr @end_from_c(ptr {}, ptr {})", value, name));
    }

    fn store_given(&mut self, cross: Cross, value: &str, target: &str, ty: &Ty, name: &str) -> Result<(), String> {
        let layout = self.layout(ty)?;
        match cross {
            Cross::MaybeHandle(_) => {
                let (tag, some, offset) = maybe(&layout);
                let is_none = self.value(format!("icmp eq ptr {}, null", value));
                let number = self.value(format!("select i1 {}, {} {}, {1} {}", is_none, tag, 1 - some, some));
                self.line(format!("store {} {}, ptr {}, align {}", tag, number, target, layout.align));
                let place = self.offset(target, offset);
                self.line(format!("store ptr {}, ptr {}, align 8", value, place));
            }
            cross => {
                if !matches!(cross, Cross::Prim(_)) {
                    self.expect_given(value, name);
                }
                self.store_as(value, target, &layout);
            }
        }
        Ok(())
    }

    fn builtin(&mut self, name: &str, signature: &Signature) -> Result<(), String> {
        let prim = match &signature.params[..] {
            [(Ty::Prim(prim), _), ..] => Some(*prim),
            _ => None,
        };
        match (name, prim) {
            ("toString", Some(prim)) => {
                self.to_string(prim);
                return Ok(());
            }
            ("hash", Some(Prim::String)) => {
                self.module.runtime("i64 @end_hash_string(ptr)");
                let hash = self.value("call i64 @end_hash_string(ptr %p0)");
                self.line(format!("ret i64 {}", hash));
                return Ok(());
            }
            ("hash", Some(prim)) => {
                let value = match prim {
                    Prim::Int(64, _) => "%p0".to_string(),
                    Prim::Int(bits, true) => self.value(format!("sext i{} %p0 to i64", bits)),
                    Prim::Int(bits, false) => self.value(format!("zext i{} %p0 to i64", bits)),
                    Prim::Char => self.value("zext i32 %p0 to i64"),
                    _ => self.value("zext i1 %p0 to i64"),
                };
                let hash = self.mixed(&value);
                self.line(format!("ret i64 {}", hash));
                return Ok(());
            }
            ("combinedHash", _) => {
                // Not the same the other way around.
                let first = self.value(format!("mul i64 %p0, {}", HASH_FACTOR));
                let both = self.value(format!("add i64 {}, %p1", first));
                let hash = self.mixed(&both);
                self.line(format!("ret i64 {}", hash));
                return Ok(());
            }
            ("firstSlot", _) => {
                // The upper bits choose, after spreading what a type of the program came up with.
                let spread = self.value(format!("mul i64 %p0, {}", HASH_FACTOR));
                let (wide, size) = (self.value(format!("zext i64 {} to i128", spread)), self.value("zext i32 %p1 to i128"));
                let product = self.value(format!("mul nuw i128 {}, {}", wide, size));
                let slot = self.value(format!("lshr i128 {}, 64", product));
                let slot = self.value(format!("trunc i128 {} to i32", slot));
                self.line(format!("ret i32 {}", slot));
                return Ok(());
            }
            ("startTask" | "newReceiver", _) => {
                // The runtime does not know the type of the values, only how to release them.
                let types = signature.result.clone();
                let Ty::Named(_, args) = &types else { unreachable!("{:?}", signature) };
                let release = self.release_function(&args[0])?;
                let (function, param) = match name {
                    "startTask" => ("end_start_task", "ptr"),
                    _ => ("end_new_channel", "i32"),
                };
                self.module.runtime(&format!("ptr @{}({}, ptr)", function, param));
                let handle = self.value(format!("call ptr @{}({} %p0, ptr {})", function, param, release));
                self.line(format!("ret ptr {}", handle));
                return Ok(());
            }
            // Each thread gets the addresses of other elements, once nobody else has the `Vec`.
            ("changeParts", _) => {
                let layout = self.layout(&signature.params[0].0)?;
                let LayoutKind::Vec(element) = &layout.kind else { unreachable!("{:?}", signature) };
                self.own_vec("%p0", element)?;
                let size = self.layout(element)?.size;
                self.module.runtime("void @end_change_parts(ptr, i64, i32, i32, i32, ptr)");
                let vec = self.value("load ptr, ptr %p0, align 8");
                self.line(format!("call void @end_change_parts(ptr {}, i64 {}, i32 %p1, i32 %p2, i32 %p3, ptr %p4)", vec, size));
                self.line("ret void");
                return Ok(());
            }
            // An `Array` without elements, which has no bytes that could be filled in.
            ("noElements", _) => {
                self.line("ret void");
                return Ok(());
            }
            ("filled", _) => {
                let array = self.layout(&signature.result)?;
                let LayoutKind::Array(element, count) = &array.kind else { unreachable!("{:?}", signature) };
                let layout = self.layout(element)?;
                if array.size > 0 {
                    self.repeat(*count, |writer, index| {
                        let offset = writer.value(format!("mul i64 {}, {}", index, layout.size));
                        let address = writer.value(format!("getelementptr inbounds i8, ptr %p0, i64 {}", offset));
                        match layout.scalar() {
                            Some(_) => writer.store_as("%p1", &address, &layout),
                            None => {
                                let copy = writer.module.copy(&address, "%p1", layout.size, layout.align);
                                writer.line(copy);
                            }
                        }
                        writer.count(&address, element, Count::Retain)
                    })?;
                }
                self.line("ret void");
                return Ok(());
            }
            // Calls go to the runtime directly, and say where they are.
            ("panic", _) => {
                let position = self.module.message("panic");
                self.module.runtime("void @end_stop(ptr, ptr) cold noreturn");
                self.line(format!("call void @end_stop(ptr {}, ptr %p0)", position));
                self.line("unreachable");
                return Ok(());
            }
            ("sqrt" | "floor" | "ceil" | "sin" | "cos" | "exp" | "log" | "pow", _) => {
                let params = if name == "pow" { "double, double" } else { "double" };
                let args = if name == "pow" { "double %p0, double %p1" } else { "double %p0" };
                self.module.runtime(&format!("double @llvm.{}.f64({})", name, params));
                let result = self.value(format!("call double @llvm.{}.f64({})", name, args));
                self.line(format!("ret double {}", result));
                return Ok(());
            }
            _ => {}
        }
        let vec = match signature.params.first() {
            Some((ty, _)) => match &self.layout(ty)?.kind {
                LayoutKind::Vec(element) => Some(element.clone()),
                _ => None,
            },
            None => None,
        };
        if let ("roomFor", LayoutKind::Vec(element)) = (name, &self.layout(&signature.result)?.kind) {
            let size = self.layout(element)?.size;
            self.module.runtime("ptr @end_vec_room(i32, i64)");
            let vec = self.value(format!("call ptr @end_vec_room(i32 %p0, i64 {})", size));
            self.line(format!("ret ptr {}", vec));
            return Ok(());
        }
        if let (Some(element), "len" | "push" | "takeLast" | "swap" | "addRange") = (vec, name) {
            return self.vec_builtin(name, &element);
        }
        // The others are functions of the runtime with the same parameters.
        let (result, params) = self.module.llvm_signature(signature)?;
        self.module.runtime(&format!("{} @end_{}({})", result, name, params.join(", ")));
        let args: Vec<_> = params.iter().enumerate().map(|(i, ty)| format!("{} %p{}", ty, i)).collect();
        let call = format!("call {} @end_{}({})", result, name, args.join(", "));
        if result == "void" {
            self.line(call);
            self.line("ret void");
        } else {
            let value = self.value(call);
            self.line(format!("ret {} {}", result, value));
        }
        Ok(())
    }

    /// Makes room for an element at the end of a `Vec`, or takes the last one off, and gives its address. That is only a call if the
    /// `Vec` has to grow, has other owners, or is empty. Everything else becomes a part of the loops that use it.
    fn vec_end(&mut self, variable: &str, size: u64, call: &str, is_new: bool) -> String {
        let label = self.fresh()[1..].to_string();
        let vec = self.value(format!("load ptr, ptr {}, align 8", variable));
        let count = self.owners(&vec);
        let single = self.value(format!("icmp eq i64 {}, 1", count));
        let length = self.length(&vec);
        let fits = match is_new {
            // The runtime never makes the capacity larger than a `Vec` can be.
            true => {
                let capacity = self.offset(&vec, VEC_CAPACITY);
                let capacity = self.value(format!("load i64, ptr {}, align 8", capacity));
                self.value(format!("icmp slt i64 {}, {}", length, capacity))
            }
            false => self.value(format!("icmp sgt i64 {}, 0", length)),
        };
        let is_simple = self.value(format!("and i1 {}, {}", single, fits));
        let expected = self.value(format!("call i1 @llvm.expect.i1(i1 {}, i1 true)", is_simple));
        self.module.runtime("i1 @llvm.expect.i1(i1, i1)");
        self.line(format!("br i1 {}, label %{}.simple, label %{1}.call", expected, label));
        let _ = writeln!(self.body, "{}.simple:", label);
        let changed = self.value(format!("add nsw i64 {}, {}", length, if is_new { 1 } else { -1 }));
        let place = self.offset(&vec, VEC_LENGTH);
        self.line(format!("store i64 {}, ptr {}, align 8", changed, place));
        let elements = self.offset(&vec, VEC_ELEMENTS);
        let position = if is_new { &length } else { &changed };
        let offset = self.value(format!("mul nsw i64 {}, {}", position, size));
        let near = self.value(format!("getelementptr inbounds i8, ptr {}, i64 {}", elements, offset));
        self.line(format!("br label %{}.done", label));
        let _ = writeln!(self.body, "{}.call:", label);
        let far = self.value(call.to_string());
        self.line(format!("br label %{}.done", label));
        let _ = writeln!(self.body, "{}.done:", label);
        self.value(format!("phi ptr [ {}, %{}.simple ], [ {}, %{1}.call ]", near, label, far))
    }

    fn vec_builtin(&mut self, name: &str, element: &Ty) -> Result<(), String> {
        let layout = self.layout(element)?;
        let size = layout.size;
        if name == "len" {
            let length = self.length("%p0");
            let length = self.value(format!("trunc i64 {} to i32", length));
            self.line(format!("ret i32 {}", length));
            return Ok(());
        }
        let retain = format!("ptr {}, ptr {}", self.retain_function(element)?, self.release_function(element)?);
        // The result, if it is in memory, comes before the `Vec`.
        let is_in_memory = layout.scalar().is_none() && size > 0;
        match name {
            "push" => {
                self.module.runtime("ptr @end_vec_push(ptr, i64, ptr, ptr)");
                let call = format!("call ptr @end_vec_push(ptr %p0, i64 {}, {})", size, retain);
                let place = self.vec_end("%p0", size, &call, true);
                if let Some(_) = layout.scalar() {
                    self.store_as("%p1", &place, &layout);
                } else if is_in_memory {
                    let copy = self.module.copy(&place, "%p1", layout.size, layout.align);
                    self.line(copy);
                }
                self.line("ret void");
            }
            "takeLast" => {
                let vec = if is_in_memory { "%p1" } else { "%p0" };
                self.module.runtime("ptr @end_vec_take_last(ptr, i64, ptr, ptr)");
                let call = format!("call ptr @end_vec_take_last(ptr {}, i64 {}, {})", vec, size, retain);
                let place = self.vec_end(vec, size, &call, false);
                if let Some(ty) = layout.scalar() {
                    let value = self.value(format!("load {}, ptr {}, align {}", ty, place, layout.align));
                    self.line(format!("ret {} {}", ty, value));
                } else {
                    if is_in_memory {
                        let copy = self.module.copy("%p0", &place, layout.size, layout.align);
                        self.line(copy);
                    }
                    self.line("ret void");
                }
            }
            "addRange" => {
                self.module.runtime("void @end_vec_add_range(ptr, i64, ptr, ptr, ptr, i32, i32)");
                self.line(format!("call void @end_vec_add_range(ptr %p0, i64 {}, {}, ptr %p1, i32 %p2, i32 %p3)", size, retain));
                self.line("ret void");
            }
            _ => {
                self.module.runtime("void @end_vec_swap(ptr, i64, ptr, ptr, i32, i32)");
                self.line(format!(
                    "call void @end_vec_swap(ptr %p0, i64 {}, {}, i32 %p1, i32 %p2)",
                    size, retain
                ));
                self.line("ret void");
            }
        }
        Ok(())
    }

    fn to_string(&mut self, prim: Prim) {
        let (function, ty, value) = match prim {
            Prim::String => {
                self.module.counting();
                self.line("call void @\"-retain\"(ptr %p0)");
                self.line("ret ptr %p0");
                return;
            }
            Prim::Float(64) => ("end_f64_to_string", "double", "%p0".to_string()),
            Prim::Float(_) => ("end_f32_to_string", "float", "%p0".to_string()),
            Prim::Char => ("end_char_to_string", "i32", "%p0".to_string()),
            Prim::Bool => ("end_bool_to_string", "i32", self.value("zext i1 %p0 to i32")),
            Prim::Int(bits, signed) => {
                let (function, extend) = match signed {
                    true => ("end_int_to_string", "sext"),
                    false => ("end_uint_to_string", "zext"),
                };
                let wide = match bits {
                    64 => "%p0".to_string(),
                    _ => self.value(format!("{} i{} %p0 to i64", extend, bits)),
                };
                (function, "i64", wide)
            }
        };
        self.module.runtime(&format!("ptr @{}({})", function, ty));
        let text = self.value(format!("call ptr @{}({} {})", function, ty, value));
        self.line(format!("ret ptr {}", text));
    }
}
