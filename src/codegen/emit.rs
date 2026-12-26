//! Writes the LLVM IR of one module.
//!
//! Every variable has a place in memory, and values larger than a register are passed as pointers.
//! LLVM moves what it can into registers. Code only deals with sizes and offsets, not with LLVM's
//! own aggregate types.

use super::layout::{Kind, Layout, Layouts, UNION_TAG};
use super::{Ending, Generated, Program, Start};
use crate::ast::BinaryOp;
use crate::checker::infer::{Implementation, Infer};
use crate::checker::foreign::{self, Cross, Gives};
use crate::checker::permissions::{is_mut, passing, value_passing, Passing};
use crate::checker::types::*;
use crate::diagnostics::{Diagnostic, Span};
use crate::ir::*;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Write;
use std::rc::Rc;

/// Before the contents of a box comes the number of its owners.
const BOX_HEADER: u64 = 8;

/// In a `Vec`, counting from its start: the number of elements, and the elements.
/// After the count and the length.
const STRING_BYTES: u64 = 16;
const VEC_LENGTH: u64 = 8;
const VEC_CAPACITY: u64 = 16;
const VEC_ELEMENTS: u64 = 24;

/// A function value points at an object with, after the header, the code, the function that releases
/// what it captured, and those values as a tuple. The code gets the object as its last argument.
const CLOSURE_CODE: u64 = BOX_HEADER;
const CLOSURE_RELEASE: u64 = BOX_HEADER + 8;
const CLOSURE_CAPTURES: u64 = BOX_HEADER + 16;

/// An odd number with bits everywhere.
const HASH_FACTOR: i64 = 0x9e3779b97f4a7c15u64 as i64;

/// What a place is needed for.
#[derive(Copy, Clone, PartialEq)]
enum Access {
    Read,
    Change,
}

/// One version of a function to generate.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Instance {
    Func(FuncId, Vec<Ty>),
    /// The function as a value. All parameters are borrowed, because the type does not tell.
    Borrowing(FuncId, Vec<Ty>),
    /// A function without a name.
    Closure(ClosureId, Vec<Ty>),
    Const(ConstId),
    /// A method of a trait for an `A | B`, which calls the one of the type that the value has.
    Choose(TraitId, usize, Ty),
    /// Adds an owner to everything in a value. Gets a pointer to it.
    Retain(Ty),
    Release(Ty),
    /// For what is in a box.
    RetainContents(Ty),
    ReleaseContents(Ty),
}

/// A definition with a graph.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Definition {
    Func(FuncId),
    Const(ConstId),
}

/// Where a function without a name is: the definition, and its position in each function around it.
#[derive(Clone, PartialEq, Eq, Hash)]
struct ClosureId {
    definition: Definition,
    path: Vec<usize>,
}

impl ClosureId {
    fn module(&self) -> usize {
        match self.definition {
            Definition::Func(id) => id.module,
            Definition::Const(id) => id.module,
        }
    }

    fn graph<'a>(&self, program: &'a Program) -> &'a Function {
        let graph = match self.definition {
            Definition::Func(id) => &program.modules[id.module].funcs[id.index],
            Definition::Const(id) => &program.modules[id.module].consts[id.index],
        };
        self.path.iter().fold(graph, |graph, index| &graph.closures[*index])
    }
}

/// A generic function that needs itself for ever larger types cannot be compiled.
const MAX_TYPE_SIZE: usize = 500;
/// Of one function, for different sizes. `f(a.with(x))` in an `f` for an `Array[T, N]` would need one for each number.
const MAX_SIZES: usize = 1000;

/// The variables of a function that passes its parameters on to another one.
fn passed_on(signature: &Signature) -> Vec<LocalDef> {
    let param = |(ty, passing): &(Ty, Passing)| {
        let kind = if *passing == Passing::Mut { LocalKind::Pointer } else { LocalKind::Borrowed };
        LocalDef::new(ty.clone(), kind)
    };
    let kind = if signature.gives_mut { LocalKind::Pointer } else { LocalKind::Owned };
    let result = LocalDef::new(signature.result.clone(), kind);
    signature.params.iter().map(param).chain([result]).collect()
}

struct ModuleWriter<'a> {
    program: &'a Program<'a>,
    module: usize,
    layouts: Layouts<'a>,
    /// Constants and function definitions.
    text: String,
    declarations: BTreeSet<String>,
    strings: HashMap<Vec<u8>, String>,
    queue: VecDeque<Instance>,
    queued: HashSet<Instance>,
    /// How many versions of each function there are for different sizes.
    sized: HashMap<FuncId, usize>,
    generated: Generated,
}

pub fn module(program: &Program, module: usize, start: Option<Start>) -> Generated {
    let mut writer = ModuleWriter {
        program,
        module,
        layouts: Layouts::new(program.env),
        text: String::new(),
        declarations: BTreeSet::new(),
        strings: HashMap::new(),
        queue: VecDeque::new(),
        queued: HashSet::new(),
        sized: HashMap::new(),
        generated: Generated {
            text: String::new(),
            errors: Vec::new(),
            calls: Vec::new(),
            consts: Vec::new(),
        },
    };
    let interface = &program.env.modules[module];
    for (index, def) in interface.funcs.iter().enumerate() {
        if def.generics.is_empty() && (!def.is_test || program.has_tests) {
            writer.request(Instance::Func(FuncId { module, index }, Vec::new()));
        }
    }
    for index in 0..interface.consts.len() {
        let id = ConstId { module, index };
        writer.request(Instance::Const(id));
        let symbol = writer.symbol(&Instance::Const(id));
        writer.generated.consts.push((symbol, id));
    }
    // First, because it can need another function.
    if let Err((id, message)) = start.map_or(Ok(()), |start| writer.start(start)) {
        writer.generated.errors.push((id.module, Diagnostic::new(message, program.env.func(id).span.clone())));
    }
    while let Some(instance) = writer.queue.pop_front() {
        if let Err(message) = writer.instance(&instance) {
            let env = program.env;
            let (module, span) = match &instance {
                Instance::Func(id, _) | Instance::Borrowing(id, _) => {
                    (id.module, env.func(*id).span.clone())
                }
                Instance::Const(id) => (id.module, env.const_(*id).span.clone()),
                Instance::Closure(id, _) => match id.definition {
                    Definition::Func(id) => (id.module, env.func(id).span.clone()),
                    Definition::Const(id) => (id.module, env.const_(id).span.clone()),
                },
                Instance::Choose(id, ..) => (id.module, 0..0),
                Instance::Retain(ty)
                | Instance::Release(ty)
                | Instance::RetainContents(ty)
                | Instance::ReleaseContents(ty) => match ty {
                    Ty::Named(id, _) => (id.module, env.type_(*id).span.clone()),
                    _ => unreachable!("{}: {}", env.show(ty), message),
                },
            };
            writer.generated.errors.push((module, Diagnostic::new(message, span)));
        }
    }
    let ModuleWriter { text, declarations, mut generated, .. } = writer;
    for declaration in declarations {
        generated.text += &declaration;
        generated.text.push('\n');
    }
    generated.text += &text;
    generated
}

/// The LLVM types of a function: its result, and parameters. A result in memory is written
/// through a first parameter.
#[derive(Debug)]
struct Signature {
    params: Vec<(Ty, Passing)>,
    result: Ty,
    /// The result is a pointer to something that can be changed.
    gives_mut: bool,
    /// The last parameter is the function value itself.
    is_value: bool,
    /// The last parameter says where the function was called, for messages. For functions of the library.
    is_placed: bool,
}

impl<'a> ModuleWriter<'a> {
    fn request(&mut self, instance: Instance) {
        if self.queued.insert(instance.clone()) {
            self.queue.push_back(instance);
        }
    }

    // Symbols

    fn type_symbol(&self, ty: &Ty) -> String {
        self.program.env.symbol(ty)
    }

    /// Always contains a `:`, so it never collides with names from C.
    fn symbol(&self, instance: &Instance) -> String {
        let env = self.program.env;
        match instance {
            Instance::Const(id) => {
                format!("{}:{}", env.modules[id.module].path, env.const_(*id).name)
            }
            Instance::Func(id, args) => {
                let def = env.func(*id);
                let owner = match &def.owner {
                    Owner::Module => String::new(),
                    Owner::Type(ty) => format!("{}.", self.type_symbol(ty)),
                    Owner::Impl(id) => {
                        let def = env.impl_(*id);
                        let mut trait_ = env.trait_(def.trait_.id).name.clone();
                        if !def.trait_.args.is_empty() {
                            let args: Vec<_> = def.trait_.args.iter().map(|ty| self.type_symbol(ty)).collect();
                            trait_ += &format!("[{}]", args.join(","));
                        }
                        let path = &env.modules[def.trait_.id.module].path;
                        format!("{}.{}^{}.", path, trait_, self.type_symbol(&def.target))
                    }
                };
                let args: Vec<_> = args.iter().map(|ty| self.type_symbol(ty)).collect();
                let args = if args.is_empty() { args.concat() } else { format!("[{}]", args.join(",")) };
                format!("{}:{}{}{}", env.modules[id.module].path, owner, def.name, args)
            }
            Instance::Borrowing(id, args) => {
                format!("borrowing {}", self.symbol(&Instance::Func(*id, args.clone())))
            }
            Instance::Closure(id, args) => {
                let definition = match id.definition {
                    Definition::Func(id) => Instance::Func(id, args.clone()),
                    Definition::Const(id) => Instance::Const(id),
                };
                let path: Vec<_> = id.path.iter().map(|index| index.to_string()).collect();
                format!("fn {} in {}", path.join("."), self.symbol(&definition))
            }
            Instance::Choose(id, member, ty) => {
                let trait_ = env.trait_(*id);
                let path = &env.modules[id.module].path;
                format!("choose:{}.{}.{} for {}", path, trait_.name, trait_.members[*member].name, self.type_symbol(ty))
            }
            Instance::Retain(ty) => format!("retain:{}", self.type_symbol(ty)),
            Instance::Release(ty) => format!("release:{}", self.type_symbol(ty)),
            Instance::RetainContents(ty) => format!("retain contents:{}", self.type_symbol(ty)),
            Instance::ReleaseContents(ty) => format!("release contents:{}", self.type_symbol(ty)),
        }
    }

    fn signature(&self, instance: &Instance) -> Signature {
        let env = self.program.env;
        match instance {
            Instance::Const(id) => {
                let result = env.const_(*id).ty.erased();
                Signature { params: Vec::new(), result, gives_mut: false, is_value: false, is_placed: false }
            }
            Instance::Func(id, args) => {
                let def = env.func(*id);
                let params = def.params.iter();
                let params = params.map(|param| (param.ty.subst(args).erased(), passing(param)));
                Signature {
                    params: params.collect(),
                    result: def.result.subst(args).erased(),
                    gives_mut: is_mut(&def.result_permission),
                    is_value: false,
                    is_placed: self.program.placed.contains(id),
                }
            }
            Instance::Choose(id, member, ty) => {
                let member = &env.trait_(*id).members[*member];
                let args = std::slice::from_ref(ty);
                let params = member.params.iter();
                let params = params.map(|param| (param.ty.subst(args).erased(), passing(param)));
                Signature {
                    params: params.collect(),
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
            Instance::Closure(id, args) => {
                let graph = id.graph(self.program);
                let ty = |local: &LocalDef| local.ty.subst(args).erased();
                let passing = |local: &LocalDef| match local.kind {
                    LocalKind::Pointer => Passing::Mut,
                    _ => Passing::Borrow,
                };
                let params = graph.locals[..graph.params].iter();
                Signature {
                    params: params.map(|local| (ty(local), passing(local))).collect(),
                    result: ty(&graph.locals[graph.result()]),
                    gives_mut: false,
                    is_value: true,
                    is_placed: false,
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
    fn reference(&mut self, instance: Instance) -> Result<String, String> {
        let env = self.program.env;
        let symbol = quote(&self.symbol(&instance));
        let (types, home): (&[Ty], usize) = match &instance {
            Instance::Func(id, args) | Instance::Borrowing(id, args) => (args, id.module),
            Instance::Const(id) => (&[], id.module),
            Instance::Closure(id, args) => (args, id.module()),
            Instance::Choose(_, _, ty)
            | Instance::Retain(ty)
            | Instance::Release(ty)
            | Instance::RetainContents(ty)
            | Instance::ReleaseContents(ty) => (std::slice::from_ref(ty), self.module),
        };
        if types.iter().map(size).sum::<usize>() > MAX_TYPE_SIZE {
            let what = match &instance {
                Instance::Func(id, _) | Instance::Borrowing(id, _) => {
                    format!("this needs versions of `{}` for infinitely many types", env.func(*id).name)
                }
                Instance::Closure(..) => "this needs versions of a function for infinitely many types".to_string(),
                _ => "this type contains infinitely many other types".to_string(),
            };
            return Err(what);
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
        let is_copied = !types.is_empty() || matches!(instance, Instance::Borrowing(..));
        if is_copied || home == self.module {
            self.request(instance);
        } else {
            let signature = self.signature(&instance);
            let (result, params) = self.llvm_signature(&signature)?;
            self.declarations.insert(format!("declare {} {}({})", result, symbol, params.join(", ")));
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
    fn string(&mut self, text: &str) -> String {
        let key = [b"s", text.as_bytes()].concat();
        if let Some(name) = self.strings.get(&key) {
            return name.clone();
        }
        let name = format!("@string.{}", self.strings.len());
        let length = text.len();
        let _ = writeln!(
            self.text,
            "{} = private unnamed_addr constant {{ i64, i64, [{} x i8] }} {{ i64 0, i64 {}, [{1} x i8] c\"{}\\00\" }}, align 8",
            name,
            length + 1,
            length,
            escape(text.as_bytes())
        );
        self.strings.insert(key, name.clone());
        name
    }

    /// A variant without values needs no space on the heap.
    fn constant_box(&mut self, tag: &str, index: usize, contents: &Layout) -> String {
        let key = format!("b{} {} {} {}", tag, index, contents.size, contents.align).into_bytes();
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
            contents.size - tag_size,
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
        let (id, args) = match instance {
            Instance::Func(id, args) => {
                let graph = &program.modules[id.module].funcs[id.index];
                let signature = self.signature(instance);
                let mut writer = FunctionWriter::new(self, id.module, graph, args);
                writer.definition = Some(ClosureId { definition: Definition::Func(*id), path: Vec::new() });
                if graph.builtin {
                    match program.env.is_library(id.module) && !program.env.modules[id.module].has_c {
                        true => writer.builtin(&program.env.func(*id).name, &signature)?,
                        false => writer.foreign(*id, &signature)?,
                    }
                } else {
                    writer.function(&signature)?;
                }
                let code = writer.finish();
                let linkage = if args.is_empty() { "" } else { "linkonce_odr " };
                return self.define(linkage, &symbol, &symbol, &signature, code);
            }
            Instance::Const(id) => {
                let graph = &program.modules[id.module].consts[id.index];
                let signature = self.signature(instance);
                let mut writer = FunctionWriter::new(self, id.module, graph, &[]);
                writer.definition = Some(ClosureId { definition: Definition::Const(*id), path: Vec::new() });
                writer.function(&signature)?;
                let code = writer.finish();
                self.define("internal ", &format!("{}.value", symbol), &symbol, &signature, code)?;
                return self.constant(&symbol, &signature.result);
            }
            Instance::Closure(id, args) => {
                let signature = self.signature(instance);
                let mut writer = FunctionWriter::new(self, id.module(), id.graph(program), args);
                writer.definition = Some(id.clone());
                writer.function(&signature)?;
                let code = writer.finish();
                let linkage = if args.is_empty() { "internal " } else { "linkonce_odr " };
                return self.define(linkage, &symbol, &symbol, &signature, code);
            }
            Instance::Retain(ty) => return self.counting_function(&symbol, ty, Count::Retain, false),
            Instance::Release(ty) => return self.counting_function(&symbol, ty, Count::Release, false),
            Instance::RetainContents(ty) => {
                return self.counting_function(&symbol, ty, Count::Retain, true)
            }
            Instance::ReleaseContents(ty) => {
                return self.counting_function(&symbol, ty, Count::Release, true)
            }
            Instance::Choose(id, member, ty) => return self.choose(&symbol, *id, *member, ty),
            Instance::Borrowing(id, args) => (*id, args),
        };
        // Call the real function with values of its own.
        let owning = self.signature(&Instance::Func(id, args.clone()));
        let signature = self.signature(instance);
        let locals = passed_on(&signature);
        let params = signature.params.len();
        let pass = |(local, (_, passing)): (usize, &(Ty, Passing))| match passing {
            Passing::Own => Argument::Value(Operand::Place(Place::local(local), Mode::Copy)),
            Passing::Borrow => Argument::Value(Operand::Place(Place::local(local), Mode::Borrow)),
            Passing::Mut => Argument::Mut(Place::local(local)),
        };
        let passed = owning.params.iter().enumerate().map(pass).collect();
        let call = Statement::Assign {
            target: Place::local(params),
            value: Value::Call(Callee::Func(id, args.clone()), passed),
            span: 0..0,
        };
        let block = Block { statements: vec![call], end: End::Return };
        let graph = Function { locals, params, blocks: vec![block], ..Function::default() };
        let mut writer = FunctionWriter::new(self, id.module, &graph, &[]);
        writer.function(&signature)?;
        let code = writer.finish();
        self.define("linkonce_odr ", &symbol, &symbol, &signature, code)
    }

    fn choose(&mut self, symbol: &str, id: TraitId, member: usize, ty: &Ty) -> Result<(), String> {
        let signature = self.signature(&Instance::Choose(id, member, ty.clone()));
        let params = signature.params.len();
        let mut blocks = Vec::new();
        let types = ty.members();
        for (index, ty) in types.iter().enumerate() {
            let first = Place::local(0).then(Step::As(ty.clone()));
            let mut args = vec![Argument::Value(Operand::Place(first, Mode::Borrow))];
            for (local, (_, passing)) in signature.params.iter().enumerate().skip(1) {
                args.push(match passing {
                    Passing::Mut => Argument::Mut(Place::local(local)),
                    Passing::Own => Argument::Value(Operand::Place(Place::local(local), Mode::Move)),
                    Passing::Borrow => Argument::Value(Operand::Place(Place::local(local), Mode::Borrow)),
                });
            }
            let callee = Callee::Member { trait_: TraitRef { id, args: Vec::new() }, member, ty: ty.clone() };
            let value = Value::Call(callee, args);
            let call = Statement::Assign { target: Place::local(params), value, span: 0..0 };
            let next = blocks.len() + 1;
            if index + 1 < types.len() {
                let end = End::IsType(Place::local(0), ty.clone(), next, next + 1);
                blocks.push(Block { statements: Vec::new(), end });
            }
            blocks.push(Block { statements: vec![call], end: End::Return });
        }
        let graph = Function { locals: passed_on(&signature), params, blocks, ..Function::default() };
        let mut writer = FunctionWriter::new(self, self.module, &graph, &[]);
        writer.function(&signature)?;
        let code = writer.finish();
        self.define("linkonce_odr ", symbol, symbol, &signature, code)
    }

    /// Retains or releases all elements of a `Vec`. Gets a pointer to what follows the count.
    fn counting_elements(&mut self, symbol: &str, element: &Ty, count: Count) -> Result<(), String> {
        let layout = self.layouts.of(element)?;
        let mut code = "  ret void\n".to_string();
        if layout.counted {
            let function = self.reference(match count {
                Count::Retain => Instance::Retain(element.clone()),
                Count::Release => Instance::Release(element.clone()),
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
        let gets_function = signature.params.iter().any(|(ty, _)| matches!(ty.unheld(), Ty::Func(..)));
        let hint = if gets_function { " inlinehint" } else { "" };
        let _ = write!(
            self.text,
            "\ndefine {}{} {}({}) nounwind{} \"probe-stack\"=\"inline-asm\" {{\nentry:\n{}}}\n",
            linkage,
            result,
            quote(name),
            numbered.join(", "),
            hint,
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
        graph: &Function,
        params: &[(Cross, Ty)],
        result: Option<Prim>,
        is_given: bool,
    ) -> Result<(), String> {
        let env = self.program.env;
        let def = env.func(id);
        let name = self.message(&format!("`{}`", def.name));
        let mut writer = FunctionWriter::new(self, home, graph, &[]);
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
                    let space = writer.space(&layout);
                    writer.store_given(*cross, &param, &space, ty, &name)?;
                    args.push(format!("ptr {}", space));
                }
                _ => {
                    writer.expect_given(&param, &name);
                    args.push(format!("ptr {}", param));
                    // The handles stay with C.
                    if let Cross::Text | Cross::List(_) = cross {
                        let layout = writer.layout(ty)?;
                        let space = writer.space(&layout);
                        writer.store(&param, &space, &layout);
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
        if let (Kind::Vec(element), true) = (&layout.kind, contents) {
            return self.counting_elements(symbol, element, count);
        }
        let empty = Function { builtin: true, ..Function::default() };
        let module = self.module;
        let mut writer = FunctionWriter::new(self, module, &empty, &[]);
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

    /// A constant is computed when it is first used.
    fn constant(&mut self, symbol: &str, ty: &Ty) -> Result<(), String> {
        let layout = self.layouts.of(ty)?;
        let part = |part: &str| quote(&format!("{}.{}", symbol, part));
        let (compute, stored, ready) = (part("value"), part("stored"), part("ready"));
        let retain = match layout.counted {
            true => format!("  call void {}(ptr {})\n", self.reference(Instance::Retain(ty.clone()))?, stored),
            false => String::new(),
        };
        // Only one thread computes it.
        self.runtime("void @end_enter_constant()");
        self.runtime("void @end_leave_constant()");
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
                format!("  {}\n  ret void\n", self.copy("%p0", &stored, &layout)),
            ),
        };
        let _ = write!(
            self.text,
            "{stored} = internal global [{size} x i8] zeroinitializer, align {align}\n\
             {ready} = internal global i8 0\n\
             define {result} {name}({params}) nounwind \"probe-stack\"=\"inline-asm\" {{\n  %ready = load atomic i8, ptr {ready} acquire, align 1\n  \
             %is_ready = icmp ne i8 %ready, 0\n  br i1 %is_ready, label %use, label %enter\nenter:\n  \
             call void @end_enter_constant()\n  %again = load atomic i8, ptr {ready} acquire, align 1\n  \
             %was_ready = icmp ne i8 %again, 0\n  br i1 %was_ready, label %leave, label %compute\ncompute:\n{call}  \
             store atomic i8 1, ptr {ready} release, align 1\n  br label %leave\nleave:\n  \
             call void @end_leave_constant()\n  br label %use\nuse:\n{retain}{give}}}\n",
            size = layout.size,
            name = quote(symbol),
        );
        Ok(())
    }

    fn copy(&mut self, to: &str, from: &str, layout: &Layout) -> String {
        self.runtime("void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)");
        format!(
            "call void @llvm.memcpy.p0.p0.i64(ptr align {0} {1}, ptr align {0} {2}, i64 {3}, i1 false)",
            layout.align, to, from, layout.size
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

fn size(ty: &Ty) -> usize {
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
    let Kind::Enum { tag, variants, .. } = &layout.kind else { unreachable!("{:?}", layout) };
    let some = variants.iter().position(|values| !values.is_empty()).expect("an `Option` has a `Some`");
    (tag, some as i64, variants[some][0].0)
}

fn escape(bytes: &[u8]) -> String {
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
    graph: &'m Function,
    /// Where the graph is from, if it is in the program.
    definition: Option<ClosureId>,
    args: &'m [Ty],
    /// Space for variables, which must be made before anything else.
    entry: String,
    body: String,
    /// The address and type of each variable.
    locals: Vec<(String, Ty)>,
    next: usize,
    calls: Vec<String>,
}

/// The finished code of a function.
struct Code {
    text: String,
    calls: Vec<String>,
}

#[derive(Copy, Clone, Debug, PartialEq)]
enum Count {
    Retain,
    Release,
}

/// How a value gets from one place to another.
#[derive(Copy, Clone, Debug, PartialEq)]
enum Transfer {
    /// The new place has owners of its own.
    Copy,
    /// The old place is not used any more, or the new one is only borrowed.
    Bits,
}

impl<'m, 'a> FunctionWriter<'m, 'a> {
    fn new(module: &'m mut ModuleWriter<'a>, home: usize, graph: &'m Function, args: &'m [Ty]) -> Self {
        FunctionWriter {
            module,
            home,
            place: None,
            graph,
            definition: None,
            args,
            entry: String::new(),
            body: String::new(),
            locals: Vec::new(),
            next: 0,
            calls: Vec::new(),
        }
    }

    fn finish(self) -> Code {
        Code { text: self.entry + &self.body, calls: self.calls }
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

    fn space(&mut self, layout: &Layout) -> String {
        let name = self.fresh();
        let _ = writeln!(self.entry, "  {} = alloca [{} x i8], align {}", name, layout.size, layout.align);
        name
    }

    fn function(&mut self, signature: &Signature) -> Result<(), String> {
        let graph = self.graph;
        let result = self.layout(&signature.result)?;
        let mut passed = 0;
        let mut next_param = || {
            passed += 1;
            format!("%p{}", passed - 1)
        };
        let in_memory = result.scalar().is_none() && result.size > 0 && !signature.gives_mut;
        let result_pointer = in_memory.then(&mut next_param);
        if signature.is_placed {
            self.place = Some(format!("%p{}", self.module.llvm_signature(signature)?.1.len() - 1));
        }
        let captured = self.captured(graph)?;
        for (index, local) in graph.locals.iter().enumerate() {
            let ty = local.ty.subst(self.args).erased();
            let layout = self.layout(&ty)?;
            let is_param = index < graph.params;
            if let Some(position) = graph.captures.iter().position(|id| *id == index) {
                let Kind::Tuple(slots) = &captured.kind else { unreachable!("{:?}", captured) };
                // They stay where they are. The object is the last parameter.
                let object = format!("%p{}", self.module.llvm_signature(signature)?.1.len() - 1);
                let address = self.offset(&object, CLOSURE_CAPTURES + slots[position].0);
                self.locals.push((address, ty));
                continue;
            }
            let address = if local.kind == LocalKind::Pointer && is_param {
                next_param()
            } else if local.kind == LocalKind::Pointer {
                let space = self.fresh();
                let _ = writeln!(self.entry, "  {} = alloca ptr, align 8", space);
                space
            } else if index == graph.result() && result_pointer.is_some() {
                result_pointer.clone().unwrap_or_default()
            } else if is_param && layout.scalar().is_none() && layout.size > 0 {
                // Either made for this call, or never changed.
                next_param()
            } else {
                let space = self.space(&layout);
                if let (true, Some(ty)) = (is_param, layout.scalar()) {
                    let param = next_param();
                    self.line(format!("store {} {}, ptr {}, align {}", ty, param, space, layout.align));
                }
                space
            };
            self.locals.push((address, ty));
        }
        self.line("br label %b0");
        for (index, block) in graph.blocks.iter().enumerate() {
            let _ = writeln!(self.body, "b{}:", index);
            for statement in &block.statements {
                self.statement(statement)?;
            }
            match &block.end {
                End::Goto(block) => self.line(format!("br label %b{}", block)),
                End::Unreachable => self.line("unreachable"),
                End::Branch(condition, yes, no) => {
                    let condition = self.scalar(condition)?;
                    self.line(format!("br i1 {}, label %b{}, label %b{}", condition, yes, no));
                }
                End::IsType(place, part, yes, no) => {
                    let (address, ty) = self.place(place, Access::Read)?;
                    let part = part.subst(self.args).erased();
                    if ty == part {
                        self.line(format!("br label %b{}", yes));
                        continue;
                    }
                    let layout = self.layout(&ty)?;
                    let Kind::Enum { tag, numbers, .. } = &layout.kind else {
                        unreachable!("{:?} in {:?}", part, ty)
                    };
                    let value = self.value(format!("load {}, ptr {}, align {}", tag, address, layout.align));
                    let mut found = "false".to_string();
                    for (ty, number) in ty.members().iter().zip(numbers) {
                        if part.members().contains(ty) {
                            let same = self.value(format!("icmp eq {} {}, {}", tag, value, number));
                            found = self.value(format!("or i1 {}, {}", found, same));
                        }
                    }
                    self.line(format!("br i1 {}, label %b{}, label %b{}", found, yes, no));
                }
                End::IsVariant(place, index, yes, no) => {
                    let (address, ty) = self.place(place, Access::Read)?;
                    let (address, layout) = self.inside(&address, &ty)?;
                    let Kind::Enum { tag, .. } = &layout.kind else {
                        unreachable!("{:?} is not an enum", ty)
                    };
                    let value = self.value(format!("load {}, ptr {}, align {}", tag, address, layout.align));
                    let same = self.value(format!("icmp eq {} {}, {}", tag, value, index));
                    self.line(format!("br i1 {}, label %b{}, label %b{}", same, yes, no));
                }
                End::Return if signature.gives_mut => {
                    let address = self.locals[graph.result()].0.clone();
                    let value = self.value(format!("load ptr, ptr {}, align 8", address));
                    self.line(format!("ret ptr {}", value));
                }
                End::Return => match result.scalar() {
                    Some(ty) => {
                        let address = self.locals[graph.result()].0.clone();
                        let value = self.value(format!("load {}, ptr {}, align {}", ty, address, result.align));
                        self.line(format!("ret {} {}", ty, value));
                    }
                    None => self.line("ret void"),
                },
            }
        }
        Ok(())
    }

    /// How a function without a name stores what it captured.
    fn captured(&mut self, graph: &Function) -> Result<Rc<Layout>, String> {
        self.layout(&self.captured_type(graph))
    }

    fn captured_type(&self, graph: &Function) -> Ty {
        let types = graph.captures.iter().map(|id| match graph.locals[*id].kind {
            // Only where it is, which nobody counts.
            LocalKind::Pointer => Ty::Prim(Prim::Int(64, false)),
            _ => graph.locals[*id].ty.subst(self.args).erased(),
        });
        Ty::Tuple(types.collect())
    }

    // Places and operands

    fn offset(&mut self, address: &str, offset: u64) -> String {
        match offset {
            0 => address.to_string(),
            _ => self.value(format!("getelementptr inbounds i8, ptr {}, i64 {}", address, offset)),
        }
    }

    /// Where a place is, and its type.
    fn place(&mut self, place: &Place, access: Access) -> Result<(String, Ty), String> {
        let (mut address, mut ty) = self.locals[place.local].clone();
        let is_param = place.local < self.graph.params;
        if self.graph.locals[place.local].kind == LocalKind::Pointer && !is_param {
            address = self.value(format!("load ptr, ptr {}, align 8", address));
        }
        for step in &place.path {
            if access == Access::Change {
                self.own_box(&address, &ty)?;
            }
            if let Step::As(part) = step {
                let part = part.subst(self.args).erased();
                // An `A | B | C` that is a `B | C` can be read as one where it is.
                if ty != part && !matches!(part, Ty::Union(_)) {
                    address = self.offset(&address, UNION_TAG);
                }
                ty = part;
                continue;
            }
            if let Step::Element(index, span) = step {
                (address, ty) = self.element(&address, &ty, index, access, span)?;
                continue;
            }
            if let (Step::Field(name), Ty::Union(_)) = (step, &ty) {
                (address, ty) = self.common_field(&address, &ty, name, access)?;
                continue;
            }
            let (inside, layout) = self.inside(&address, &ty)?;
            let (offset, next) = match (step, &layout.kind) {
                (Step::Field(name), Kind::Record(fields)) => fields[name].clone(),
                (Step::Item(index), Kind::Tuple(items)) => items[*index].clone(),
                (Step::Value(variant, index), Kind::Enum { variants, .. }) => {
                    variants[*variant][*index].clone()
                }
                _ => unreachable!("{:?} in {:?}", step, ty),
            };
            address = self.offset(&inside, offset);
            ty = next;
        }
        Ok((address, ty))
    }

    /// A field that all types of an `A | B` have, in generic code that only knows of this field. It can be somewhere else in each.
    fn common_field(&mut self, address: &str, ty: &Ty, name: &str, access: Access) -> Result<(String, Ty), String> {
        let layout = self.layout(ty)?;
        let Kind::Enum { numbers, variants, .. } = &layout.kind else { unreachable!("{:?}", layout) };
        let slot = self.fresh();
        let _ = writeln!(self.entry, "  {} = alloca ptr, align 8", slot);
        let tag = self.value(format!("load i64, ptr {}, align 8", address));
        let label = self.fresh()[1..].to_string();
        let mut found = None;
        for (index, (number, values)) in numbers.iter().zip(variants).enumerate() {
            let same = self.value(format!("icmp eq i64 {}, {}", tag, number));
            self.line(format!("br i1 {}, label %{}.{}, label %{1}.not{2}", same, label, index));
            let _ = writeln!(self.body, "{}.{}:", label, index);
            let (offset, part) = &values[0];
            let value = self.offset(address, *offset);
            if access == Access::Change {
                self.own_box(&value, part)?;
            }
            let (inside, layout) = self.inside(&value, part)?;
            let Kind::Record(fields) = &layout.kind else { unreachable!("{:?} has no field `{}`", part, name) };
            let (offset, field) = fields[name].clone();
            let place = self.offset(&inside, offset);
            self.line(format!("store ptr {}, ptr {}, align 8", place, slot));
            self.line(format!("br label %{}.done", label));
            let _ = writeln!(self.body, "{}.not{}:", label, index);
            found = Some(field);
        }
        // It is always one of them.
        self.line("unreachable".to_string());
        let _ = writeln!(self.body, "{}.done:", label);
        let place = self.value(format!("load ptr, ptr {}, align 8", slot));
        Ok((place, found.expect("an `A | B` has at least two types")))
    }

    fn element(
        &mut self,
        address: &str,
        ty: &Ty,
        index: &Operand,
        access: Access,
        span: &Span,
    ) -> Result<(String, Ty), String> {
        let layout = self.layout(ty)?;
        let (Kind::Vec(element) | Kind::Array(element, _)) = &layout.kind else {
            unreachable!("{:?} is not a `Vec`", ty)
        };
        let size = self.layout(element)?.size;
        if let (Kind::Vec(_), Access::Change) = (&layout.kind, access) {
            self.own_vec(address, element)?;
        }
        let Ty::Prim(Prim::Int(bits, signed)) = self.operand_type(index)? else {
            unreachable!("{:?} is not an index", index)
        };
        let index = self.scalar(index)?;
        let index = match (bits, signed) {
            (64, _) => index,
            (_, true) => self.value(format!("sext i{} {} to i64", bits, index)),
            (_, false) => self.value(format!("zext i{} {} to i64", bits, index)),
        };
        let (elements, length) = match layout.kind {
            // The elements are the value itself.
            Kind::Array(_, count) => (address.to_string(), count.to_string()),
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
        let offset = self.value(format!("mul i64 {}, {}", index, size));
        let address = self.value(format!("getelementptr inbounds i8, ptr {}, i64 {}", elements, offset));
        Ok((address, element.clone()))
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

    /// Where the parts of a value are, which can be in a box.
    fn inside(&mut self, address: &str, ty: &Ty) -> Result<(String, Rc<Layout>), String> {
        let layout = self.layout(ty)?;
        let Kind::Boxed = layout.kind else { return Ok((address.to_string(), layout)) };
        let pointer = self.value(format!("load ptr, ptr {}, align 8", address));
        Ok((self.offset(&pointer, BOX_HEADER), self.module.layouts.contents(ty)?))
    }

    /// Before changing what is in a box, make sure that nobody else sees it.
    fn own_box(&mut self, address: &str, ty: &Ty) -> Result<(), String> {
        let layout = self.layout(ty)?;
        let Kind::Boxed = layout.kind else { return Ok(()) };
        let contents = self.module.layouts.contents(ty)?;
        let label = self.fresh()[1..].to_string();
        let old = self.value(format!("load ptr, ptr {}, align 8", address));
        let count = self.owners(&old);
        let single = self.value(format!("icmp eq i64 {}, 1", count));
        self.line(format!("br i1 {}, label %{}.owned, label %{1}.copy", single, label));
        let _ = writeln!(self.body, "{}.copy:", label);
        let new = self.new_box(&contents);
        let (from, to) = (self.offset(&old, BOX_HEADER), self.offset(&new, BOX_HEADER));
        let copy = self.module.copy(&to, &from, &contents);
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

    fn new_box(&mut self, contents: &Layout) -> String {
        self.module.runtime("noalias ptr @end_box(i64)");
        self.value(format!("call ptr @end_box(i64 {})", contents.size))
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
            };
            let function = self.reference(instance)?;
            self.line(format!("call void {}(ptr {})", function, address));
            return Ok(());
        }
        let object = self.value(format!("load ptr, ptr {}, align 8", address));
        self.module.counting();
        if count == Count::Retain {
            self.line(format!("call void @\"-retain\"(ptr {})", object));
            return Ok(());
        }
        let last = self.value(format!("call i1 @\"-release\"(ptr {})", object));
        let label = self.fresh()[1..].to_string();
        self.line(format!("br i1 {}, label %{}.free, label %{1}.next", last, label));
        let _ = writeln!(self.body, "{}.free:", label);
        if let Kind::Handle = layout.kind {
            self.module.runtime("void @end_release_handle(ptr)");
            self.line(format!("call void @end_release_handle(ptr {})", object));
        } else if let Kind::Func = layout.kind {
            self.module.runtime("void @end_free_box(ptr, ptr)");
            self.module.runtime("void @end_release_closure(ptr)");
            self.line(format!("call void @end_free_box(ptr {}, ptr @end_release_closure)", object));
        } else if let Kind::Boxed | Kind::Vec(_) = layout.kind {
            let release = self.reference(Instance::ReleaseContents(ty.clone()))?;
            self.module.runtime("void @end_free_box(ptr, ptr)");
            self.line(format!("call void @end_free_box(ptr {}, ptr {})", object, release));
        } else {
            self.module.runtime("void @free(ptr)");
            self.line(format!("call void @free(ptr {})", object));
        }
        self.line(format!("br label %{}.next", label));
        let _ = writeln!(self.body, "{}.next:", label);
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
            Kind::Array(element, size) => {
                let (stride, element) = (self.layout(element)?.size, element.clone());
                self.repeat(*size, |writer, index| {
                    let offset = writer.value(format!("mul i64 {}, {}", index, stride));
                    let address = writer.value(format!("getelementptr inbounds i8, ptr {}, i64 {}", address, offset));
                    writer.count(&address, &element, count)
                })
            }
            Kind::Tuple(items) => parts(self, &mut items.iter()),
            Kind::Record(fields) => parts(self, &mut fields.values()),
            Kind::Enum { tag, numbers, variants } => {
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

    fn operand_type(&mut self, operand: &Operand) -> Result<Ty, String> {
        match operand {
            Operand::Place(place, _) => Ok(self.place(place, Access::Read)?.1),
            Operand::Constant(_, ty) => Ok(ty.clone()),
        }
    }

    /// The value of an operand that fits in a register.
    fn scalar(&mut self, operand: &Operand) -> Result<String, String> {
        match operand {
            Operand::Place(place, _) => {
                let (address, ty) = self.place(place, Access::Read)?;
                let layout = self.layout(&ty)?;
                let Some(llvm) = layout.scalar() else { unreachable!("{:?} is not a scalar", ty) };
                Ok(self.value(format!("load {}, ptr {}, align {}", llvm, address, layout.align)))
            }
            Operand::Constant(constant, ty) => Ok(match constant {
                Constant::Int(value) => value.to_string(),
                Constant::Float(value) => {
                    // LLVM writes both sizes as the bits of a double.
                    let value = match ty {
                        Ty::Prim(Prim::Float(32)) => *value as f32 as f64,
                        _ => *value,
                    };
                    format!("0x{:016X}", value.to_bits())
                }
                Constant::Bool(value) => value.to_string(),
                Constant::Char(value) => (*value as u32).to_string(),
                Constant::Str(text) => self.module.string(text),
            }),
        }
    }

    fn store(&mut self, value: &str, address: &str, layout: &Layout) {
        let ty = layout.scalar().expect("only scalars are stored in one go");
        self.line(format!("store {} {}, ptr {}, align {}", ty, value, address, layout.align));
    }

    /// Put a value of its own in a place.
    fn store_operand(&mut self, operand: &Operand, address: &str, ty: &Ty) -> Result<(), String> {
        match operand {
            Operand::Place(place, mode) => {
                let (from, from_type) = self.place(place, Access::Read)?;
                match mode {
                    // Only for types that are not counted.
                    Mode::Borrow => self.convert(&from, &from_type, address, ty, Transfer::Bits),
                    Mode::Copy => self.convert(&from, &from_type, address, ty, Transfer::Copy),
                    Mode::Move => self.move_value(&from, &from_type, address, ty),
                }
            }
            Operand::Constant(..) => {
                let value = self.scalar(operand)?;
                let layout = self.layout(ty)?;
                self.store(&value, address, &layout);
                Ok(())
            }
        }
    }

    fn move_value(&mut self, from: &str, from_type: &Ty, to: &str, to_type: &Ty) -> Result<(), String> {
        if from_type == to_type {
            return self.convert(from, from_type, to, to_type, Transfer::Bits);
        }
        if let (Ty::Union(from_types), Ty::Union(to_types)) = (from_type, to_type) {
            if from_types.iter().all(|ty| to_types.contains(ty)) {
                return self.convert(from, from_type, to, to_type, Transfer::Bits);
            }
        }
        // Some fields may stay behind.
        self.convert(from, from_type, to, to_type, Transfer::Copy)?;
        self.count(from, from_type, Count::Release)
    }

    /// Put a value in a place whose type may have fewer fields.
    fn convert(
        &mut self,
        from: &str,
        from_type: &Ty,
        to: &str,
        to_type: &Ty,
        transfer: Transfer,
    ) -> Result<(), String> {
        let (source, target) = (self.layout(from_type)?, self.layout(to_type)?);
        if target.size == 0 || from == to {
            return Ok(());
        }
        if from_type != to_type && [from_type, to_type].iter().any(|ty| matches!(ty, Ty::Union(_))) {
            return self.convert_union(from, from_type, to, to_type, transfer);
        }
        let boxes = [&source.kind, &target.kind].map(|kind| matches!(kind, Kind::Boxed));
        if from_type == to_type || boxes == [false, false] && !matches!(target.kind, Kind::Record(_)) {
            debug_assert_eq!((source.size, source.align), (target.size, target.align));
            if let Some(ty) = target.scalar() {
                let value = self.value(format!("load {}, ptr {}, align {}", ty, from, source.align));
                self.store(&value, to, &target);
            } else {
                let copy = self.module.copy(to, from, &target);
                self.line(copy);
            }
            return match transfer {
                Transfer::Copy => self.count(to, to_type, Count::Retain),
                Transfer::Bits => Ok(()),
            };
        }
        let (from, source) = self.inside(from, from_type)?;
        let (to, target) = match boxes[1] {
            false => (to.to_string(), target),
            true => {
                // The new box owns its contents.
                debug_assert_eq!(transfer, Transfer::Copy);
                let contents = self.module.layouts.contents(to_type)?;
                let new = self.new_box(&contents);
                self.line(format!("store ptr {}, ptr {}, align 8", new, to));
                (self.offset(&new, BOX_HEADER), contents)
            }
        };
        match (&source.kind, &target.kind) {
            (Kind::Record(source), Kind::Record(target)) => {
                for (name, (to_offset, to_type)) in target {
                    let (from_offset, from_type) = &source[name];
                    let from = self.offset(&from, *from_offset);
                    let to = self.offset(&to, *to_offset);
                    self.convert(&from, from_type, &to, to_type, transfer)?;
                }
                Ok(())
            }
            _ => {
                debug_assert_eq!((source.size, source.align), (target.size, target.align));
                let copy = self.module.copy(&to, &from, &target);
                self.line(copy);
                match transfer {
                    Transfer::Copy if target.counted => self.count_parts(&to, &target, Count::Retain),
                    _ => Ok(()),
                }
            }
        }
    }

    /// To an `A | B`, or from one.
    fn convert_union(
        &mut self,
        from: &str,
        from_type: &Ty,
        to: &str,
        to_type: &Ty,
        transfer: Transfer,
    ) -> Result<(), String> {
        let env = self.module.program.env;
        let target = self.layout(to_type)?;
        let Ty::Union(types) = from_type else {
            let Ty::Union(types) = to_type else { unreachable!("{:?}", to_type) };
            let index = Infer::erased(env).which(from_type, types).expect("one of the types");
            let Kind::Enum { tag, numbers, variants } = &target.kind else { unreachable!("{:?}", target) };
            let (offset, ty) = &variants[index][0];
            self.line(format!("store {} {}, ptr {}, align {}", tag, numbers[index], to, target.align));
            let to = self.offset(to, *offset);
            return self.convert(from, from_type, &to, ty, transfer);
        };
        let source = self.layout(from_type)?;
        if let Ty::Union(others) = to_type {
            // Both start in the same way, if the types are the same and not based on them.
            if types.iter().all(|ty| others.contains(ty)) {
                let copy = self.module.copy(to, from, &source);
                self.line(copy);
                return match transfer {
                    Transfer::Copy => self.count(to, to_type, Count::Retain),
                    Transfer::Bits => Ok(()),
                };
            }
        }
        let Kind::Enum { tag, numbers, variants } = &source.kind else { unreachable!("{:?}", source) };
        let value = self.value(format!("load {}, ptr {}, align {}", tag, from, source.align));
        let label = self.fresh()[1..].to_string();
        let mut cases = String::new();
        for (index, number) in numbers.iter().enumerate() {
            let _ = write!(cases, " {} {}, label %{}.v{}", tag, number, label, index);
        }
        self.line(format!("switch {} {}, label %{}.none [{} ]", tag, value, label, cases));
        for (index, values) in variants.iter().enumerate() {
            let _ = writeln!(self.body, "{}.v{}:", label, index);
            let (offset, ty) = &values[0];
            let from = self.offset(from, *offset);
            self.convert(&from, ty, to, to_type, transfer)?;
            self.line(format!("br label %{}.done", label));
        }
        let _ = writeln!(self.body, "{}.none:", label);
        self.line("unreachable");
        let _ = writeln!(self.body, "{}.done:", label);
        Ok(())
    }

    // Statements

    fn statement(&mut self, statement: &Statement) -> Result<(), String> {
        let (target, value, span) = match statement {
            Statement::Assign { target, value, span } => (target, value, span),
            Statement::Keep(_) | Statement::Give(_) => return Ok(()),
            Statement::Release(place) => {
                let (address, ty) = self.place(place, Access::Change)?;
                return self.count(&address, &ty, Count::Release);
            }
        };
        // These say where the target points, instead of changing what it points at.
        let pointer = match value {
            Value::Address(place) => Some(self.place(place, Access::Change)?.0),
            Value::Call(Callee::Func(id, _), args) if self.is_panic(*id) => {
                let [Argument::Value(message)] = &args[..] else { unreachable!("{:?}", args) };
                let message = self.scalar(message)?;
                let position = self.position(span);
                self.module.runtime("void @end_stop(ptr, ptr) cold noreturn");
                self.line(format!("call void @end_stop(ptr {}, ptr {})", position, message));
                return Ok(());
            }
            Value::Call(callee, args) => {
                let (name, signature) = self.callee(callee)?;
                if !signature.gives_mut {
                    let (address, ty) = self.place(target, Access::Change)?;
                    self.call(&name, &signature, args, &address, &ty, span)?;
                    return Ok(());
                }
                let ty = signature.result.clone();
                Some(self.call(&name, &signature, args, "", &ty, span)?)
            }
            _ => None,
        };
        if let Some(pointer) = pointer {
            let slot = self.locals[target.local].0.clone();
            self.line(format!("store ptr {}, ptr {}, align 8", pointer, slot));
            return Ok(());
        }
        let (address, ty) = self.place(target, Access::Change)?;
        let layout = self.layout(&ty)?;
        // New values with parts are built inside their box.
        if let (Kind::Boxed, Value::Record(_) | Value::Variant(..)) = (&layout.kind, value) {
            let contents = self.module.layouts.contents(&ty)?;
            if let (Kind::Enum { tag, .. }, Value::Variant(index, values)) = (&contents.kind, value) {
                if values.is_empty() {
                    let constant = self.module.constant_box(tag, *index, &contents);
                    self.store(&constant, &address, &layout);
                    return Ok(());
                }
            }
            let new = self.new_box(&contents);
            let inside = self.offset(&new, BOX_HEADER);
            self.build(value, &inside, &contents)?;
            self.store(&new, &address, &layout);
            return Ok(());
        }
        match value {
            Value::Use(operand) => self.store_operand(operand, &address, &ty)?,
            Value::OneOf(member, operand) => {
                let member = member.subst(self.args).erased();
                // A type parameter can be an `A | B` itself, or all that there is.
                let Some(index) = ty.members().iter().position(|ty| *ty == member).filter(|_| ty != member) else {
                    return self.store_operand(operand, &address, &ty);
                };
                let Kind::Enum { tag, numbers, .. } = &layout.kind else { unreachable!("{:?}", layout) };
                self.line(format!("store {} {}, ptr {}, align {}", tag, numbers[index], address, layout.align));
                let address = self.offset(&address, UNION_TAG);
                self.store_operand(operand, &address, &member)?;
            }
            Value::Tuple(_) | Value::Record(_) | Value::Variant(..) => {
                self.build(value, &address, &layout)?;
            }
            Value::List(items) if matches!(layout.kind, Kind::Array(..)) => {
                let Kind::Array(element, _) = &layout.kind else { unreachable!("{:?}", ty) };
                let size = self.layout(element)?.size;
                for (index, item) in items.iter().enumerate() {
                    let place = self.offset(&address, index as u64 * size);
                    self.store_operand(item, &place, element)?;
                }
            }
            Value::List(items) => {
                let Kind::Vec(element) = &layout.kind else { unreachable!("{:?}", ty) };
                let size = self.layout(element)?.size;
                self.module.runtime("ptr @end_vec_new(i64, i64)");
                let new = self.value(format!("call ptr @end_vec_new(i64 {}, i64 {})", items.len(), size));
                for (index, item) in items.iter().enumerate() {
                    let place = self.offset(&new, VEC_ELEMENTS + index as u64 * size);
                    self.store_operand(item, &place, element)?;
                }
                self.store(&new, &address, &layout);
            }
            Value::Size(size) => {
                let Ty::Size(size) = size.subst(self.args) else { unreachable!("{:?} is not known", size) };
                if size > i32::MAX as u64 {
                    return Err(format!("a size can be at most {}", i32::MAX));
                }
                self.store(&size.to_string(), &address, &layout);
            }
            Value::Length(operand) => {
                let ty = self.operand_type(operand)?;
                if let Kind::Array(_, count) = self.layout(&ty)?.kind {
                    self.store(&count.to_string(), &address, &layout);
                    return Ok(());
                }
                let pointer = self.scalar(operand)?;
                let length = self.length(&pointer);
                let length = self.value(format!("trunc i64 {} to i32", length));
                self.store(&length, &address, &layout);
            }
            Value::Convert(operand) => {
                let (Ty::Prim(from), Ty::Prim(to)) = (self.operand_type(operand)?, &ty) else {
                    unreachable!("{:?} to {:?}", operand, ty)
                };
                let value = self.scalar(operand)?;
                let value = self.number(&value, from, *to, span);
                self.store(&value, &address, &layout);
            }
            Value::Not(operand) => {
                let value = self.scalar(operand)?;
                let value = self.value(format!("xor i1 {}, true", value));
                self.store(&value, &address, &layout);
            }
            Value::Negate(operand) => {
                let Ty::Prim(prim) = ty else { unreachable!("{:?}", ty) };
                let value = self.scalar(operand)?;
                let value = match prim {
                    Prim::Float(_) => {
                        let llvm = layout.scalar().unwrap_or_default();
                        self.value(format!("fneg {} {}", llvm, value))
                    }
                    _ => self.checked("sub", prim, "0", &value, span),
                };
                self.store(&value, &address, &layout);
            }
            Value::Binary(left, op, right) => {
                let value = self.binary(left, *op, right, span)?;
                self.store(&value, &address, &layout);
            }
            Value::Func(id, args) => {
                let args = args.iter().map(|ty| ty.subst(self.args).erased()).collect();
                let code = self.reference(Instance::Borrowing(*id, args))?;
                let object = self.module.constant_closure(&code);
                self.store(&object, &address, &layout);
            }
            Value::Closure(index, values) => {
                let mut id = self.definition.clone().expect("only definitions have functions inside");
                id.path.push(*index);
                let graph = &self.graph.closures[*index];
                let code = self.reference(Instance::Closure(id, self.args.to_vec()))?;
                if values.is_empty() {
                    let object = self.module.constant_closure(&code);
                    self.store(&object, &address, &layout);
                    return Ok(());
                }
                let ty = self.captured_type(graph);
                let captured = self.layout(&ty)?;
                let release = match captured.counted {
                    true => self.reference(Instance::Release(ty))?,
                    false => "null".to_string(),
                };
                let size = CLOSURE_CAPTURES - BOX_HEADER + captured.size;
                let changes = values.iter().any(|value| matches!(value, Argument::Mut(_)));
                let object = if changes && !captured.counted {
                    // It cannot outlive the variables that it changes, so it does not need the heap.
                    let object = self.fresh();
                    let _ = writeln!(self.entry, "  {} = alloca [{} x i8], align 8", object, BOX_HEADER + size);
                    self.line(format!("store i64 0, ptr {}, align 8", object));
                    object
                } else {
                    self.module.runtime("noalias ptr @end_box(i64)");
                    self.value(format!("call ptr @end_box(i64 {})", size))
                };
                for (offset, function) in [(CLOSURE_CODE, code), (CLOSURE_RELEASE, release)] {
                    let slot = self.offset(&object, offset);
                    self.line(format!("store ptr {}, ptr {}, align 8", function, slot));
                }
                let Kind::Tuple(slots) = &captured.kind else { unreachable!("{:?}", captured) };
                for (value, (offset, ty)) in values.iter().zip(slots) {
                    let slot = self.offset(&object, CLOSURE_CAPTURES + offset);
                    match value {
                        Argument::Value(operand) => self.store_operand(operand, &slot, ty)?,
                        Argument::Mut(place) => {
                            let address = self.place(place, Access::Change)?.0;
                            self.line(format!("store ptr {}, ptr {}, align 8", address, slot));
                        }
                    }
                }
                self.store(&object, &address, &layout);
            }
            Value::Const(id) => {
                let graph = &self.module.program.modules[id.module].consts[id.index];
                if let [Block { statements, .. }] = &graph.blocks[..] {
                    if let [Statement::Assign { value: Value::Use(constant @ Operand::Constant(..)), .. }] =
                        &statements[..]
                    {
                        return self.store_operand(constant, &address, &ty);
                    }
                }
                let instance = Instance::Const(*id);
                let signature = self.module.signature(&instance);
                let name = self.reference(instance)?;
                self.call(&name, &signature, &[], &address, &ty, &(0..0))?;
            }
            Value::Call(..) | Value::Address(_) => unreachable!("handled above"),
        }
        Ok(())
    }

    /// Fill in the parts of a new value.
    fn build(&mut self, value: &Value, address: &str, layout: &Layout) -> Result<(), String> {
        let slots: Vec<(&Operand, &(u64, Ty))> = match (value, &layout.kind) {
            (Value::Tuple(items), Kind::Tuple(slots)) => items.iter().zip(slots).collect(),
            (Value::Record(values), Kind::Record(fields)) => {
                values.iter().map(|(name, value)| (value, &fields[name])).collect()
            }
            (Value::Variant(index, values), Kind::Enum { tag, numbers, variants }) => {
                self.line(format!("store {} {}, ptr {}, align {}", tag, numbers[*index], address, layout.align));
                values.iter().zip(&variants[*index]).collect()
            }
            _ => unreachable!("{:?} as {:?}", value, layout),
        };
        for (value, (offset, ty)) in slots {
            let address = self.offset(address, *offset);
            self.store_operand(value, &address, ty)?;
        }
        Ok(())
    }

    fn reference(&mut self, instance: Instance) -> Result<String, String> {
        self.calls.push(self.module.symbol(&instance));
        self.module.reference(instance)
    }

    fn callee(&mut self, callee: &Callee) -> Result<(String, Signature), String> {
        let instance = match callee {
            Callee::Value(operand) => {
                let ty = self.operand_type(operand)?;
                // Its type can have a name.
                let plain = match &ty {
                    Ty::Func(..) => Some(ty.clone()),
                    _ => Infer::new(self.module.program.env, &[]).facts(&ty).base,
                };
                let Some(Ty::Func(params, result)) = plain.map(|ty| ty.erased()) else {
                    unreachable!("{:?} is not a function", ty)
                };
                let params = params.iter().map(|ty| (ty.as_param().0.clone(), value_passing(ty))).collect();
                let signature = Signature { params, result: *result, gives_mut: false, is_value: true, is_placed: false };
                return Ok((self.scalar(operand)?, signature));
            }
            Callee::Func(id, args) => {
                Instance::Func(*id, args.iter().map(|ty| ty.subst(self.args).erased()).collect())
            }
            Callee::Member { trait_, member, ty } => {
                let env = self.module.program.env;
                let ty = ty.subst(self.args).erased();
                let args = trait_.args.iter().map(|ty| ty.subst(self.args).erased()).collect();
                let trait_ = TraitRef { id: trait_.id, args };
                match Infer::erased(env).implementation(&ty, &trait_) {
                    Ok(Implementation::Impl { id, args, .. }) => {
                        let name = &env.trait_(trait_.id).members[*member].name;
                        Instance::Func(env.impl_(id).methods[name], args)
                    }
                    Ok(Implementation::Each) => Instance::Choose(trait_.id, *member, ty),
                    other => unreachable!("{:?} for {:?}", other, ty),
                }
            }
        };
        let signature = self.module.signature(&instance);
        Ok((self.reference(instance)?, signature))
    }

    /// Gives the pointer that a function with a `mut` result returns. Others fill in the target.
    fn call(
        &mut self,
        name: &str,
        signature: &Signature,
        args: &[Argument],
        target: &str,
        target_type: &Ty,
        span: &Span,
    ) -> Result<String, String> {
        let result = self.layout(&signature.result)?;
        let mut passed = Vec::new();
        // The result can be a supertype's when the method belongs to one.
        let destination = match signature.result == *target_type {
            true => target.to_string(),
            false => self.space(&result),
        };
        if result.scalar().is_none() && result.size > 0 && !signature.gives_mut {
            passed.push(format!("ptr {}", destination));
        }
        // Converted for the call, but only borrowed by it.
        let mut converted: Vec<(String, Ty)> = Vec::new();
        for (arg, (ty, passing)) in args.iter().zip(&signature.params) {
            let read;
            let operand = match arg {
                // Generic code lets a function change this, but the one of this type only reads it.
                Argument::Mut(place) if *passing != Passing::Mut => {
                    read = Operand::Place(place.clone(), Mode::Borrow);
                    &read
                }
                Argument::Mut(place) => {
                    let (address, actual) = self.place(place, Access::Change)?;
                    let same = Infer::new(self.module.program.env, &[]).unify(&actual, ty);
                    assert!(same, "{:?} is changed as a {:?}", actual, ty);
                    passed.push(format!("ptr {}", address));
                    continue;
                }
                Argument::Value(operand) => operand,
            };
            let layout = self.layout(ty)?;
            if layout.size == 0 {
                continue;
            }
            let address = match operand {
                Operand::Constant(..) => {
                    let value = self.scalar(operand)?;
                    passed.push(format!("{} {}", layout.scalar().unwrap_or_default(), value));
                    continue;
                }
                Operand::Place(place, mode) => {
                    let owns = *passing == Passing::Own;
                    debug_assert_eq!(*mode != Mode::Borrow, owns, "{:?} for {:?}", arg, signature);
                    let (address, actual) = self.place(place, Access::Read)?;
                    if actual == *ty && *mode != Mode::Copy {
                        address
                    } else {
                        let space = self.space(&layout);
                        if *mode == Mode::Move {
                            self.move_value(&address, &actual, &space, ty)?;
                        } else {
                            self.convert(&address, &actual, &space, ty, Transfer::Copy)?;
                        }
                        if !owns {
                            converted.push((space.clone(), ty.clone()));
                        }
                        space
                    }
                }
            };
            passed.push(match layout.scalar() {
                None => format!("ptr {}", address),
                Some(ty) => {
                    let value = self.value(format!("load {}, ptr {}, align {}", ty, address, layout.align));
                    format!("{} {}", ty, value)
                }
            });
        }
        if signature.is_placed {
            let position = self.position(span);
            passed.push(format!("ptr {}", position));
        }
        let mut name = name.to_string();
        if signature.is_value {
            passed.push(format!("ptr {}", name));
            let code = self.offset(&name, CLOSURE_CODE);
            name = self.value(format!("load ptr, ptr {}, align 8", code));
        }
        let passed = passed.join(", ");
        let mut pointer = String::new();
        match result.scalar() {
            _ if signature.gives_mut => pointer = self.value(format!("call ptr {}({})", name, passed)),
            None => self.line(format!("call void {}({})", name, passed)),
            Some(ty) => {
                let value = self.value(format!("call {} {}({})", ty, name, passed));
                self.store(&value, &destination, &result);
            }
        }
        for (address, ty) in converted {
            self.count(&address, &ty, Count::Release)?;
        }
        if destination != target {
            self.move_value(&destination, &signature.result, target, target_type)?;
        }
        Ok(pointer)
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

    /// A call that says where it stopped says it better than the function that stops.
    fn is_panic(&self, id: FuncId) -> bool {
        self.module.program.env.is_prelude_func(id, "panic")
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
        let Prim::Int(bits, signed) = prim else { unreachable!("{:?}", prim) };
        let sign = if signed { "s" } else { "u" };
        let function = format!("@llvm.{}{}.with.overflow.i{}", sign, op, bits);
        self.module.runtime(&format!("{{ i{0}, i1 }} {1}(i{0}, i{0})", bits, function));
        let both = self.value(format!("call {{ i{0}, i1 }} {1}(i{0} {2}, i{0} {3})", bits, function, left, right));
        let value = self.value(format!("extractvalue {{ i{}, i1 }} {}, 0", bits, both));
        let overflow = self.value(format!("extractvalue {{ i{}, i1 }} {}, 1", bits, both));
        self.panic_if(&overflow, "integer overflow", span);
        value
    }

    fn binary(&mut self, left: &Operand, op: BinaryOp, right: &Operand, span: &Span) -> Result<String, String> {
        let Ty::Prim(prim) = self.operand_type(left)? else { unreachable!("{:?}", left) };
        let ty = self.layout(&Ty::Prim(prim))?.scalar().unwrap_or_default();
        let (a, b) = (self.scalar(left)?, self.scalar(right)?);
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
            BinaryOp::Add => return Ok(self.checked("add", prim, &a, &b, span)),
            BinaryOp::Sub => return Ok(self.checked("sub", prim, &a, &b, span)),
            BinaryOp::Mul => return Ok(self.checked("mul", prim, &a, &b, span)),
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
        for (index, (ty, passing)) in signature.params.iter().enumerate() {
            let param = format!("%p{}", index + is_in_memory as usize);
            match foreign::cross(env, ty).expect("the checker allows nothing else") {
                Cross::Prim(prim) => args.push(format!("{} {}", c_type(prim), param)),
                cross @ (Cross::Text | Cross::List(_)) => {
                    let start = if cross == Cross::Text { STRING_BYTES } else { VEC_ELEMENTS };
                    let view = self.fresh();
                    let _ = writeln!(self.entry, "  {} = alloca {{ ptr, i64 }}, align 8", view);
                    let (bytes, length) = (self.offset(&param, start), self.length(&param));
                    self.line(format!("store ptr {}, ptr {}, align 8", bytes, view));
                    let place = self.offset(&view, 8);
                    self.line(format!("store i64 {}, ptr {}, align 8", length, place));
                    args.push(format!("ptr {}", view));
                }
                Cross::Function => {
                    args.push(format!("ptr {}", param));
                    let (params, result) = foreign::lent(env, ty).expect("the checker allows nothing else");
                    let is_given = *passing == Passing::Own;
                    self.module.bridge(id, index, self.home, self.graph, &params, result, is_given)?;
                    if is_given {
                        let layout = self.layout(ty)?;
                        let space = self.space(&layout);
                        self.store(&param, &space, &layout);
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
                let Kind::Record(places) = &result.kind else { unreachable!("{:?}", result) };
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
                self.store(value, target, &layout);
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
            ("asValues", _) => {
                self.line("ret ptr %p0".to_string());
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
            // Calls a function for some elements without making sure that the `Vec` has one owner. The
            // caller did that, and no two threads get the same elements.
            ("changeElements", _) => {
                let (Ty::Named(..), Kind::Vec(element)) = (&signature.params[0].0, &self.layout(&signature.params[0].0)?.kind)
                else {
                    unreachable!("{:?}", signature)
                };
                let size = self.layout(element)?.size;
                let elements = self.offset("%p0", VEC_ELEMENTS);
                let (first, end) = (self.value("sext i32 %p1 to i64"), self.value("sext i32 %p2 to i64"));
                let count = self.value(format!("sub i64 {}, {}", end, first));
                let slot = self.offset("%p3", CLOSURE_CODE);
                let code = self.value(format!("load ptr, ptr {}, align 8", slot));
                self.repeat(count, |writer, index| {
                    let position = writer.value(format!("add i64 {}, {}", first, index));
                    let offset = writer.value(format!("mul i64 {}, {}", position, size));
                    let address = writer.value(format!("getelementptr inbounds i8, ptr {}, i64 {}", elements, offset));
                    writer.line(format!("call void {}(ptr {}, ptr %p3)", code, address));
                    Ok(())
                })?;
                self.line("ret void");
                return Ok(());
            }
            ("ownElements", _) => {
                let layout = self.layout(&signature.params[0].0)?;
                let Kind::Vec(element) = &layout.kind else { unreachable!("{:?}", signature) };
                self.own_vec("%p0", element)?;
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
                let Kind::Array(element, count) = &array.kind else { unreachable!("{:?}", signature) };
                let layout = self.layout(element)?;
                if array.size > 0 {
                    self.repeat(*count, |writer, index| {
                        let offset = writer.value(format!("mul i64 {}, {}", index, layout.size));
                        let address = writer.value(format!("getelementptr inbounds i8, ptr %p0, i64 {}", offset));
                        match layout.scalar() {
                            Some(_) => writer.store("%p1", &address, &layout),
                            None => {
                                let copy = writer.module.copy(&address, "%p1", &layout);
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
                Kind::Vec(element) => Some(element.clone()),
                _ => None,
            },
            None => None,
        };
        if let ("roomFor", Kind::Vec(element)) = (name, &self.layout(&signature.result)?.kind) {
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
                    self.store("%p1", &place, &layout);
                } else if is_in_memory {
                    let copy = self.module.copy(&place, "%p1", &layout);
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
                        let copy = self.module.copy("%p0", &place, &layout);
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
