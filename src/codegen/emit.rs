//! Writes the LLVM IR of one module.
//!
//! Every variable has a place in memory, and values larger than a register are passed as pointers.
//! LLVM moves what it can into registers. Code only deals with sizes and offsets, not with LLVM's
//! own aggregate types.

use super::layout::{Kind, Layout, Layouts};
use super::{Generated, Program};
use crate::ast::BinaryOp;
use crate::checker::infer::{Implementation, Infer};
use crate::checker::permissions::is_mut;
use crate::checker::types::*;
use crate::diagnostics::{Diagnostic, Span};
use crate::ir::*;
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Write;
use std::rc::Rc;

/// One version of a function to generate.
#[derive(Clone, PartialEq, Eq, Hash)]
enum Instance {
    Func(FuncId, Vec<Ty>),
    Const(ConstId),
}

/// A generic function that needs itself for ever larger types cannot be compiled.
const MAX_TYPE_SIZE: usize = 500;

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
    generated: Generated,
}

pub fn module(program: &Program, module: usize, main: Option<FuncId>) -> Generated {
    let mut writer = ModuleWriter {
        program,
        module,
        layouts: Layouts::new(program.env),
        text: String::new(),
        declarations: BTreeSet::new(),
        strings: HashMap::new(),
        queue: VecDeque::new(),
        queued: HashSet::new(),
        generated: Generated {
            text: String::new(),
            errors: Vec::new(),
            calls: Vec::new(),
            consts: Vec::new(),
        },
    };
    let interface = &program.env.modules[module];
    for (index, def) in interface.funcs.iter().enumerate() {
        if def.generics.is_empty() {
            writer.request(Instance::Func(FuncId { module, index }, Vec::new()));
        }
    }
    for index in 0..interface.consts.len() {
        let id = ConstId { module, index };
        writer.request(Instance::Const(id));
        let symbol = writer.symbol(&Instance::Const(id));
        writer.generated.consts.push((symbol, id));
    }
    while let Some(instance) = writer.queue.pop_front() {
        if let Err(message) = writer.instance(&instance) {
            let env = program.env;
            let (module, span) = match &instance {
                Instance::Func(id, _) => (id.module, env.func(*id).span.clone()),
                Instance::Const(id) => (id.module, env.const_(*id).span.clone()),
            };
            writer.generated.errors.push((module, Diagnostic::new(message, span)));
        }
    }
    if let Some(main) = main {
        writer.entry(main);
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
struct Signature {
    params: Vec<(Ty, bool)>,
    result: Ty,
}

impl<'a> ModuleWriter<'a> {
    fn request(&mut self, instance: Instance) {
        if self.queued.insert(instance.clone()) {
            self.queue.push_back(instance);
        }
    }

    // Symbols

    fn type_symbol(&self, ty: &Ty) -> String {
        let env = self.program.env;
        let list = |items: &[Ty]| {
            items.iter().map(|ty| self.type_symbol(ty)).collect::<Vec<_>>().join(",")
        };
        let named = |id: &TypeId, args: &[Ty]| {
            let name = format!("{}.{}", env.modules[id.module].path, env.type_(*id).name);
            if args.is_empty() { name } else { format!("{}[{}]", name, list(args)) }
        };
        match ty {
            Ty::Tuple(items) => format!("({})", list(items)),
            Ty::Func(params, result) => format!("({})->{}", list(params), self.type_symbol(result)),
            Ty::Named(id, args) => named(id, args),
            Ty::Meet(meet) => {
                let names = meet.named.iter().map(|(id, args)| named(id, args));
                let fields = meet.fields.iter().map(|(name, ty)| format!("{}:{}", name, self.type_symbol(ty)));
                let names = names.collect::<Vec<_>>().join("^");
                format!("{}{{{}}}", names, fields.collect::<Vec<_>>().join(","))
            }
            _ => env.show(ty),
        }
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
                        let trait_ = &env.trait_(def.trait_).name;
                        let path = &env.modules[def.trait_.module].path;
                        format!("{}.{}^{}.", path, trait_, self.type_symbol(&def.target))
                    }
                };
                let args: Vec<_> = args.iter().map(|ty| self.type_symbol(ty)).collect();
                let args = if args.is_empty() { args.concat() } else { format!("[{}]", args.join(",")) };
                format!("{}:{}{}{}", env.modules[id.module].path, owner, def.name, args)
            }
        }
    }

    fn signature(&self, instance: &Instance) -> Signature {
        let env = self.program.env;
        match instance {
            Instance::Const(id) => {
                Signature { params: Vec::new(), result: env.const_(*id).ty.clone() }
            }
            Instance::Func(id, args) => {
                let def = env.func(*id);
                let params = def.params.iter().map(|param| (param.ty.subst(args), is_mut(param)));
                Signature { params: params.collect(), result: def.result.subst(args) }
            }
        }
    }

    /// The type of the result, and the types of the parameters that are really passed.
    fn llvm_signature(&mut self, signature: &Signature) -> Result<(&'static str, Vec<&'static str>), String> {
        let mut params = Vec::new();
        let result = self.layouts.of(&signature.result)?;
        let result = match result.scalar() {
            Some(ty) => ty,
            None => {
                if result.size > 0 {
                    params.push("ptr");
                }
                "void"
            }
        };
        for (ty, by_pointer) in &signature.params {
            let layout = self.layouts.of(ty)?;
            if *by_pointer {
                params.push("ptr");
            } else if layout.size > 0 {
                params.push(layout.scalar().unwrap_or("ptr"));
            }
        }
        Ok((result, params))
    }

    /// Make sure that a function exists, here or in its own module. Returns its name in LLVM.
    fn reference(&mut self, instance: Instance) -> Result<String, String> {
        let env = self.program.env;
        let symbol = quote(&self.symbol(&instance));
        let is_generic = match &instance {
            Instance::Func(id, args) => {
                if args.iter().map(size).sum::<usize>() > MAX_TYPE_SIZE {
                    let name = &env.func(*id).name;
                    return Err(format!("this needs versions of `{}` for infinitely many types", name));
                }
                !args.is_empty()
            }
            Instance::Const(_) => false,
        };
        let home = match &instance {
            Instance::Func(id, _) => id.module,
            Instance::Const(id) => id.module,
        };
        if is_generic || home == self.module {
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
            "{} = private unnamed_addr constant {{ i64, i64, [{} x i8] }} {{ i64 0, i64 {}, [{1} x i8] c\"{}\" }}, align 8",
            name,
            length,
            length,
            escape(text.as_bytes())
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
        let signature = self.signature(instance);
        let (result, params) = self.llvm_signature(&signature)?;
        let (graph, args): (&Function, &[Ty]) = match instance {
            Instance::Func(id, args) => (&program.modules[id.module].funcs[id.index], args),
            Instance::Const(id) => (&program.modules[id.module].consts[id.index], &[]),
        };
        let symbol = self.symbol(instance);
        let name = quote(&symbol);
        let home = match instance {
            Instance::Func(id, _) => id.module,
            Instance::Const(id) => id.module,
        };
        let mut writer = FunctionWriter {
            module: self,
            home,
            graph,
            args,
            entry: String::new(),
            body: String::new(),
            locals: Vec::new(),
            next: 0,
            calls: Vec::new(),
        };
        match instance {
            Instance::Func(id, _) if graph.builtin => {
                let def = program.env.func(*id);
                writer.builtin(&def.name, &signature)?;
            }
            _ => writer.function(&signature)?,
        }
        let FunctionWriter { entry, body, calls, .. } = writer;

        let numbered: Vec<_> = params.iter().enumerate().map(|(i, ty)| format!("{} %p{}", ty, i)).collect();
        let linkage = match (instance, args) {
            (Instance::Const(_), _) => "internal ",
            (_, []) => "",
            _ => "linkonce_odr ",
        };
        let own_name = match instance {
            Instance::Const(_) => quote(&format!("{}.value", symbol)),
            Instance::Func(..) => name.clone(),
        };
        let _ = write!(
            self.text,
            "\ndefine {}{} {}({}) nounwind {{\nentry:\n{}{}}}\n",
            linkage,
            result,
            own_name,
            numbered.join(", "),
            entry,
            body
        );
        self.generated.calls.push((symbol, calls));
        if let Instance::Const(_) = instance {
            self.constant(&name, &own_name, &signature.result, result)?;
        }
        Ok(())
    }

    /// A constant is computed when it is first used.
    fn constant(&mut self, name: &str, compute: &str, ty: &Ty, result: &str) -> Result<(), String> {
        let layout = self.layouts.of(ty)?;
        let base = compute.trim_end_matches('"');
        let (value, ready) = (format!("{}.stored\"", base), format!("{}.ready\"", base));
        let _ = write!(
            self.text,
            "{value} = internal global [{size} x i8] zeroinitializer, align {align}\n\
             {ready} = internal global i1 false\n",
            size = layout.size,
            align = layout.align
        );
        let (params, call, give) = match layout.scalar() {
            Some(ty) => (
                "",
                format!("  %new = call {ty} {compute}()\n  store {ty} %new, ptr {value}, align {}\n", layout.align),
                format!("  %value = load {ty}, ptr {value}, align {}\n  ret {ty} %value\n", layout.align),
            ),
            None if layout.size == 0 => ("", format!("  call void {compute}()\n"), "  ret void\n".to_string()),
            None => (
                "ptr %p0",
                format!("  call void {compute}(ptr {value})\n"),
                format!("  {}\n  ret void\n", self.copy("%p0", &value, &layout)),
            ),
        };
        let _ = write!(
            self.text,
            "define {result} {name}({params}) nounwind {{\n  %ready = load i1, ptr {ready}\n  \
             br i1 %ready, label %use, label %compute\ncompute:\n{call}  store i1 true, ptr {ready}\n  \
             br label %use\nuse:\n{give}}}\n"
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
    fn entry(&mut self, main: FuncId) {
        let name = quote(&self.symbol(&Instance::Func(main, Vec::new())));
        let code = match self.program.env.func(main).result.is_unit() {
            true => format!("  call void {}()\n  ret i32 0\n", name),
            false => format!("  %code = call i32 {}()\n  ret i32 %code\n", name),
        };
        let _ = write!(self.text, "\ndefine i32 @main() {{\n{}}}\n", code);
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
    graph: &'a Function,
    args: &'m [Ty],
    /// Space for variables, which must be made before anything else.
    entry: String,
    body: String,
    /// The address and type of each variable.
    locals: Vec<(String, Ty)>,
    next: usize,
    calls: Vec<String>,
}

impl<'m, 'a> FunctionWriter<'m, 'a> {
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
        let result_pointer = (result.scalar().is_none() && result.size > 0).then(&mut next_param);
        for (index, local) in graph.locals.iter().enumerate() {
            let ty = local.ty.subst(self.args);
            let layout = self.layout(&ty)?;
            let is_param = index < graph.params;
            let address = if local.by_pointer {
                next_param()
            } else if index == graph.result() && result_pointer.is_some() {
                result_pointer.clone().unwrap_or_default()
            } else if is_param && layout.scalar().is_none() && layout.size > 0 {
                // The caller made a copy for this call, so it can be used as a variable.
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
                End::IsVariant(place, index, yes, no) => {
                    let (address, ty) = self.place(place)?;
                    let layout = self.layout(&ty)?;
                    let Kind::Enum { tag, .. } = &layout.kind else {
                        unreachable!("{:?} is not an enum", ty)
                    };
                    let value = self.value(format!("load {}, ptr {}, align {}", tag, address, layout.align));
                    let same = self.value(format!("icmp eq {} {}, {}", tag, value, index));
                    self.line(format!("br i1 {}, label %b{}, label %b{}", same, yes, no));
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

    // Places and operands

    fn offset(&mut self, address: &str, offset: u64) -> String {
        match offset {
            0 => address.to_string(),
            _ => self.value(format!("getelementptr inbounds i8, ptr {}, i64 {}", address, offset)),
        }
    }

    /// Where a place is, and its type.
    fn place(&mut self, place: &Place) -> Result<(String, Ty), String> {
        let (mut address, mut ty) = self.locals[place.local].clone();
        for step in &place.path {
            let layout = self.layout(&ty)?;
            let (offset, next) = match (step, &layout.kind) {
                (Step::Field(name), Kind::Record(fields)) => fields[name].clone(),
                (Step::Value(variant, index), Kind::Enum { variants, .. }) => {
                    variants[*variant][*index].clone()
                }
                _ => unreachable!("{:?} in {:?}", step, ty),
            };
            address = self.offset(&address, offset);
            ty = next;
        }
        Ok((address, ty))
    }

    fn operand_type(&mut self, operand: &Operand) -> Result<Ty, String> {
        match operand {
            Operand::Place(place) => Ok(self.place(place)?.1),
            Operand::Constant(_, ty) => Ok(ty.clone()),
        }
    }

    /// The value of an operand that fits in a register.
    fn scalar(&mut self, operand: &Operand) -> Result<String, String> {
        match operand {
            Operand::Place(place) => {
                let (address, ty) = self.place(place)?;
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

    fn store_operand(&mut self, operand: &Operand, address: &str, ty: &Ty) -> Result<(), String> {
        match operand {
            Operand::Place(place) => {
                let (from, from_type) = self.place(place)?;
                self.convert(&from, &from_type, address, ty)
            }
            Operand::Constant(..) => {
                let value = self.scalar(operand)?;
                let layout = self.layout(ty)?;
                self.store(&value, address, &layout);
                Ok(())
            }
        }
    }

    /// Copy a value to where its type may have fewer fields.
    fn convert(&mut self, from: &str, from_type: &Ty, to: &str, to_type: &Ty) -> Result<(), String> {
        let (source, target) = (self.layout(from_type)?, self.layout(to_type)?);
        if target.size == 0 || from == to {
            return Ok(());
        }
        if let Some(ty) = target.scalar() {
            let value = self.value(format!("load {}, ptr {}, align {}", ty, from, source.align));
            self.store(&value, to, &target);
            return Ok(());
        }
        match (&source.kind, &target.kind) {
            (Kind::Record(source), Kind::Record(target)) if from_type != to_type => {
                for (name, (to_offset, to_type)) in target {
                    let (from_offset, from_type) = &source[name];
                    let from = self.offset(from, *from_offset);
                    let to = self.offset(to, *to_offset);
                    self.convert(&from, from_type, &to, to_type)?;
                }
            }
            _ => {
                debug_assert_eq!((source.size, source.align), (target.size, target.align));
                let copy = self.module.copy(to, from, &target);
                self.line(copy);
            }
        }
        Ok(())
    }

    // Statements

    fn statement(&mut self, statement: &Statement) -> Result<(), String> {
        let (address, ty) = self.place(&statement.target)?;
        let layout = self.layout(&ty)?;
        match &statement.value {
            Value::Use(operand) => self.store_operand(operand, &address, &ty)?,
            Value::Tuple(items) => {
                let Kind::Tuple(slots) = &layout.kind else { unreachable!("{:?}", ty) };
                for (item, (offset, ty)) in items.iter().zip(slots) {
                    let address = self.offset(&address, *offset);
                    self.store_operand(item, &address, ty)?;
                }
            }
            Value::Record(values) => {
                let Kind::Record(fields) = &layout.kind else { unreachable!("{:?}", ty) };
                for (name, value) in values {
                    let (offset, ty) = &fields[name];
                    let address = self.offset(&address, *offset);
                    self.store_operand(value, &address, ty)?;
                }
            }
            Value::Variant(index, values) => {
                let Kind::Enum { tag, variants } = &layout.kind else { unreachable!("{:?}", ty) };
                self.line(format!("store {} {}, ptr {}, align {}", tag, index, address, layout.align));
                for (value, (offset, ty)) in values.iter().zip(&variants[*index]) {
                    let address = self.offset(&address, *offset);
                    self.store_operand(value, &address, ty)?;
                }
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
                    _ => self.checked("sub", prim, "0", &value, &statement.span),
                };
                self.store(&value, &address, &layout);
            }
            Value::Binary(left, op, right) => {
                let value = self.binary(left, *op, right, &statement.span)?;
                self.store(&value, &address, &layout);
            }
            Value::Func(id, args) => {
                let args = args.iter().map(|ty| ty.subst(self.args)).collect();
                let name = self.reference(Instance::Func(*id, args))?;
                self.store(&name, &address, &layout);
            }
            Value::Const(id) => {
                let graph = &self.module.program.modules[id.module].consts[id.index];
                if let [Block { statements, .. }] = &graph.blocks[..] {
                    if let [Statement { value: Value::Use(constant @ Operand::Constant(..)), .. }] = &statements[..] {
                        return self.store_operand(constant, &address, &ty);
                    }
                }
                let instance = Instance::Const(*id);
                let signature = self.module.signature(&instance);
                let name = self.reference(instance)?;
                self.call(&name, &signature, &[], &address, &ty)?;
            }
            Value::Call(callee, args) => {
                let (name, signature) = self.callee(callee)?;
                self.call(&name, &signature, args, &address, &ty)?;
            }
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
                let Ty::Func(params, result) = self.operand_type(operand)? else {
                    unreachable!("{:?} is not a function", operand)
                };
                let params = params.into_iter().map(|ty| (ty, false)).collect();
                return Ok((self.scalar(operand)?, Signature { params, result: *result }));
            }
            Callee::Func(id, args) => {
                Instance::Func(*id, args.iter().map(|ty| ty.subst(self.args)).collect())
            }
            Callee::Member { trait_, member, ty } => {
                let env = self.module.program.env;
                let ty = ty.subst(self.args);
                match Infer::new(env, &[]).implementation(&ty, *trait_) {
                    Ok(Implementation::Impl { id, args, .. }) => {
                        let name = &env.trait_(*trait_).members[*member].name;
                        Instance::Func(env.impl_(id).methods[name], args)
                    }
                    other => unreachable!("{:?} for {:?}", other, ty),
                }
            }
        };
        let signature = self.module.signature(&instance);
        Ok((self.reference(instance)?, signature))
    }

    fn call(
        &mut self,
        name: &str,
        signature: &Signature,
        args: &[Argument],
        target: &str,
        target_type: &Ty,
    ) -> Result<(), String> {
        let result = self.layout(&signature.result)?;
        let mut passed = Vec::new();
        // The result can be a supertype's when the method belongs to one.
        let destination = match signature.result == *target_type {
            true => target.to_string(),
            false => self.space(&result),
        };
        if result.scalar().is_none() && result.size > 0 {
            passed.push(format!("ptr {}", destination));
        }
        for (arg, (ty, _)) in args.iter().zip(&signature.params) {
            let operand = match arg {
                Argument::Mut(place) => {
                    let (address, actual) = self.place(place)?;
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
            // Arguments are temporaries, so the callee can have them.
            let address = match operand {
                Operand::Constant(..) => {
                    let value = self.scalar(operand)?;
                    passed.push(format!("{} {}", layout.scalar().unwrap_or_default(), value));
                    continue;
                }
                Operand::Place(place) => {
                    let (address, actual) = self.place(place)?;
                    if actual == *ty {
                        address
                    } else {
                        let space = self.space(&layout);
                        self.convert(&address, &actual, &space, ty)?;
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
        let passed = passed.join(", ");
        match result.scalar() {
            None => self.line(format!("call void {}({})", name, passed)),
            Some(ty) => {
                let value = self.value(format!("call {} {}({})", ty, name, passed));
                self.store(&value, &destination, &result);
            }
        }
        if destination != target {
            self.convert(&destination, &signature.result, target, target_type)?;
        }
        Ok(())
    }

    // Operators

    /// Stop the program with a message if the condition holds.
    fn panic_if(&mut self, condition: &str, message: &str, span: &Span) {
        let position = self.module.program.files[self.home].position(span.start);
        let message = self.module.message(&format!("{}: {}", position, message));
        self.module.runtime("void @end_panic(ptr) cold noreturn");
        let label = self.fresh()[1..].to_string();
        self.line(format!("br i1 {}, label %{}.panic, label %{1}.next", condition, label));
        let _ = write!(
            self.body,
            "{0}.panic:\n  call void @end_panic(ptr {1})\n  unreachable\n{0}.next:\n",
            label, message
        );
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

    /// Functions of the prelude without a body of their own.
    fn builtin(&mut self, name: &str, signature: &Signature) -> Result<(), String> {
        let prim = match &signature.params[..] {
            [(Ty::Prim(prim), _)] => *prim,
            params => unreachable!("`{}` with {:?}", name, params),
        };
        let mut to_string = |function: &str, ty: &str, value: &str| {
            self.module.runtime(&format!("ptr @{}({})", function, ty));
            let text = self.value(format!("call ptr @{}({} {})", function, ty, value));
            self.line(format!("ret ptr {}", text));
        };
        match (name, prim) {
            ("printLine", Prim::String) => {
                self.module.runtime("void @end_print_line(ptr)");
                self.line("call void @end_print_line(ptr %p0)");
                self.line("ret void");
            }
            ("sqrt", Prim::Float(64)) => {
                self.module.runtime("double @llvm.sqrt.f64(double)");
                let root = self.value("call double @llvm.sqrt.f64(double %p0)");
                self.line(format!("ret double {}", root));
            }
            ("toString", Prim::String) => self.line("ret ptr %p0"),
            ("toString", Prim::Float(64)) => to_string("end_f64_to_string", "double", "%p0"),
            ("toString", Prim::Float(_)) => to_string("end_f32_to_string", "float", "%p0"),
            ("toString", Prim::Char) => to_string("end_char_to_string", "i32", "%p0"),
            ("toString", Prim::Bool) => {
                let wide = self.value("zext i1 %p0 to i32");
                self.module.runtime("ptr @end_bool_to_string(i32)");
                let text = self.value(format!("call ptr @end_bool_to_string(i32 {})", wide));
                self.line(format!("ret ptr {}", text));
            }
            ("toString", Prim::Int(bits, signed)) => {
                let (function, extend) = match signed {
                    true => ("end_int_to_string", "sext"),
                    false => ("end_uint_to_string", "zext"),
                };
                let wide = match bits {
                    64 => "%p0".to_string(),
                    _ => self.value(format!("{} i{} %p0 to i64", extend, bits)),
                };
                self.module.runtime(&format!("ptr @{}(i64)", function));
                let text = self.value(format!("call ptr @{}(i64 {})", function, wide));
                self.line(format!("ret ptr {}", text));
            }
            _ => unreachable!("the prelude has no `{}` for {:?}", name, prim),
        }
        Ok(())
    }
}
