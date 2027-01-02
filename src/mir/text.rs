//! The text of the last form of a program, for people and for the checker in `proof`.
//!
//! ```text
//! type Tree box 8 counted Tree'
//! type Tree' record 16 counted kids 0 Vec[Tree] , n 8 i32
//!
//! function ":first" ( borrowed Tree ) -> i32
//!   var %0_t borrowed Tree
//!   var %1_kid borrowed Tree
//!   var %2 owned i32
//! block 0
//!   holds %0
//!   %1_kid = borrow %0_t.*.0_kids[0]
//!   %2 = copy %1_kid.*.1_n
//!   return
//! ```
//!
//! `%1_kid` is variable 1, and what comes after the number is only for people. The same goes for fields. `.*` is what is in a box, `.1:0` the first
//! value of case 1, `.as:{T}` an `A | B | C` that can only be a `T`, and `[%3]` an element. Everything is separated by spaces.

use super::check::{LoanKind, State, OUTSIDE};
use super::*;
use std::fmt::Write;

/// Names are only there if this is known.
#[derive(Clone, Copy, Default)]
struct Printer<'a> {
    context: Option<(&'a Types, &'a Function, &'a [String])>,
}

pub fn place(place: &Place) -> String {
    Printer::default().place(place)
}

pub fn step(step: &Step) -> String {
    Printer::default().step(step, None).0
}

pub fn op(op: &Op) -> String {
    Printer::default().op(op)
}

/// `names` are those of the variables. The ones that the compiler has added have none.
pub fn function(types: &Types, function: &Function, names: &[String]) -> String {
    let printer = Printer { context: Some((types, function, names)) };
    let mut text = String::new();
    let _ = writeln!(text, "function {} {}", quote(&function.symbol), signature(types, &function.signature));
    if !function.captures.is_empty() {
        let captures = function.captures.iter().map(|id| printer.local(*id));
        let _ = writeln!(text, "  captures {}", captures.collect::<Vec<_>>().join(" "));
    }
    for (id, local) in function.locals.iter().enumerate() {
        let result = if id == function.result { " result" } else { "" };
        let _ = writeln!(text, "  var {} {}{}", printer.local(id), param(types, &Param { ty: local.ty, kind: local.kind, is_lent: local.is_lent }), result);
    }
    for (index, block) in function.blocks.iter().enumerate() {
        let _ = writeln!(text, "block {}", index);
        printer.state(&block.entry, &mut text);
        for statement in &block.statements {
            let _ = writeln!(text, "  {}", printer.op(&statement.op));
        }
        let _ = writeln!(text, "  {}", printer.end(&block.end));
    }
    text
}

pub fn types(types: &Types) -> String {
    let mut text = String::new();
    for ty in &types.0 {
        let fields = |fields: &[Field]| {
            let field = |field: &Field| format!("{} {} {}", field.name, field.offset, name(types, field.ty));
            fields.iter().map(field).collect::<Vec<_>>().join(" , ")
        };
        let (kind, rest) = match &ty.shape {
            Shape::Plain(llvm) => ("plain", llvm.to_string()),
            Shape::Text => ("text", String::new()),
            Shape::Handle => ("handle", String::new()),
            Shape::Func(found) => ("function", signature(types, found)),
            Shape::Box(contents) => ("box", name(types, *contents)),
            Shape::Vec(element) => ("vec", name(types, *element)),
            Shape::Array(element, count) => ("array", format!("{} {}", name(types, *element), count)),
            Shape::Record(all) => ("record", fields(all)),
            Shape::Enum(cases) => {
                let case = |case: &Case| format!("| {} {} {}", case.name, case.number, fields(&case.values));
                ("enum", format!("{} {}", ty.tag, cases.iter().map(case).collect::<Vec<_>>().join(" ")))
            }
        };
        let counted = if ty.counted { "counted" } else { "bits" };
        let _ = writeln!(text, "{}", format!("type {} {} {} {} {}", ty.name, kind, ty.size, counted, rest).trim_end());
    }
    text
}

fn name(types: &Types, ty: TypeId) -> String {
    types.get(ty).name.clone()
}

/// A function that is defined somewhere else, or by the runtime.
pub fn declaration(types: &Types, symbol: &str, found: &Signature) -> String {
    format!("declare {} {}\n", quote(symbol), signature(types, found))
}

pub fn signature(types: &Types, signature: &Signature) -> String {
    let params: Vec<_> = signature.params.iter().map(|found| param(types, found)).collect();
    let params = if params.is_empty() { String::new() } else { params.join(" , ") + " " };
    let mut_ = if signature.gives_mut { "mut " } else { "" };
    format!("( {}) -> {}{}", params, mut_, name(types, signature.result))
}

fn param(types: &Types, param: &Param) -> String {
    let kind = match param.kind {
        Kind::Owned => "owned",
        Kind::Borrowed => "borrowed",
        Kind::Pointer => "pointer",
    };
    format!("{} {}{}", kind, if param.is_lent { "lent " } else { "" }, name(types, param.ty))
}

/// On one line, and without anything that has to be read in a special way, except for `\"` and `\\`.
fn quote(text: &str) -> String {
    let mut quoted = "\"".to_string();
    for c in text.chars() {
        match c {
            '"' | '\\' => {
                quoted.push('\\');
                quoted.push(c);
            }
            c if c.is_control() => {
                let _ = write!(quoted, "\\\\u{{{:x}}}", c as u32);
            }
            c => quoted.push(c),
        }
    }
    quoted.push('"');
    quoted
}

fn with_name(number: impl std::fmt::Display, name: Option<&str>) -> String {
    let is_simple = |name: &&str| !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || c == '_');
    // Such as a position in a tuple.
    match name.filter(is_simple).filter(|name| !name.starts_with(|c: char| c.is_ascii_digit())) {
        Some(name) => format!("{}_{}", number, name),
        None => number.to_string(),
    }
}

impl Printer<'_> {
    fn local(&self, id: LocalId) -> String {
        if id == OUTSIDE {
            return "%outside".to_string();
        }
        let name = self.context.and_then(|(_, _, names)| names.get(id)).map(|name| name.replace('.', "_"));
        format!("%{}", with_name(id, name.as_deref()))
    }

    fn place(&self, place: &Place) -> String {
        let mut text = self.local(place.local);
        let mut ty = self.context.and_then(|(_, function, _)| function.locals.get(place.local)).map(|local| local.ty);
        for step in &place.path {
            let (shown, next) = self.step(step, ty);
            text += &shown;
            ty = next;
        }
        text
    }

    /// Gives the type after it as well, if it is known.
    fn step(&self, step: &Step, ty: Option<TypeId>) -> (String, Option<TypeId>) {
        let shape = self.context.zip(ty).map(|((types, ..), ty)| types.shape(ty));
        match (step, shape) {
            (Step::Inside, Some(Shape::Box(contents))) => (".*".to_string(), Some(*contents)),
            (Step::Inside, _) => (".*".to_string(), None),
            (Step::Field(index), Some(Shape::Record(fields))) if *index < fields.len() => {
                let field = &fields[*index];
                (format!(".{}", with_name(index, Some(&field.name))), Some(field.ty))
            }
            (Step::Field(index), _) => (format!(".{}", index), None),
            (Step::Value(case, value), Some(Shape::Enum(cases))) if *case < cases.len() => {
                let next = cases[*case].values.get(*value).map(|field| field.ty);
                (format!(".{}:{}", with_name(case, Some(&cases[*case].name)), value), next)
            }
            (Step::Value(case, value), _) => (format!(".{}:{}", case, value), None),
            (Step::Part(part), _) => {
                let shown = self.context.map_or(part.to_string(), |(types, ..)| name(types, *part));
                (format!(".as:{{{}}}", shown), Some(*part))
            }
            (Step::Element(index, _), shape) => {
                let index = match index {
                    Index::Constant(index) => index.to_string(),
                    Index::Local(id) => self.local(*id),
                };
                let next = match shape {
                    Some(Shape::Vec(element) | Shape::Array(element, _)) => Some(*element),
                    _ => None,
                };
                (format!("[{}]", index), next)
            }
        }
    }

    fn state(&self, state: &State, text: &mut String) {
        let locals = |bits: &super::check::Bits| bits.all().map(|id| format!(" %{}", id)).collect::<String>();
        let _ = writeln!(text, "  holds{}", locals(&state.live));
        if state.stale.all().next().is_some() {
            let _ = writeln!(text, "  stale{}", locals(&state.stale));
        }
        for (id, loans) in &state.loans {
            for loan in loans {
                let kind = match loan.kind {
                    LoanKind::Shared => "like",
                    LoanKind::Mut => "at",
                    LoanKind::Captured => "changes",
                };
                let _ = writeln!(text, "  loan {} {} {}", self.local(*id), kind, self.place(&loan.place));
            }
        }
        for place in &state.unique {
            let _ = writeln!(text, "  alone {}", self.place(place));
        }
        for (place, cases) in &state.cases {
            let cases: String = cases.iter().map(|case| format!(" {}", case)).collect();
            let _ = writeln!(text, "  case {}{}", self.place(place), cases);
        }
    }

    fn constant(&self, constant: &Constant, ty: TypeId) -> String {
        let ty = self.context.map_or(ty.to_string(), |(types, ..)| name(types, ty));
        let value = match constant {
            Constant::Int(value) => value.to_string(),
            Constant::Float(value) => format!("f{:016x}", value.to_bits()),
            Constant::Bool(value) => value.to_string(),
            Constant::Char(value) => format!("c{}", *value as u32),
            Constant::Str(text) => quote(text),
        };
        format!("const {} {}", value, ty)
    }

    fn operand(&self, operand: &Operand) -> String {
        match operand {
            Operand::Copy(place) => format!("copy {}", self.place(place)),
            Operand::Move(id) => format!("move {}", self.local(*id)),
            Operand::Constant(constant, ty) => self.constant(constant, *ty),
        }
    }

    fn operands(&self, operands: &[Operand]) -> String {
        operands.iter().map(|operand| self.operand(operand)).collect::<Vec<_>>().join(" , ")
    }

    fn input(&self, input: &Input) -> String {
        match input {
            Input::Place(place) => format!("read {}", self.place(place)),
            Input::Constant(constant, ty) => self.constant(constant, *ty),
        }
    }

    fn args(&self, args: &[Arg]) -> String {
        let arg = |arg: &Arg| match arg {
            Arg::Own(operand) => format!("own {}", self.operand(operand)),
            Arg::Borrow(input) => format!("borrow {}", self.input(input)),
            Arg::Mut(place) => format!("mut {}", self.place(place)),
            Arg::Lend(place) => format!("lend {}", self.place(place)),
        };
        args.iter().map(arg).collect::<Vec<_>>().join(" , ")
    }

    fn op(&self, op: &Op) -> String {
        match op {
            Op::Assign(id, value) => format!("{} = {}", self.local(*id), self.value(value)),
            Op::Replace(place, value) => format!("replace {} {}", self.place(place), self.operand(value)),
            Op::Unique(place) => format!("unique {}", self.place(place)),
            Op::Release(id) => format!("release {}", self.local(*id)),
        }
    }

    fn value(&self, value: &Value) -> String {
        let text = match value {
            Value::Use(operand) => return self.operand(operand),
            Value::Borrow(place) => format!("borrow {}", self.place(place)),
            Value::Address(place) => format!("address {}", self.place(place)),
            Value::Widen(operand) => format!("widen {}", self.operand(operand)),
            Value::Boxed(operand) => format!("boxed {}", self.operand(operand)),
            Value::Negate(input) => format!("negate {}", self.input(input)),
            Value::Not(input) => format!("not {}", self.input(input)),
            Value::Binary(left, op, right) => {
                let op = match op {
                    BinaryOp::Add => "add",
                    BinaryOp::Sub => "sub",
                    BinaryOp::Mul => "mul",
                    BinaryOp::Div => "div",
                    BinaryOp::Rem => "rem",
                    BinaryOp::Eq => "eq",
                    BinaryOp::NotEq => "ne",
                    BinaryOp::Less => "lt",
                    BinaryOp::LessEq => "le",
                    BinaryOp::Greater => "gt",
                    BinaryOp::GreaterEq => "ge",
                    BinaryOp::BitAnd => "and",
                    BinaryOp::BitOr => "or",
                    BinaryOp::BitXor => "xor",
                    BinaryOp::ShiftLeft => "shl",
                    BinaryOp::ShiftRight => "shr",
                    BinaryOp::WrappingAdd => "wrapping_add",
                    BinaryOp::WrappingSub => "wrapping_sub",
                    BinaryOp::WrappingMul => "wrapping_mul",
                    BinaryOp::AddOverflows => "add_overflows",
                    BinaryOp::SubOverflows => "sub_overflows",
                    BinaryOp::MulOverflows => "mul_overflows",
                    BinaryOp::And | BinaryOp::Or => unreachable!("lowered to branches"),
                };
                format!("binary {} {} , {}", op, self.input(left), self.input(right))
            }
            Value::Convert(input) | Value::Count(input) => format!("convert {}", self.input(input)),
            Value::Length(place) => format!("length {}", self.place(place)),
            Value::Record(items) => format!("record {}", self.operands(items)),
            Value::Case(case, items) => format!("case {} {}", case, self.operands(items)),
            Value::List(items) => format!("list {}", self.operands(items)),
            Value::Func(symbol) => format!("function {}", quote(symbol)),
            Value::Closure(symbol, _, args) => format!("closure {} {}", quote(symbol), self.args(args)),
            Value::Call(callee, _, args) => match callee {
                Callee::Func(symbol, _) => format!("call {} {}", quote(symbol), self.args(args)),
                Callee::Panic => format!("panic {}", self.args(args)),
                Callee::Value => format!("apply {}", self.args(args)),
            },
        };
        text.trim_end().to_string()
    }

    fn end(&self, end: &End) -> String {
        match end {
            End::Goto(target) => format!("goto {}", target),
            End::Branch(condition, yes, no) => format!("branch {} {} {}", yes, no, self.input(condition)),
            End::IsCase(place, cases, yes, no) => {
                let cases: Vec<_> = cases.iter().map(|case| case.to_string()).collect();
                format!("switch {} {} {} {}", yes, no, self.place(place), cases.join(" "))
            }
            End::Return => "return".to_string(),
            End::Unreachable => "unreachable".to_string(),
            End::Stop => "stop".to_string(),
        }
    }
}
