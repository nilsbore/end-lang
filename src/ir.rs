//! Function bodies as a control-flow graph.
//!
//! Evaluation order, temporaries and jumps are explicit. Type parameters are still in place, so a
//! generic function has one graph, and code generation fills in the types for each use.

use crate::ast::BinaryOp;
use crate::checker::types::*;
use crate::diagnostics::Span;

#[derive(Debug, Default)]
pub struct Function {
    /// The parameters, then variables and temporaries. The last one holds the result.
    pub locals: Vec<LocalDef>,
    pub params: usize,
    /// Starts at block 0. All blocks can be reached.
    pub blocks: Vec<Block>,
    /// The compiler supplies the code, and there are no blocks.
    pub builtin: bool,
    /// For a function without a name, the variables whose values come with it.
    pub captures: Vec<LocalId>,
    /// The functions without a name inside this one.
    pub closures: Vec<Function>,
    /// For a function with a `yield`. Then it has those of its body.
    pub generator: Option<Box<crate::generator::Generator>>,
}

#[derive(Debug, Clone)]
pub struct LocalDef {
    /// Empty if the compiler made it.
    pub name: String,
    pub ty: Ty,
    pub kind: LocalKind,
    /// The variables that a borrowed one or a pointer needs, which must not be released before.
    pub needs: Vec<LocalId>,
    /// A function that somebody else has, and that changes nothing. It may be on the stack, so nobody gets a copy.
    pub is_lent: bool,
}

impl LocalDef {
    pub fn new(ty: Ty, kind: LocalKind) -> Self {
        LocalDef { name: String::new(), ty, kind, needs: Vec::new(), is_lent: false }
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum LocalKind {
    /// Releases what it holds after its last use.
    Owned,
    /// Its value belongs to something else, which does not change while this is used.
    Borrowed,
    /// It points at a variable, or a part of one. Reading and assigning go through it.
    Pointer,
}

pub type LocalId = usize;
pub type BlockId = usize;

impl Function {
    pub fn result(&self) -> LocalId {
        self.locals.len() - 1
    }
}

#[derive(Debug, Default)]
pub struct Block {
    pub statements: Vec<Statement>,
    pub end: End,
}

#[derive(Debug, Clone)]
pub struct Place {
    pub local: LocalId,
    pub path: Vec<Step>,
}

#[derive(Debug, Clone)]
pub enum Step {
    Field(String),
    /// An element of a `Vec`. Stops the program if there is none with this index.
    Element(Box<Operand>, Span),
    /// The position in a tuple.
    Item(usize),
    /// A value of a variant, once its tag was checked: the variant, and the position in it.
    Value(usize, usize),
    /// An `A | B | C` as the type that it has, or as an `A | B` if it is known to be one of those.
    As(Ty),
}

impl Place {
    pub fn local(local: LocalId) -> Place {
        Place { local, path: Vec::new() }
    }

    pub fn then(mut self, step: Step) -> Place {
        self.path.push(step);
        self
    }
}

#[derive(Debug, Clone)]
pub enum Constant {
    Int(i128),
    Float(f64),
    Bool(bool),
    Char(char),
    Str(String),
}

#[derive(Debug, Clone)]
pub enum Operand {
    Place(Place, Mode),
    Constant(Constant, Ty),
}

/// What happens to a place when it is read.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Mode {
    /// The value is only used by this statement.
    Borrow,
    /// The value gets another owner.
    Copy,
    /// The new owner replaces this variable. Added by `release`, at the last use.
    Move,
}

#[derive(Debug)]
pub enum Callee {
    Func(FuncId, Vec<Ty>),
    /// A trait member. The function is known once the type is.
    Member { trait_: TraitRef, member: usize, ty: Ty },
    Value(Operand),
    /// Makes a `dyn` from a value of this type, which comes second.
    Dyn(Ty, Ty),
    /// The address of the methods for that.
    DynTable(Ty, Ty),
}

#[derive(Debug)]
pub enum Argument {
    /// Borrowed when the function borrows it, else copied or moved.
    Value(Operand),
    /// For a `mut` parameter.
    Mut(Place),
}

#[derive(Debug)]
pub enum Value {
    /// Converts to the type of the target, when that has fewer fields.
    Use(Operand),
    Negate(Operand),
    Not(Operand),
    Binary(Operand, BinaryOp, Operand),
    Tuple(Vec<Operand>),
    /// A new `Vec`.
    List(Vec<Operand>),
    Convert(Operand),
    /// The same for how far a number is shifted, which has another message.
    Count(Operand),
    /// The number of elements in a `Vec` or `Array`.
    Length(Operand),
    Record(Vec<(String, Operand)>),
    Variant(usize, Vec<Operand>),
    /// A value of this type as an `A | B`.
    OneOf(Ty, Operand),
    Func(FuncId, Vec<Ty>),
    /// One of the `closures` of this function, and the values that it captures.
    /// Those that it changes stay where they are.
    Closure(usize, Vec<Argument>),
    Const(ConstId),
    /// A type parameter for a size, as a number.
    Size(Ty),
    Call(Callee, Vec<Argument>),
    /// Where a place is. Makes the target, which is a pointer, point there. So does a call that
    /// gives a `mut`.
    Address(Place),
}

#[derive(Debug)]
pub enum Statement {
    /// Whatever was in the target is overwritten without releasing it.
    Assign { target: Place, value: Value, span: Span },
    Release(Place),
    /// The end of a variable's block. It keeps its value until here, because releasing it does
    /// something that a program can notice.
    Keep(LocalId),
    /// A variable, or a part of it, is given away by the next use. Only until releases are decided.
    Give(LocalId),
}

/// How control leaves a block.
#[derive(Debug, Default)]
pub enum End {
    Goto(BlockId),
    /// On a `bool`.
    Branch(Operand, BlockId, BlockId),
    /// Whether an enum value is this variant.
    IsVariant(Place, usize, BlockId, BlockId),
    /// Whether an `A | B` is of this type, which can be one itself.
    IsType(Place, Ty, BlockId, BlockId),
    Return,
    /// A generator gives its result, and goes on in this block the next time. Only until `generator.rs` has split it.
    Yield(BlockId),
    /// Control never gets here.
    #[default]
    Unreachable,
}

impl Value {
    /// Everything it reads, and the places that a call can change.
    pub fn parts(&self) -> (Vec<&Operand>, Vec<&Place>) {
        fn add<'a>(operands: &mut Vec<&'a Operand>, changed: &mut Vec<&'a Place>, args: &'a [Argument]) {
            for arg in args {
                match arg {
                    Argument::Value(operand) => operands.push(operand),
                    Argument::Mut(place) => changed.push(place),
                }
            }
        }
        match self {
            Value::Use(a)
            | Value::OneOf(_, a)
            | Value::Negate(a)
            | Value::Not(a)
            | Value::Convert(a)
            | Value::Count(a)
            | Value::Length(a) => (vec![a], Vec::new()),
            Value::Binary(a, _, b) => (vec![a, b], Vec::new()),
            Value::Tuple(items)
            | Value::List(items)
            | Value::Variant(_, items) => {
                (items.iter().collect(), Vec::new())
            }
            Value::Record(fields) => (fields.iter().map(|(_, value)| value).collect(), Vec::new()),
            Value::Func(..) | Value::Const(_) | Value::Size(_) => (Vec::new(), Vec::new()),
            Value::Address(place) => (Vec::new(), vec![place]),
            Value::Call(callee, args) => {
                let (mut operands, mut changed) = (Vec::new(), Vec::new());
                if let Callee::Value(function) = callee {
                    operands.push(function);
                }
                add(&mut operands, &mut changed, args);
                (operands, changed)
            }
            Value::Closure(_, captured) => {
                let (mut operands, mut changed) = (Vec::new(), Vec::new());
                add(&mut operands, &mut changed, captured);
                (operands, changed)
            }
        }
    }

    /// The same, to change them.
    pub fn parts_mut(&mut self) -> (Vec<&mut Operand>, Vec<&mut Place>) {
        fn add<'a>(operands: &mut Vec<&'a mut Operand>, changed: &mut Vec<&'a mut Place>, args: &'a mut [Argument]) {
            for arg in args {
                match arg {
                    Argument::Value(operand) => operands.push(operand),
                    Argument::Mut(place) => changed.push(place),
                }
            }
        }
        let (mut operands, mut changed) = (Vec::new(), Vec::new());
        match self {
            Value::Use(a) | Value::OneOf(_, a) | Value::Negate(a) | Value::Not(a) | Value::Convert(a) | Value::Count(a) | Value::Length(a) => operands.push(a),
            Value::Binary(a, _, b) => operands.extend([a, b]),
            Value::Tuple(items) | Value::List(items) | Value::Variant(_, items) => operands.extend(items),
            Value::Record(fields) => operands.extend(fields.iter_mut().map(|(_, value)| value)),
            Value::Func(..) | Value::Const(_) | Value::Size(_) => {}
            Value::Address(place) => changed.push(place),
            Value::Call(callee, args) => {
                if let Callee::Value(function) = callee {
                    operands.push(function);
                }
                add(&mut operands, &mut changed, args);
            }
            Value::Closure(_, captured) => add(&mut operands, &mut changed, captured),
        }
        (operands, changed)
    }

    /// The operands that can be moved into the value.
    pub fn operands_mut(&mut self) -> Vec<&mut Operand> {
        match self {
            Value::Use(a) | Value::OneOf(_, a) => vec![a],
            Value::Tuple(items)
            | Value::List(items)
            | Value::Variant(_, items) => {
                items.iter_mut().collect()
            }
            Value::Record(fields) => fields.iter_mut().map(|(_, value)| value).collect(),
            Value::Call(_, args) | Value::Closure(_, args) => args
                .iter_mut()
                .filter_map(|arg| match arg {
                    Argument::Value(operand) => Some(operand),
                    Argument::Mut(_) => None,
                })
                .collect(),
            _ => Vec::new(),
        }
    }
}

impl End {
    pub fn targets(&self) -> Vec<BlockId> {
        match self {
            End::Goto(block) | End::Yield(block) => vec![*block],
            End::Branch(_, a, b) | End::IsVariant(_, _, a, b) | End::IsType(_, _, a, b) => vec![*a, *b],
            End::Return | End::Unreachable => Vec::new(),
        }
    }

    pub fn targets_mut(&mut self) -> Vec<&mut BlockId> {
        match self {
            End::Goto(block) | End::Yield(block) => vec![block],
            End::Branch(_, a, b) | End::IsVariant(_, _, a, b) | End::IsType(_, _, a, b) => vec![a, b],
            End::Return | End::Unreachable => Vec::new(),
        }
    }
}
