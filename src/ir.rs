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
    /// For one that has a type of its own, as in `OwnFunc`.
    pub number: Option<usize>,
    /// The functions without a name inside this one.
    pub closures: Vec<Function>,
    /// For the `next` of a generator: the variables that are in its state, for debuggers.
    pub stored: Vec<Stored>,
    /// For a function with a `yield`. Then it has those of its body.
    pub generator: Option<Box<crate::generator::Generator>>,
}

/// A variable of a generator, while that waits.
#[derive(Debug, Clone)]
pub struct Stored {
    pub name: String,
    pub scope: Span,
    /// Its position in the state.
    pub at: usize,
    /// There is an `Option` of it, as it does not always have a value.
    pub is_option: bool,
}

#[derive(Debug, Clone)]
pub struct LocalDef {
    /// Empty if the compiler made it.
    pub name: String,
    pub ty: Ty,
    pub kind: LocalKind,
    /// The variables that a borrowed one or a pointer needs, which must not be released before.
    pub needs: Vec<LocalId>,
    /// Where in the text its name stands for it, which is only for debuggers. Nothing if nobody has written it. `EVERYWHERE` is for parameters.
    pub scope: Option<Span>,
}

pub const EVERYWHERE: Span = 0..usize::MAX;

impl LocalDef {
    pub fn new(ty: Ty, kind: LocalKind) -> Self {
        LocalDef { name: String::new(), ty, kind, needs: Vec::new(), scope: None }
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
    /// A function without a name as an ordinary one, whose first parameter has what it has captured, and which has this type.
    pub fn with_captured(&self, ty: Ty) -> Function {
        fn place(place: &Place) -> Place {
            let step = |step: &Step| match step {
                Step::Element(index, span) => Step::Element(Box::new(operand(index)), span.clone()),
                step => step.clone(),
            };
            Place { local: place.local + 1, path: place.path.iter().map(step).collect() }
        }
        fn operand(old: &Operand) -> Operand {
            match old {
                Operand::Place(old, mode) => Operand::Place(place(old), *mode),
                constant => constant.clone(),
            }
        }
        let captured = self.captures.iter().enumerate().map(|(index, id)| {
            let from = Place::local(0).then(Step::Item(index));
            Statement::Assign { target: Place::local(id + 1), value: Value::Use(Operand::Place(from, Mode::Borrow)), span: 0..0 }
        });
        let statement = |old: &Statement| match old {
            Statement::Assign { target, value, span } => {
                let mut value = value.clone();
                let (operands, places) = value.parts_mut();
                operands.into_iter().for_each(|old| *old = operand(old));
                places.into_iter().for_each(|old| *old = place(old));
                Statement::Assign { target: place(target), value, span: span.clone() }
            }
            Statement::Release(old) => Statement::Release(place(old)),
            Statement::Keep(id) => Statement::Keep(id + 1),
            Statement::Give(id) => Statement::Give(id + 1),
        };
        let blocks = self.blocks.iter().enumerate().map(|(index, block)| {
            let mut statements: Vec<Statement> = if index == 0 { captured.clone().collect() } else { Vec::new() };
            statements.extend(block.statements.iter().map(statement));
            let end = match &block.end {
                End::Goto(a) => End::Goto(*a),
                End::Branch(condition, a, b) => End::Branch(operand(condition), *a, *b),
                End::IsVariant(old, case, a, b) => End::IsVariant(place(old), *case, *a, *b),
                End::IsType(old, ty, a, b) => End::IsType(place(old), ty.clone(), *a, *b),
                End::Return => End::Return,
                End::Yield(a) => End::Yield(*a),
                End::Unreachable => End::Unreachable,
            };
            Block { statements, end, span: block.span.clone() }
        });
        let own = LocalDef { name: "captured".to_string(), ..LocalDef::new(ty, LocalKind::Borrowed) };
        let shift = |local: &LocalDef| LocalDef { needs: local.needs.iter().map(|id| id + 1).collect(), ..local.clone() };
        Function {
            locals: std::iter::once(own).chain(self.locals.iter().map(shift)).collect(),
            params: self.params + 1,
            blocks: blocks.collect(),
            builtin: false,
            captures: Vec::new(),
            number: None,
            // They are found by where they are written.
            closures: Vec::new(),
            stored: Vec::new(),
            generator: None,
        }
    }

    /// The position of a function without a name, in each function around it.
    pub fn find(&self, number: usize) -> Option<Vec<usize>> {
        let whole = self.generator.as_ref().map_or(self, |generator| &generator.next);
        whole.closures.iter().enumerate().find_map(|(index, closure)| match closure.number {
            Some(other) if other == number => Some(vec![index]),
            _ => closure.find(number).map(|path| std::iter::once(index).chain(path).collect()),
        })
    }

    pub fn result(&self) -> LocalId {
        self.locals.len() - 1
    }
}

#[derive(Debug, Default)]
pub struct Block {
    pub statements: Vec<Statement>,
    pub end: End,
    /// What decides where control goes, for debuggers. Empty if that is the last statement, or nothing.
    pub span: Span,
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

#[derive(Debug, Clone)]
pub enum Callee {
    Func(FuncId, Vec<Ty>),
    /// A trait member. The function is known once the type is.
    /// The last are for the type parameters of the member itself.
    Member { trait_: TraitRef, member: usize, ty: Ty, args: Vec<Ty> },
    Value(Operand),
    /// Makes a `dyn` from a value of this type, which comes second.
    Dyn(Ty, Ty),
    /// The address of the methods for that.
    DynTable(Ty, Ty),
}

#[derive(Debug, Clone)]
pub enum Argument {
    /// Borrowed when the function borrows it, else copied or moved.
    Value(Operand),
    /// For a `mut` parameter.
    Mut(Place),
}

#[derive(Debug, Clone)]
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

#[derive(Debug, Clone)]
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
