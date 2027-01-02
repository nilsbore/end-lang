//! The last form of a program before LLVM: functions without type parameters, in which every memory operation is written out.
//!
//! `codegen/build.rs` makes it from the graphs of `ir.rs`, once for all types that a generic function is used with. `check.rs` makes sure that
//! it cannot use memory wrongly, so nothing before that has to be trusted. `emit.rs` only writes it down as LLVM code, and decides nothing.
//! `text.rs` has the form for people, and for the checker in `proof`.
//!
//! Values are flat. Only a `Vec`, a box, a text, a function and a handle point at something on the heap, which counts its owners. Everything that
//! is stored somewhere is counted, also if it is a `ref` in End. Three kinds of variables tell who owns what:
//!
//! - `Owned`: its value has to be moved or released, once
//! - `Borrowed`: a copy of the bits, which nobody has counted. What they came from has to stay as it is
//! - `Pointer`: the address of a place, which nothing else may use in the meantime

pub mod check;
pub mod optimize;
#[cfg(test)]
pub mod tests;
pub mod text;

use crate::ast::BinaryOp;
use crate::checker::types::Ty;
use crate::diagnostics::Span;
use std::rc::Rc;

pub type TypeId = usize;
pub type LocalId = usize;
pub type BlockId = usize;

/// The types of a module that its functions use.
#[derive(Debug, Default)]
pub struct Types(pub Vec<Rc<Type>>);

#[derive(Debug, Clone)]
pub struct Type {
    /// For people.
    pub name: String,
    /// The type of the language.
    pub ty: Ty,
    pub size: u64,
    pub align: u64,
    /// The LLVM type of the tag of an enum.
    pub tag: &'static str,
    /// What is in a box of the type `ty`, and not that itself.
    pub is_contents: bool,
    /// Whether it has something in it that counts its owners.
    pub counted: bool,
    pub shape: Shape,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Shape {
    /// In a register, as this LLVM type.
    Plain(&'static str),
    /// Never changes.
    Text,
    /// Belongs to the runtime, such as a channel.
    Handle,
    Func(Box<Signature>),
    /// The contents, for types that contain themselves.
    Box(TypeId),
    Vec(TypeId),
    Array(TypeId, u64),
    Record(Vec<Field>),
    /// Also for an `A | B`, where each type is a case with one value.
    Enum(Vec<Case>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Field {
    pub name: String,
    pub offset: u64,
    pub ty: TypeId,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Case {
    pub name: String,
    /// The tag.
    pub number: i64,
    pub values: Vec<Field>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Signature {
    pub params: Vec<Param>,
    pub result: TypeId,
    /// The result is a pointer into one of the `Mut` arguments.
    pub gives_mut: bool,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Param {
    pub ty: TypeId,
    pub kind: Kind,
    /// A function that can be called, but never kept, since it may be on the stack. As a `Pointer`, it may also change variables of the caller, but it is passed as it is.
    /// As `Borrowed`, it changes nothing, so several can use it at the same time.
    pub is_lent: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Owned,
    Borrowed,
    Pointer,
}

#[derive(Debug, Clone)]
pub struct Function {
    pub symbol: String,
    pub signature: Signature,
    /// The parameters, then all others.
    pub locals: Vec<Local>,
    /// The variables that a function without a name gets from its value.
    pub captures: Vec<LocalId>,
    pub result: LocalId,
    pub blocks: Vec<Block>,
}

impl Function {
    pub fn params(&self) -> usize {
        self.signature.params.len()
    }

    /// Whether the variable has a value from the start.
    pub fn is_given(&self, local: LocalId) -> bool {
        local < self.params() || self.captures.contains(&local)
    }
}

#[derive(Debug, Clone)]
pub struct Local {
    pub ty: TypeId,
    pub kind: Kind,
    /// A function that can only be called and lent. Nobody has a copy. If it is owned, it was made for this variable, and is in there instead of on the heap. So it can never leave it.
    pub is_lent: bool,
}

#[derive(Debug, Clone, Default)]
pub struct Block {
    /// What is known at its start, on every way that leads there.
    pub entry: check::State,
    pub statements: Vec<Statement>,
    pub end: End,
}

#[derive(Debug, Clone)]
pub struct Statement {
    pub op: Op,
    /// For messages of the compiled program.
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum Op {
    /// Give a variable a new value. An owned one must not have any.
    Assign(LocalId, Value),
    /// Put another value into a place, and release the one that was there.
    Replace(Place, Operand),
    /// Make sure that the `Vec` or box in this place has no other owners, by copying it if it has.
    Unique(Place),
    /// Give up an owner. Whoever is the last one frees the memory, and releases what is in it.
    Release(LocalId),
}

#[derive(Debug, Clone)]
pub enum Value {
    /// Of the same type, or one that looks the same.
    Use(Operand),
    /// The bits of a place, without another owner. Only for `Borrowed` variables.
    Borrow(Place),
    /// Where a place is. Only for `Pointer` variables.
    Address(Place),
    /// An `A | B` as an `A | B | C`.
    Widen(Operand),
    /// Something new on the heap.
    Boxed(Operand),
    Negate(Input),
    Not(Input),
    Binary(Input, BinaryOp, Input),
    /// Between numbers. Stops the program if the result does not fit.
    Convert(Input),
    /// The same for how far a number is shifted, which has another message.
    Count(Input),
    /// Of a `Vec`.
    Length(Place),
    /// These three can also make a box or `Vec` around what they build.
    Record(Vec<Operand>),
    Case(usize, Vec<Operand>),
    List(Vec<Operand>),
    /// A function as a value.
    Func(String),
    /// A function without a name, and what it captures: the variables that they become there, and their values.
    Closure(String, Vec<Param>, Vec<Arg>),
    Call(Callee, Box<Signature>, Vec<Arg>),
}

#[derive(Debug, Clone)]
pub enum Callee {
    /// Whether it gets the position of the call as well, for its messages.
    Func(String, bool),
    /// Stops the program. Nothing comes after it.
    Panic,
    /// The function that is lent as the first argument. The signature is that of its type, without itself.
    Value,
}

/// What gives away an owner.
#[derive(Debug, Clone)]
pub enum Operand {
    /// Adds an owner to everything that is counted.
    Copy(Place),
    /// The variable has no value any more.
    Move(LocalId),
    Constant(Constant, TypeId),
}

/// What is only looked at.
#[derive(Debug, Clone)]
pub enum Input {
    Place(Place),
    Constant(Constant, TypeId),
}

#[derive(Debug, Clone)]
pub enum Arg {
    Own(Operand),
    Borrow(Input),
    Mut(Place),
    /// A function. If it changes something, nobody else can use what that is until the call is over.
    Lend(Place),
}

pub use crate::ir::Constant;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place {
    pub local: LocalId,
    pub path: Vec<Step>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Step {
    /// The contents of a box.
    Inside,
    Field(usize),
    /// A value of a case, which has to be the right one.
    Value(usize, usize),
    /// An `A | B | C` that can only be an `A` or a `B`, as an `A | B`.
    Part(TypeId),
    /// Stops the program if there is none.
    Element(Index, At),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Index {
    Constant(i64),
    Local(LocalId),
}

/// Where something is in the source code. Nothing depends on it.
#[derive(Debug, Clone)]
pub struct At(pub Span);

impl PartialEq for At {
    fn eq(&self, _: &At) -> bool {
        true
    }
}

impl Eq for At {}

impl PartialOrd for At {
    fn partial_cmp(&self, other: &At) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for At {
    fn cmp(&self, _: &At) -> std::cmp::Ordering {
        std::cmp::Ordering::Equal
    }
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

#[derive(Debug, Clone, Default)]
pub enum End {
    Goto(BlockId),
    Branch(Input, BlockId, BlockId),
    /// Whether the value in a place is one of these cases.
    IsCase(Place, Vec<usize>, BlockId, BlockId),
    Return,
    /// The checker knows that control never gets here.
    Unreachable,
    /// Control should not get here, but only the program itself can tell. Stops it.
    #[default]
    Stop,
}

impl Type {
    /// The LLVM type of a value that fits in a register.
    pub fn scalar(&self) -> Option<&'static str> {
        match self.shape {
            Shape::Plain(llvm) => Some(llvm),
            Shape::Text | Shape::Handle | Shape::Func(_) | Shape::Box(_) | Shape::Vec(_) => Some("ptr"),
            Shape::Array(..) | Shape::Record(_) | Shape::Enum(_) => None,
        }
    }
}

impl End {
    pub fn targets(&self) -> Vec<BlockId> {
        match self {
            End::Goto(block) => vec![*block],
            End::Branch(_, a, b) | End::IsCase(_, _, a, b) => vec![*a, *b],
            End::Return | End::Unreachable | End::Stop => Vec::new(),
        }
    }

    pub fn targets_mut(&mut self) -> Vec<&mut BlockId> {
        match self {
            End::Goto(block) => vec![block],
            End::Branch(_, a, b) | End::IsCase(_, _, a, b) => vec![a, b],
            End::Return | End::Unreachable | End::Stop => Vec::new(),
        }
    }
}

impl Types {
    pub fn get(&self, id: TypeId) -> &Rc<Type> {
        &self.0[id]
    }

    pub fn shape(&self, id: TypeId) -> &Shape {
        &self.0[id].shape
    }

    /// Whether values of two types look the same. The names do not matter.
    pub fn same(&self, a: TypeId, b: TypeId) -> bool {
        a == b || self.alike(a, b, &mut Vec::new())
    }

    fn alike(&self, a: TypeId, b: TypeId, assumed: &mut Vec<(TypeId, TypeId)>) -> bool {
        // A type that contains itself is the same if everything else in it is.
        if a == b || assumed.contains(&(a, b)) {
            return true;
        }
        let (first, second) = (self.get(a), self.get(b));
        if first.size != second.size || first.counted != second.counted || first.tag != second.tag {
            return false;
        }
        assumed.push((a, b));
        let mut fields = |a: &[Field], b: &[Field]| {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.offset == b.offset && self.alike(a.ty, b.ty, assumed))
        };
        match (self.shape(a), self.shape(b)) {
            (Shape::Plain(a), Shape::Plain(b)) => a == b,
            (Shape::Text, Shape::Text) | (Shape::Handle, Shape::Handle) => true,
            (Shape::Box(a), Shape::Box(b)) | (Shape::Vec(a), Shape::Vec(b)) => self.alike(*a, *b, assumed),
            (Shape::Array(a, m), Shape::Array(b, n)) => m == n && self.alike(*a, *b, assumed),
            (Shape::Record(a), Shape::Record(b)) => fields(a, b),
            (Shape::Enum(a), Shape::Enum(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.number == b.number && fields(&a.values, &b.values))
            }
            (Shape::Func(a), Shape::Func(b)) => {
                let params = |assumed: &mut Vec<_>| {
                    let mut all = a.params.iter().zip(&b.params);
                    all.all(|(a, b)| a.kind == b.kind && a.is_lent == b.is_lent && self.alike(a.ty, b.ty, assumed))
                };
                a.params.len() == b.params.len()
                    && a.gives_mut == b.gives_mut
                    && params(assumed)
                    && self.alike(a.result, b.result, assumed)
            }
            _ => false,
        }
    }

    pub fn same_signature(&self, a: &Signature, b: &Signature) -> bool {
        let mut params = a.params.iter().zip(&b.params);
        a.params.len() == b.params.len()
            && a.gives_mut == b.gives_mut
            && params.all(|(a, b)| a.kind == b.kind && a.is_lent == b.is_lent && self.same(a.ty, b.ty))
            && self.same(a.result, b.result)
    }
}
