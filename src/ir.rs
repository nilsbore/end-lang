//! Function bodies as a control-flow graph.
//!
//! Evaluation order, temporaries and jumps are explicit. Type parameters are still in place, so a
//! generic function has one graph, and code generation fills in the types for each use.

use crate::ast::BinaryOp;
use crate::checker::types::*;
use crate::diagnostics::Span;

#[derive(Debug)]
pub struct Function {
    /// The parameters, then variables and temporaries. The last one holds the result.
    pub locals: Vec<LocalDef>,
    pub params: usize,
    /// Starts at block 0. All blocks can be reached.
    pub blocks: Vec<Block>,
    /// The compiler supplies the code, and there are no blocks.
    pub builtin: bool,
}

#[derive(Debug, Clone)]
pub struct LocalDef {
    pub ty: Ty,
    /// A `mut` parameter: it points at a variable of the caller.
    pub by_pointer: bool,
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

#[derive(Debug, Clone, PartialEq)]
pub enum Step {
    Field(String),
    /// A value of a variant, once its tag was checked: the variant, and the position in it.
    Value(usize, usize),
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
    Place(Place),
    Constant(Constant, Ty),
}

#[derive(Debug)]
pub enum Callee {
    Func(FuncId, Vec<Ty>),
    /// A trait member. The function is known once the type is.
    Member { trait_: TraitId, member: usize, ty: Ty },
    Value(Operand),
}

#[derive(Debug)]
pub enum Argument {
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
    Record(Vec<(String, Operand)>),
    Variant(usize, Vec<Operand>),
    Func(FuncId, Vec<Ty>),
    Const(ConstId),
    Call(Callee, Vec<Argument>),
}

#[derive(Debug)]
pub struct Statement {
    pub target: Place,
    pub value: Value,
    pub span: Span,
}

/// How control leaves a block.
#[derive(Debug, Default)]
pub enum End {
    Goto(BlockId),
    /// On a `bool`.
    Branch(Operand, BlockId, BlockId),
    /// Whether an enum value is this variant.
    IsVariant(Place, usize, BlockId, BlockId),
    Return,
    /// Control never gets here.
    #[default]
    Unreachable,
}

impl End {
    pub fn targets_mut(&mut self) -> Vec<&mut BlockId> {
        match self {
            End::Goto(block) => vec![block],
            End::Branch(_, a, b) | End::IsVariant(_, _, a, b) => vec![a, b],
            End::Return | End::Unreachable => Vec::new(),
        }
    }
}
