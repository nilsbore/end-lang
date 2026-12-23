//! The result of type checking: every name, method, conversion and type argument is resolved.


use super::types::*;
use crate::ast::{AccessOp, BinaryOp, Literal, Permission, UnaryOp};
use crate::diagnostics::Span;

/// All modules, checked. This is what later compiler stages work from.
#[derive(Debug)]
pub struct Checked {
    pub env: Env,
    pub modules: Vec<CheckedModule>,
}

/// Bodies are in the order of their definitions in the interface.
#[derive(Debug, Default)]
pub struct CheckedModule {
    pub funcs: Vec<Body>,
    pub consts: Vec<Body>,
}

#[derive(Debug)]
pub struct Body {
    /// The parameters, then the variables in the order they appear.
    pub locals: Vec<Local>,
    pub value: Expr,
}

#[derive(Debug, Clone)]
pub struct Local {
    pub name: String,
    pub ty: Ty,
    /// As written in a `let`, as in `let x: shared T = ...`.
    pub permission: Option<Permission>,
    pub is_param: bool,
    pub holding: Holding,
}

/// What a variable is at run time.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Holding {
    /// It has a value of its own.
    Own,
    /// It can only be read, and what it was borrowed from stays the same while it is used.
    Borrow,
    /// It points at another variable, or a part of one, which can be changed through it.
    Pointer,
}

/// Position in `Body::locals`.
pub type LocalId = usize;

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Literal(Literal),
    Local(LocalId),
    Const(ConstId),
    /// A function used as a value.
    Func(FuncId, Vec<Ty>),
    Tuple(Vec<Expr>),
    /// Every field of the expression's type, in the order they are evaluated.
    Record(Vec<(String, Expr)>),
    /// Position of the variant in the enum.
    Variant(usize, Vec<Expr>),
    /// Gives the value a name. The representation stays the same.
    Name(Box<Expr>),
    Field(Box<Expr>, String),
    /// An element of a `Vec`.
    Index(Box<Expr>, Box<Expr>),
    /// The elements of a new `Vec`.
    List(Vec<Expr>),
    /// To another number type, or between `char` and numbers. Stops the program if it does not fit.
    Convert(Box<Expr>),
    Access(AccessOp, Box<Expr>),
    /// Operands are always built-in types. Other operators are method calls.
    Unary(UnaryOp, Box<Expr>),
    Binary(Box<Expr>, BinaryOp, Box<Expr>),
    /// Each argument with the position of its parameter, in the order they are evaluated.
    Call(Callee, Vec<(usize, Expr)>),
    /// Converts a value to a supertype, by keeping only the fields that the type has.
    Coerce(Box<Expr>),
    /// The value is that of the last expression, or none if the block has the type `()`.
    Block(Vec<Expr>),
    Let(LocalId, Box<Expr>),
    /// `let (a, b) = value`. The pattern matches every value.
    Destructure(Pattern, Box<Expr>),
    /// The first is a `Local` or a `Field` of one.
    Assign(Box<Expr>, Box<Expr>),
    Return(Option<Box<Expr>>),
    If(Box<Expr>, Box<Expr>, Option<Box<Expr>>),
    While(Box<Expr>, Box<Expr>),
    /// The iterated value is a `Range` or a `Vec`.
    For(LocalId, Box<Expr>, Box<Expr>),
    Match(Box<Expr>, Vec<(Pattern, Expr)>),
    /// The body of a prelude function that the compiler supplies.
    Builtin,
    /// An error was reported here.
    Error,
}

#[derive(Debug, Clone)]
pub enum Callee {
    Func(FuncId, Vec<Ty>),
    /// A member of a trait, for a type that is or contains a type parameter. The function is
    /// known once the type arguments are.
    TraitMember { trait_: TraitId, member: usize, ty: Ty },
    Value(Box<Expr>),
}

#[derive(Debug, Clone)]
pub enum Pattern {
    Any,
    Bind(LocalId),
    Tuple(Vec<Pattern>),
    /// The value is behind a `ref` or `shared`.
    Held(Hold, Box<Pattern>),
    Variant { enum_: TypeId, index: usize, values: Vec<Pattern> },
}

impl Expr {
    /// For a field or an element, what it is a part of.
    pub fn whole(&self) -> Option<&Expr> {
        match &self.kind {
            ExprKind::Field(object, _) | ExprKind::Index(object, _) => Some(object),
            _ => None,
        }
    }

    /// Call `each` on the expressions directly inside this one.
    pub fn children(&self, each: &mut dyn FnMut(&Expr)) {
        match &self.kind {
            ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Const(_)
            | ExprKind::Func(..)
            | ExprKind::Return(None)
            | ExprKind::Builtin
            | ExprKind::Error => {}
            ExprKind::Tuple(items)
            | ExprKind::List(items)
            | ExprKind::Variant(_, items)
            | ExprKind::Block(items) => {
                items.iter().for_each(each)
            }
            ExprKind::Record(fields) => fields.iter().for_each(|(_, expr)| each(expr)),
            ExprKind::Name(inner)
            | ExprKind::Field(inner, _)
            | ExprKind::Convert(inner)
            | ExprKind::Access(_, inner)
            | ExprKind::Unary(_, inner)
            | ExprKind::Coerce(inner)
            | ExprKind::Let(_, inner)
            | ExprKind::Destructure(_, inner)
            | ExprKind::Return(Some(inner)) => each(inner),
            ExprKind::Binary(a, _, b)
            | ExprKind::Index(a, b)
            | ExprKind::Assign(a, b)
            | ExprKind::While(a, b)
            | ExprKind::For(_, a, b) => {
                each(a);
                each(b);
            }
            ExprKind::If(condition, then, otherwise) => {
                each(condition);
                each(then);
                otherwise.iter().for_each(|expr| each(expr));
            }
            ExprKind::Match(value, arms) => {
                each(value);
                arms.iter().for_each(|(_, expr)| each(expr));
            }
            ExprKind::Call(callee, args) => {
                if let Callee::Value(function) = callee {
                    each(function);
                }
                args.iter().for_each(|(_, expr)| each(expr));
            }
        }
    }

    /// Visit every type and expression below and including this one, children first.
    pub fn visit(&mut self, on_type: &mut dyn FnMut(&mut Ty), on_expr: &mut dyn FnMut(&mut Expr)) {
        let mut child = |expr: &mut Expr| expr.visit(on_type, on_expr);
        match &mut self.kind {
            ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Const(_)
            | ExprKind::Return(None)
            | ExprKind::Builtin
            | ExprKind::Error => {}
            ExprKind::Func(_, args) => args.iter_mut().for_each(|ty| on_type(ty)),
            ExprKind::Tuple(items)
            | ExprKind::List(items)
            | ExprKind::Variant(_, items)
            | ExprKind::Block(items) => {
                items.iter_mut().for_each(child)
            }
            ExprKind::Record(fields) => fields.iter_mut().for_each(|(_, expr)| child(expr)),
            ExprKind::Name(inner)
            | ExprKind::Field(inner, _)
            | ExprKind::Convert(inner)
            | ExprKind::Access(_, inner)
            | ExprKind::Unary(_, inner)
            | ExprKind::Coerce(inner)
            | ExprKind::Let(_, inner)
            | ExprKind::Destructure(_, inner)
            | ExprKind::Return(Some(inner)) => child(inner),
            ExprKind::Binary(a, _, b)
            | ExprKind::Index(a, b)
            | ExprKind::Assign(a, b)
            | ExprKind::While(a, b)
            | ExprKind::For(_, a, b) => {
                child(a);
                child(b);
            }
            ExprKind::If(condition, then, otherwise) => {
                child(condition);
                child(then);
                otherwise.iter_mut().for_each(|expr| child(expr));
            }
            ExprKind::Match(value, arms) => {
                child(value);
                arms.iter_mut().for_each(|(_, expr)| child(expr));
            }
            ExprKind::Call(callee, args) => {
                if let Callee::Value(function) = callee {
                    child(function);
                }
                args.iter_mut().for_each(|(_, expr)| child(expr));
                match callee {
                    Callee::Func(_, args) => args.iter_mut().for_each(|ty| on_type(ty)),
                    Callee::TraitMember { ty, .. } => on_type(ty),
                    Callee::Value(_) => {}
                }
            }
        }
        on_type(&mut self.ty);
        on_expr(self);
    }
}
