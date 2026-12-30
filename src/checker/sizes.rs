//! Constants that are used as sizes, as in `Array[i32, width]`.
//!
//! A type contains the number, and never the constant. Most of them are only made of literals, and `simple` finds their value in the text. Others
//! need functions, whose bodies can only be checked once all signatures are known, and those can have sizes in them. So the signatures are resolved
//! without these first, then the constants are computed, and the signatures are resolved again (`check_all`). There is never a third time: what
//! computes a size cannot have a type with another one that has to be computed.
//!
//! The first time, implementations for types with an unknown size are left out. That can lead to another one, for a more general type. So all sizes
//! are computed again in the end, and an error if they are not the same.
//!
//! So a type can depend on the body of a function, but only through the value of a constant. `Hidden::sizes` has those for the cache.

use super::names::Names;
use super::types::*;
use crate::ast::{Const, Expr, Literal, Type, UnaryOp};
use crate::codegen::numbers;
use crate::diagnostics::Spanned;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Mutex, RwLock};

#[derive(Default)]
pub struct Sizes {
    /// Those that were computed.
    known: RwLock<BTreeMap<ConstId, i128>>,
    /// Those that somebody has asked for, and that have no value, or not yet.
    missing: Mutex<BTreeSet<ConstId>>,
}

impl Sizes {
    pub fn known(&self) -> BTreeMap<ConstId, i128> {
        self.known.read().expect("nobody stops while writing it").clone()
    }

    pub fn set(&self, new: BTreeMap<ConstId, i128>) {
        *self.known.write().expect("nobody stops while reading it") = new;
    }

    pub fn is_missing(&self) -> bool {
        !self.missing.lock().expect("nobody stops while adding one").is_empty()
    }

    pub fn take_missing(&self) -> BTreeSet<ConstId> {
        std::mem::take(&mut self.missing.lock().expect("nobody stops while adding one"))
    }
}

/// What a constant is as a size.
pub enum Size {
    Number(i128),
    /// There is no value, or not yet. Somebody else says why.
    Missing,
    /// Why it cannot be one.
    Wrong(String),
}

pub fn size_of(names: &[Names], id: ConstId) -> Size {
    let def = names[id.module].consts[id.index];
    let name = &def.name.0;
    if def.is_lazy {
        return Size::Wrong(format!("`{}` is `lazy`, so only the program knows its value. A size has to be known before", name));
    }
    if prim_of(def).is_none() {
        return Size::Wrong(format!("a size is a whole number, and `{}` is a `{}`", name, def.ty.0));
    }
    if let Some(value) = simple(names, id) {
        return Size::Number(value);
    }
    let sizes = &names[id.module].sizes;
    if let Some(value) = sizes.known.read().expect("nobody stops while writing it").get(&id) {
        return Size::Number(*value);
    }
    sizes.missing.lock().expect("nobody stops while adding one").insert(id);
    Size::Missing
}

/// The type of a constant that is a whole number.
fn prim_of(def: &Const) -> Option<Prim> {
    let Type::Ident(name) = &def.ty.0 else { return None };
    let [(text, _)] = &name.path[..] else { return None };
    Prim::from_name(text).filter(|prim| matches!(prim, Prim::Int(..)) && name.type_args.is_empty())
}

/// Whether it can be a size, and has to be computed for that.
pub fn needs_computing(names: &[Names], id: ConstId) -> bool {
    let def = names[id.module].consts[id.index];
    !def.is_lazy && prim_of(def).is_some() && simple(names, id).is_none()
}

/// The value of a constant that is only made of literals, arithmetic, and others like it in the same module.
fn simple(names: &[Names], id: ConstId) -> Option<i128> {
    fn constant(names: &[Names], id: ConstId, left: &mut usize) -> Option<i128> {
        // One that needs itself never ends.
        *left = left.checked_sub(1)?;
        let def = names[id.module].consts[id.index];
        let prim = prim_of(def).filter(|_| !def.is_lazy)?;
        let value = expr(names, id.module, prim, &def.value, left)?;
        numbers::fits(prim, value).then_some(value)
    }
    fn expr(names: &[Names], module: usize, prim: Prim, (value, _): &Spanned<Expr>, left: &mut usize) -> Option<i128> {
        let found = match value {
            Expr::Literal(Literal::Nat(value)) => *value as i128,
            Expr::Unary(UnaryOp::Neg, inner) => -expr(names, module, prim, inner, left)?,
            Expr::Binary(a, op, b) => {
                let (a, b) = (expr(names, module, prim, a, left)?, expr(names, module, prim, b, left)?);
                numbers::arithmetic(prim, a, *op, b).ok()?
            }
            Expr::QualifiedIdent(name) if name.path.len() == 1 && name.type_args.is_empty() => {
                let Symbol::Const(id) = names[module].defined.get(&name.path[0].0[..])?.symbol else { return None };
                // Another type is an error.
                return constant(names, id, left).filter(|_| prim_of(names[id.module].consts[id.index]) == Some(prim));
            }
            _ => return None,
        };
        // Like when it is computed, every step has to fit. `-128` is a step of its own only here.
        (numbers::fits(prim, found) || matches!(value, Expr::Literal(_))).then_some(found)
    }
    constant(names, id, &mut 1000)
}
