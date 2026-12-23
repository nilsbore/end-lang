//! What `mut` means, as far as code generation depends on it.
//!
//! A `mut` parameter points at the caller's variable, so an argument has to be a variable that
//! may be changed, with exactly the type of the parameter. Who may still use a value after it was
//! given away or borrowed is not checked yet.

use super::typed::*;
use super::types::*;
use crate::ast::{AccessOp, PermissionKind};
use crate::diagnostics::{Diagnostic, Span};

pub fn is_mut(param: &ParamDef) -> bool {
    matches!(&param.permission, Some(permission) if permission.kind == PermissionKind::Mut)
}

/// `params` are those of the function that the body belongs to.
pub fn check(env: &Env, params: &[ParamDef], body: &Body) -> Vec<Diagnostic> {
    let mut checker = Checker { env, params, locals: &body.locals, errors: Vec::new() };
    checker.expr(&body.value);
    checker.errors
}

struct Checker<'a> {
    env: &'a Env,
    params: &'a [ParamDef],
    locals: &'a [Local],
    errors: Vec<Diagnostic>,
}

impl<'a> Checker<'a> {
    fn error(&mut self, message: impl Into<String>, span: &Span) {
        self.errors.push(Diagnostic::new(message, span.clone()));
    }

    fn expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Access(AccessOp::Mut, inner) => {
                self.error("`.mut` is only supported on an argument for a `mut` parameter for now", &expr.span);
                self.expr(inner);
            }
            ExprKind::Func(id, _) if self.env.func(*id).params.iter().any(is_mut) => {
                let name = &self.env.func(*id).name;
                let message = format!("`{}` has a `mut` parameter, so it cannot be used as a value yet", name);
                self.error(message, &expr.span);
            }
            ExprKind::Assign(target, value) => {
                if let ExprKind::Field(..) = target.kind {
                    self.changeable(target);
                }
                self.expr(value);
            }
            ExprKind::Call(callee, args) => {
                let params: &[ParamDef] = match callee {
                    Callee::Func(id, _) => &self.env.func(*id).params,
                    Callee::TraitMember { trait_, member, .. } => {
                        &self.env.trait_(*trait_).members[*member].params
                    }
                    Callee::Value(function) => {
                        self.expr(function);
                        &[]
                    }
                };
                for (index, arg) in args {
                    match params.get(*index) {
                        Some(param) if is_mut(param) => self.mut_argument(arg),
                        _ => self.expr(arg),
                    }
                }
            }
            _ => expr.children(&mut |child| self.expr(child)),
        }
    }

    fn mut_argument(&mut self, arg: &Expr) {
        match &arg.kind {
            ExprKind::Access(AccessOp::Mut, place) => self.changeable(place),
            ExprKind::Coerce(inner) if matches!(inner.kind, ExprKind::Access(AccessOp::Mut, _)) => {
                let message = format!(
                    "a `mut` argument must have exactly the type of the parameter for now: expected `{}`, found `{}`",
                    self.env.show(&arg.ty),
                    self.env.show(&inner.ty)
                );
                self.error(message, &arg.span);
            }
            _ => {
                self.error("this can be changed by the call, so it must be passed as `x.mut`", &arg.span);
                self.expr(arg);
            }
        }
    }

    /// A variable, or a field of one, that this function may change.
    fn changeable(&mut self, place: &Expr) {
        let mut root = place;
        while let ExprKind::Field(object, name) = &root.kind {
            // The type argument can have a more specific type for the field than its bound says.
            if let (Ty::Param(param), Ty::Named(..) | Ty::Meet(_)) = (&object.ty, &root.ty) {
                let message = format!(
                    "field `{}` of a `{}` cannot be changed, because its exact type is not known",
                    name, param.name
                );
                self.error(message, &place.span);
                return;
            }
            root = object;
        }
        let ExprKind::Local(id) = root.kind else {
            self.error("only a variable or its fields can be changed", &place.span);
            return;
        };
        let Some(param) = self.params.get(id) else { return };
        // A parameter whose type is a type parameter is passed by move.
        let owned = matches!(param.ty, Ty::Param(_));
        let allowed = match &param.permission {
            Some(permission) => matches!(permission.kind, PermissionKind::Mut | PermissionKind::Given),
            None => owned,
        };
        if !allowed {
            let name = &self.locals[id].name;
            let message = format!("`{0}` can only be read here. To change it, declare it as `{0}: mut ...`", name);
            self.error(message, &place.span);
        }
    }
}
