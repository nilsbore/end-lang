//! `const f(x)` in the middle of a function: a constant without a name.
//!
//! While a body is checked, it is like a function without parameters (`ExprKind::Fixed`). Its type is only known after that, so it cannot be a part of
//! the interfaces like other constants. `collect` puts it there when all bodies are checked, after those that have a name. From then on, it is a constant like any
//! other: the compiler computes it, and its value is in the file `-constants`.
//!
//! It is named after the function that it is in, and never by a position in the module. What a module is compiled to contains this name, and must not
//! depend on what is in other modules.

use super::typed::*;
use super::types::*;
use crate::diagnostics::Span;

/// Add all of them to the constants of their module.
pub fn collect(env: &mut Env, checked: &mut [CheckedModule]) {
    for (module, bodies) in checked.iter_mut().enumerate() {
        let CheckedModule { funcs, consts } = bodies;
        let mut new = Vec::new();
        let written = consts.len();
        for (index, body) in funcs.iter_mut().enumerate() {
            let id = FuncId { module, index };
            let home = env.written(id).module;
            let def = env.func(id);
            let asked = match def.owner {
                Owner::Impl(owner) if def.made.is_some() && !env.impl_(owner).asked.is_empty() => Some(def.span.clone()),
                _ => None,
            };
            let mut found = Vec::new();
            take(module, written + new.len(), body, &mut found);
            let name = if found.is_empty() { String::new() } else { env.full_name(id) };
            new.extend(found.into_iter().enumerate().map(|(index, (span, closure))| named(&name, index, home, asked.clone(), span, closure)));
        }
        for (index, body) in consts.iter_mut().enumerate() {
            let mut found = Vec::new();
            take(module, written + new.len(), body, &mut found);
            let name = env.modules[module].consts[index].name.clone();
            new.extend(found.into_iter().enumerate().map(|(index, (span, closure))| named(&name, index, module, None, span, closure)));
        }
        for (def, body) in new {
            env.modules[module].consts.push(def);
            consts.push(body);
        }
    }
}

fn named(function: &str, index: usize, home: usize, asked: Option<Span>, span: Span, closure: Closure) -> (ConstDef, Body) {
    let def = ConstDef {
        // No other name has a space.
        name: format!("{} const {}", function, index + 1),
        nameless: Some(home),
        is_asked: asked.is_some(),
        is_lazy: false,
        span: asked.unwrap_or(span),
        ty: closure.result,
        claims: Claims::default(),
    };
    (def, closure.body)
}

/// Replace them by the constants that start at this position. Those inside of others come first.
fn take(module: usize, first: usize, body: &mut Body, found: &mut Vec<(Span, Closure)>) {
    body.value.visit(&mut |_| {}, &mut |expr| {
        if let ExprKind::Fixed(_) = expr.kind {
            let kind = ExprKind::Const(ConstId { module, index: first + found.len() });
            let ExprKind::Fixed(closure) = std::mem::replace(&mut expr.kind, kind) else { unreachable!("it was just looked at") };
            found.push((expr.span.clone(), *closure));
        }
    });
}

/// For what runs before all bodies are checked: there, each is a function that is called where it is.
pub fn called(mut body: Body) -> Body {
    body.value.visit(&mut |_| {}, &mut |expr| {
        if let ExprKind::Fixed(closure) = &mut expr.kind {
            let ty = Ty::Func(Vec::new(), Box::new(closure.result.clone()));
            let nothing = Closure { captures: Vec::new(), params: 0, result: Ty::unit(), body: super::body::nothing() };
            let closure = std::mem::replace(&mut **closure, nothing);
            let function = Expr { kind: ExprKind::Closure(Box::new(closure)), ty, span: expr.span.clone() };
            expr.kind = ExprKind::Call(Callee::Value(Box::new(function)), Vec::new());
        }
    });
    body
}

/// The first one with a type parameter in it, whose value would not always be the same.
pub fn open_type(value: &mut Expr) -> Option<(String, Span)> {
    let mut found = None;
    value.visit(&mut |_| {}, &mut |expr| {
        let ExprKind::Fixed(closure) = &mut expr.kind else { return };
        let mut param = None;
        let mut look = |ty: &mut Ty| {
            ty.any(&mut |ty| match ty {
                Ty::Param(other) => {
                    param.get_or_insert(other.name.to_string());
                    true
                }
                _ => false,
            });
        };
        closure.body.value.visit(&mut look, &mut |_| {});
        closure.body.locals.iter_mut().for_each(|local| look(&mut local.ty));
        if found.is_none() {
            found = param.map(|param| (param, expr.span.clone()));
        }
    });
    found
}
