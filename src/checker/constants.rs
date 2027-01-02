//! `const f(x)` in the middle of a function: a constant without a name.
//!
//! While a body is checked, it is like a function without parameters (`Body::fixed`). Its type is only known after that, so it cannot be a part of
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
            let asked = env.func(id).made.is_some().then(|| env.func(id).span.clone());
            let mut found = Vec::new();
            take(written + new.len(), module, body, &mut found);
            let name = if found.is_empty() { String::new() } else { env.full_name(id) };
            new.extend(found.into_iter().enumerate().map(|(index, (span, closure))| named(&name, index, home, asked.clone(), span, closure)));
        }
        for (index, body) in consts.iter_mut().enumerate() {
            let mut found = Vec::new();
            take(written + new.len(), module, body, &mut found);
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

/// Replace them by the constants that start at this position. Each can use those before it.
fn take(first: usize, module: usize, body: &mut Body, found: &mut Vec<(Span, Closure)>) {
    let ids: Vec<ConstId> = (0..body.fixed.len()).map(|index| ConstId { module, index: first + index }).collect();
    body.visit(&mut |_| {}, &mut |expr| {
        if let ExprKind::Fixed(number, _) = expr.kind {
            expr.kind = ExprKind::Const(ids[number]);
        }
    });
    found.extend(body.fixed.drain(..).map(|closure| (closure.body.value.span.clone(), closure)));
}

/// For what runs before all bodies are checked: there, each is a function that is called where it is.
pub fn called(mut body: Body) -> Body {
    let mut fixed: Vec<Closure> = Vec::new();
    let replace = |value: &mut Expr, fixed: &[Closure]| value.visit(&mut |_| {}, &mut |expr| {
        if let ExprKind::Fixed(number, _) = expr.kind {
            let closure: &Closure = &fixed[number];
            let ty = Ty::Func(Vec::new(), Box::new(closure.result.clone()));
            let function = Expr { kind: ExprKind::Closure(Box::new(closure.clone())), ty, span: expr.span.clone() };
            let shape = function.ty.clone();
            expr.kind = ExprKind::Call(Callee::Value(Box::new(function), shape), Vec::new());
        }
    });
    for mut closure in std::mem::take(&mut body.fixed) {
        replace(&mut closure.body.value, &fixed);
        fixed.push(closure);
    }
    replace(&mut body.value, &fixed);
    body
}

/// The first one with a type parameter in it, whose value would not always be the same.
pub fn open_type(body: &mut Body) -> Option<(String, Span)> {
    let mut found = None;
    for closure in &mut body.fixed {
        let mut param = None;
        let span = closure.body.value.span.clone();
        closure.visit(&mut |ty| {
            ty.any(&mut |ty| match ty {
                Ty::Param(other) => {
                    param.get_or_insert(other.name.to_string());
                    true
                }
                _ => false,
            });
        }, &mut |_| {});
        found = found.or(param.map(|param| (param, span)));
    }
    found
}

/// Whether the compiler can compute this without knowing any variable.
pub fn is_closed(expr: &Expr) -> bool {
    use ExprKind::*;
    let mut is_closed = matches!(
        expr.kind,
        Literal(_) | Const(_) | Fixed(..) | Tuple(_) | Unary(..) | Binary(..) | Variant(..) | Record(_) | List(_) | Name(_) | OneOf(_) | Coerce(_) | Convert(_) | Func(..)
    );
    expr.children(&mut |child| is_closed &= self::is_closed(child));
    is_closed
}

/// The first `return` in it, also that of a `?`.
pub fn returns(expr: &Expr) -> Option<Span> {
    let mut found = matches!(expr.kind, ExprKind::Return(_)).then(|| expr.span.clone());
    expr.children(&mut |child| found = found.take().or_else(|| returns(child)));
    found
}

/// Give the variables of an expression other numbers, to put it into another function.
pub fn renumber(expr: &mut Expr, to: &[LocalId]) {
    expr.children_mut(&mut |child| renumber(child, to));
    match &mut expr.kind {
        ExprKind::Local(id) | ExprKind::Let(id, _) | ExprKind::For(id, ..) => *id = to[*id],
        ExprKind::Destructure(pattern, ..) => pattern.variables(&mut |id| *id = to[*id]),
        ExprKind::Match(_, arms) => arms.iter_mut().for_each(|(pattern, _)| pattern.variables(&mut |id| *id = to[*id])),
        ExprKind::Build { field, variant, .. } => {
            *field = to[*field];
            variant.iter_mut().for_each(|id| *id = to[*id]);
        }
        ExprKind::PerField { field, .. } => *field = to[*field],
        _ => {}
    }
}

/// The same pattern with something else for each variable.
pub fn rebind(pattern: &Pattern, to: &dyn Fn(LocalId) -> Pattern) -> Pattern {
    let all = |values: &[Pattern]| values.iter().map(|value| rebind(value, to)).collect();
    let one = |inner: &Pattern| Box::new(rebind(inner, to));
    match pattern {
        Pattern::Bind(id) => to(*id),
        Pattern::Any | Pattern::Is(_) | Pattern::Each { .. } => pattern.clone(),
        Pattern::Tuple(values) => Pattern::Tuple(all(values)),
        Pattern::Or(patterns) => Pattern::Or(all(patterns)),
        Pattern::Fields { of, fields, span } => {
            let fields = fields.iter().map(|(name, value)| (name.clone(), rebind(value, to))).collect();
            Pattern::Fields { of: of.clone(), fields, span: span.clone() }
        }
        Pattern::Held(hold, inner) => Pattern::Held(*hold, one(inner)),
        Pattern::Variant { of, index, values } => Pattern::Variant { of: of.clone(), index: *index, values: all(values) },
        Pattern::Several { of, part, inner } => Pattern::Several { of: of.clone(), part: part.clone(), inner: one(inner) },
        Pattern::Part(ty, inner) => Pattern::Part(ty.clone(), one(inner)),
    }
}
