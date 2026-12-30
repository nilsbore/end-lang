//! What functions without a name use of the function around them.
//!
//! While a body is checked, they capture whole variables. Once all types are known, that becomes
//! only the fields that they use, so that the others can still be used by something else.

use super::typed::*;
use super::types::*;
use std::collections::{BTreeMap, HashMap};

/// Calls `each` with every place that is used, and whether it is changed. Does not go into
/// functions without a name, but reports what they capture.
fn places(expr: &Expr, each: &mut dyn FnMut(&Expr, bool)) {
    match &expr.kind {
        ExprKind::Assign(target, value) => {
            place(target, true, each);
            places(value, each);
        }
        ExprKind::Access(crate::ast::AccessOp::Mut, inner) => place(inner, true, each),
        ExprKind::Closure(closure) => {
            for capture in &closure.captures {
                place(&capture.place, capture.changes, each);
            }
        }
        ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..) => {
            // Calling such a function changes something, and so does passing it on.
            place(expr, expr.ty.is_changing(), each)
        }
        _ => expr.children(&mut |child| places(child, each)),
    }
}

fn place(expr: &Expr, changes: bool, each: &mut dyn FnMut(&Expr, bool)) {
    let mut root = expr;
    while let Some(whole) = root.whole() {
        if let ExprKind::Index(_, index) = &root.kind {
            places(index, each);
        }
        root = whole;
    }
    match root.kind {
        ExprKind::Local(_) => each(expr, changes),
        _ => places(root, each),
    }
}

/// The variable that a place starts from, and the fields up to where something else begins: an
/// element, what is behind a `ref`, or a value whose exact type is not known.
fn fields(expr: &Expr) -> Option<(LocalId, Vec<(&str, &Expr)>)> {
    match &expr.kind {
        ExprKind::Local(id) => Some((*id, Vec::new())),
        ExprKind::Index(object, _) => fields(object),
        ExprKind::Field(object, name) => {
            let (id, mut path) = fields(object)?;
            let is_whole = path.last().map_or(matches!(object.kind, ExprKind::Local(_)), |(_, last)| {
                std::ptr::eq(*last, &**object)
            });
            if is_whole && !matches!(object.ty, Ty::Held(..) | Ty::Param(_) | Ty::Meta(_) | Ty::Error) {
                path.push((name, expr));
            }
            Some((id, path))
        }
        _ => None,
    }
}

impl Closure {
    /// Mark the captured variables that the body changes.
    pub fn find_changes(&mut self) {
        let mut changed = Vec::new();
        places(&self.body.value, &mut |place, changes| {
            changed.extend(fields(place).filter(|_| changes).map(|(id, _)| id));
        });
        for capture in &mut self.captures {
            capture.changes |= changed.contains(&capture.id);
        }
    }
}

/// Capture fields instead of whole variables, in all functions without a name.
pub fn split(expr: &mut Expr) {
    expr.children_mut(&mut split);
    if let ExprKind::Fixed(closure) = &mut expr.kind {
        split(&mut closure.body.value);
    }
    let ExprKind::Closure(closure) = &mut expr.kind else { return };
    split(&mut closure.body.value);

    let Closure { captures, body, .. } = &mut **closure;
    // The type of each place, and whether it is changed.
    let mut used: HashMap<LocalId, BTreeMap<Vec<String>, (Vec<Expr>, bool)>> = HashMap::new();
    places(&body.value, &mut |place, changes| {
        let Some((id, path)) = fields(place) else { return };
        let names = path.iter().map(|(name, _)| name.to_string()).collect();
        let steps = || path.iter().map(|(_, step)| (*step).clone()).collect();
        used.entry(id).or_default().entry(names).or_insert_with(|| (steps(), false)).1 |= changes;
    });
    let mut replaced: HashMap<(LocalId, Vec<String>), LocalId> = HashMap::new();
    let mut new = Vec::new();
    for capture in std::mem::take(captures) {
        // Sorted, so a place comes directly before its parts.
        let mut wholes: Vec<(Vec<String>, Vec<Expr>, bool)> = Vec::new();
        for (path, (steps, changes)) in used.remove(&capture.id).unwrap_or_default() {
            match wholes.last_mut() {
                Some((whole, _, changed)) if path.starts_with(whole) => *changed |= changes,
                _ => wholes.push((path, steps, changes)),
            }
        }
        if wholes.is_empty() || wholes[0].0.is_empty() {
            let changes = wholes.first().map_or(capture.changes, |(.., changes)| *changes);
            new.push(Capture { changes, ..capture });
            continue;
        }
        for (path, steps, changes) in wholes {
            let mut place = capture.place.clone();
            let mut local = body.locals[capture.id].clone();
            for (name, step) in path.iter().zip(&steps) {
                let kind = ExprKind::Field(Box::new(place), name.clone());
                place = Expr { kind, ty: step.ty.clone(), span: step.span.clone() };
                local.name += &format!(".{}", name);
                local.ty = step.ty.clone();
            }
            let id = body.locals.len();
            body.locals.push(local);
            replaced.insert((capture.id, path), id);
            new.push(Capture { place, id, changes });
        }
    }
    *captures = new;
    if !replaced.is_empty() {
        replace(&mut body.value, &replaced);
    }
}

fn replace(expr: &mut Expr, replaced: &HashMap<(LocalId, Vec<String>), LocalId>) {
    if let ExprKind::Field(..) = expr.kind {
        // Only if all of the place counts, and not a part of it.
        let found = fields(expr).and_then(|(id, path)| {
            let is_all = path.last().map_or(false, |(_, last)| std::ptr::eq(*last, expr));
            let names = path.iter().map(|(name, _)| name.to_string()).collect();
            replaced.get(&(id, names)).filter(|_| is_all).copied()
        });
        if let Some(id) = found {
            expr.kind = ExprKind::Local(id);
            return;
        }
    }
    expr.children_mut(&mut |child| replace(child, replaced));
}
