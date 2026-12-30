//! Implementations that are written once for all tuples, as in `def (Order & T).compare(a: T, b: T) -> i32 for T: tuple Order`.
//!
//! Nothing computes the length of a tuple, so each one that a program has is written somewhere. For each of them, there is an implementation
//! as if somebody had written it, such as `Order & (A, B)`. These have the ids after all others in their module (`Names::add_lengths`), and
//! `func` makes their signatures.
//!
//! The body is checked once, for any tuple. In `for field in T.fields`, a type parameter stands for the type of the field, and has the bound that is
//! written after `tuple`. That is where mistakes are found. `write_out` then replaces the loop by its body for each field. It does that with the
//! typed tree, since `x.f()` could mean something else in a text once the type of `x` is known.

use super::permissions::variables;
use super::typed::*;
use super::types::*;
use crate::ast::Literal;
use crate::diagnostics::Span;
use std::collections::{HashMap, HashSet};

pub const ONLY_IMPLEMENTATIONS: &str =
    "`tuple` is only possible for the type that a trait is implemented for, as in `def (Show & T).show(self: T) -> String for T: tuple Show`";

/// Before how to get its value.
pub const NO_VALUE: &str = "`{}` is a field of a type, and has only `of` and `position`.";

/// The names of the type parameters for the values.
fn name(index: usize) -> String {
    let letter = (b'A' + (index % 26) as u8) as char;
    if index < 26 { letter.to_string() } else { format!("{}{}", letter, index / 26) }
}

/// The type parameters for tuples of this length, and what the old ones stand for.
fn with_length(generics: &[GenericParam], length: usize) -> (Vec<GenericParam>, Vec<Ty>) {
    let mut next = 0;
    let mut param = |name: &str| {
        next += 1;
        Ty::Param(Param { index: next - 1, name: name.into() })
    };
    let args: Vec<Ty> = generics
        .iter()
        .map(|old| match old.parts {
            Some(_) => Ty::Tuple((0..length).map(|index| param(&name(index))).collect()),
            None => param(&old.name),
        })
        .collect();
    let mut new = Vec::new();
    for (old, arg) in generics.iter().zip(&args) {
        match (&old.parts, arg) {
            (Some(bound), Ty::Tuple(items)) => new.extend(items.iter().enumerate().map(|(index, _)| GenericParam {
                name: name(index).as_str().into(),
                bound: bound.subst(&args),
                parts: None,
                ..old.clone()
            })),
            _ => new.push(GenericParam { bound: old.bound.subst(&args), ..old.clone() }),
        }
    }
    (new, args)
}

/// The function with this id, for tuples of this length. Adds its implementation, if that is not there yet.
pub fn func(written: &FuncDef, impls: &mut Vec<ImplDef>, from: usize, id: FuncId, length: usize) -> FuncDef {
    let (generics, args) = with_length(&written.generics, length);
    let owner = match written.owner {
        Owner::Impl(of) => {
            let def = &impls[of.index];
            let (generics, args) = with_length(&def.generics, length);
            let target = def.target.subst(&args);
            let is_same = |other: &ImplDef| other.target == target && other.made.as_ref().map_or(false, |made| made.from == of.index);
            let index = impls.iter().position(is_same).unwrap_or(impls.len());
            if index == impls.len() {
                let def = &impls[of.index];
                impls.push(ImplDef {
                    trait_: def.trait_.subst(&args),
                    generics,
                    target,
                    methods: Default::default(),
                    span: def.span.clone(),
                    claims: Claims::default(),
                    made: Some(Made { from: of.index, args }),
                });
            }
            impls[index].methods.insert(written.name.clone(), id);
            Owner::Impl(ImplId { index, ..of })
        }
        // There is an error about this.
        _ => Owner::Type(Ty::Error),
    };
    FuncDef {
        name: written.name.clone(),
        span: written.span.clone(),
        exported: written.exported,
        is_test: written.is_test,
        must_use: written.must_use,
        owner,
        generics,
        params: written.params.iter().map(|param| ParamDef { ty: param.ty.subst(&args), ..param.clone() }).collect(),
        result: written.result.subst(&args),
        result_permission: written.result_permission.clone(),
        origins: written.origins.clone(),
        claims: Claims::default(),
        made: Some(Made { from, args }),
    }
}

/// What the type of the field in a loop is called in messages.
pub fn part_name(variable: &str) -> String {
    format!("type of {}", variable)
}

/// Nobody can write such a name.
pub fn is_part_name(name: &str) -> bool {
    name.starts_with("type of ")
}

/// The first value whose type has the type of a field in it, but that is outside of the loop over the fields. Such types are the type parameters
/// after the first `own`.
pub fn escaping(value: &Expr, own: usize) -> Option<(Param, Span)> {
    fn find(expr: &Expr, own: usize, inside: &mut Vec<usize>, found: &mut Option<(Param, Span)>) {
        if found.is_some() {
            return;
        }
        if let ExprKind::For(_, values, body) = &expr.kind {
            if let ExprKind::Fields(_, Ty::Param(part)) = &values.kind {
                inside.push(part.index);
                find(body, own, inside, found);
                inside.pop();
                return;
            }
        }
        // First what is inside, since that is a smaller place.
        expr.children(&mut |child| find(child, own, inside, found));
        if let ExprKind::Closure(closure) = &expr.kind {
            find(&closure.body.value, own, inside, found);
        }
        if found.is_none() {
            expr.ty.any(&mut |ty| match ty {
                Ty::Param(param) if param.index >= own && !inside.contains(&param.index) => {
                    *found = Some((param.clone(), expr.span.clone()));
                    true
                }
                _ => false,
            });
        }
    }
    let mut found = None;
    find(value, own, &mut Vec::new(), &mut found);
    found
}

/// The body for one length. `args` is what the type parameters of the function stand for, and `loops` how many loops over fields there are.
pub fn write_out(body: &Body, args: &[Ty], loops: usize) -> Body {
    let mut value = body.value.clone();
    // Outside of its loop, nothing has the type of a field, except for variables that are not used any more.
    let args = args.iter().cloned().chain(std::iter::repeat(Ty::unit()).take(loops)).collect();
    let scope = Scope { args, positions: HashMap::new(), renamed: HashMap::new() };
    let mut writer = Writer::new(&body.locals, &scope);
    writer.expr(&mut value, &scope);
    Body { locals: writer.locals, value, gives: Gives::new(), spreads: body.spreads.clone(), index: None }
}

#[derive(Clone)]
struct Scope {
    args: Vec<Ty>,
    /// The variables of loops over fields, and which field it is.
    positions: HashMap<LocalId, usize>,
    /// Each time that the body of a loop is written, its variables are others.
    renamed: HashMap<LocalId, LocalId>,
}

struct Writer<'a> {
    before: &'a [Local],
    locals: Vec<Local>,
}

impl<'a> Writer<'a> {
    fn new(before: &'a [Local], scope: &Scope) -> Self {
        let locals = before.iter().map(|local| Local { ty: local.ty.subst(&scope.args), ..local.clone() }).collect();
        Writer { before, locals }
    }

    fn expr(&mut self, expr: &mut Expr, scope: &Scope) {
        let literal = |number: usize| ExprKind::Literal(Literal::Nat(number as u64));
        let renamed = |id: &mut LocalId| *id = scope.renamed.get(id).copied().unwrap_or(*id);
        match &mut expr.kind {
            ExprKind::For(id, values, body) if matches!(values.kind, ExprKind::Fields(..)) => {
                let ExprKind::Fields(tuple, Ty::Param(part)) = &values.kind else { unreachable!("{:?}", values) };
                let Ty::Tuple(items) = tuple.subst(&scope.args) else { unreachable!("{:?} is no tuple", tuple) };
                let mut inside = HashSet::new();
                variables(body, &mut inside);
                let mut inside: Vec<LocalId> = inside.into_iter().collect();
                inside.sort();
                let rounds = items.into_iter().enumerate().map(|(position, ty)| {
                    let mut scope = scope.clone();
                    scope.args[part.index] = ty;
                    scope.positions.insert(*id, position);
                    for id in &inside {
                        let local = &self.before[*id];
                        scope.renamed.insert(*id, self.locals.len());
                        self.locals.push(Local { ty: local.ty.subst(&scope.args), ..local.clone() });
                    }
                    let mut round = (**body).clone();
                    self.expr(&mut round, &scope);
                    // Its variables end here.
                    Expr { span: round.span.clone(), kind: ExprKind::Block(vec![round]), ty: Ty::unit() }
                });
                expr.kind = ExprKind::Block(rounds.collect());
                return;
            }
            ExprKind::Local(id) => match scope.positions.get(id) {
                Some(position) => expr.kind = literal(*position),
                None => renamed(id),
            },
            ExprKind::Size(ty) => {
                if let Ty::Tuple(items) = ty.subst(&scope.args) {
                    expr.kind = literal(items.len());
                }
            }
            ExprKind::Index(object, index) => {
                self.expr(object, scope);
                let position = match &index.kind {
                    // `v[field.position]` is an element as usual.
                    ExprKind::Local(id) if matches!(object.ty.unheld(), Ty::Tuple(_)) => scope.positions.get(id),
                    _ => None,
                };
                match position {
                    Some(position) => {
                        let object = std::mem::replace(object, Box::new(Expr { kind: ExprKind::Error, ty: Ty::Error, span: expr.span.clone() }));
                        expr.kind = ExprKind::Field(object, position.to_string());
                    }
                    None => self.expr(index, scope),
                }
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Closure(closure) => {
                let mut inner = Scope { args: scope.args.clone(), positions: HashMap::new(), renamed: HashMap::new() };
                closure.captures.retain_mut(|capture| {
                    if let ExprKind::Local(id) = &capture.place.kind {
                        if let Some(position) = scope.positions.get(id) {
                            inner.positions.insert(capture.id, *position);
                            return false;
                        }
                    }
                    self.expr(&mut capture.place, scope);
                    true
                });
                let mut writer = Writer::new(&closure.body.locals, &inner);
                writer.expr(&mut closure.body.value, &inner);
                closure.body.locals = writer.locals;
                closure.result = closure.result.subst(&scope.args);
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Let(id, _) | ExprKind::For(id, ..) => renamed(id),
            ExprKind::Destructure(pattern, ..) => pattern.variables(&mut |id| renamed(id)),
            ExprKind::Match(_, arms) => arms.iter_mut().for_each(|(pattern, _)| pattern.variables(&mut |id| renamed(id))),
            _ => {}
        }
        expr.own_types(&mut |ty| *ty = ty.subst(&scope.args));
        expr.children_mut(&mut |child| self.expr(child, scope));
    }
}
