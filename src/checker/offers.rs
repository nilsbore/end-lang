//! What a trait offers to types that ask for it.
//!
//!     def Order.compare(a: T, b: T) -> i32 for T: fields Order = ...
//!     def Order & Date
//!
//! The first line gives `compare` to nobody. The second one is an implementation without methods, and takes those that are offered. `add_functions` adds
//! a function for each of them, with a `Made`, after all others in the module of the line that asks.
//!
//! What is offered is checked once, where it is written, for any type that fits the bounds. In a `const for` over `T.fields`, a type parameter stands for the
//! type of the field, and has the bound that is written after `fields`. That is where mistakes are found. `write_out` then replaces `T` by the type that asks,
//! and the body of the loop by one for each field. It does that with the typed tree, since `x.f()` could mean something else in a text once the type of `x` is
//! known.

use super::infer::{matches, Infer};
use super::permissions::variables;
use super::typed::*;
use super::types::*;
use crate::ast::{BinaryOp, Literal};
use crate::diagnostics::{Diagnostic, Span};
use std::collections::{HashMap, HashSet};

/// All fields of a type in the order of its definition, as they are seen in this module.
pub fn fields_of(infer: &Infer, ty: &Ty) -> Vec<(String, Ty)> {
    let facts = infer.facts(ty);
    let order = facts.named.first().map_or(Vec::new(), |(id, ..)| infer.env.field_order(*id));
    let place = |name: &String| order.iter().position(|other| other == name).unwrap_or(order.len());
    let mut fields: Vec<(String, Ty)> = facts.fields.into_iter().collect();
    fields.sort_by_key(|(name, _)| place(name));
    fields
}

/// A `Field[ty]`, which only the compiler makes.
pub fn field_value(env: &Env, ty: &Ty, position: usize, name: &str, span: &Span) -> Expr {
    let string = Expr { kind: ExprKind::Literal(Literal::Str(name.to_string())), ty: Ty::Prim(Prim::String), span: span.clone() };
    let number = Expr { kind: ExprKind::Literal(Literal::Nat(position as u64)), ty: Ty::Prim(Prim::Int(32, true)), span: span.clone() };
    let nothing = Expr { kind: ExprKind::Block(Vec::new()), ty: Ty::unit(), span: span.clone() };
    let parts = [("name", string), ("position", number), ("of_compiler", nothing)];
    let record = ExprKind::Record(parts.into_iter().map(|(name, value)| (name.to_string(), value)).collect());
    Expr { kind: record, ty: field_type(env, ty), span: span.clone() }
}

pub fn field_type(env: &Env, ty: &Ty) -> Ty {
    env.prelude_type("Field").map_or(Ty::Error, |id| Ty::Named(id, vec![ty.clone()]))
}

/// The value of `T.fields`.
fn all_fields(env: &Env, ty: &Ty, fields: &[(String, Ty)], span: &Span) -> ExprKind {
    ExprKind::List(fields.iter().enumerate().map(|(position, (name, _))| field_value(env, ty, position, name, span)).collect())
}

/// `field.name` and `field.position`, if the compiler knows which field it is.
pub fn about_field(what: &str, position: usize, name: &str) -> Option<ExprKind> {
    match what {
        "name" => Some(ExprKind::Literal(Literal::Str(name.to_string()))),
        "position" => Some(ExprKind::Literal(Literal::Nat(position as u64))),
        _ => None,
    }
}

/// Whether anything needs the value of this variable.
pub fn is_used(expr: &Expr, id: LocalId) -> bool {
    let mut found = matches!(expr.kind, ExprKind::Local(other) if other == id);
    expr.children(&mut |child| found = found || is_used(child, id));
    found
}

/// Replace `Person.fields` and `Person.name` by their values, once all types are known. `T` of what is offered stays.
pub fn fill(infer: &Infer, value: &mut Expr) {
    value.visit(&mut |_| {}, &mut |expr| match &expr.kind {
        ExprKind::Fields(ty) if !matches!(ty, Ty::Param(_)) => expr.kind = all_fields(infer.env, ty, &fields_of(infer, ty), &expr.span),
        ExprKind::TypeName(ty) if !matches!(ty, Ty::Param(_)) => expr.kind = ExprKind::Literal(Literal::Str(infer.env.head_name(ty))),
        _ => {}
    });
}

/// Adds the methods that types take from a trait. Gives the lines that ask for something that they cannot get.
pub fn add_functions(env: &mut Env) -> Vec<(usize, Diagnostic)> {
    let mut errors = Vec::new();
    let all: Vec<ImplId> = env.modules.iter().enumerate().flat_map(|(module, interface)| (0..interface.impls.len()).map(move |index| ImplId { module, index })).collect();
    let mut made = Vec::new();
    let mut refused = Vec::new();
    for id in all {
        let def = env.impl_(id);
        let Some(asked) = def.asked.first().filter(|_| !def.target.has_error()) else { continue };
        let mut error = |message: String, span: &Span| errors.push((id.module, Diagnostic::new(message, span.clone())));
        let members = &env.trait_(def.trait_.id).members;
        if let Some(again) = def.asked.get(1) {
            error(format!("`{}` already has this trait", env.show(&def.target)), again);
        }
        let missing: Vec<&TraitMember> = members.iter().filter(|member| !def.methods.contains_key(&member.name)).collect();
        if missing.is_empty() && !members.is_empty() {
            // The line asks for nothing then.
            let name = &members[0].name;
            error(format!("`{}` is already defined for `{}`, so there is nothing that this could take. Leave it out", name, env.show(&def.target)), asked);
            continue;
        }
        for member in missing {
            match choose(env, id, def, &member.name) {
                Some(Ok(from)) => made.push((id, member.name.clone(), from, asked.clone())),
                Some(Err(problem)) => {
                    error(problem, asked);
                    refused.push(id);
                    break;
                }
                None => {}
            }
        }
    }
    env.refused.extend(refused);
    for (id, name, from, span) in made {
        let def = env.impl_(id);
        let new = match &from {
            Made::Equals => {
                let param = |name: &str| ParamDef { name: Some(name.to_string()), ty: def.target.clone(), permission: None, span: span.clone() };
                FuncDef {
                    name: name.clone(),
                    span: span.clone(),
                    exported: false,
                    is_test: false,
                    must_use: false,
                    owner: Owner::Impl(id),
                    generics: def.generics.clone(),
                    params: vec![param("a"), param("b")],
                    result: Ty::Prim(Prim::Bool),
                    result_permission: None,
                    origins: None,
                    claims: Claims::default(),
                    made: Some(from),
                }
            }
            Made::From { offer, args } => {
                let written = env.func(*offer);
                // For whoever calls this, it comes from the line that asks for it.
                let params = written.params.iter().map(|param| ParamDef { ty: param.ty.subst(args), span: span.clone(), ..param.clone() }).collect();
                FuncDef {
                    name: name.clone(),
                    span: span.clone(),
                    exported: written.exported,
                    is_test: false,
                    must_use: written.must_use,
                    owner: Owner::Impl(id),
                    generics: def.generics.clone(),
                    params,
                    result: written.result.subst(args),
                    result_permission: written.result_permission.clone(),
                    origins: written.origins.clone(),
                    claims: Claims::default(),
                    made: Some(from),
                }
            }
        };
        let interface = &mut env.modules[id.module];
        interface.impls[id.index].methods.insert(name, FuncId { module: id.module, index: interface.funcs.len() });
        interface.funcs.push(new);
    }
    errors
}

/// What a type gets for a method. Nothing if the trait does not offer it to anybody.
fn choose(env: &Env, id: ImplId, def: &ImplDef, name: &str) -> Option<Result<Made, String>> {
    let offers: Vec<FuncId> = env.offers.get(&def.trait_.id).into_iter().flatten().copied().filter(|id| env.func(*id).name == name).collect();
    let is_equal = env.prelude_trait("Equal") == Some(def.trait_.id);
    if is_equal && fields_of(&Infer::new(env, &def.generics), &def.target).is_empty() {
        return Some(Ok(Made::Equals));
    }
    let mut problems = Vec::new();
    let mut fitting = Vec::new();
    for offer in offers {
        match fits(env, id.module, def, offer) {
            Ok(args) => fitting.push(Made::From { offer, args }),
            Err(problem) => problems.push(problem),
        }
    }
    let show = || env.show_trait(&def.trait_);
    match fitting.len() {
        0 if problems.is_empty() => None,
        // Whatever comes closest
        0 => Some(Err(problems.into_iter().max_by_key(|(closeness, _)| *closeness).expect("it is not empty").1)),
        1 => fitting.pop().map(Ok),
        _ => Some(Err(format!("`{0}` offers `{1}` in several ways that all fit `{2}`. Write `{1}` yourself, which can call something that both use", show(), name, env.show(&def.target)))),
    }
}

/// What the type parameters of an offer stand for, or why it is not for this type, and how close that was.
fn fits(env: &Env, module: usize, def: &ImplDef, offer: FuncId) -> Result<Vec<Ty>, (usize, String)> {
    let written = env.func(offer);
    let Owner::Impl(of) = written.owner else { unreachable!("it is a method of a trait") };
    let of = env.impl_(of);
    let whole = of.offered_to.expect("it is an offer");
    let (trait_, target, name) = (env.show_trait(&def.trait_), env.show(&def.target), &written.name);
    let mut args = vec![None; of.generics.len()];
    args[whole] = Some(def.target.clone());
    let is_same = of.trait_.args.iter().zip(&def.trait_.args).all(|(pattern, ty)| matches(pattern, ty, &mut args));
    let Some(args) = args.into_iter().collect::<Option<Vec<Ty>>>().filter(|_| is_same) else {
        return Err((0, format!("`{}` offers `{}` only for other arguments in the brackets. Write it yourself", trait_, name)));
    };
    let mut infer = Infer::new(env, &def.generics);
    for (index, (param, ty)) in of.generics.iter().zip(&args).enumerate() {
        let mut bound = param.bound.subst(&args);
        if index == whole {
            // It has this one because it asks.
            bound.traits.retain(|trait_| *trait_ != def.trait_);
        }
        if let Some(problem) = infer.unsatisfied(ty, &bound) {
            return Err((1, format!("`{}` does not offer `{}` to this type, because {}", trait_, name, problem)));
        }
    }
    let Some(bound) = of.generics[whole].fields() else { return Ok(args) };
    let bound = bound.subst(&args);
    let fields = fields_of(&infer, &def.target);
    if fields.is_empty() {
        let has = if infer.as_enum(&def.target).is_some() { "variants and no fields" } else { "no fields" };
        return Err((0, format!("`{}` has {}, and `{}` only offers `{}` to types with fields. Write it yourself", target, has, trait_, name)));
    }
    let seen = Infer::seen_from(env, &def.generics, module).facts(&def.target).fields;
    for (field, ty) in &fields {
        if !seen.contains_key(field) {
            return Err((2, format!("`{}` is private to another module, so write `{}` yourself", field, name)));
        }
        if ty.has_error() {
            continue;
        }
        for trait_ in &bound.traits {
            if infer.implementation(ty, trait_).is_err() {
                let needed = env.show_trait(trait_);
                let hint = match ty {
                    Ty::Param(param) => format!("Write `for {}: {}`", param.name, needed),
                    _ => format!("Without that, write `{}` yourself", name),
                };
                return Err((2, format!("`{}` is `{}`, which does not implement `{}`. {}", field, env.show(ty), needed, hint)));
            }
        }
        if let Some(problem) = infer.unsatisfied(ty, &bound) {
            return Err((2, format!("`{}` is `{}`: {}", field, env.show(ty), problem)));
        }
    }
    Ok(args)
}

/// Whether a type could take everything that this trait needs. How it can be implemented is said in errors.
pub fn could_take(env: &Env, generics: &[GenericParam], trait_: &TraitRef, ty: &Ty) -> bool {
    let has_offer = |member: &TraitMember| env.offers.get(&trait_.id).into_iter().flatten().any(|id| {
        let func = env.func(*id);
        let Owner::Impl(of) = func.owner else { return false };
        let of = env.impl_(of);
        let needs_fields = of.offered_to.map_or(false, |whole| of.generics[whole].fields().is_some());
        func.name == member.name && (!needs_fields || !fields_of(&Infer::new(env, generics), ty).is_empty())
    });
    let members = &env.trait_(trait_.id).members;
    !members.is_empty() && members.iter().all(has_offer)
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
        if let ExprKind::PerField { part: Ty::Param(part), body, .. } = &expr.kind {
            inside.push(part.index);
            find(body, own, inside, found);
            inside.pop();
            return;
        }
        // First what is inside, since that is a smaller place.
        expr.children(&mut |child| find(child, own, inside, found));
        if let ExprKind::Closure(closure) | ExprKind::Fixed(closure) = &expr.kind {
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

/// The body for one type, where `args` is what the type parameters of the function stand for. There are `extra` ones that were added in the body.
pub fn write_out(env: &Env, generics: &[GenericParam], written: &FuncDef, body: &Body, args: &[Ty], extra: usize) -> Body {
    let mut value = body.value.clone();
    let whole = match written.owner {
        Owner::Impl(id) => env.impl_(id).offered_to.or(env.impl_(id).any_tuple()).expect("it is an offer, or for tuples"),
        _ => unreachable!("only traits have these"),
    };
    let ty = &args[whole];
    let fields = match ty {
        Ty::Tuple(items) => items.iter().enumerate().map(|(position, ty)| (position.to_string(), ty.clone())).collect(),
        _ => fields_of(&Infer::new(env, generics), ty),
    };
    // Outside of its loop, nothing has the type of a field, except for variables that are not used any more.
    let args = args.iter().cloned().chain((0..extra).map(|_| Ty::unit())).collect();
    let scope = Scope { args, positions: HashMap::new(), renamed: HashMap::new() };
    let mut writer = Writer::new(env, &body.locals, &scope, whole, ty, &fields);
    writer.expr(&mut value, &scope);
    let mut body = Body { locals: writer.locals, value, gives: Gives::new(), spreads: body.spreads.clone(), index: None };
    if !generics.is_empty() {
        body.value.visit(&mut |_| {}, &mut |expr| {
            if let ExprKind::Fixed(closure) = &mut expr.kind {
                without_params(env, closure, generics.len());
            }
        });
    }
    body
}

/// What is written once for all tuples, for those with this many values: the function, with a type parameter for each value, and its body.
pub fn for_length(env: &Env, id: FuncId, body: &Body, length: usize) -> (FuncDef, Body) {
    let written = env.func(id);
    let whole = env.any_tuple(id).expect("it is for all tuples");
    let args = (0..written.generics.len()).map(|index| match index {
        _ if index == whole => Ty::Tuple((0..length).map(|value| Ty::Param(Param { index: whole + value, name: name_of(value) })).collect()),
        _ => Ty::Param(Param { index: if index < whole { index } else { index + length - 1 }, name: written.generics[index].name.clone() }),
    });
    let args: Vec<Ty> = args.collect();
    let mut generics = Vec::new();
    for (index, param) in written.generics.iter().enumerate() {
        match param.tuple().filter(|_| index == whole) {
            Some(bound) => {
                generics.extend((0..length).map(|value| GenericParam { name: name_of(value), bound: bound.subst(&args), parts: None, ..param.clone() }))
            }
            None => generics.push(GenericParam { bound: param.bound.subst(&args), ..param.clone() }),
        }
    }
    // The type parameters that were added for the values in loops.
    let mut last = written.generics.len();
    let mut value = body.value.clone();
    value.visit(&mut |ty| {
        ty.any(&mut |ty| {
            if let Ty::Param(param) = ty {
                last = last.max(param.index + 1);
            }
            false
        });
    }, &mut |_| {});
    let body = write_out(env, &generics, written, body, &args, last - written.generics.len());
    let params = written.params.iter().map(|param| ParamDef { ty: param.ty.subst(&args), ..param.clone() }).collect();
    let def = FuncDef { generics, params, result: written.result.subst(&args), ..written.clone() };
    (def, body)
}

fn name_of(value: usize) -> std::sync::Arc<str> {
    let letter = (b'A' + (value % 26) as u8) as char;
    if value < 26 { letter.to_string().into() } else { format!("{}{}", letter, value / 26).into() }
}

/// A `const` for `Pair[A, B]` only computes something with the names of fields, and is the same for all types that `A` stands for. So it can use `()` for that.
/// That is not so if something with a bound uses the type.
fn without_params(env: &Env, closure: &mut Closure, params: usize) {
    let is_open = |ty: &Ty| ty.any(&mut |ty| matches!(ty, Ty::Param(_)));
    let mut can_leave_out = !is_open(&closure.result);
    closure.body.value.visit(&mut |_| {}, &mut |expr| match &expr.kind {
        ExprKind::Func(id, args) | ExprKind::Call(Callee::Func(id, args), _) => {
            let bounds = env.func(*id).generics.iter().map(|param| param.bound == Bound::default());
            can_leave_out &= args.iter().zip(bounds).all(|(ty, is_free)| is_free || !is_open(ty));
        }
        ExprKind::Call(Callee::TraitMember { ty, trait_, .. }, _) => can_leave_out &= !is_open(ty) && !trait_.args.iter().any(is_open),
        _ => {}
    });
    if can_leave_out {
        let args = vec![Ty::unit(); params];
        let mut replace = |ty: &mut Ty| *ty = ty.subst(&args);
        closure.body.value.visit(&mut replace, &mut |_| {});
        closure.body.locals.iter_mut().for_each(|local| replace(&mut local.ty));
    }
}

#[derive(Clone)]
struct Scope {
    args: Vec<Ty>,
    /// The variables for fields, with the position of the current one.
    positions: HashMap<LocalId, usize>,
    /// Each time that the body of a loop is written, its variables are others.
    renamed: HashMap<LocalId, LocalId>,
}

struct Writer<'a> {
    env: &'a Env,
    before: &'a [Local],
    locals: Vec<Local>,
    /// The type parameter for the type that asks, and what that is.
    whole: usize,
    ty: &'a Ty,
    fields: &'a [(String, Ty)],
}

impl<'a> Writer<'a> {
    fn new(env: &'a Env, before: &'a [Local], scope: &Scope, whole: usize, ty: &'a Ty, fields: &'a [(String, Ty)]) -> Self {
        let locals = before.iter().map(|local| Local { ty: local.ty.subst(&scope.args), ..local.clone() }).collect();
        Writer { env, before, locals, whole, ty, fields }
    }

    fn is_whole(&self, ty: &Ty) -> bool {
        matches!(ty.unheld(), Ty::Param(param) if param.index == self.whole)
    }

    /// The body of a loop once more, with variables of its own.
    fn round(&mut self, body: &Expr, scope: &Scope, field: LocalId, position: usize, others: &[LocalId]) -> (Expr, Scope) {
        let mut inside = HashSet::new();
        variables(body, &mut inside);
        inside.extend(others);
        let mut inside: Vec<LocalId> = inside.into_iter().collect();
        inside.sort();
        let mut scope = scope.clone();
        scope.positions.insert(field, position);
        for id in inside {
            scope.renamed.insert(id, self.locals.len());
            // The types are those of this round once they are known.
            self.locals.push(self.before[id].clone());
        }
        let first = self.locals.len();
        let mut round = body.clone();
        self.expr(&mut round, &scope);
        debug_assert!(self.locals.len() >= first);
        (round, scope)
    }

    fn expr(&mut self, expr: &mut Expr, scope: &Scope) {
        let renamed = |id: &mut LocalId| *id = scope.renamed.get(id).copied().unwrap_or(*id);
        let block = |items: Vec<Expr>, span: &Span| Expr { kind: ExprKind::Block(items), ty: Ty::unit(), span: span.clone() };
        match &mut expr.kind {
            // `const for field in T.fields`
            ExprKind::For(id, values, body) if self.before[*id].part.is_some() && matches!(&values.kind, ExprKind::Fields(ty) if self.is_whole(ty)) => {
                let rounds = (0..self.fields.len()).map(|position| {
                    let (round, scope) = self.round(body, scope, *id, position, &[*id]);
                    let own = scope.renamed[id];
                    self.locals[own].ty = field_type(self.env, self.ty);
                    let value = field_value(self.env, self.ty, position, &self.fields[position].0, &values.span);
                    let start = Expr { kind: ExprKind::Let(own, Box::new(value)), ty: Ty::unit(), span: values.span.clone() };
                    // Its variables end here.
                    let items = if is_used(&round, own) { vec![start, round] } else { vec![round] };
                    block(items, &expr.span)
                });
                expr.kind = ExprKind::Block(rounds.collect());
                return;
            }
            ExprKind::PerField { field, part, body } => {
                let Ty::Param(part) = &*part else { unreachable!("it stands for the type of a field") };
                if let Some(position) = scope.positions.get(field) {
                    let mut scope = scope.clone();
                    scope.args[part.index] = self.fields[*position].1.clone();
                    // Variables in here have been renamed for this round.
                    let mut inside = HashSet::new();
                    variables(body, &mut inside);
                    for id in inside {
                        self.locals[scope.renamed[&id]].ty = self.before[id].ty.subst(&scope.args);
                    }
                    let mut inner = std::mem::replace(&mut **body, nothing(&expr.span));
                    self.expr(&mut inner, &scope);
                    *expr = inner;
                    return;
                }
                // The compiler has computed a list of fields, so this is the one with that position.
                let (i32_, bool_) = (Ty::Prim(Prim::Int(32, true)), Ty::Prim(Prim::Bool));
                let own = scope.renamed.get(field).copied().unwrap_or(*field);
                let mut chosen: Option<Expr> = None;
                for position in (0..self.fields.len()).rev() {
                    let again = Expr { kind: ExprKind::PerField { field: *field, part: Ty::Param(part.clone()), body: body.clone() }, ty: Ty::unit(), span: expr.span.clone() };
                    let (round, _) = self.round(&again, scope, *field, position, &[]);
                    chosen = Some(match chosen {
                        None => block(vec![round], &expr.span),
                        Some(others) => {
                            let span = expr.span.clone();
                            let field = Expr { kind: ExprKind::Local(own), ty: field_type(self.env, self.ty), span: span.clone() };
                            let found = Expr { kind: ExprKind::Field(Box::new(field), "position".to_string()), ty: i32_.clone(), span: span.clone() };
                            let number = Expr { kind: ExprKind::Literal(Literal::Nat(position as u64)), ty: i32_.clone(), span: span.clone() };
                            let is_this = Expr { kind: ExprKind::Binary(Box::new(found), BinaryOp::Eq, Box::new(number)), ty: bool_.clone(), span };
                            let kind = ExprKind::If(Box::new(is_this), Box::new(block(vec![round], &expr.span)), Some(Box::new(others)));
                            Expr { kind, ty: Ty::unit(), span: expr.span.clone() }
                        }
                    });
                }
                *expr = chosen.unwrap_or_else(|| block(Vec::new(), &expr.span));
                return;
            }
            ExprKind::Fields(ty) if self.is_whole(ty) => {
                expr.kind = all_fields(self.env, self.ty, self.fields, &expr.span);
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::TypeName(ty) if self.is_whole(ty) => {
                expr.kind = ExprKind::Literal(Literal::Str(self.env.head_name(self.ty)));
                return;
            }
            ExprKind::Field(object, what) if matches!(&object.kind, ExprKind::Local(id) if scope.positions.contains_key(id)) => {
                let ExprKind::Local(id) = &object.kind else { unreachable!("it was just looked at") };
                let position = scope.positions[id];
                match about_field(what, position, &self.fields[position].0) {
                    Some(kind) => expr.kind = kind,
                    None => self.expr(object, scope),
                }
                return;
            }
            // `field.of(x)`
            ExprKind::Index(object, index) if self.is_whole(&object.ty) => {
                self.expr(object, scope);
                let ExprKind::Local(id) = &index.kind else { unreachable!("{:?}", index) };
                let name = self.fields[scope.positions[id]].0.clone();
                let object = std::mem::replace(object, Box::new(nothing(&expr.span)));
                expr.kind = ExprKind::Field(object, name);
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Closure(closure) | ExprKind::Fixed(closure) => {
                let mut inner = Scope { args: scope.args.clone(), positions: HashMap::new(), renamed: HashMap::new() };
                for capture in &mut closure.captures {
                    if let ExprKind::Local(id) = &capture.place.kind {
                        inner.positions.extend(scope.positions.get(id).map(|position| (capture.id, *position)));
                    }
                    self.expr(&mut capture.place, scope);
                }
                let mut writer = Writer::new(self.env, &closure.body.locals, &inner, self.whole, self.ty, self.fields);
                writer.expr(&mut closure.body.value, &inner);
                closure.body.locals = writer.locals;
                // What is known about a field is written into it.
                let Closure { captures, body, .. } = &mut **closure;
                captures.retain(|capture| !inner.positions.contains_key(&capture.id) || is_used(&body.value, capture.id));
                closure.result = closure.result.subst(&scope.args);
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Local(id) | ExprKind::Let(id, _) | ExprKind::For(id, ..) => renamed(id),
            ExprKind::Destructure(pattern, ..) => pattern.variables(&mut |id| renamed(id)),
            ExprKind::Match(_, arms) => arms.iter_mut().for_each(|(pattern, _)| pattern.variables(&mut |id| renamed(id))),
            _ => {}
        }
        expr.own_types(&mut |ty| *ty = ty.subst(&scope.args));
        expr.children_mut(&mut |child| self.expr(child, scope));
        // `==` of a built-in type needs no call.
        if let ExprKind::Call(Callee::TraitMember { trait_, ty: Ty::Prim(_), .. }, args) = &mut expr.kind {
            if let (true, [(0, _), (1, _)]) = (Some(trait_.id) == self.env.prelude_trait("Equal"), &args[..]) {
                let (b, a) = (args.pop().expect("there are two").1, args.pop().expect("there are two").1);
                expr.kind = ExprKind::Binary(Box::new(a), BinaryOp::Eq, Box::new(b));
            }
        }
    }
}

fn nothing(span: &Span) -> Expr {
    Expr { kind: ExprKind::Error, ty: Ty::Error, span: span.clone() }
}
