//! Implementations that go through the parts of a type: all values of a tuple, fields of a record or variants of an enum.
//!
//!     def (Order & T).compare(a: T, b: T) -> i32 for T: tuple Order = ...
//!     def template (Order & T).compare(a: T, b: T) -> i32 for T: fields Order = ...
//!
//! One for tuples is for all of them. Nothing computes the length of a tuple, so each one that a program has is written somewhere, and there is
//! an implementation for each of them, as if somebody had written `Order & (A, B)`. A template is only for types that ask for it, with
//! `def Order & Date`. In both cases, `add_functions` adds functions with a `Made`, which nobody has written like that. They come after all others in the
//! module of the tuple's trait, or of the line that asks.
//!
//! The body is checked once, for any type of that kind. In `for field in T.fields`, a type parameter stands for the type of the field, and has the
//! bound that is written after `fields`. That is where mistakes are found. `write_out` then replaces the loop by its body for each field, and
//! `each variant` by an arm for each variant. It does that with the typed tree, since `x.f()` could mean something else in a text once the
//! type of `x` is known.

use super::infer::{matches, Infer};
use super::interface::overlap;
use super::permissions::variables;
use super::typed::*;
use super::types::*;
use crate::ast::{AccessOp, Literal, PartsKind};
use crate::diagnostics::{Diagnostic, Span};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

pub fn only_implementations(kind: PartsKind) -> String {
    let word = if kind == PartsKind::Tuple { "" } else { "template " };
    format!("`{0}` is only possible for the type that a trait is implemented for, as in `def {1}(Show & T).show(self: T) -> String for T: {0} Show`", kind, word)
}

/// What kind of type parameter was added for a loop or an arm, to those of the function.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Extra {
    /// The type of a field, another one in each round.
    Field,
    /// A tuple with all fields.
    Values,
    /// A tuple with the values of a variant, another one for each.
    Variant,
}

/// The parts of a type.
enum Shape {
    Tuple(Vec<Ty>),
    Fields(Vec<(String, Ty)>),
    /// Also the type that has these variants, which can be based on that.
    Variants(Ty, Vec<(String, Vec<Ty>)>),
}

impl Shape {
    fn of(env: &Env, generics: &[GenericParam], ty: &Ty) -> Option<Shape> {
        let infer = Infer::new(env, generics);
        if let Ty::Tuple(items) = ty {
            return Some(Shape::Tuple(items.clone()));
        }
        if let Some((id, args)) = infer.as_enum(ty) {
            let variants = env.variants(id).unwrap_or_default().iter();
            let variants = variants.map(|variant| (variant.name.clone(), variant.values.iter().map(|ty| ty.subst(&args)).collect())).collect();
            return Some(Shape::Variants(Ty::Named(id, args), variants));
        }
        let facts = infer.facts(ty);
        let order = facts.named.first().map_or(Vec::new(), |(id, ..)| env.field_order(*id));
        let place = |name: &String| order.iter().position(|other| other == name).unwrap_or(order.len());
        let mut fields: Vec<(String, Ty)> = facts.fields.into_iter().collect();
        fields.sort_by_key(|(name, _)| place(name));
        (!fields.is_empty()).then_some(Shape::Fields(fields))
    }

    fn kind(&self) -> PartsKind {
        match self {
            Shape::Tuple(_) => PartsKind::Tuple,
            Shape::Fields(_) => PartsKind::Fields,
            Shape::Variants(..) => PartsKind::Variants,
        }
    }

    /// For each round of a loop: the name, and the type.
    fn rounds(&self) -> Vec<(String, Ty)> {
        match self {
            Shape::Tuple(items) => items.iter().enumerate().map(|(position, ty)| (position.to_string(), ty.clone())).collect(),
            Shape::Fields(fields) => fields.clone(),
            Shape::Variants(..) => unreachable!("only a `match` goes through variants"),
        }
    }
}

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
            (Some((_, bound)), Ty::Tuple(items)) => new.extend(items.iter().enumerate().map(|(index, _)| GenericParam {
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

/// Adds what is made from implementations for the parts of a type: for tuples of each of these lengths, and for all types that ask for a template.
pub fn add_functions(env: &mut Env, lengths: &BTreeSet<usize>) -> Vec<(usize, Diagnostic)> {
    let mut errors = Vec::new();
    let all = |env: &Env| -> Vec<ImplId> {
        env.modules.iter().enumerate().flat_map(|(module, interface)| (0..interface.impls.len()).map(move |index| ImplId { module, index })).collect()
    };
    for id in all(env) {
        let Some(kind) = env.impl_(id).parts() else { continue };
        let trait_ = env.impl_(id).trait_.id;
        let others = env.for_parts.entry(trait_).or_default().clone();
        // Those for tuples are compared for each length.
        if kind != PartsKind::Tuple && others.iter().any(|other| env.impl_(*other).parts() == Some(kind) && overlap(env, id, *other)) {
            let message = format!("`{}` already has a template for types with {}", env.show_trait(&env.impl_(id).trait_), kind);
            errors.push((id.module, Diagnostic::new(message, env.impl_(id).span.clone())));
            continue;
        }
        env.for_parts.entry(trait_).or_default().push(id);
    }
    let mut lengths = lengths.clone();
    for id in all(env) {
        let def = env.impl_(id);
        if def.asked.is_empty() || def.parts().is_some() || def.target.has_error() {
            continue;
        }
        let Some((template, args)) = template_for(env, def) else { continue };
        let methods: Vec<(String, FuncId)> = env.impl_(template).methods.iter().map(|(name, id)| (name.clone(), *id)).collect();
        let (generics, asked) = (def.generics.clone(), def.asked.clone());
        // The template can use these as tuples.
        match Shape::of(env, &generics, &def.target) {
            Some(Shape::Variants(_, variants)) => lengths.extend(variants.iter().map(|(_, values)| values.len())),
            Some(shape) if env.modules[template.module].has_values => drop(lengths.insert(shape.rounds().len())),
            _ => {}
        }
        // Whoever writes a method decides what it does, and the template has the others.
        let (written, made): (Vec<_>, Vec<_>) = methods.into_iter().partition(|(name, _)| env.impl_(id).methods.contains_key(name));
        let again = match (&written[..], made.is_empty()) {
            // The line asks for nothing then.
            ([(name, _), ..], true) => Some((name, env.func(env.impl_(id).methods[name]).span.clone())),
            _ => made.first().map(|(name, _)| name).zip(asked.get(1).cloned()),
        };
        if let Some((name, span)) = again {
            errors.push((id.module, Diagnostic::new(format!("`{}` is already defined", name), span)));
        }
        for (_, from) in made {
            add_function(env, id, from, &generics, &args, asked[0].clone());
        }
    }
    for id in all(env) {
        if env.impl_(id).parts() == Some(PartsKind::Tuple) {
            lengths.iter().for_each(|length| add_length(env, id, *length));
        }
    }
    errors
}

/// Whether a type could ask for this trait, and what parts it has.
pub fn has_template(env: &Env, generics: &[GenericParam], trait_: TraitId, ty: &Ty) -> Option<PartsKind> {
    let kind = Shape::of(env, generics, ty)?.kind();
    let templates = env.for_parts.get(&trait_)?;
    templates.iter().any(|id| kind != PartsKind::Tuple && env.impl_(*id).parts() == Some(kind)).then_some(kind)
}

/// The template that a type asks for, and what its type parameters stand for.
fn template_for(env: &Env, def: &ImplDef) -> Option<(ImplId, Vec<Ty>)> {
    let kind = Shape::of(env, &def.generics, &def.target)?.kind();
    env.for_parts.get(&def.trait_.id)?.iter().find_map(|id| {
        let template = env.impl_(*id);
        if template.parts() != Some(kind) {
            return None;
        }
        let mut args = vec![None; template.generics.len()];
        let fits = matches(&template.target, &def.target, &mut args)
            && template.trait_.args.iter().zip(&def.trait_.args).all(|(pattern, ty)| matches(pattern, ty, &mut args));
        args.into_iter().collect::<Option<Vec<Ty>>>().filter(|_| fits).map(|args| (*id, args))
    })
}

fn add_length(env: &mut Env, of: ImplId, length: usize) {
    let def = env.impl_(of);
    let (generics, args) = with_length(&def.generics, length);
    let new = ImplDef {
        trait_: def.trait_.subst(&args),
        generics: generics.clone(),
        target: def.target.subst(&args),
        methods: BTreeMap::new(),
        span: def.span.clone(),
        claims: Claims::default(),
        is_made: true,
        asked: Vec::new(),
    };
    let methods: Vec<FuncId> = def.methods.values().copied().collect();
    let id = ImplId { index: env.modules[of.module].impls.len(), ..of };
    env.modules[of.module].impls.push(new);
    for from in methods {
        let span = env.func(from).span.clone();
        add_function(env, id, from, &generics, &args, span);
    }
}

/// A method for an implementation, made from another one.
fn add_function(env: &mut Env, id: ImplId, from: FuncId, generics: &[GenericParam], args: &[Ty], span: Span) {
    let written = env.func(from);
    // A template can be in another module. For whoever calls this, it comes from the line that asks for it.
    let is_asked = !env.impl_(id).asked.is_empty();
    let place = |param: &ParamDef| if is_asked { span.clone() } else { param.span.clone() };
    let params = written.params.iter().map(|param| ParamDef { ty: param.ty.subst(args), span: place(param), ..param.clone() }).collect();
    let new = FuncDef {
        name: written.name.clone(),
        span: span.clone(),
        exported: written.exported,
        is_test: written.is_test,
        must_use: written.must_use,
        owner: Owner::Impl(id),
        generics: generics.to_vec(),
        params,
        result: written.result.subst(args),
        result_permission: written.result_permission.clone(),
        origins: written.origins.clone(),
        claims: Claims::default(),
        made: Some(Made { from, args: args.to_vec() }),
    };
    let name = written.name.clone();
    let interface = &mut env.modules[id.module];
    interface.impls[id.index].methods.insert(name, FuncId { module: id.module, index: interface.funcs.len() });
    interface.funcs.push(new);
}

/// Why a template cannot be used for a type that asks for it: something about each part that does not fit.
pub fn problems(env: &Env, module: usize, def: &ImplDef) -> Vec<String> {
    let Some(made) = def.methods.values().find_map(|id| env.func(*id).made.as_ref()).filter(|_| !def.asked.is_empty()) else { return Vec::new() };
    let Some(shape) = Shape::of(env, &def.generics, &def.target) else { return Vec::new() };
    let written = env.func(made.from).generics.iter().find_map(|param| param.parts.as_ref());
    let bound = written.map(|(_, bound)| bound.subst(&made.args)).unwrap_or_default();
    let mut infer = Infer::new(env, &def.generics);
    let mut found = Vec::new();
    let method = def.methods.iter().find(|(_, id)| env.func(**id).made.is_some()).map(|(name, _)| name.clone()).unwrap_or_default();
    let mut check = |what: String, ty: &Ty| {
        if ty.has_error() {
            return;
        }
        for trait_ in &bound.traits {
            if infer.implementation(ty, trait_).is_err() {
                let name = env.show_trait(trait_);
                let hint = match ty {
                    Ty::Param(param) => format!(". Write `for {}: {}`", param.name, name),
                    _ => format!(". Without that, write `{}` yourself", method),
                };
                return found.push(format!("{} `{}`, which does not implement `{}`{}", what, env.show(ty), name, hint));
            }
        }
        found.extend(infer.unsatisfied(ty, &bound).map(|problem| format!("{} `{}`: {}", what, env.show(ty), problem)));
    };
    match shape {
        Shape::Variants(_, variants) => variants.iter().for_each(|(name, values)| values.iter().for_each(|ty| check(format!("`{}` has a", name), ty))),
        shape => {
            let seen = Infer::seen_from(env, &def.generics, module).facts(&def.target).fields;
            for (name, ty) in shape.rounds() {
                if !seen.contains_key(&name) {
                    return vec![format!("`{}` is private to another module, so write `{}`", name, method)];
                }
                check(format!("`{}` is", name), &ty);
            }
        }
    }
    found
}

/// For a type that asks for a trait with methods, why there is no template for it. Nothing if the trait has none at all.
pub fn no_template(env: &Env, def: &ImplDef, method: &str) -> Option<String> {
    let templates = env.for_parts.get(&def.trait_.id).cloned().unwrap_or_default();
    let mut kinds: Vec<String> = templates.iter().filter_map(|id| env.impl_(*id).parts()).filter(|kind| *kind != PartsKind::Tuple).map(|kind| kind.to_string()).collect();
    kinds.dedup();
    if kinds.is_empty() || def.asked.is_empty() {
        return None;
    }
    let (name, target) = (env.show_trait(&def.trait_), env.show(&def.target));
    Some(match Shape::of(env, &def.generics, &def.target) {
        None => format!("`{}` has no {}, so write `{}`", target, kinds.join(" or "), method),
        Some(_) => format!("`{}` can only be made for types with {}, and not for `{}`. So write `{}`", name, kinds.join(" or "), target, method),
    })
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
/// after the first `own`. A tuple with all fields is the same everywhere.
pub fn escaping(value: &Expr, own: usize, kinds: &[Extra]) -> Option<(Param, Span)> {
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
        if let ExprKind::Match(value, arms) = &expr.kind {
            find(value, own, inside, found);
            for (pattern, body) in arms {
                let before = inside.len();
                inside.extend(each(pattern).map(|(_, part, ..)| part));
                find(body, own, inside, found);
                inside.truncate(before);
            }
        }
        // First what is inside, since that is a smaller place.
        if !matches!(expr.kind, ExprKind::Match(..)) {
            expr.children(&mut |child| find(child, own, inside, found));
        }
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
    let everywhere = kinds.iter().enumerate().filter(|(_, kind)| **kind == Extra::Values).map(|(index, _)| own + index);
    find(value, own, &mut everywhere.collect(), &mut found);
    found
}

/// The body for one type, where `args` is what the type parameters of the function stand for. `kinds` has those that were added in its body.
pub fn write_out(env: &Env, generics: &[GenericParam], written: &FuncDef, body: &Body, args: &[Ty], kinds: &[Extra]) -> Body {
    let mut value = body.value.clone();
    let whole = written.generics.iter().position(|param| param.parts.is_some()).expect("it goes through the parts of a type");
    let shape = Shape::of(env, generics, &args[whole]).expect("it was found by its shape");
    let name = env.head_name(&args[whole]);
    // Outside of its loop, nothing has the type of a field, except for variables that are not used any more.
    let extra = |kind: &Extra| match kind {
        Extra::Values => Ty::Tuple(shape.rounds().into_iter().map(|(_, ty)| ty).collect()),
        Extra::Field | Extra::Variant => Ty::unit(),
    };
    let args = args.iter().cloned().chain(kinds.iter().map(extra)).collect();
    let scope = Scope { args, positions: HashMap::new(), renamed: HashMap::new() };
    let mut writer = Writer::new(&body.locals, &scope, whole, &shape, &name);
    writer.expr(&mut value, &scope);
    Body { locals: writer.locals, value, gives: Gives::new(), spreads: body.spreads.clone(), index: None }
}

#[derive(Clone)]
struct Scope {
    args: Vec<Ty>,
    /// The variables for fields and variants, with the position and the name of the current one.
    positions: HashMap<LocalId, (usize, String)>,
    /// Each time that the body of a loop is written, its variables are others.
    renamed: HashMap<LocalId, LocalId>,
}

struct Writer<'a> {
    before: &'a [Local],
    locals: Vec<Local>,
    /// The type parameter for the type with these parts.
    whole: usize,
    shape: &'a Shape,
    /// Its name, without type arguments.
    name: &'a str,
}

impl<'a> Writer<'a> {
    fn new(before: &'a [Local], scope: &Scope, whole: usize, shape: &'a Shape, name: &'a str) -> Self {
        let locals = before.iter().map(|local| Local { ty: local.ty.subst(&scope.args), ..local.clone() }).collect();
        Writer { before, locals, whole, shape, name }
    }

    fn is_whole(&self, ty: &Ty) -> bool {
        matches!(ty.unheld(), Ty::Param(param) if param.index == self.whole)
    }

    /// Variables of a part of the body, for writing it once more.
    fn again(&mut self, inside: &HashSet<LocalId>, scope: &mut Scope) {
        let mut inside: Vec<LocalId> = inside.iter().copied().collect();
        inside.sort();
        for id in inside {
            let local = &self.before[id];
            scope.renamed.insert(id, self.locals.len());
            self.locals.push(Local { ty: local.ty.subst(&scope.args), ..local.clone() });
        }
    }

    /// The arms for `each variant(values)`, or the one for `variant(values)`.
    fn arms(&mut self, pattern: &Pattern, body: &Expr, scope: &Scope) -> Vec<(Pattern, Expr)> {
        let Some((variant, part, is_same, values)) = each(pattern) else {
            let (mut pattern, mut body) = (pattern.clone(), body.clone());
            pattern.variables(&mut |id| *id = scope.renamed.get(id).copied().unwrap_or(*id));
            pattern.types(&mut |ty| *ty = ty.subst(&scope.args));
            self.expr(&mut body, scope);
            return vec![(pattern, body)];
        };
        let Shape::Variants(Ty::Named(enum_, _), variants) = self.shape else { unreachable!("it is for variants") };
        let mut inside = HashSet::new();
        variables(body, &mut inside);
        inside.extend(values);
        let only = is_same.then(|| scope.positions[&variant].0);
        let chosen = variants.iter().enumerate().filter(|(index, _)| only.map_or(true, |only| only == *index));
        chosen.map(|(index, (name, types))| {
            let mut scope = scope.clone();
            if !is_same {
                scope.args[part] = Ty::Tuple(types.clone());
                scope.positions.insert(variant, (index, name.clone()));
            }
            self.again(&inside, &mut scope);
            let mut round = body.clone();
            self.expr(&mut round, &scope);
            let span = body.span.clone();
            let mut patterns = vec![Pattern::Any; types.len()];
            if let Some(values) = values {
                // The tuple is another owner of what is in the variant.
                let mut items = Vec::new();
                for (pattern, ty) in patterns.iter_mut().zip(types) {
                    let id = self.locals.len();
                    self.locals.push(Local { ty: ty.clone(), ..self.before[values].clone() });
                    *pattern = Pattern::Bind(id);
                    let value = Expr { kind: ExprKind::Local(id), ty: ty.clone(), span: span.clone() };
                    items.push(share(value));
                }
                let tuple = Expr { kind: ExprKind::Tuple(items), ty: Ty::Tuple(types.clone()), span: span.clone() };
                let first = Expr { kind: ExprKind::Let(scope.renamed[&values], Box::new(tuple)), ty: Ty::unit(), span: span.clone() };
                round = Expr { ty: round.ty.clone(), span, kind: ExprKind::Block(vec![first, round]) };
            }
            let inner = Pattern::Variant { of: Cases::Enum(*enum_), index, values: patterns };
            (replaced(pattern, inner), round)
        }).collect()
    }

    fn expr(&mut self, expr: &mut Expr, scope: &Scope) {
        let literal = |number: usize| ExprKind::Literal(Literal::Nat(number as u64));
        let renamed = |id: &mut LocalId| *id = scope.renamed.get(id).copied().unwrap_or(*id);
        match &mut expr.kind {
            ExprKind::For(id, values, body) if matches!(values.kind, ExprKind::Fields(..)) => {
                let ExprKind::Fields(_, Ty::Param(part)) = &values.kind else { unreachable!("{:?}", values) };
                let mut inside = HashSet::new();
                variables(body, &mut inside);
                let rounds = self.shape.rounds().into_iter().enumerate().map(|(position, (name, ty))| {
                    let mut scope = scope.clone();
                    scope.args[part.index] = ty;
                    scope.positions.insert(*id, (position, name));
                    self.again(&inside, &mut scope);
                    let mut round = (**body).clone();
                    self.expr(&mut round, &scope);
                    // Its variables end here.
                    Expr { span: round.span.clone(), kind: ExprKind::Block(vec![round]), ty: Ty::unit() }
                });
                expr.kind = ExprKind::Block(rounds.collect());
                return;
            }
            ExprKind::Match(value, arms) => {
                self.expr(value, scope);
                if let (Shape::Variants(ty, _), true) = (self.shape, arms.iter().any(|(pattern, _)| each(pattern).is_some())) {
                    let ty = match &value.ty {
                        Ty::Held(hold, _) => Ty::held(*hold, ty.clone()),
                        _ => ty.clone(),
                    };
                    if value.ty != ty {
                        let inner = std::mem::replace(&mut **value, nothing(&expr.span));
                        **value = Expr { span: inner.span.clone(), kind: ExprKind::Coerce(Box::new(inner)), ty };
                    }
                }
                *arms = std::mem::take(arms).iter().flat_map(|(pattern, body)| self.arms(pattern, body, scope)).collect();
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Local(id) => match scope.positions.get(id) {
                Some((position, _)) => expr.kind = literal(*position),
                None => renamed(id),
            },
            ExprKind::TypeName(_) => expr.kind = ExprKind::Literal(Literal::Str(self.name.to_string())),
            ExprKind::PartName(id) => expr.kind = ExprKind::Literal(Literal::Str(scope.positions[id].1.clone())),
            ExprKind::Size(ty) if self.is_whole(ty) => expr.kind = literal(self.shape.rounds().len()),
            // `T.values(x)`
            ExprKind::Access(AccessOp::Share, inner) if self.is_whole(&inner.ty) && !self.is_whole(&expr.ty) => {
                self.expr(inner, scope);
                let items = self.shape.rounds().into_iter().map(|(name, ty)| {
                    let kind = ExprKind::Field(inner.clone(), name);
                    share(Expr { kind, ty, span: expr.span.clone() })
                });
                expr.kind = ExprKind::Tuple(items.collect());
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Index(object, index) if self.is_whole(&object.ty) => {
                self.expr(object, scope);
                let ExprKind::Local(id) = &index.kind else { unreachable!("{:?}", index) };
                let name = scope.positions[id].1.clone();
                let object = std::mem::replace(object, Box::new(nothing(&expr.span)));
                expr.kind = ExprKind::Field(object, name);
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Closure(closure) | ExprKind::Fixed(closure) => {
                let mut inner = Scope { args: scope.args.clone(), positions: HashMap::new(), renamed: HashMap::new() };
                closure.captures.retain_mut(|capture| {
                    if let ExprKind::Local(id) = &capture.place.kind {
                        if let Some(position) = scope.positions.get(id) {
                            inner.positions.insert(capture.id, position.clone());
                            return false;
                        }
                    }
                    self.expr(&mut capture.place, scope);
                    true
                });
                let mut writer = Writer::new(&closure.body.locals, &inner, self.whole, self.shape, self.name);
                writer.expr(&mut closure.body.value, &inner);
                closure.body.locals = writer.locals;
                closure.result = closure.result.subst(&scope.args);
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Let(id, _) | ExprKind::For(id, ..) => renamed(id),
            ExprKind::Destructure(pattern, ..) => pattern.variables(&mut |id| renamed(id)),
            _ => {}
        }
        expr.own_types(&mut |ty| *ty = ty.subst(&scope.args));
        expr.children_mut(&mut |child| self.expr(child, scope));
    }
}

fn nothing(span: &Span) -> Expr {
    Expr { kind: ExprKind::Error, ty: Ty::Error, span: span.clone() }
}

/// `x.share`
fn share(value: Expr) -> Expr {
    Expr { ty: value.ty.unheld().clone(), span: value.span.clone(), kind: ExprKind::Access(AccessOp::Share, Box::new(value)) }
}

/// For `each variant(values)`, also behind a `ref`: the variable for the variant, the type parameter for its values, whether the variable was there before,
/// and the one for its values.
pub fn each(pattern: &Pattern) -> Option<(LocalId, usize, bool, Option<LocalId>)> {
    match pattern {
        Pattern::Each { variant, part: Ty::Param(part), is_same, values } => Some((*variant, part.index, *is_same, *values)),
        Pattern::Held(_, inner) => each(inner),
        _ => None,
    }
}

fn replaced(pattern: &Pattern, by: Pattern) -> Pattern {
    match pattern {
        Pattern::Held(hold, inner) => Pattern::Held(*hold, Box::new(replaced(inner, by))),
        _ => by,
    }
}
