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
use crate::ast::{AccessOp, BinaryOp, Literal, PartsKind};
use crate::diagnostics::{Diagnostic, Span};
use std::collections::{HashMap, HashSet};
use std::cell::RefCell;
use std::rc::Rc;

/// All fields of a type in the order of its definition, as they are seen in this module.
pub fn fields_of(infer: &Infer, ty: &Ty) -> Vec<(String, Ty)> {
    let facts = infer.facts(ty);
    let order = facts.named.first().map_or(Vec::new(), |(id, ..)| infer.env.field_order(*id));
    let place = |name: &String| order.iter().position(|other| other == name).unwrap_or(order.len());
    let mut fields: Vec<(String, Ty)> = facts.fields.into_iter().collect();
    fields.sort_by_key(|(name, _)| place(name));
    fields
}

/// The same, but for a tuple, these are its values with their positions.
pub fn parts_of(infer: &Infer, ty: &Ty) -> Vec<(String, Ty)> {
    match ty {
        Ty::Tuple(items) => items.iter().enumerate().map(|(position, ty)| (position.to_string(), ty.clone())).collect(),
        _ => fields_of(infer, ty),
    }
}

/// All variants of an enum, with the types of their values.
pub fn variants_of(infer: &Infer, ty: &Ty) -> Vec<(String, Vec<Ty>)> {
    let Some((id, args)) = infer.as_enum(ty) else { return Vec::new() };
    let variants = infer.env.variants(id).unwrap_or_default().iter();
    variants.map(|variant| (variant.name.clone(), variant.values.iter().map(|value| value.subst(&args)).collect())).collect()
}

/// A reference to this variable.
pub fn lent(value: Expr) -> Expr {
    if let Ty::Held(..) = value.ty {
        return value;
    }
    let (ty, span) = (Ty::held(Hold::Ref, value.ty.clone()), value.span.clone());
    Expr { kind: ExprKind::Access(AccessOp::Ref, Box::new(value)), ty, span }
}

/// A `Field[ty]`, which only the compiler makes.
pub fn field_value(env: &Env, ty: &Ty, position: usize, name: &str, span: &Span) -> Expr {
    let mut value = about(field_type(env, ty), position, name, span);
    let infer = Infer::new(env, &[]);
    let has_default = infer.facts(ty).fields.get(name).map_or(false, |field| default_of(&infer, ty, name, field, span).is_some());
    if let ExprKind::Record(parts) = &mut value.kind {
        let kind = ExprKind::Literal(Literal::Bool(has_default));
        parts.push(("hasDefault".to_string(), Expr { kind, ty: Ty::Prim(Prim::Bool), span: span.clone() }));
    }
    value
}

pub fn variant_value(env: &Env, ty: &Ty, position: usize, name: &str, span: &Span) -> Expr {
    about(variant_type(env, ty), position, name, span)
}

fn about(ty: Ty, position: usize, name: &str, span: &Span) -> Expr {
    let string = Expr { kind: ExprKind::Literal(Literal::Str(name.to_string())), ty: Ty::Prim(Prim::String), span: span.clone() };
    let number = Expr { kind: ExprKind::Literal(Literal::Nat(position as u64)), ty: Ty::Prim(Prim::Int(32, true)), span: span.clone() };
    let nothing = Expr { kind: ExprKind::Block(Vec::new()), ty: Ty::unit(), span: span.clone() };
    let parts = [("name", string), ("position", number), ("of_compiler", nothing)];
    let record = ExprKind::Record(parts.into_iter().map(|(name, value)| (name.to_string(), value)).collect());
    Expr { kind: record, ty, span: span.clone() }
}

pub fn field_type(env: &Env, ty: &Ty) -> Ty {
    env.prelude_type("Field").map_or(Ty::Error, |id| Ty::Named(id, vec![ty.clone()]))
}

pub fn variant_type(env: &Env, ty: &Ty) -> Ty {
    env.prelude_type("Variant").map_or(Ty::Error, |id| Ty::Named(id, vec![ty.clone()]))
}

fn all_variants(env: &Env, ty: &Ty, variants: &[(String, Vec<Ty>)], span: &Span) -> ExprKind {
    ExprKind::List(variants.iter().enumerate().map(|(position, (name, _))| variant_value(env, ty, position, name, span)).collect())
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

/// The value of a field that nobody has given one.
pub fn default_of(infer: &Infer, ty: &Ty, name: &str, field: &Ty, span: &Span) -> Option<Expr> {
    let (symbol, args) = infer.default(ty, name)?;
    let (kind, found) = match symbol {
        Symbol::Const(id) => (ExprKind::Const(id), infer.env.const_(id).ty.clone()),
        Symbol::Func(id) => (ExprKind::Call(Callee::Func(id, args.clone()), Vec::new()), infer.env.func(id).result.subst(&args)),
        _ => return None,
    };
    // Another type can have added something to the field, which the default does not have.
    (infer.resolve(&found) == infer.resolve(field)).then(|| Expr { kind, ty: found, span: span.clone() })
}

/// `field.default`, if the compiler knows which field it is.
pub fn default_option(infer: &Infer, ty: &Ty, name: &str, field: &Ty, span: &Span) -> Option<Expr> {
    let option = infer.env.prelude_type("Option")?;
    let found = default_of(infer, ty, name, field, span);
    let shown = if found.is_some() { "Some" } else { "None" };
    let index = infer.env.variants(option)?.iter().position(|variant| variant.name == shown)?;
    let kind = ExprKind::Variant(index, found.into_iter().collect());
    Some(Expr { kind, ty: Ty::Named(option, vec![field.clone()]), span: span.clone() })
}

/// Whether anything needs the value of this variable.
pub fn is_used(expr: &Expr, id: LocalId) -> bool {
    let mut found = matches!(expr.kind, ExprKind::Local(other) if other == id);
    expr.children(&mut |child| found = found || is_used(child, id));
    found
}

/// Replace `Person.fields` and `Person.name` by their values, once all types are known. `T` of what is offered stays.
pub fn fill(infer: &Infer, body: &mut Body) {
    body.visit(&mut |_| {}, &mut |expr| match &expr.kind {
        ExprKind::Fields(ty) if !matches!(ty, Ty::Param(_)) => expr.kind = all_fields(infer.env, ty, &parts_of(infer, ty), &expr.span),
        ExprKind::Variants(ty) if !matches!(ty, Ty::Param(_)) => expr.kind = all_variants(infer.env, ty, &variants_of(infer, ty), &expr.span),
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
        let Made { offer, args } = &from;
        let written = env.func(*offer);
        // For whoever calls this, it comes from the line that asks for it.
        let params = written.params.iter().map(|param| ParamDef { ty: param.ty.subst(args), span: span.clone(), ..param.clone() }).collect();
        let new = FuncDef {
            hides: Vec::new(),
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
            rest: None,
            defaults: Default::default(),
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
    let mut problems = Vec::new();
    let mut fitting = Vec::new();
    for offer in offers {
        match fits(env, id.module, def, offer) {
            Ok(args) => fitting.push(Made { offer, args }),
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
    let Some((kind, bound)) = &of.generics[whole].parts else { return Ok(args) };
    let bound = bound.subst(&args);
    let (fields, variants) = (fields_of(&infer, &def.target), variants_of(&infer, &def.target));
    let has = match (fields.is_empty(), variants.is_empty()) {
        (true, true) => return Err((0, format!("`{}` has no fields or variants, so `{}` offers no `{}` for it. Write it yourself", target, trait_, name))),
        (true, false) => "variants and no fields",
        (false, true) => "fields and no variants",
        (false, false) => "both fields and variants",
    };
    if fields.is_empty() || !variants.is_empty() {
        if *kind == PartsKind::Fields {
            return Err((0, format!("`{}` has {}, and `{}` only offers `{}` to types with fields. Write it yourself", target, has, trait_, name)));
        }
    }
    if *kind == PartsKind::Variants {
        if !fields.is_empty() || variants.is_empty() {
            return Err((0, format!("`{}` has {}, and `{}` only offers `{}` to types with variants. Write it yourself", target, has, trait_, name)));
        }
        // Its values become those of the enum wherever something looks at the variants.
        if let Some((id, _)) = infer.as_enum(&def.target).filter(|(id, _)| def.target.head() != Some(Head::Named(*id))) {
            let base = &env.type_(id).name;
            return Err((2, format!("`{}` is a `{}`, and uses what that has. Write `def {} & {1}`, or `{}` yourself", target, base, trait_, name)));
        }
        for (variant, values) in &variants {
            for ty in values {
                part_fits(&mut infer, &format!("`{}` has a", variant), ty, &bound, name)?;
            }
        }
        return Ok(args);
    }
    let seen = Infer::seen_from(env, &def.generics, module).facts(&def.target).fields;
    for (field, ty) in &fields {
        if !seen.contains_key(field) {
            return Err((2, format!("`{}` is private to another module, so write `{}` yourself", field, name)));
        }
        part_fits(&mut infer, &format!("`{}` is", field), ty, &bound, name)?;
    }
    Ok(args)
}

/// Whether a field, or a value of a variant, has what is needed. `what` is how a message starts.
fn part_fits(infer: &mut Infer, what: &str, ty: &Ty, bound: &Bound, method: &str) -> Result<(), (usize, String)> {
    let env = infer.env;
    if ty.has_error() {
        return Ok(());
    }
    for trait_ in &bound.traits {
        if infer.implementation(ty, trait_).is_err() {
            let needed = env.show_trait(trait_);
            let hint = match ty {
                Ty::Param(param) => format!("Write `for {}: {}`", param.name, needed),
                _ => format!("Without that, write `{}` yourself", method),
            };
            return Err((2, format!("{} `{}`, which does not implement `{}`. {}", what, env.show(ty), needed, hint)));
        }
    }
    match infer.unsatisfied(ty, bound) {
        Some(problem) => Err((2, format!("{} `{}`: {}", what, env.show(ty), problem))),
        None => Ok(()),
    }
}

/// Whether a type could take everything that this trait needs. How it can be implemented is said in errors.
pub fn could_take(env: &Env, generics: &[GenericParam], trait_: &TraitRef, ty: &Ty) -> bool {
    let has_offer = |member: &TraitMember| env.offers.get(&trait_.id).into_iter().flatten().any(|id| {
        let func = env.func(*id);
        let Owner::Impl(of) = func.owner else { return false };
        let of = env.impl_(of);
        let infer = Infer::new(env, generics);
        let kind = of.offered_to.and_then(|whole| of.generics[whole].parts.as_ref()).map(|(kind, _)| *kind);
        func.name == member.name && match kind {
            Some(PartsKind::Fields) => !fields_of(&infer, ty).is_empty(),
            Some(PartsKind::Variants) => infer.as_enum(ty).is_some(),
            _ => true,
        }
    });
    let members = &env.trait_(trait_.id).members;
    !members.is_empty() && members.iter().all(has_offer)
}

/// What the type of the field in a loop is called in messages.
pub fn part_name(variable: &str) -> String {
    format!("type of {}", variable)
}

/// The same for all values of a variant.
pub fn values_name(variable: &str) -> String {
    format!("values of {}", variable)
}

pub fn is_values_name(name: &str) -> bool {
    name.starts_with("values of ")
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
            // For a variant, there are two of them.
            inside.extend([part.index, part.index + 1].into_iter().filter(|index| *index == part.index || is_values_name(&part.name)));
            let count = 1 + is_values_name(&part.name) as usize;
            find(body, own, inside, found);
            inside.truncate(inside.len() - count);
            return;
        }
        if let ExprKind::Match(value, arms) = &expr.kind {
            find(value, own, inside, found);
            for (pattern, body) in arms {
                let part = first_variant(pattern).map(|(_, part)| part);
                let before = inside.len();
                inside.extend(part.iter().flat_map(|part| [*part, *part + 1]));
                find(body, own, inside, found);
                inside.truncate(before);
            }
        } else {
            // First what is inside, since that is a smaller place.
            expr.children(&mut |child| find(child, own, inside, found));
        }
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

/// The body for one type, where `args` is what the type parameters of the function stand for. There are `extra` ones that were added in the body.
/// `whole` is the one for the type with these parts.
pub fn write_out(env: &Env, generics: &[GenericParam], whole: usize, body: &Body, args: &[Ty], extra: usize) -> Body {
    let mut value = body.value.clone();
    let ty = &args[whole];
    let infer = Infer::new(env, generics);
    let parts = Whole::of(&infer, ty);
    // Outside of its loop, nothing has the type of a field, except for variables that are not used any more.
    let args = args.iter().cloned().chain((0..extra).map(|_| Ty::unit())).collect();
    let scope = Scope { args, wholes: HashMap::from([(whole, Rc::new(parts))]), known: HashMap::new(), renamed: HashMap::new(), values: HashMap::new() };
    let constants = Constants { before: &body.fixed, written: RefCell::default() };
    let mut writer = Writer::new(env, &body.locals, &constants, &scope);
    writer.expr(&mut value, &scope);
    let locals = writer.locals;
    let fixed = constants.written.into_inner().found;
    let mut body = Body { locals, value, fixed, gives: Gives::new(), spreads: body.spreads.clone(), hidden: body.hidden.clone(), yields: body.yields.clone(), index: None };
    if !generics.is_empty() {
        body.fixed.iter_mut().for_each(|closure| without_params(env, closure, generics.len()));
    }
    body
}

/// What is written once for all tuples or records, for one of this shape: the function, with a type parameter for each value, and its body.
pub fn for_shape(env: &Env, id: FuncId, body: &Body, shape: &PartsShape) -> (FuncDef, Body) {
    let written = env.func(id);
    let whole = env.any_shape(id).expect("it is for all of them");
    let length = shape.len();
    let args = (0..written.generics.len()).map(|index| match index {
        _ if index == whole => shape.with((0..length).map(|value| Ty::Param(Param { index: whole + value, name: name_of(value), is_function: false, can_borrow: false })).collect()),
        _ => Ty::Param(Param { index: if index < whole { index } else { index + length - 1 }, name: written.generics[index].name.clone(), is_function: false, can_borrow: false }),
    });
    let args: Vec<Ty> = args.collect();
    let mut generics = Vec::new();
    for (index, param) in written.generics.iter().enumerate() {
        match param.parts.as_ref().filter(|_| index == whole) {
            Some((_, bound)) => {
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
    let body = write_out(env, &generics, whole, body, &args, last - written.generics.len());
    let params = written.params.iter().map(|param| ParamDef { ty: param.ty.subst(&args), ..param.clone() }).collect();
    let def = FuncDef { generics, params, result: written.result.subst(&args), rest: None, ..written.clone() };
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
        ExprKind::Call(Callee::TraitMember { ty, trait_, args, .. }, _) => can_leave_out &= !is_open(ty) && !trait_.args.iter().chain(args).any(is_open),
        _ => {}
    });
    if can_leave_out {
        let args = vec![Ty::unit(); params];
        let mut replace = |ty: &mut Ty| *ty = ty.subst(&args);
        closure.body.value.visit(&mut replace, &mut |_| {});
        closure.body.locals.iter_mut().for_each(|local| replace(&mut local.ty));
    }
}

/// A type whose parts are written out.
struct Whole {
    ty: Ty,
    /// For a tuple, the names are the positions.
    fields: Vec<(String, Ty)>,
    variants: Vec<(String, Vec<Ty>)>,
    enum_: Option<TypeId>,
}

impl Whole {
    fn of(infer: &Infer, ty: &Ty) -> Self {
        Whole { ty: ty.clone(), fields: parts_of(infer, ty), variants: variants_of(infer, ty), enum_: infer.as_enum(ty).map(|(id, _)| id) }
    }
}

#[derive(Clone)]
struct Scope {
    args: Vec<Ty>,
    /// What the type parameters for types with parts stand for: the type that asks, and the tuple of values of each variant around this.
    wholes: HashMap<usize, Rc<Whole>>,
    /// The variables for fields and variants, with the position and name of the current one.
    known: HashMap<LocalId, (usize, String)>,
    /// Each time that the body of a loop is written, its variables are others.
    renamed: HashMap<LocalId, LocalId>,
    /// The variables that `*values` stands for.
    values: HashMap<LocalId, Vec<LocalId>>,
}

/// The variable for the variant if this arm is there for each of them, and the type parameter for the values.
fn first_variant(pattern: &Pattern) -> Option<(LocalId, usize)> {
    match pattern {
        Pattern::Each { variant, part: Ty::Param(part), is_first: true, .. } => Some((*variant, part.index)),
        Pattern::Held(_, inner) | Pattern::Part(_, inner) | Pattern::Several { inner, .. } => first_variant(inner),
        Pattern::Tuple(values) | Pattern::Variant { values, .. } | Pattern::Or(values) => values.iter().find_map(first_variant),
        Pattern::Fields { fields, .. } => fields.iter().find_map(|(_, value)| first_variant(value)),
        _ => None,
    }
}

struct Writer<'a> {
    env: &'a Env,
    before: &'a [Local],
    locals: Vec<Local>,
    constants: &'a Constants<'a>,
}

/// What the compiler computes. That is written once for each variant that it needs, with the position and name of that.
struct Constants<'a> {
    before: &'a [Closure],
    written: RefCell<Written>,
}

#[derive(Default)]
struct Written {
    found: Vec<Closure>,
    numbers: HashMap<(usize, Vec<(usize, String)>), usize>,
}

impl<'a> Writer<'a> {
    fn new(env: &'a Env, before: &'a [Local], constants: &'a Constants<'a>, scope: &Scope) -> Self {
        let locals = before.iter().map(|local| Local { ty: local.ty.subst(&scope.args), ..local.clone() }).collect();
        Writer { env, before, locals, constants }
    }

    /// What this type is, if its parts are written out.
    fn whole(&self, ty: &Ty, scope: &Scope) -> Option<Rc<Whole>> {
        match ty.unheld() {
            Ty::Param(param) => scope.wholes.get(&param.index).cloned(),
            _ => None,
        }
    }

    /// The type that this variable for a field or variant belongs to.
    fn owner(&self, id: LocalId, scope: &Scope) -> Rc<Whole> {
        let Ty::Named(_, args) = self.before[id].ty.unheld() else { unreachable!("{:?}", self.before[id]) };
        self.whole(&args[0], scope).expect("its parts are written out")
    }

    /// From here on, the variable stands for this variant, and the type parameters for tuples with its values.
    fn enter(&self, scope: &mut Scope, variant: LocalId, part: usize, owner: &Whole, position: usize) {
        let (name, values) = &owner.variants[position];
        let lent = values.iter().map(|ty| if let Ty::Held(..) = ty { ty.clone() } else { Ty::held(Hold::Ref, ty.clone()) }).collect();
        let infer = Infer::new(self.env, &[]);
        for (index, ty) in [(part, Ty::Tuple(lent)), (part + 1, Ty::Tuple(values.clone()))] {
            scope.wholes.insert(index, Rc::new(Whole::of(&infer, &ty)));
            scope.args[index] = ty;
        }
        scope.known.insert(variant, (position, name.clone()));
    }

    /// Whether this is the variable for a variant, and not for a field.
    fn is_variant(&self, id: LocalId) -> bool {
        matches!(self.before[id].ty.unheld(), Ty::Named(id, _) if self.env.prelude_type("Variant") == Some(*id))
    }

    /// What such a variable goes through, with the names, and its value for each.
    fn all(&self, id: LocalId, owner: &Whole) -> Vec<String> {
        match self.is_variant(id) {
            true => owner.variants.iter().map(|(name, _)| name.clone()).collect(),
            false => owner.fields.iter().map(|(name, _)| name.clone()).collect(),
        }
    }

    fn about(&self, id: LocalId, owner: &Whole, position: usize, name: &str, span: &Span) -> Expr {
        match self.is_variant(id) {
            true => variant_value(self.env, &owner.ty, position, name, span),
            false => field_value(self.env, &owner.ty, position, name, span),
        }
    }

    /// The arm for each variant, or only one.
    fn arms(&mut self, pattern: Pattern, body: Expr, scope: &Scope) -> Vec<(Pattern, Expr)> {
        let Some((variant, part)) = first_variant(&pattern) else { return vec![self.arm(pattern, body, scope, None)] };
        let owner = self.owner(variant, scope);
        let mut inside = HashSet::new();
        variables(&body, &mut inside);
        let mut bound = Vec::new();
        super::borrows::bound(&pattern, &mut bound);
        inside.extend(bound);
        let mut inside: Vec<LocalId> = inside.into_iter().collect();
        inside.sort();
        let rounds = (0..owner.variants.len()).map(|position| {
            let mut scope = scope.clone();
            self.enter(&mut scope, variant, part, &owner, position);
            for id in &inside {
                scope.renamed.insert(*id, self.locals.len());
                self.locals.push(Local { ty: self.before[*id].ty.subst(&scope.args), ..self.before[*id].clone() });
            }
            self.arm(pattern.clone(), body.clone(), &scope, Some(variant))
        });
        rounds.collect()
    }

    fn arm(&mut self, mut pattern: Pattern, mut body: Expr, scope: &Scope, variant: Option<LocalId>) -> (Pattern, Expr) {
        let mut scope = scope.clone();
        let span = body.span.clone();
        let mut tuples = Vec::new();
        self.pattern(&mut pattern, &mut scope, &mut tuples);
        self.expr(&mut body, &scope);
        let mut start = Vec::new();
        if let Some(variant) = variant {
            let owner = self.owner(variant, &scope);
            let (position, name) = &scope.known[&variant];
            start.push((scope.renamed[&variant], variant_value(self.env, &owner.ty, *position, name, &span)));
        }
        // What only looks at one value after another needs no tuple.
        for id in tuples {
            let own = scope.renamed.get(&id).copied().unwrap_or(id);
            let items: Vec<Expr> = scope.values[&id].iter().map(|value| self.lent(*value, &span)).collect();
            let ty = Ty::Tuple(items.iter().map(|item| item.ty.clone()).collect());
            start.push((own, Expr { kind: ExprKind::Tuple(items), ty, span: span.clone() }));
        }
        let mut items: Vec<Expr> = Vec::new();
        for (id, value) in start.into_iter().filter(|(id, _)| is_used(&body, *id)) {
            self.locals[id].ty = value.ty.clone();
            items.push(Expr { kind: ExprKind::Let(id, Box::new(value)), ty: Ty::unit(), span: span.clone() });
        }
        if !items.is_empty() {
            let ty = body.ty.clone();
            items.push(body);
            body = Expr { kind: ExprKind::Block(items), ty, span };
        }
        (pattern, body)
    }

    fn lent(&self, id: LocalId, span: &Span) -> Expr {
        lent(Expr { kind: ExprKind::Local(id), ty: self.locals[id].ty.clone(), span: span.clone() })
    }

    /// The new number of a constant for these variants.
    fn constant(&self, number: usize, variants: Vec<(usize, String)>, scope: &Scope) -> usize {
        let key = (number, variants);
        if let Some(number) = self.constants.written.borrow().numbers.get(&key) {
            return *number;
        }
        let mut closure = self.constants.before[number].clone();
        let known = closure.captures.iter().zip(&key.1).map(|(capture, known)| (capture.id, known.clone())).collect();
        let inner = Scope { known, renamed: HashMap::new(), values: HashMap::new(), ..scope.clone() };
        let locals = std::mem::take(&mut closure.body.locals);
        let mut writer = Writer::new(self.env, &locals, self.constants, &inner);
        writer.expr(&mut closure.body.value, &inner);
        // There is no function around it, so it makes the variables that it still needs.
        let span = closure.body.value.span.clone();
        let mut items = Vec::new();
        for capture in closure.captures.drain(..).filter(|capture| is_used(&closure.body.value, capture.id)) {
            let (position, name) = &inner.known[&capture.id];
            let value = writer.about(capture.id, &writer.owner(capture.id, &inner), *position, name, &span);
            let local = &mut writer.locals[capture.id];
            (local.ty, local.is_param, local.is_captured) = (value.ty.clone(), false, false);
            items.push(Expr { kind: ExprKind::Let(capture.id, Box::new(value)), ty: Ty::unit(), span: span.clone() });
        }
        closure.body.locals = writer.locals;
        if !items.is_empty() {
            let ty = closure.body.value.ty.clone();
            items.push(std::mem::replace(&mut closure.body.value, nothing(&span)));
            closure.body.value = Expr { kind: ExprKind::Block(items), ty, span };
        }
        closure.result = closure.result.subst(&scope.args);
        let mut written = self.constants.written.borrow_mut();
        written.found.push(closure);
        let new = written.found.len() - 1;
        written.numbers.insert(key, new);
        new
    }

    /// `tuples` gets the variables that stand for all values of a variant.
    fn pattern(&mut self, pattern: &mut Pattern, scope: &mut Scope, tuples: &mut Vec<LocalId>) {
        match pattern {
            Pattern::Each { variant, values, .. } => {
                let owner = self.owner(*variant, scope);
                let index = scope.known[variant].0;
                let patterns = owner.variants[index].1.iter().enumerate().map(|(position, ty)| {
                    let Some(all) = values else { return Pattern::Any };
                    let name = format!("{}.{}", self.before[*all].name, position);
                    let all = scope.values.entry(*all).or_default();
                    if position == 0 {
                        all.clear();
                    }
                    all.push(self.locals.len());
                    let id = self.locals.len();
                    self.locals.push(Local { name, ty: ty.clone(), ..self.before[values.expect("it was just looked at")].clone() });
                    Pattern::Bind(id)
                });
                let patterns = patterns.collect();
                if let Some(all) = values {
                    scope.values.entry(*all).or_default();
                    tuples.push(*all);
                }
                *pattern = Pattern::Variant { of: Cases::Enum(owner.enum_.expect("it has variants")), index, values: patterns };
            }
            Pattern::Bind(id) => *id = scope.renamed.get(id).copied().unwrap_or(*id),
            Pattern::Held(_, inner) => self.pattern(inner, scope, tuples),
            Pattern::Part(ty, inner) => {
                *ty = ty.subst(&scope.args);
                self.pattern(inner, scope, tuples);
            }
            Pattern::Several { of, part, inner } => {
                of.iter_mut().for_each(|ty| *ty = ty.subst(&scope.args));
                *part = part.subst(&scope.args);
                self.pattern(inner, scope, tuples);
            }
            Pattern::Tuple(values) | Pattern::Or(values) => values.iter_mut().for_each(|value| self.pattern(value, scope, tuples)),
            Pattern::Fields { of, fields, .. } => {
                *of = of.subst(&scope.args);
                fields.iter_mut().for_each(|(_, value)| self.pattern(value, scope, tuples));
            }
            Pattern::Variant { of, values, .. } => {
                if let Cases::Union(types) = of {
                    types.iter_mut().for_each(|ty| *ty = ty.subst(&scope.args));
                }
                values.iter_mut().for_each(|value| self.pattern(value, scope, tuples));
            }
            Pattern::Any | Pattern::Is(_) => {}
        }
    }

    /// The body of a loop once more, with variables of its own.
    fn round(&mut self, body: &Expr, scope: &Scope, field: LocalId, position: usize, name: &str, others: &[LocalId]) -> (Expr, Scope) {
        let mut inside = HashSet::new();
        variables(body, &mut inside);
        inside.extend(others);
        let mut inside: Vec<LocalId> = inside.into_iter().collect();
        inside.sort();
        let mut scope = scope.clone();
        scope.known.insert(field, (position, name.to_string()));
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
            ExprKind::For(id, values, body) if self.before[*id].part.is_some() && matches!(&values.kind, ExprKind::Fields(ty) | ExprKind::Variants(ty) if self.whole(ty, scope).is_some()) => {
                let whole = self.owner(*id, scope);
                let rounds = self.all(*id, &whole).into_iter().enumerate().map(|(position, name)| {
                    let (round, scope) = self.round(body, scope, *id, position, &name, &[*id]);
                    let own = scope.renamed[id];
                    let value = self.about(*id, &whole, position, &name, &values.span);
                    self.locals[own].ty = value.ty.clone();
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
                let whole = self.owner(*field, scope);
                if let Some((position, _)) = scope.known.get(field) {
                    let mut scope = scope.clone();
                    match self.is_variant(*field) {
                        true => self.enter(&mut scope, *field, part.index, &whole, *position),
                        false => scope.args[part.index] = whole.fields[*position].1.clone(),
                    }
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
                for (position, name) in self.all(*field, &whole).into_iter().enumerate().rev() {
                    let again = Expr { kind: ExprKind::PerField { field: *field, part: Ty::Param(part.clone()), body: body.clone() }, ty: Ty::unit(), span: expr.span.clone() };
                    let (round, _) = self.round(&again, scope, *field, position, &name, &[]);
                    chosen = Some(match chosen {
                        None => block(vec![round], &expr.span),
                        Some(others) => {
                            let span = expr.span.clone();
                            let field = Expr { kind: ExprKind::Local(own), ty: self.about(*field, &whole, position, &name, &span).ty, span: span.clone() };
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
            // `T(const for field in T.fields: field = ...)`
            ExprKind::Build { field, variant, value } => {
                let whole = self.owner(*field, scope);
                let mut values = Vec::new();
                for (position, (name, _)) in whole.fields.iter().enumerate() {
                    let (round, inside) = self.round(value, scope, *field, position, name, &[*field]);
                    let own = inside.renamed[field];
                    if !is_used(&round, own) {
                        values.push(round);
                        continue;
                    }
                    let start = self.about(*field, &whole, position, name, &value.span);
                    self.locals[own].ty = start.ty.clone();
                    let start = Expr { kind: ExprKind::Let(own, Box::new(start)), ty: Ty::unit(), span: value.span.clone() };
                    let (ty, span) = (round.ty.clone(), round.span.clone());
                    values.push(Expr { kind: ExprKind::Block(vec![start, round]), ty, span });
                }
                expr.kind = match (variant, &whole.ty) {
                    (Some(variant), _) => ExprKind::Variant(scope.known[variant].0, values),
                    (None, Ty::Tuple(_)) => ExprKind::Tuple(values),
                    (None, _) => ExprKind::Record(whole.fields.iter().map(|(name, _)| name.clone()).zip(values).collect()),
                };
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Match(value, arms) => {
                self.expr(value, scope);
                *arms = std::mem::take(arms).into_iter().flat_map(|(pattern, body)| self.arms(pattern, body, scope)).collect();
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Fields(ty) | ExprKind::Variants(ty) | ExprKind::TypeName(ty) => {
                if let Some(whole) = self.whole(ty, scope) {
                    expr.kind = match expr.kind {
                        ExprKind::Fields(_) => all_fields(self.env, &whole.ty, &whole.fields, &expr.span),
                        ExprKind::Variants(_) => all_variants(self.env, &whole.ty, &whole.variants, &expr.span),
                        _ => ExprKind::Literal(Literal::Str(self.env.head_name(&whole.ty))),
                    };
                    expr.ty = expr.ty.subst(&scope.args);
                    return;
                }
            }
            ExprKind::Field(object, what) if matches!(&object.kind, ExprKind::Local(id) if scope.known.contains_key(id)) => {
                let ExprKind::Local(id) = &object.kind else { unreachable!("it was just looked at") };
                let (position, name) = &scope.known[id];
                match about_field(what, *position, name) {
                    Some(kind) => expr.kind = kind,
                    None => self.expr(object, scope),
                }
                return;
            }
            ExprKind::Default(field) => {
                let ExprKind::Local(id) = &field.kind else { unreachable!("{:?}", field) };
                let whole = self.owner(*id, scope);
                let (name, ty) = &whole.fields[scope.known[id].0];
                *expr = default_option(&Infer::new(self.env, &[]), &whole.ty, name, ty, &expr.span).expect("there is an `Option`");
                return;
            }
            // `field.of(x)`
            ExprKind::Index(object, index) if self.whole(&object.ty, scope).is_some() => {
                let ExprKind::Local(id) = &index.kind else { unreachable!("{:?}", index) };
                let (position, name) = scope.known[id].clone();
                if let ExprKind::Local(values) = &object.kind {
                    if let Some(values) = scope.values.get(values) {
                        *expr = self.lent(values[position], &expr.span);
                        return;
                    }
                }
                self.expr(object, scope);
                let object = std::mem::replace(object, Box::new(nothing(&expr.span)));
                expr.kind = ExprKind::Field(object, name);
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Fixed(number, variants) => {
                let variants = variants.iter().map(|variant| match &variant.kind {
                    ExprKind::Local(id) => scope.known[id].clone(),
                    other => unreachable!("{:?}", other),
                });
                *number = self.constant(*number, variants.collect(), scope);
                expr.kind = ExprKind::Fixed(*number, Vec::new());
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Closure(closure) => {
                let mut inner = Scope { known: HashMap::new(), renamed: HashMap::new(), values: HashMap::new(), ..scope.clone() };
                for capture in &mut closure.captures {
                    if let ExprKind::Local(id) = &capture.place.kind {
                        inner.known.extend(scope.known.get(id).map(|known| (capture.id, known.clone())));
                    }
                    self.expr(&mut capture.place, scope);
                }
                let mut writer = Writer::new(self.env, &closure.body.locals, self.constants, &inner);
                writer.expr(&mut closure.body.value, &inner);
                closure.body.locals = writer.locals;
                // What is known about a field is written into it.
                let Closure { captures, body, .. } = &mut **closure;
                captures.retain(|capture| !inner.known.contains_key(&capture.id) || is_used(&body.value, capture.id));
                closure.result = closure.result.subst(&scope.args);
                expr.ty = expr.ty.subst(&scope.args);
                return;
            }
            ExprKind::Local(id) | ExprKind::Let(id, _) | ExprKind::For(id, ..) => renamed(id),
            ExprKind::Destructure(pattern, ..) => pattern.variables(&mut |id| renamed(id)),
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
