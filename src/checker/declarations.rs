//! Step 4: check the signatures of a module, and that its implementations are complete.

use super::infer::{needed_by, Infer};
use super::permissions::{copyable, is_mut, passing, Passing};
use super::types::*;
use crate::diagnostics::{Diagnostic, Note, Span};

pub fn check(env: &Env, module: usize) -> Vec<Diagnostic> {
    let interface = &env.modules[module];
    let mut errors = Vec::new();
    let mut claims = |generics: &[GenericParam], claims: &Claims| {
        let problems = Infer::new(env, generics).check_claims(claims);
        errors.extend(problems.into_iter().map(|(message, span)| Diagnostic::new(message, span)));
    };
    for def in &interface.types {
        claims(&def.generics, &def.claims);
    }
    for def in &interface.traits {
        claims(&def.generics, &def.claims);
        for member in def.members.iter().filter(|member| !member.generics.is_empty()) {
            claims(&[&def.generics[..], &member.generics].concat(), &member.claims);
        }
    }
    for def in &interface.consts {
        claims(&[], &def.claims);
    }
    for def in &interface.funcs {
        claims(&def.generics, &def.claims);
    }
    for def in &interface.impls {
        claims(&def.generics, &def.claims);
    }
    for (index, def) in interface.impls.iter().enumerate() {
        let id = ImplId { module, index };
        implementation(env, id, def, &mut errors);
        errors.extend(can_be_copied(env, module, def));
    }
    for (index, def) in interface.types.iter().enumerate() {
        if let Some(reason) = moves_silently(env, TypeId { module, index }) {
            let message = format!("`{}` has to say `without copy`, because its values move: {}", def.name, reason);
            errors.push(Diagnostic::new(message, def.span.clone()));
        }
        errors.extend(two_defaults(env, TypeId { module, index }));
    }
    errors
}

/// With `def type C = A & B`, both can have a default for the same field.
fn two_defaults(env: &Env, id: TypeId) -> Option<Diagnostic> {
    let def = env.type_(id);
    let args: Vec<Ty> = def.generics.iter().enumerate().map(|(index, param)| Ty::Param(param.param(index))).collect();
    let infer = Infer::new(env, &def.generics);
    let ty = Ty::Named(id, args);
    let names = infer.facts(&ty).fields.into_keys();
    names.into_iter().find_map(|name| {
        let (first, other) = infer.two_defaults(&ty, &name)?;
        let message = format!("`{0}` has a default in `{1}` and in `{2}`. Add `{{{0}: ... = ...}}` to say which it is here", name, env.type_(first).name, env.type_(other).name);
        Some(Diagnostic::new(message, def.span.clone()))
    })
}

/// With `for T: type without copy`, a copy of a `T` would be a mistake, such as one of an iterator. A function that gets one only moves
/// the copy forward. That does not matter if the value itself never changes.
fn can_be_copied(env: &Env, module: usize, def: &ImplDef) -> Option<Diagnostic> {
    let trait_ = env.trait_(def.trait_.id);
    let changes = |id: &FuncId| {
        let func = env.func(*id);
        func.params.iter().any(|param| param.ty == def.target && passing(param) == Passing::Mut)
    };
    let args: Vec<Ty> = def.generics.iter().map(|param| if param.is_size { Ty::Size(1) } else { Ty::Prim(Prim::Bool) }).collect();
    let Ty::Named(id, _) = &def.target else { return None };
    if !trait_.without_copy || !def.methods.values().any(changes) || !copyable(env, &def.target.subst(&args)) {
        return None;
    }
    let name = &env.type_(*id).name;
    if id.module == module {
        let message = format!("`{}` has to say `without copy`, because `{}` asks for it. Otherwise, a function could change only a copy", name, trait_.name);
        let note = Note::within("it is implemented here", def.span.clone(), module);
        return Some(Diagnostic { notes: vec![note], ..Diagnostic::new(message, env.type_(*id).span.clone()) });
    }
    let message = format!("`{}` can only be implemented for types that are `without copy`, and `{}` is not", trait_.name, name);
    let note = Note::within("it is defined here", env.type_(*id).span.clone(), id.module);
    Some(Diagnostic { notes: vec![note], ..Diagnostic::new(message, def.span.clone()) })
}

/// Why values of a type move, if its definition does not say it. With type parameters, whatever they stand for decides,
/// so only the rest counts.
fn moves_silently(env: &Env, id: TypeId) -> Option<String> {
    let def = env.type_(id);
    if def.without_copy || matches!(def.body, TypeBody::Opaque) {
        return None;
    }
    let args: Vec<Ty> = def.generics.iter().map(|param| if param.is_size { Ty::Size(1) } else { Ty::Prim(Prim::Bool) }).collect();
    if copyable(env, &Ty::Named(id, args.clone())) {
        return None;
    }
    let moves = |ty: &&Ty| !copyable(env, &ty.subst(&args));
    let contains = |ty: &Ty| format!("it is a `{}`", env.show(ty));
    match &def.body {
        TypeBody::Enum(variants) => {
            let found = variants.iter().find_map(|variant| Some((variant, variant.values.iter().find(moves)?)));
            found.map(|(variant, ty)| format!("`{}` contains `{}`", variant.name, env.show(ty)))
        }
        TypeBody::Is(ty @ Ty::Meet(meet)) => {
            let field = meet.fields.iter().find(|(_, ty)| moves(ty));
            field.map(|(name, ty)| format!("`{}` is `{}`", name, env.show(ty))).or(Some(format!("it is based on `{}`", env.show(ty))))
        }
        TypeBody::Is(ty @ Ty::Named(..)) => Some(format!("it is based on `{}`", env.show(ty))),
        TypeBody::Is(ty) => Some(contains(ty)),
        TypeBody::Opaque => None,
    }
}

fn implementation(env: &Env, id: ImplId, def: &ImplDef, errors: &mut Vec<Diagnostic>) {
    let mut error = |message: String, span: &Span, notes: Vec<Note>| {
        errors.push(Diagnostic { notes, ..Diagnostic::new(message, span.clone()) })
    };
    let trait_ = env.trait_(def.trait_.id);
    let place = |note: &str, span: &Span| vec![Note::within(note, span.clone(), def.trait_.id.module)];
    let target = env.show(&def.target);
    let mut infer = Infer::new(env, &def.generics);
    let self_type = def.trait_.with(&def.target);

    if let Some(param) = trait_.generics.first() {
        if let Some(problem) = infer.unsatisfied(&def.target, &param.bound.subst(&self_type)) {
            error(needed_by(&problem, &trait_.name), &def.span, Vec::new());
        }
    }

    // Whoever uses the implementation has to be able to tell what its type parameters are.
    let mut known = vec![false; def.generics.len()];
    let mark = |known: &mut Vec<bool>, ty: &Ty| {
        ty.any(&mut |ty| {
            if let Ty::Param(param) = ty {
                known[param.index] = true;
            }
            false
        })
    };
    self_type.iter().for_each(|ty| {
        mark(&mut known, ty);
    });
    for _ in 0..def.generics.len() {
        for index in 0..def.generics.len() {
            if known[index] {
                let args = def.generics[index].bound.traits.iter().flat_map(|trait_| &trait_.args);
                args.for_each(|ty| {
                    mark(&mut known, ty);
                });
            }
        }
    }
    // The method has another type than that of the trait then, which is an error already.
    let is_refused = def.offered_to.is_some() && def.methods.is_empty();
    if let Some(index) = known.iter().enumerate().position(|(index, known)| !known && !def.generics[index].is_implicit && !is_refused) {
        let message = format!("nothing decides what `{}` is in this implementation", def.generics[index].name);
        error(message, &def.span, Vec::new());
    }

    let is_missing = |member: &&TraitMember| !def.methods.contains_key(&member.name);
    let first_missing = trait_.members.iter().find(is_missing);
    let missing: Vec<_> = trait_
        .members
        .iter()
        .filter(is_missing)
        .map(|member| format!("`{}`", member.name))
        .collect();
    // An offer has what it has, and types that take it write the others.
    if !missing.is_empty() && def.offered_to.is_none() && !env.refused.contains(&id) {
        let missing = missing.join(", ");
        error(format!("`{}` for `{}` is missing {}", trait_.name, target, missing), &def.span, first_missing.map_or(Vec::new(), |member| place("the trait asks for it here", &member.span)));
    }

    for (name, id) in &def.methods {
        let func = env.func(*id);
        let Some(member) = trait_.members.iter().find(|member| member.name == *name) else {
            error(
                format!(
                    "`{0}` is not a member of the trait `{1}`. End its block with `close {1}{2}` \
                     before defining other functions",
                    name,
                    trait_.name,
                    if def.offered_to.is_some() { String::new() } else { format!(" & {}", target) }
                ),
                &func.span,
                place(&format!("`{}` is defined here", trait_.name), &trait_.span),
            );
            continue;
        };
        let (shared, own) = func.generics.split_at(def.generics.len().min(func.generics.len()));
        // Its own bounds can say more about what borrows.
        let plain = |all: &[GenericParam]| all.iter().map(|param| GenericParam { can_borrow: false, ..param.clone() }).collect::<Vec<_>>();
        if plain(shared) != plain(&def.generics) {
            error(format!("`{}` must have the type parameters of its implementation", name), &func.span, Vec::new());
            continue;
        }
        // Each parameter that is only known by a trait or function type counts too.
        let sizes = |all: &[GenericParam]| all.iter().map(|param| param.is_size).collect::<Vec<_>>();
        if sizes(own) != sizes(&member.generics) {
            let written: Vec<_> = own.iter().map(|param| format!("`{}`", param.name)).collect();
            let message = match (own.len(), member.generics.len()) {
                (0, _) => {
                    let asked: Vec<_> = member.generics.iter().map(|param| format!("`{}`", param.name)).collect();
                    format!("`{}` is for any {} in the trait, and has to be that here too. Write the types as they are there", name, asked.join(" and "))
                }
                (_, 0) if own.iter().all(|param| param.is_implicit) => format!("the trait says which type `{}` gets here, but {} is for any type with that. Write the type of the trait", name, written.join(" and ")),
                (_, 0) => format!("the trait does not say that `{}` is for more than one type, but this is for any {}. Write the types of the trait, or the type parameters there too, as in `{}: (T, U) -> U for U: type`", name, written.join(" and "), name),
                (found, needed) => format!("`{}` has {} of its own, but {} in the trait", name, crate::checker::interface::count(found, "type parameter"), needed),
            };
            error(message, &func.span, place("the trait asks for it here", &member.span));
            continue;
        }
        // In there, all that is known about a type is what the trait says.
        let first = def.generics.len();
        let own_args = own.iter().enumerate().map(|(index, param)| Ty::Param(param.param(first + index)));
        let self_type: Vec<Ty> = self_type.iter().cloned().chain(own_args).collect();
        let given = member.generics.iter().zip(own).map(|(param, own)| GenericParam { name: own.name.clone(), bound: param.bound.subst(&self_type), ..param.clone() });
        let all: Vec<GenericParam> = def.generics.iter().cloned().chain(given).collect();
        let mut infer = Infer::new(env, &all);
        let stricter = own.iter().enumerate().find_map(|(index, param)| infer.unsatisfied(&Ty::Param(param.param(first + index)), &param.bound).map(|problem| (problem, param)));
        if let Some((problem, param)) = stricter {
            let headline = problem.split(". ").next().unwrap_or_default();
            error(format!("`{}` asks for more than the trait: {}. Ask for it in the trait too, or leave it out here", name, headline), &param.written.span, place("the trait says what is known here", &member.span));
            continue;
        }
        // A function that only reads also does where it could change something.
        let fits = |actual: Passing, asked: Passing| actual == asked || (actual, asked) == (Passing::Borrow, Passing::Mut);
        let mut pairs = func.params.iter().map(passing).zip(member.params.iter().map(passing));
        if func.params.len() == member.params.len() && !pairs.all(|(actual, asked)| fits(actual, asked)) {
            let message = format!(
                "`{}` must have the same permissions on its parameters as in `{}`, such as `mut` or `given`",
                name, trait_.name
            );
            error(message, &func.span, place("the trait asks for it here", &member.span));
            continue;
        }
        if is_mut(&func.result_permission) != is_mut(&member.result_permission) {
            error(format!("`{}` must give a `mut` exactly if it does in `{}`", name, trait_.name), &func.span, place("the trait asks for it here", &member.span));
            continue;
        }
        // Generic code relies on what the trait says.
        if let Some(allowed) = &member.origins {
            let index = |params: &[ParamDef], place: &crate::ast::Place| {
                params.iter().position(|param| param.name.as_ref() == Some(&place.root))
            };
            let allowed: Vec<_> = allowed.iter().filter_map(|place| index(&member.params, place)).collect();
            let fits = |place| index(&func.params, place).map_or(false, |index| allowed.contains(&index));
            let is_borrowing = func.result_permission.is_some() || env.is_borrowing(&func.result);
            if is_borrowing && !func.origins.as_ref().map_or(false, |origins| origins.iter().all(fits)) {
                let names: Vec<_> = allowed.iter().filter_map(|index| func.params.get(*index)?.name.clone()).collect();
                let kind = if is_mut(&func.result_permission) { "mut" } else { "ref" };
                let message = format!(
                    "what `{}` gives can only be borrowed from {}. Write `{}[{}]` in its result",
                    name,
                    names.iter().map(|name| format!("`{}`", name)).collect::<Vec<_>>().join(" and "),
                    kind,
                    names.join(", ")
                );
                error(message, &func.span, place("the trait says so here", &member.span));
                continue;
            }
        }
        if !func.hides.is_empty() && member.hides.is_empty() {
            error("the result of this method has the type that its trait says, and nobody else would know this one. Write the type".to_string(), &func.span, place("the trait says it here", &member.span));
            continue;
        }
        let params: Vec<_> = member.params.iter().map(|param| param.ty.subst(&self_type)).collect();
        let position = trait_.members.iter().position(|other| other.name == *name).expect("it was just found");
        let giver = Giver::Member(def.trait_.id, position);
        let given = def.given.get(&position).cloned().unwrap_or_default();
        let result = member.result.subst(&self_type).with_given(giver, &given);
        let actual: Vec<_> = func.params.iter().map(|param| param.ty.clone()).collect();
        if !infer.unify_all(&params, &actual) || !infer.unify(&result, &func.result) {
            let show = |params: Vec<Ty>, result: &Ty| {
                env.show_signature(&Ty::Func(params, Box::new(result.clone())))
            };
            let (needed, found) = (Ty::Func(params.clone(), Box::new(result.clone())), &func.result);
            let found = Ty::Func(actual.clone(), Box::new(found.clone()));
            let difference = infer.namesakes(&needed, &found).unwrap_or_default();
            let message = format!(
                "`{}` must have the type `{}` to implement `{}`, not `{}`{}",
                name,
                show(params, &member.result.subst(&self_type)).replace(&format!(" of {}", name), ""),
                trait_.name,
                show(actual, &func.result),
                difference
            );
            error(message, &func.span, place("the trait asks for it here", &member.span));
            continue;
        }
        // What it gives where the trait only says what that can do.
        let mut infer = Infer::new(env, &func.generics);
        for (ty, part) in given.iter().zip(&member.hides) {
            let bound = part.bound.subst(&self_type);
            let with = |ty: &Ty| ty.with_given(giver, &given);
            let traits = bound.traits.iter().map(|trait_| TraitRef { id: trait_.id, args: trait_.args.iter().map(with).collect() }).collect();
            let bound = Bound { ty: bound.ty.as_ref().map(with), traits };
            if let Some(problem) = infer.unsatisfied(ty, &bound).filter(|_| !ty.has_error()) {
                error(needed_by(&problem, &trait_.name), &func.span, place("the trait asks for it here", &part.span));
                break;
            }
        }
    }
}
