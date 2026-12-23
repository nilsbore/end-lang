//! Step 4: check the signatures of a module, and that its implementations are complete.

use super::infer::Infer;
use super::permissions::{is_mut, member_passing, passing};
use super::types::*;
use crate::diagnostics::{Diagnostic, Span};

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
    for def in &interface.impls {
        implementation(env, def, &mut errors);
    }
    errors
}

fn implementation(env: &Env, def: &ImplDef, errors: &mut Vec<Diagnostic>) {
    let mut error = |message: String, span: &Span| errors.push(Diagnostic::new(message, span.clone()));
    let trait_ = env.trait_(def.trait_);
    let target = env.show(&def.target);
    let mut infer = Infer::new(env, &def.generics);
    let self_type = [def.target.clone()];

    if let Some(param) = trait_.generics.first() {
        let bound = Bound {
            ty: param.bound.ty.as_ref().map(|ty| ty.subst(&self_type)),
            traits: param.bound.traits.clone(),
        };
        if let Some(problem) = infer.unsatisfied(&def.target, &bound) {
            error(format!("{} (needed by `{}`)", problem, trait_.name), &def.span);
        }
    }

    let missing: Vec<_> = trait_
        .members
        .iter()
        .filter(|member| !def.methods.contains_key(&member.name))
        .map(|member| format!("`{}`", member.name))
        .collect();
    if !missing.is_empty() {
        let missing = missing.join(", ");
        error(format!("`{}` for `{}` is missing {}", trait_.name, target, missing), &def.span);
    }

    for (name, id) in &def.methods {
        let func = env.func(*id);
        let Some(member) = trait_.members.iter().find(|member| member.name == *name) else {
            error(
                format!(
                    "`{0}` is not a member of the trait `{1}`. End its block with `close {1}^{2}` \
                     before defining other functions",
                    name, trait_.name, target
                ),
                &func.span,
            );
            continue;
        };
        if func.generics != def.generics {
            error(format!("`{}` must have the type parameters of its implementation", name), &func.span);
            continue;
        }
        let actual = func.params.iter().map(|param| passing(func, param));
        if func.params.len() == member.params.len() && !actual.eq(member.params.iter().map(member_passing)) {
            let message = format!(
                "`{}` must have the same permissions on its parameters as in `{}`, such as `mut` or `given`",
                name, trait_.name
            );
            error(message, &func.span);
            continue;
        }
        if is_mut(&func.result_permission) != is_mut(&member.result_permission) {
            error(format!("`{}` must give a `mut` exactly if it does in `{}`", name, trait_.name), &func.span);
            continue;
        }
        let params: Vec<_> = member.params.iter().map(|param| param.ty.subst(&self_type)).collect();
        let result = member.result.subst(&self_type);
        let actual: Vec<_> = func.params.iter().map(|param| param.ty.clone()).collect();
        if !infer.unify_all(&params, &actual) || !infer.unify(&result, &func.result) {
            let show = |params: Vec<Ty>, result: &Ty| {
                env.show(&Ty::Func(params, Box::new(result.clone())))
            };
            let message = format!(
                "`{}` must have the type `{}` to implement `{}`, not `{}`",
                name,
                show(params, &result),
                trait_.name,
                show(actual, &func.result)
            );
            error(message, &func.span);
        }
    }
}
