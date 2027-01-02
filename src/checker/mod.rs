//! The type checker.
//!
//! 1. `names`: list the definitions of each module. In parallel.
//! 2. `interface`: resolve their types, using the names of the other modules. In parallel.
//! 3. `interface::merge`: combine the interfaces, which are read-only from then on.
//! 4. `body` and `declarations`: check bodies and signatures. In parallel.
//!
//! No step waits for the bodies of another module, so modules can import each other.

mod body;
pub use body::check_shape;
pub mod borrows;
mod captures;
mod constants;
mod declarations;
pub mod foreign;
pub mod infer;
pub mod index;
mod interface;
mod names;
mod offers;
mod patterns;
pub mod permissions;
mod sizes;
#[cfg(test)]
mod ported_tests;
#[cfg(test)]
mod tests;
pub mod typed;
pub mod types;
mod verify;

use crate::ast::{AssignExpr, Program};
use crate::diagnostics::{Diagnostic, Span};
use crate::packages::Imports;
use crate::parallel;
use index::Analysis;
use names::Names;
use sizes::Sizes;
use infer::{Implementation, Infer};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::{Arc, OnceLock};
use typed::{Checked, CheckedModule, Definitions};
use types::*;

/// A parsed module. Its path is empty for the main module.
pub struct Source<'a> {
    pub path: String,
    pub imports: Arc<Imports>,
    /// There is a C file for the functions that are `= c`.
    pub has_c: bool,
    pub program: &'a Program,
}

/// An error and the module it is in, as an index into the sources.
pub type ModuleError = (usize, Diagnostic);

/// One independent piece of step 4.
enum Work {
    Declarations(usize),
    Func(FuncId),
    Const(ConstId),
}

/// The library that every module can use.
pub const PRELUDE_SOURCE: &str = include_str!("prelude.end");

enum Done {
    Declarations,
    Func(FuncId, typed::Body),
    Const(ConstId, typed::Body),
}

/// What nobody can see from outside of a module.
#[derive(Debug, Default)]
pub struct Hidden {
    /// The bodies of functions that are compiled once, in their own module.
    pub bodies: Vec<Span>,
    /// The other functions. Whoever uses one compiles it, or has to know the type of its result.
    pub generic: Vec<Span>,
    /// The constants that others can have in their types, as sizes, and whose value is not in the text.
    pub sizes: Vec<(String, i128)>,
}

#[cfg(test)]
pub fn check<'a>(sources: &[Source<'a>], threads: usize) -> Result<Checked<'a>, Vec<ModuleError>> {
    check_changed(sources, threads, &|_| Vec::new())
}

/// Without the bodies of modules that `known` says were checked before, when everything that they depend on was the same. It gets what is
/// hidden in each module. The library is always checked, since it is only known afterwards which functions of it are told where their calls are.
pub fn check_changed<'a>(sources: &[Source<'a>], threads: usize, known: &dyn Fn(&[Hidden]) -> Vec<bool>) -> Result<Checked<'a>, Vec<ModuleError>> {
    let (checked, errors, _) = check_all(sources, threads, false, Some(known));
    if errors.is_empty() {
        if cfg!(debug_assertions) {
            verify::verify(&checked);
        }
        return Ok(checked);
    }
    Err(errors)
}

/// For editors, which also want to know something about programs with mistakes. `mistakes` finds those in constants, once the rest is right.
pub fn analyze(sources: &[Source], threads: usize, mistakes: impl FnOnce(&Checked) -> Vec<ModuleError>) -> Analysis {
    let (checked, mut errors, analysis) = check_all(sources, threads, true, None);
    if errors.is_empty() {
        errors = mistakes(&checked);
    }
    Analysis { errors, ..analysis }
}

/// For descriptions of a program, which has to be right.
pub fn describe(sources: &[Source], threads: usize) -> Result<(Env, Analysis), Vec<ModuleError>> {
    let (checked, errors, analysis) = check_all(sources, threads, true, None);
    if errors.is_empty() { Ok((checked.env, analysis)) } else { Err(errors) }
}

/// The library, which is only parsed once. The language server checks programs again and again.
fn prelude() -> &'static Program {
    static PARSED: OnceLock<Program> = OnceLock::new();
    PARSED.get_or_init(|| crate::parser::parse_program(PRELUDE_SOURCE).expect("the prelude should parse"))
}

fn check_all<'a>(
    sources: &[Source<'a>],
    threads: usize,
    is_indexing: bool,
    known: Option<&dyn Fn(&[Hidden]) -> Vec<bool>>,
) -> (Checked<'a>, Vec<ModuleError>, Analysis) {
    let mut programs: Vec<(usize, String, Arc<Imports>, bool, &'a Program)> =
        vec![(PRELUDE, "-prelude".to_string(), Arc::default(), false, prelude())];
    for source in sources {
        programs.push((programs.len(), source.path.clone(), source.imports.clone(), source.has_c, source.program));
    }
    let sizes = Arc::new(Sizes::default());
    let names = parallel::map(threads, &programs, |(module, path, imports, has_c, program)| {
        let mut names = Names::collect(*module, path.clone(), imports.clone(), program, sizes.clone());
        names.is_indexing = is_indexing;
        names.has_c = *has_c;
        names
    });
    let modules: Vec<usize> = (0..names.len()).collect();
    let definitions = Definitions(names);
    let names = &definitions.0;

    let resolve = |is_first: bool| {
        let mut errors: Vec<ModuleError> = Vec::new();
        let mut interfaces = Vec::new();
        let results = parallel::map(threads, &modules, |module| interface::interface(*module, names));
        for (module, (interface, problems)) in results.into_iter().enumerate() {
            interfaces.push(interface);
            errors.extend(problems.into_iter().map(|problem| (module, problem)));
        }
        let (env, problems) = interface::merge(interfaces, is_first && sizes.is_missing());
        errors.extend(problems);
        (env, errors)
    };
    let (mut env, mut errors) = resolve(true);
    // See `sizes.rs`. Most programs have none of these.
    let computed = computed_sizes(names, &env);
    let (mut wrong_sizes, mut others) = (Vec::new(), BTreeMap::new());
    if !computed.is_empty() {
        let (found, _) = crate::codegen::sizes(&env, &definitions, &computed);
        sizes.set(found);
        // Whatever has a value now is not missing any more.
        sizes.take_missing();
        (env, errors) = resolve(false);
        (others, wrong_sizes) = crate::codegen::sizes(&env, &definitions, &computed);
    }

    let hidden = || {
        let mut all: Vec<Hidden> = names.iter().zip(&env.modules).map(|(names, interface)| hidden(names, interface)).collect();
        for (id, value) in sizes.known() {
            all[id.module].sizes.push((env.const_(id).name.clone(), value));
        }
        all
    };
    let known = known.filter(|_| errors.is_empty()).map(|known| known(&hidden())).unwrap_or_default();
    // Others only need those that are generic, or for C.
    let is_skipped = |id: FuncId| {
        let is_known = known.get(id.module).copied().unwrap_or(false) && !env.is_library(id.module);
        // The compiler computes what is in a `const`, so it has to be there.
        let written = env.written(id);
        // Nobody has written an `equals` for an enum.
        let func = names[written.module].funcs.get(written.index).map(|found| found.func);
        let has_const = func.map_or(false, |func| func.has_const);
        let is_foreign = func.map_or(false, |func| env.func(id).made.is_none() && foreign::is_foreign(&env, id, &func.body));
        is_known && !has_const && env.func(id).generics.is_empty() && env.func(id).hides.is_empty() && !is_foreign
    };

    let mut work = Vec::new();
    for (module, interface) in env.modules.iter().enumerate() {
        work.push(Work::Declarations(module));
        work.extend((0..interface.funcs.len()).map(|index| Work::Func(FuncId { module, index })));
        work.extend((0..interface.consts.len()).map(|index| Work::Const(ConstId { module, index })));
    }
    let results = parallel::map(threads, &work, |work| match work {
        Work::Declarations(module) => {
            (*module, Done::Declarations, declarations::check(&env, *module))
        }
        Work::Func(id) if is_skipped(*id) => (id.module, Done::Func(*id, body::nothing()), Vec::new()),
        Work::Func(id) => {
            let (body, problems) = body::check_func(&env, names, *id);
            (id.module, Done::Func(*id, body), problems)
        }
        Work::Const(id) => {
            let value = &names[id.module].consts[id.index].value;
            let (body, problems) = body::check_const(&env, names, *id, value);
            (id.module, Done::Const(*id, body), problems)
        }
    });

    let mut checked: Vec<_> = env.modules.iter().map(|_| CheckedModule::default()).collect();
    for (module, done, problems) in results {
        errors.extend(problems.into_iter().map(|problem| (module, problem)));
        // Work is in the order of the ids, so the bodies are too.
        match done {
            Done::Declarations => {}
            Done::Func(id, body) => checked[id.module].funcs.push(body),
            Done::Const(id, body) => checked[id.module].consts.push(body),
        }
    }
    // Those in signatures, and in bodies
    let missing = sizes.take_missing();
    let known = sizes.known();
    if !missing.is_empty() {
        errors.append(&mut wrong_sizes);
    }
    if errors.is_empty() {
        errors = endless_results(&env, &checked);
    }
    if errors.is_empty() {
        // A type with the size decides which implementation computes it.
        let changed = known.iter().filter(|(id, value)| others.get(id) != Some(value)).map(|(id, _)| *id);
        errors.extend(changed.chain(missing).map(|id| {
            let def = env.const_(id);
            let message = match others.contains_key(&id) && !known.contains_key(&id) {
                true => format!(
                    "`{}` cannot be a size, since what computes it has a type whose size has to be computed too. Write a number there, or use the constant with that size instead of the type",
                    def.name
                ),
                false => format!("the value of `{0}` depends on itself, since what computes it has a type with the size `{0}`", def.name),
            };
            (id.module, Diagnostic::new(message, def.span.clone()))
        }));
    }
    errors.sort_by_key(|(module, error)| (*module, error.span.start, error.span.end));
    errors.dedup();
    assert!(errors.is_empty() || errors[0].0 != PRELUDE, "error in the prelude: {:?}", errors[0]);
    // Files do not include the library, so nothing can point into it.
    let errors = errors.into_iter().map(|(module, mut error)| {
        error.notes.retain(|note| note.file != Some(PRELUDE));
        for note in &mut error.notes {
            note.file = note.file.filter(|file| *file != module).map(|file| file - 1);
        }
        (module - 1, error)
    });
    let errors: Vec<ModuleError> = errors.collect();
    let analysis = if is_indexing { analysis(names, &env, &mut checked) } else { Analysis::default() };
    let funcs = env.modules.iter().enumerate().flat_map(|(module, interface)| (0..interface.funcs.len()).map(move |index| FuncId { module, index }));
    let skipped = funcs.filter(|id| is_skipped(*id)).collect();
    let imports = interface::imports(names);
    if errors.is_empty() {
        constants::collect(&mut env, &mut checked);
    }
    (Checked { env, modules: checked, imports, skipped, sources: definitions }, errors, analysis)
}

/// Functions with a result such as `-> Show` whose real type would contain itself. Nobody looks into the body of another function before this.
fn endless_results(env: &Env, checked: &[CheckedModule]) -> Vec<ModuleError> {
    let mut wrong = Vec::new();
    for (module, interface) in checked.iter().enumerate() {
        for index in 0..interface.funcs.len() {
            let id = FuncId { module, index };
            let args: Vec<Ty> = env.func(id).generics.iter().enumerate().map(|(index, param)| Ty::Param(param.param(index))).collect();
            let mut inside = Inside { env, checked, infer: Infer::new(env, &env.func(id).generics), first: id, seen: HashSet::new(), stack: Vec::new() };
            if inside.leads_back(id, args) {
                wrong.push(id);
            }
        }
    }
    let message = |id: FuncId| format!("the type that `{}` gives would contain itself, without an end. Use a `dyn`, which is always a single address", env.func(id).name);
    wrong.into_iter().map(|id| (id.module, Diagnostic::new(message(id), env.func(id).span.clone()))).collect()
}

/// Looks for a function in what it gives itself.
struct Inside<'a> {
    env: &'a Env,
    checked: &'a [CheckedModule],
    infer: Infer<'a>,
    first: FuncId,
    /// Those that were looked at, and those that lead to this place.
    seen: HashSet<(FuncId, Vec<Ty>)>,
    stack: Vec<(FuncId, Vec<Ty>)>,
}

/// How often a function can be in the type that it gives, for other types each time.
const MOST_INSIDE: usize = 16;

impl Inside<'_> {
    fn leads_back(&mut self, id: FuncId, args: Vec<Ty>) -> bool {
        let body = &self.checked[id.module].funcs[id.index];
        // A generator keeps its variables until it goes on.
        let kept = body.yields.iter().flat_map(|_| body.locals.iter().map(|local| &local.ty));
        let types: Vec<Ty> = body.hidden.iter().chain(kept).map(|ty| ty.subst(&args)).collect();
        self.stack.push((id, args));
        let found = types.iter().any(|ty| self.has_first(ty));
        self.stack.pop();
        found
    }

    fn has_first(&mut self, ty: &Ty) -> bool {
        let mut hidden = Vec::new();
        ty.any(&mut |ty| {
            if let Ty::Hidden(id, args) = ty {
                hidden.push((*id, args.clone()));
            }
            false
        });
        hidden.into_iter().any(|(id, args)| match id.of {
            Giver::Func(func) => {
                // A circle, or one with larger types each time.
                let same = self.stack.iter().position(|(other, others)| *other == func && *others == args);
                let count = self.stack.iter().filter(|(other, _)| *other == func).count();
                match same {
                    Some(start) => self.stack[start..].iter().any(|(other, _)| *other == self.first),
                    None if count > MOST_INSIDE => func == self.first,
                    None => self.seen.insert((func, args.clone())) && self.leads_back(func, args),
                }
            }
            // For a type parameter, nobody knows yet.
            Giver::Member(trait_, member) => {
                let (of_trait, own) = args.split_at(self.env.trait_(trait_).generics.len());
                let wanted = TraitRef { id: trait_, args: of_trait[1..].to_vec() };
                let Ok(Implementation::Impl { id: found, args, .. }) = self.infer.implementation(&of_trait[0], &wanted) else { return false };
                let Some(ty) = self.env.impl_(found).given.get(&member).and_then(|types| types.get(id.part)) else { return false };
                let args: Vec<Ty> = args.iter().map(|ty| self.infer.resolve(ty)).chain(own.iter().cloned()).collect();
                self.has_first(&ty.subst(&args))
            }
        })
    }
}

/// Constants that are used as sizes, or look like that, and whose value is not in the text.
fn computed_sizes(names: &[Names], env: &Env) -> Vec<ConstId> {
    let used = names.iter().enumerate().flat_map(|(module, names)| names.maybe_sizes.iter().map(move |name| (module, name)));
    let constants = used.filter_map(|(module, name)| match env.lookup(module, name) {
        Some(Symbol::Const(id)) => Some(id),
        _ => None,
    });
    let found: BTreeSet<ConstId> = constants.filter(|id| sizes::needs_computing(names, *id)).collect();
    found.into_iter().collect()
}

fn hidden(names: &Names, interface: &Interface) -> Hidden {
    let mut hidden = Hidden::default();
    // Those that a type takes from a trait come last, and have no text of their own.
    for (ast, def) in names.funcs.iter().zip(&interface.funcs) {
        let body = match &*ast.func.body {
            AssignExpr::Expr(body) => body.1.clone(),
            AssignExpr::BlockExpr(_, span) => span.clone(),
        };
        // What its result is depends on the body.
        if !def.generics.is_empty() || !def.hides.is_empty() {
            hidden.generic.push(ast.func.ident_span.start..body.end);
        } else if !foreign::is_body(&ast.func.body) {
            // What is written in C looks different from outside.
            hidden.bodies.push(body);
        }
    }
    hidden
}

/// Put together what was found in all modules.
fn analysis(names: &[Names], env: &Env, checked: &mut [CheckedModule]) -> Analysis {
    let mut analysis = Analysis::default();
    for (module, checked) in checked.iter_mut().enumerate() {
        let mut found = env.modules[module].index.clone();
        for body in checked.funcs.iter_mut().chain(&mut checked.consts) {
            if let Some(index) = body.index.take() {
                found.add(*index);
            }
        }
        // A marker where a type should be.
        if found.suggestions.iter().any(|found| found.name == index::MARKER) {
            found.suggestions = index::in_scope(env, module, true);
        }
        analysis.uses.push(found.uses);
        analysis.suggestions.append(&mut found.suggestions);
    }
    index::collect(names, env, &mut analysis);
    analysis
}
