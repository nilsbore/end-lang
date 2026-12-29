//! The type checker.
//!
//! 1. `names`: list the definitions of each module. In parallel.
//! 2. `interface`: resolve their types, using the names of the other modules. In parallel.
//! 3. `interface::merge`: combine the interfaces, which are read-only from then on.
//! 4. `body` and `declarations`: check bodies and signatures. In parallel.
//!
//! No step waits for the bodies of another module, so modules can import each other.

mod body;
pub mod borrows;
mod captures;
mod declarations;
pub mod foreign;
pub mod infer;
pub mod index;
mod interface;
mod names;
mod patterns;
pub mod permissions;
#[cfg(test)]
mod ported_tests;
#[cfg(test)]
mod tests;
pub mod typed;
pub mod types;
mod verify;

use crate::ast::Program;
use crate::diagnostics::Diagnostic;
use crate::packages::Imports;
use crate::parallel;
use index::Analysis;
use names::Names;
use std::sync::Arc;
use typed::{Checked, CheckedModule};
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

pub fn check(sources: &[Source], threads: usize) -> Result<Checked, Vec<ModuleError>> {
    let (checked, errors, _) = check_all(sources, threads, false);
    if errors.is_empty() {
        if cfg!(debug_assertions) {
            verify::verify(&checked);
        }
        return Ok(checked);
    }
    Err(errors)
}

/// For editors, which also want to know something about programs with mistakes.
pub fn analyze(sources: &[Source], threads: usize) -> Analysis {
    let (_, errors, analysis) = check_all(sources, threads, true);
    Analysis { errors, ..analysis }
}

/// For descriptions of a program, which has to be right.
pub fn describe(sources: &[Source], threads: usize) -> Result<(Env, Analysis), Vec<ModuleError>> {
    let (checked, errors, analysis) = check_all(sources, threads, true);
    if errors.is_empty() { Ok((checked.env, analysis)) } else { Err(errors) }
}

fn check_all(sources: &[Source], threads: usize, is_indexing: bool) -> (Checked, Vec<ModuleError>, Analysis) {
    let prelude = crate::parser::parse_program(PRELUDE_SOURCE)
        .expect("the prelude should parse");
    let mut programs: Vec<(usize, String, Arc<Imports>, bool, &Program)> =
        vec![(PRELUDE, "-prelude".to_string(), Arc::default(), false, &prelude)];
    for source in sources {
        programs.push((programs.len(), source.path.clone(), source.imports.clone(), source.has_c, source.program));
    }
    let names = parallel::map(threads, &programs, |(module, path, imports, has_c, program)| {
        let mut names = Names::collect(*module, path.clone(), imports.clone(), program);
        names.is_indexing = is_indexing;
        names.has_c = *has_c;
        names
    });
    let modules: Vec<usize> = (0..names.len()).collect();

    let mut errors: Vec<ModuleError> = Vec::new();
    let mut interfaces = Vec::new();
    let results = parallel::map(threads, &modules, |module| interface::interface(*module, &names));
    for (module, (interface, problems)) in results.into_iter().enumerate() {
        interfaces.push(interface);
        errors.extend(problems.into_iter().map(|problem| (module, problem)));
    }
    let (env, problems) = interface::merge(interfaces);
    errors.extend(problems);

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
        Work::Func(id) => {
            let func = names[id.module].funcs[id.index].func;
            let (body, problems) = body::check_func(&env, &names, *id, func);
            (id.module, Done::Func(*id, body), problems)
        }
        Work::Const(id) => {
            let value = &names[id.module].consts[id.index].value;
            let (body, problems) = body::check_const(&env, &names, *id, value);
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
    let errors = errors.collect();
    let analysis = if is_indexing { analysis(&names, &env, &mut checked) } else { Analysis::default() };
    (Checked { env, modules: checked }, errors, analysis)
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
