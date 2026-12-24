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
pub mod infer;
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
use names::Names;
use std::sync::Arc;
use typed::{Checked, CheckedModule};
use types::*;

/// A parsed module. Its path is empty for the main module.
pub struct Source<'a> {
    pub path: String,
    pub imports: Arc<Imports>,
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
    let prelude = crate::parser::parse_program(PRELUDE_SOURCE)
        .expect("the prelude should parse");
    let mut programs: Vec<(usize, String, Arc<Imports>, &Program)> =
        vec![(PRELUDE, "-prelude".to_string(), Arc::default(), &prelude)];
    for source in sources {
        programs.push((programs.len(), source.path.clone(), source.imports.clone(), source.program));
    }
    let names = parallel::map(threads, &programs, |(module, path, imports, program)| {
        Names::collect(*module, path.clone(), imports.clone(), program)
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
    if errors.is_empty() {
        let checked = Checked { env, modules: checked };
        if cfg!(debug_assertions) {
            verify::verify(&checked);
        }
        return Ok(checked);
    }
    errors.sort_by_key(|(module, error)| (*module, error.span.start, error.span.end));
    errors.dedup();
    assert!(errors[0].0 != PRELUDE, "error in the prelude: {:?}", errors[0]);
    Err(errors.into_iter().map(|(module, error)| (module - 1, error)).collect())
}
