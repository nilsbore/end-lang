//! Finds out what a build can take from an earlier one. There are three steps:
//!
//! 1. If nothing has changed at all, the finished program is in the cache. `program_key` stands for everything it is made of
//! 2. If nothing has changed that a module depends on, its object file is there. `module_keys` stands for that
//! 3. What no module that is needed imports is no part of the program (`used`)
//!
//! Nothing depends on the body of a function in another module, unless that is generic. So a module depends on its own text, and on all
//! texts without such bodies. That is more than what it uses, but nobody can forget anything: what is not known to be hidden counts.

use crate::checker::Hidden;
use crate::codegen::File;
use crate::diagnostics::Span;
use crate::lexer::{self, Token};
use crate::link::hash_of;
use crate::module_system::SourceFile;
use crate::native::Native;
use std::collections::BTreeSet;
use std::sync::Arc;

/// This version of the compiler, from `build.rs`. The library is a part of it.
const COMPILER: &str = env!("END_COMPILER");

/// For everything that a program is made of, except for the C files, which `link::Record` knows. `None` if something is not known
/// before the program is compiled: what is not downloaded yet, or belongs to the system.
pub fn program_key(settings: &str, files: &[SourceFile], native: &[Arc<Native>], system: &str) -> Option<String> {
    let mut parts = vec![COMPILER.to_string(), settings.to_string()];
    for file in files {
        parts.extend([&file.module, &file.shown, &file.text].map(String::clone));
        parts.push(format!("{:?}", file.imports));
        if let Some((path, native)) = &file.c {
            parts.push(native.known(system)?);
            parts.push(path.display().to_string());
        }
        // So that no part can look like one of the next file.
        parts.push(file.c.is_some().to_string());
    }
    for native in native {
        parts.push(native.known(system)?);
    }
    Some(hash_of(&parts.iter().map(String::as_str).collect::<Vec<_>>()))
}

/// One for each module, like in `hidden`, which starts with the library that is always there.
pub fn module_keys(settings: &str, files: &[SourceFile], hidden: &[Hidden]) -> Vec<String> {
    let seen: Vec<String> = files.iter().zip(&hidden[1..]).map(|(file, hidden)| visible(file, hidden)).collect();
    let mut shared = vec![COMPILER, settings];
    shared.extend(seen.iter().map(String::as_str));
    let shared = hash_of(&shared);
    let own = files.iter().map(|file| hash_of(&[&shared, &file.module, &file.text]));
    std::iter::once(hash_of(&[&shared])).chain(own).collect()
}

/// What other modules can depend on. Comments and empty lines are nothing of that.
fn visible(file: &SourceFile, hidden: &Hidden) -> String {
    let mut parts = vec![file.module.clone(), file.shown.clone(), format!("{:?}", file.imports), file.c.is_some().to_string()];
    let lines = File::new(&file.shown, &file.text);
    let tokens = lexer::lex(&file.text).unwrap_or_else(|_| unreachable!("it was parsed before"));
    // Functions are never in each other, so only the last one before a token can be around it.
    let is_in = |functions: &[Span], span: &Span| {
        let next = functions.partition_point(|around| around.start <= span.start);
        next > 0 && span.start < functions[next - 1].end
    };
    let sorted = |spans: &[Span]| {
        let mut spans = spans.to_vec();
        spans.sort_by_key(|span| span.start);
        spans
    };
    let (bodies, generic) = (sorted(&hidden.bodies), sorted(&hidden.generic));
    parts.extend(hidden.sizes.iter().map(|(name, value)| format!("{} is {}", name, value)));
    let mut is_after_body = false;
    for (token, span) in &tokens {
        // How many blocks end with a body is only known after it.
        let is_layout = matches!(token, Token::Newline | Token::Indent | Token::Dedent);
        is_after_body = is_in(&bodies, span) || is_after_body && is_layout;
        if is_after_body {
            continue;
        }
        parts.push(format!("{:?}", token));
        // Panics in a generic function say where it is, also in the code of other modules.
        if is_in(&generic, span) {
            parts.push(lines.position(span.start));
        }
    }
    hash_of(&parts.iter().map(String::as_str).collect::<Vec<_>>())
}

/// The modules that a program needs, by what each imports. Implementations are always in the module of a trait or type, so
/// whoever can use one also imports that, maybe through others.
pub fn used(imports: &[Vec<usize>], roots: impl IntoIterator<Item = usize>) -> BTreeSet<usize> {
    let mut found = BTreeSet::new();
    let mut waiting: Vec<usize> = roots.into_iter().collect();
    while let Some(module) = waiting.pop() {
        if found.insert(module) {
            waiting.extend(&imports[module]);
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::checker::types::PRELUDE;
    use crate::checker::{check_changed, Source};
    use crate::codegen::{generate, Calls, Code, Constants, Need};
    use crate::{library, module_system, parallel, parser};
    use std::sync::Mutex;

    struct Compiled {
        keys: Vec<String>,
        /// Of the modules that had to be compiled, and the calls in there.
        code: Vec<Option<(String, Calls)>>,
        /// What an earlier build keeps about the file of constants: the calls that it is for, the modules that it was made from, and its code.
        constants: (Vec<String>, Vec<usize>, Option<(String, Calls)>),
    }

    /// Compiles what is needed after an earlier build. Gives the errors as text.
    fn compile(files: &[SourceFile], before: Option<&Compiled>, is_optimized: bool) -> Result<Compiled, String> {
        let known: &[String] = before.map_or(&[], |before| &before.keys);
        crate::mir::tests::IS_PLANTING.set(false);
        let programs = files.iter().map(|file| parser::parse_program(&file.text)).collect::<Result<Vec<_>, _>>().map_err(|_| "syntax")?;
        let source = |(file, program)| {
            let file: &SourceFile = file;
            Source { path: file.module.clone(), imports: file.imports.clone(), has_c: file.c.is_some(), program }
        };
        let sources: Vec<Source> = files.iter().zip(&programs).map(source).collect();
        let keys = Mutex::new(Vec::new());
        let checked = check_changed(&sources, 1, &|hidden| {
            let found = module_keys("", files, hidden);
            let is_known = found.iter().map(|key| known.contains(key)).collect();
            *keys.lock().unwrap() = found;
            is_known
        });
        let checked = checked.map_err(|errors| format!("{:?}", errors))?;
        let keys = keys.into_inner().unwrap();
        let calls = |key| {
            let module = known.iter().position(|other| other == key)?;
            Some(before?.code[module].as_ref().map(|(_, calls)| calls.clone()).unwrap_or_default())
        };
        let needs = keys.iter().map(|key| calls(key).map_or(Need::Compile, Need::Known)).collect();
        // Like `link::Cache::constants`.
        let known_constants = |called: &[String]| {
            let (for_these, read, code) = &before?.constants;
            let is_same = keys[0] == known[0] && for_these == called && read.iter().all(|module| keys.get(*module) == known.get(*module));
            is_same.then(|| code.as_ref().map(|(_, calls)| calls.clone()).unwrap_or_default())
        };
        let texts: Vec<_> = files.iter().map(|file| (file.shown.clone(), file.text.as_str())).collect();
        // What is there for debuggers also depends on other modules.
        let debug = std::iter::once("prelude".to_string()).chain(files.iter().map(|file| file.shown.clone())).collect();
        let code = generate(&checked, &texts, None, needs, &known_constants, 1, false, false, false, is_optimized, false, Some(debug)).map_err(|errors| format!("{:?}", errors))?;
        let kept = |code: Option<Code>| code.map(|code| (code.llvm, code.calls));
        let constants = match code.constants {
            Constants::Known => before.expect("somebody knew it").constants.clone(),
            Constants::New { code, called, read } => (called, read, kept(code)),
        };
        Ok(Compiled { keys, code: code.modules.into_iter().map(kept).collect(), constants })
    }

    /// Small changes of a line, which often are still a program.
    fn changes(line: &str) -> Vec<String> {
        let mut found = vec![String::new(), format!("\n{}", line), format!("# new\n{}", line)];
        // The first number is often a part of `i32`.
        let digits = [line.find(|c: char| c.is_ascii_digit()), line.rfind(|c: char| c.is_ascii_digit())];
        found.extend(digits.into_iter().flatten().map(|at| format!("{}7{}", &line[..at], &line[at..])));
        for (from, to) in [("+", "-"), (" * ", " + "), ("i32", "i64"), ("\"", "\"new "), ("export ", ""), ("def ", "export def "), (": ", ": given "), (">", "<")] {
            if line.contains(from) {
                found.push(line.replacen(from, to, 1));
            }
        }
        found
    }

    /// Changes a program in many ways, and looks at what would come from the cache.
    fn nothing_is_missed(path: &str, step: usize, is_optimized: bool) {
        let mut files = module_system::load(std::path::Path::new(path)).unwrap();
        library::add(&mut files);
        let before = compile(&files, None, is_optimized).unwrap_or_else(|error| panic!("{}: {}", path, error));
        let own = files.iter().filter(|file| !file.module.starts_with(library::PREFIX)).count();
        let mut changed = Vec::new();
        for (index, file) in files[..own].iter().enumerate() {
            for (number, line) in file.text.lines().enumerate() {
                changed.extend(changes(line).into_iter().map(|new| (index, number, new)));
            }
        }
        let changed: Vec<_> = changed.into_iter().step_by(step).collect();
        // Programs, and modules of them that were not compiled again although another one has changed.
        let count = Mutex::new((0, 0));
        parallel::map(4, &changed, |(index, number, new)| {
            let mut files = files.clone();
            let lines: Vec<&str> = files[*index].text.lines().enumerate().map(|(at, line)| if at == *number { new } else { line }).collect();
            files[*index].text = lines.join("\n") + "\n";
            let shown = format!("{}, line {} of `{}`, now `{}`", path, number + 1, files[*index].module, new);
            let (all, some) = match (compile(&files, None, is_optimized), compile(&files, Some(&before), is_optimized)) {
                (Ok(all), Ok(some)) => (all, some),
                // Mistakes are found all the same.
                (Err(all), Err(some)) => return assert_eq!(all, some, "{}", shown),
                (all, some) => panic!("{}: {:?} but {:?}", shown, all.err(), some.err()),
            };
            assert_eq!(all.keys, some.keys);
            assert!(all.constants.2 == some.constants.2, "{}: the constants are wrong", shown);
            for (module, key) in all.keys.iter().enumerate() {
                let is_known = *key == before.keys[module];
                let expected = if is_known { &before.code } else { &some.code };
                assert!(all.code[module] == expected[module], "{}: module {} is wrong", shown, module);
                let mut count = count.lock().unwrap();
                count.0 += (module == PRELUDE) as usize;
                count.1 += (is_known && module != index + 1) as usize;
            }
        });
        let (programs, known) = count.into_inner().unwrap();
        println!("{}: {} programs of {}, {} modules known", path, programs, changed.len(), known);
        let has_constants = before.constants.2.is_some();
        assert!(has_constants || path != "tests/changes", "there are no constants");
        assert!(programs > 20 && known > programs, "{}: too little was tested: {} programs, {} modules", path, programs, known);
    }

    #[test]
    fn nothing_is_missed_in_small_modules() {
        nothing_is_missed("tests/changes", 1, false);
        nothing_is_missed("tests/changes", 1, true);
    }

    #[test]
    fn nothing_is_missed_in_the_module_example() {
        nothing_is_missed("examples/module_system", 5, false);
    }

    #[test]
    fn nothing_is_missed_in_the_sales_example() {
        nothing_is_missed("examples/sales", 9, true);
    }

    #[test]
    fn modules_that_nobody_imports_are_not_used() {
        assert_eq!(used(&[vec![], vec![2], vec![3], vec![2], vec![1]], [0, 1]), BTreeSet::from([0, 1, 2, 3]));
    }
}
