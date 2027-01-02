use std::sync::Arc;
use std::io::Write;
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::{env, thread};

mod ast;
mod changes;
mod checker;
mod codegen;
mod diagnostics;
mod doc;
mod format;
mod generator;
mod graph;
mod hints;
mod ir;
mod lexer;
mod library;
mod link;
mod lower;
mod lsp;
mod mir;
mod module_system;
mod native;
mod packages;
mod parallel;
mod parser;
mod debugger;
mod release;
mod testing;

use crate::checker::index::Analysis;
use crate::checker::types::{Env, FuncId};
use crate::checker::Source;
use crate::diagnostics::{report, Diagnostic, ErrorFormat};
use crate::doc::Subject;
use crate::checker::foreign;
use crate::checker::typed::Checked;
use crate::codegen::{Constants, Need};
use module_system::SourceFile;
use crate::native::{Native, Units};
use crate::packages::Problem;
use crate::testing::{Attempt, Test};

/// `dacapo 0.1.0`
fn print_version(program: &str) -> ExitCode {
    println!("{} {}", program, env!("CARGO_PKG_VERSION"));
    ExitCode::SUCCESS
}

fn is_version(arguments: &[String]) -> bool {
    matches!(arguments.first().map(String::as_str), Some("--version" | "-V"))
}

const COMPILER_USAGE: &str = "\
usage: endc [options] <file.end | directory>

Compiles a program to an executable. `dacapo` does that for packages, which have a dacapo.toml.

options:
  -o FILE                 where to put the executable. Otherwise, it is here and has the name of the file or directory
  --check                 only report errors
  --release               optimize the program. This takes longer, so it is not done otherwise
  --opt=N                 how much LLVM optimizes, from 0 to 3. `--release` is 2, and the default 0
  -g                      keep what debuggers and profilers have to know, also in an optimized program. Others always have it
  --emit-llvm=DIR         also write the LLVM code of each module to this directory
  --emit-mir=DIR          the same for what comes before that, in which every use of memory is written out and checked
  --sanitize=KIND         stop the program when it uses memory wrongly (address), when threads get in the way of each
                          other (thread), or when the runtime counts owners wrongly
                          (promises). This looks for mistakes in the compiler, and needs those parts of clang
  --target=NAME           with `build`: compile it for another kind of computer, such as `aarch64-linux-gnu`. This needs
                          the C headers and libraries for that one
  --no-cache              compile all modules again, also those that did not change
  --error-format=short    print errors as path:line:column: error: message
  --threads=N             use at most N threads
  --parse-only            stop after parsing
  --trace                 print the result of each step
  --version               only say which version this is";

const USAGE: &str = "\
usage: dacapo <command> [options] [file.end | directory] [-- arguments]

Without a file or directory, it is the package around the current one, which has a dacapo.toml.

commands:
  new DIRECTORY [--lib]   make a package, for a program or a library
  add FROM [NAME]         add a dependency to dacapo.toml: the address of a git repository, or a directory.
                          If it is there already, use the newest version
  check                   report errors in the program
  build                   compile it to an executable. That of a package goes to target/debug or target/release
  run                     compile it and run it, with the arguments after `--`
  debug                   compile it and start `gdb` or `lldb` with it, which show its values as they look in the program.
                          `END_DEBUGGER` names another one. `--script` only says which file does that, for editors
  test                    run every `def test`, or with `-- WORD...` those that have one of these in their name
  doc [--library]         write pages about everything that others can use, with the comments in front of it. Those of a
                          package go to target/doc. `--library` is for the library of the language instead
  format [--check]        give all files the same layout, or only list those that do not have it
  lsp                     tell an editor about mistakes, types and definitions, with the language server protocol

options:
  --release               optimize the program. This takes longer, so it is not done otherwise
  -o FILE                 with `build`: where to put the executable. With `test`: only build the program with the
                          tests, which runs the one whose number it gets. With `doc`: the directory for the pages
  --opt=N                 how much LLVM optimizes, from 0 to 3. `--release` is 2, and the default 0
  -g                      keep what debuggers and profilers have to know, also in an optimized program. Others always have it
  --emit-llvm=DIR         also write the LLVM code of each module to this directory
  --emit-mir=DIR          the same for what comes before that, in which every use of memory is written out and checked
  --sanitize=KIND         stop the program when it uses memory wrongly (address), when threads get in the way of each
                          other (thread), or when the runtime counts owners wrongly
                          (promises). This looks for mistakes in the compiler, and needs those parts of clang
  --target=NAME           with `build`: compile it for another kind of computer, such as `aarch64-linux-gnu`. This needs
                          the C headers and libraries for that one
  --no-cache              compile all modules again, also those that did not change
  --error-format=short    print errors as path:line:column: error: message
  --threads=N             use at most N threads
  --version               only say which version this is";

/// Which of the two programs this is.
#[derive(Clone, Copy, PartialEq)]
enum Tool {
    Endc,
    Dacapo,
}

#[derive(Clone, Copy, PartialEq)]
enum Action {
    Check,
    Build,
    Run,
    Debug,
    Test,
    Doc,
}

struct Options {
    tool: Tool,
    action: Action,
    path: PathBuf,
    /// For the program that is run, or parts of the names of tests.
    arguments: Vec<String>,
    output: Option<PathBuf>,
    emit_llvm: Option<PathBuf>,
    emit_mir: Option<PathBuf>,
    use_cache: bool,
    optimize: u8,
    /// Debuggers can look at the program, although it is optimized.
    keep_debug: bool,
    sanitize: Option<link::Sanitizer>,
    target: Option<String>,
    parse_only: bool,
    error_format: ErrorFormat,
    threads: usize,
    trace: bool,
    /// Run the program or its tests without compiling them, to test what computes constants. This is only for work on the compiler.
    interpret: bool,
    /// With that: say where something was copied because it had other owners.
    finds_copies: bool,
    /// With `debug`: only say where the script for debuggers is.
    wants_script: bool,
    /// With `doc`: about the library, and not a program.
    is_library: bool,
}

fn parse_arguments(tool: Tool, action: Action, args: &[String]) -> Result<Options, String> {
    let mut args = args.iter().cloned();
    let is_compiler = tool == Tool::Endc;
    let mut path = None;
    let mut options = Options {
        tool,
        action,
        path: PathBuf::new(),
        arguments: Vec::new(),
        output: None,
        emit_llvm: None,
        emit_mir: None,
        use_cache: true,
        optimize: 0,
        keep_debug: false,
        sanitize: None,
        target: None,
        parse_only: false,
        error_format: ErrorFormat::Pretty,
        threads: thread::available_parallelism().map_or(1, NonZeroUsize::get),
        trace: false,
        interpret: false,
        finds_copies: false,
        wants_script: false,
        is_library: false,
    };
    while let Some(arg) = args.next() {
        let (name, value) = match arg.split_once('=') {
            Some((name, value)) if name.starts_with("--") => (name, Some(value)),
            _ => (arg.as_str(), None),
        };
        match (name, value) {
            ("--", None) if matches!(options.action, Action::Run | Action::Debug | Action::Test) => options.arguments = args.by_ref().collect(),
            ("--check", None) if is_compiler => options.action = Action::Check,
            ("--parse-only", None) if is_compiler => options.parse_only = true,
            ("--error-format", Some("short")) => options.error_format = ErrorFormat::Short,
            ("--no-cache", None) => options.use_cache = false,
            ("--trace", None) if is_compiler => options.trace = true,
            ("--interpret", None) if matches!(options.action, Action::Run | Action::Test) => options.interpret = true,
            ("--copies", None) if options.interpret => options.finds_copies = true,
            ("--library", None) if options.action == Action::Doc => options.is_library = true,
            ("--release", None) => options.optimize = 2,
            ("-g", None) => options.keep_debug = true,
            ("--script", None) if options.action == Action::Debug => options.wants_script = true,
            ("--threads", Some(value)) => {
                let threads = value.parse().ok().filter(|threads| *threads > 0);
                options.threads = threads.ok_or("`--threads` needs a positive number")?;
            }
            ("--opt", Some(value)) => {
                let level = value.parse().ok().filter(|level| *level <= 3);
                options.optimize = level.ok_or("`--opt` needs a number from 0 to 3")?;
            }
            ("--sanitize", Some("address")) => options.sanitize = Some(link::Sanitizer::Address),
            ("--sanitize", Some("thread")) => options.sanitize = Some(link::Sanitizer::Thread),
            ("--sanitize", Some("promises")) => options.sanitize = Some(link::Sanitizer::Promises),
            ("--sanitize", _) => return Err("`--sanitize` needs `address`, `thread` or `promises`".to_string()),
            ("--target", Some(target)) if !target.is_empty() && (options.action == Action::Build || testing::runner().is_some()) => {
                options.target = Some(target.to_string())
            }
            ("--target", _) => return Err("`--target` is for building, as in `--target=aarch64-linux-gnu`".to_string()),
            ("--emit-llvm", Some(value)) if !value.is_empty() => {
                options.emit_llvm = Some(value.into());
            }
            ("--emit-mir", Some(value)) if !value.is_empty() => {
                options.emit_mir = Some(value.into());
            }
            ("-o", None) => {
                if !is_compiler && !matches!(options.action, Action::Build | Action::Test | Action::Doc) {
                    return Err("`-o` is only for `build`, `test` and `doc`".to_string());
                }
                options.output = Some(args.next().ok_or(if options.action == Action::Doc { "`-o` needs a directory" } else { "`-o` needs a file" })?.into());
            }
            _ if arg.starts_with('-') => return Err(format!("unknown option `{}`", arg)),
            _ if path.is_some() => return Err("expected only one path".to_string()),
            _ => path = Some(PathBuf::from(&arg)),
        }
    }
    if options.action == Action::Doc && options.output.is_none() {
        let is_package = path.as_ref().map_or(true, |path| path.join(packages::MANIFEST).is_file());
        if options.is_library || !is_package {
            return Err("only a package has a place for its pages, so say where to put them with `-o DIRECTORY`".to_string());
        }
    }
    options.path = match path {
        Some(_) if options.is_library => return Err("`--library` is about the library, so there is no path".to_string()),
        None if options.is_library || options.wants_script => return Ok(options),
        Some(path) if is_compiler && path.join(packages::MANIFEST).is_file() => {
            return Err(format!("{} is a package, so use `dacapo build {0}`", module_system::shown(&path)));
        }
        Some(path) => path,
        None if is_compiler => return Err("expected a file or a directory".to_string()),
        None => package_here().ok_or("expected a file or a directory, or a dacapo.toml here")?,
    };
    Ok(options)
}

/// The package around the current directory, as seen from there.
fn package_here() -> Option<PathBuf> {
    let here = env::current_dir().ok()?;
    let found = packages::around(&here)?;
    let up: PathBuf = here.strip_prefix(&found).ok()?.components().map(|_| "..").collect();
    Some(if up.as_os_str().is_empty() { PathBuf::from(".") } else { up })
}

enum Failure {
    /// Mistakes in the program, with the index of the file they are in.
    Errors(Vec<(usize, Diagnostic)>),
    /// Anything else.
    Other(String),
}

impl From<Vec<(usize, Diagnostic)>> for Failure {
    fn from(errors: Vec<(usize, Diagnostic)>) -> Self {
        Failure::Errors(errors)
    }
}

impl From<String> for Failure {
    fn from(message: String) -> Self {
        Failure::Other(message)
    }
}

/// Makes the code of a program with one module, but no executable.
#[cfg(test)]
fn compile_for_tests(text: &str) -> codegen::Generation {
    let program = parser::parse_program(text).expect("the program has no syntax errors");
    let source = Source { path: String::new(), imports: Default::default(), has_c: false, program: &program };
    let checked = checker::check(&[source], 2).unwrap_or_else(|errors| panic!("{:?}", errors));
    codegen::generate(&checked, &[("test.end".to_string(), text)], None, Vec::new(), &|_| None, 2, false, true, false, false, false, None).unwrap_or_else(|errors| panic!("{:?}", errors))
}

/// Compile as far as the options ask. Returns the exit code.
fn compile(files: &[SourceFile], native: &[Arc<Native>], package: Option<&str>, options: &Options) -> Result<ExitCode, Failure> {
    let is_shown = options.trace || options.interpret || options.emit_llvm.is_some() || options.emit_mir.is_some();
    let is_built = matches!(options.action, Action::Build | Action::Run | Action::Debug | Action::Test) && !options.parse_only;
    let cache = if options.use_cache && is_built { link::Cache::open() } else { None };
    // If `clang` is not there, mistakes in the program are still more important.
    let toolchain = cache.as_ref().and_then(|cache| link::toolchain(Some(cache)).ok());
    let debug = (is_built && (options.optimize == 0 || options.keep_debug || options.action == Action::Debug)).then(|| debug_paths(files));
    // Who wants to see the code of all modules needs all of them.
    let reused = cache.as_ref().filter(|_| !is_shown).zip(toolchain.as_deref()).map(|(cache, toolchain)| {
        let action = if options.action == Action::Test { "test" } else { "build" };
        // Where the files are is only a part of the program if debuggers look for them.
        (cache, format!("{} -O{} {:?} {:?} {:?}\n{}", action, options.optimize, options.sanitize, options.target, debug, toolchain))
    });
    let key = || {
        let (_, settings) = reused.as_ref()?;
        let system = native::system(options.target.as_deref());
        changes::program_key(settings, files, &all_native(files, native), system)
    };
    if let Some(found) = reused.as_ref().and_then(|(cache, _)| cache.program(&key()?)) {
        return finish(files, package, options, |output| link::put(&found.program, output).map(|()| found.tests));
    }
    let parsed = parallel::map(options.threads, files, |file| parser::parse_program(&file.text));
    let mut programs = Vec::new();
    let mut errors = Vec::new();
    for (index, result) in parsed.into_iter().enumerate() {
        match result {
            Ok(mut program) => {
                // Those of dependencies do not matter here.
                let is_own = files[index].imports.prefix.is_empty();
                program.defs.retain(|def| is_own || !matches!(def, ast::Def::Func(func) if func.is_test));
                programs.push(program)
            }
            Err(problems) => errors.extend(problems.into_iter().map(|problem| (index, problem))),
        }
    }
    if !errors.is_empty() {
        return Err(errors.into());
    }
    if options.trace {
        println!("{:#?}", programs);
    }
    if options.parse_only {
        return Ok(ExitCode::SUCCESS);
    }

    let source = |(file, program)| {
        let file: &SourceFile = file;
        Source { path: file.module.clone(), imports: file.imports.clone(), has_c: file.c.is_some(), program }
    };
    let sources: Vec<Source> = files.iter().zip(&programs).map(source).collect();
    if options.action == Action::Doc {
        let (env, analysis) = checker::describe(&sources, options.threads)?;
        let first = write_docs(files, &programs, package, &env, &analysis, options)?;
        println!("wrote {}", module_system::shown(&first));
        return Ok(ExitCode::SUCCESS);
    }
    let mut keys = Vec::new();
    let mut known = Vec::new();
    let checked = {
        let found = std::sync::Mutex::new((&mut keys, &mut known));
        checker::check_changed(&sources, options.threads, &|hidden| {
            let Some((cache, settings)) = &reused else { return Vec::new() };
            let mut found = found.lock().expect("this is only called once");
            *found.0 = changes::module_keys(settings, files, hidden);
            *found.1 = parallel::map(options.threads, found.0, |key| cache.module(key));
            found.1.iter().map(Option::is_some).collect()
        })?
    };
    if options.trace {
        println!("{:#?}", checked);
    }
    let is_for_windows = native::system(options.target.as_deref()) == "windows";
    if options.action == Action::Check {
        let mistakes = codegen::mistakes(&checked, is_for_windows, options.threads);
        // Freeing all of it piece by piece takes longer than looking for these mistakes, and the compiler ends now.
        std::mem::forget((checked, sources));
        std::mem::forget(programs);
        return if mistakes.is_empty() { Ok(ExitCode::SUCCESS) } else { Err(mistakes.into()) };
    }

    let tests: Vec<FuncId> = match options.action {
        Action::Test => all_tests(&checked.env),
        _ => Vec::new(),
    };
    // Files are ordered by module, and the main module has the empty name.
    if options.action != Action::Test && !files[0].module.is_empty() {
        return Err(match package {
            Some(name) => format!("`{}` has no main.end, so it can only be checked, or used by other packages", name),
            None => format!("there is no main.end in {}", module_system::shown(&options.path)),
        }
        .into());
    }
    let texts: Vec<_> =
        files.iter().map(|file| (file.shown.clone(), file.text.as_str())).collect();
    if options.interpret {
        let mistakes = codegen::mistakes(&checked, is_for_windows, options.threads);
        if !mistakes.is_empty() {
            return Err(mistakes.into());
        }
        let interpreter = codegen::Interpreter::new(&checked, &texts, is_for_windows, options.finds_copies);
        if options.action == Action::Test {
            let named = wanted_tests(test_names(&tests, files, &checked.env), options);
            let is_fine = testing::run(&named, files, options.threads, |test| match interpreter.test(tests[test.number]) {
                Ok(Ok(found)) => {
                    let code = Some(found.code);
                    Ok(Attempt::Done { code, status: String::new(), printed: found.printed, errors: found.errors })
                }
                Ok(Err(why)) => Ok(Attempt::Skipped(why)),
                Err(errors) => Err(errors.into_iter().map(|(_, error)| error.message).collect::<Vec<_>>().join("\n")),
            })?;
            print!("{}", interpreter.copies().unwrap_or_default());
            return Ok(if is_fine { ExitCode::SUCCESS } else { ExitCode::FAILURE });
        }
        let found = interpreter.main()?.map_err(|why| format!("this does not work without compiling it: {}", why))?;
        let _ = std::io::stdout().write_all(&found.printed);
        let _ = std::io::stderr().write_all(&found.errors);
        eprint!("{}", interpreter.copies().unwrap_or_default());
        return Ok(ExitCode::from(found.code as u8));
    }
    let is_test = options.action == Action::Test;
    let used = {
        // Tests can be in any module. The main one comes after the library.
        let tested = tests.iter().map(|id| id.module);
        changes::used(&checked.imports, [checker::types::PRELUDE, checker::types::PRELUDE + 1].into_iter().chain(tested))
    };
    let mut objects = Vec::new();
    let mut needs = Vec::new();
    if !is_shown {
        known.resize_with(checked.modules.len(), || None);
        for (module, known) in known.into_iter().enumerate() {
            let (object, need) = match known {
                _ if !used.contains(&module) => (None, Need::Unused),
                Some((object, calls)) => (Some(object), Need::Known(calls)),
                None => (None, Need::Compile),
            };
            objects.push(object);
            needs.push(need);
        }
    }
    let checks_promises = options.sanitize == Some(link::Sanitizer::Promises);
    let tested = is_test.then_some(&tests[..]);
    // Everything that the file of constants depends on, except for the bodies of functions. It says itself which ones it has used.
    let constants_key = |called: &[String]| {
        let first = keys.first()?;
        let used: Vec<String> = used.iter().map(usize::to_string).collect();
        Some(link::hash_of(&["constants", first, &used.join(" "), &called.join("\n")]))
    };
    let known_constants = std::cell::RefCell::new(None);
    let find_constants = |called: &[String]| {
        let (cache, _) = reused.as_ref()?;
        let (object, calls) = cache.constants(&constants_key(called)?, &keys)?;
        *known_constants.borrow_mut() = object;
        Some(calls)
    };
    let codegen::Generation { modules: code, constants } =
        codegen::generate(&checked, &texts, tested, needs, &find_constants, options.threads, options.trace, options.emit_mir.is_some(), checks_promises, options.optimize > 0, is_for_windows, debug)?;
    let names = files.iter().map(|file| if file.module.is_empty() { "main" } else { &file.module });
    let names: Vec<String> = std::iter::once("-prelude").chain(names).map(str::to_string).collect();
    let shown = |text: fn(&codegen::Code) -> &str| -> Vec<(String, &str)> {
        let constants = if let Constants::New { code: Some(code), .. } = &constants { Some(("-constants".to_string(), text(code))) } else { None };
        names.iter().zip(&code).filter_map(|(name, code)| Some((name.clone(), text(code.as_ref()?)))).chain(constants).collect()
    };
    if let Some(directory) = &options.emit_mir {
        link::write_modules(directory, &shown(|code| &code.mir), "mir")?;
    }
    if let Some(directory) = &options.emit_llvm {
        link::write_modules(directory, &shown(|code| &code.llvm), "ll")?;
    }
    let mut modules = Vec::new();
    let mut new = Vec::new();
    objects.resize(code.len(), None);
    for (index, (code, object)) in code.iter().zip(objects).enumerate() {
        let module = match (code, object) {
            (Some(code), _) => {
                new.push((modules.len(), index, &code.calls));
                link::Module::New(&code.llvm)
            }
            (None, Some(object)) => link::Module::Known(object),
            (None, None) => continue,
        };
        modules.push((names[index].clone(), module));
    }
    let constants_object = known_constants.take().map(link::Module::Known).or(match &constants {
        Constants::New { code: Some(code), .. } => Some(link::Module::New(&code.llvm)),
        _ => None,
    });
    let has_constants = constants_object.is_some();
    modules.extend(constants_object.map(|module| ("-constants".to_string(), module)));
    let settings = link::Settings {
        optimize: options.optimize,
        sanitize: options.sanitize,
        target: options.target.as_deref(),
        threads: options.threads,
        cache: cache.as_ref(),
        toolchain: toolchain.as_deref(),
    };
    let units = units(files, native, &checked, options.target.as_deref())?;
    let tests = test_names(&tests, files, &checked.env);
    finish(files, package, options, |output| {
        let built = link::build(&modules, &units, output, settings)?;
        if let Some((cache, _)) = &reused {
            for (position, index, calls) in new {
                cache.keep_module(&keys[index], &built.objects[position], calls);
            }
            if let Constants::New { code, called, read } = &constants {
                let object = has_constants.then(|| built.objects[modules.len() - 1].as_path());
                let calls = code.as_ref().map(|code| code.calls.clone()).unwrap_or_default();
                if let Some(key) = constants_key(called) {
                    cache.keep_constants(&key, &keys, read, object, &calls);
                }
            }
            // Now everything is downloaded.
            if let Some(key) = key() {
                cache.keep_program(&key, &built, &tests);
            }
        }
        Ok(tests)
    })
}

/// Put the program where it belongs, and run it if that is wanted. `make` does the first, and gives the names of its tests.
fn finish(files: &[SourceFile], package: Option<&str>, options: &Options, make: impl FnOnce(&Path) -> Result<Vec<String>, String>) -> Result<ExitCode, Failure> {
    if options.action == Action::Build {
        let output = match &options.output {
            // The linker would add it, and nobody would know.
            Some(output) if output.extension().is_none() => with_ending(output.clone(), options),
            Some(output) => output.clone(),
            None => with_ending(default_output(options, package)?, options),
        };
        make(&output)?;
        if options.tool == Tool::Dacapo {
            println!("built {}", module_system::shown(&output));
        }
        return Ok(ExitCode::SUCCESS);
    }
    let directory = tempfile::tempdir().map_err(|error| error.to_string())?;
    let program = with_ending(directory.path().join("program"), options);
    if options.action == Action::Test {
        let program = options.output.clone().unwrap_or(program);
        let tests = make(&program)?;
        if options.output.is_some() {
            return Ok(ExitCode::SUCCESS);
        }
        let named = wanted_tests(tests, options);
        // Where files that they read are.
        let directory = if options.path.is_dir() { &options.path } else { options.path.parent().unwrap_or(&options.path) };
        let directory = if directory.as_os_str().is_empty() { Path::new(".") } else { directory };
        let is_fine = testing::run(&named, files, options.threads, |test| testing::attempt(&program, test, directory))?;
        return Ok(if is_fine { ExitCode::SUCCESS } else { ExitCode::FAILURE });
    }
    make(&program)?;
    if options.action == Action::Debug {
        return Ok(debugger::start(&program, &options.arguments)?);
    }
    let status = testing::command(&program).args(&options.arguments).status().map_err(|error| error.to_string())?;
    match status.code() {
        // Windows keeps all of it.
        Some(code) if cfg!(windows) => std::process::exit(code),
        // The others only keep the last 8 bits.
        Some(code) => Ok(ExitCode::from(code as u8)),
        None => Err(format!("the program was stopped: {}", status).into()),
    }
}

/// Where a debugger finds each module, starting with the prelude.
fn debug_paths(files: &[SourceFile]) -> Vec<String> {
    let library = library::written_whole().unwrap_or_else(|| PathBuf::from("library"));
    let path = |file: &SourceFile| match library::name(&file.module) {
        Some(name) => library.join(name),
        None => module_system::full(&file.path).unwrap_or_else(|_| file.path.clone()),
    };
    std::iter::once(library.join("prelude.end")).chain(files.iter().map(path)).map(|path| module_system::shown(&path)).collect()
}

/// What packages say about C. Those of the library are not in a `dacapo.toml`.
fn all_native(files: &[SourceFile], native: &[Arc<Native>]) -> Vec<Arc<Native>> {
    let library = files.iter().filter(|file| file.module.starts_with(library::PREFIX)).filter_map(|file| Some(file.c.as_ref()?.1.clone()));
    native.iter().cloned().chain(library).collect()
}

/// Gives the first page.
fn write_docs(
    files: &[SourceFile], programs: &[ast::Program], package: Option<&str>, env: &Env, analysis: &Analysis, options: &Options,
) -> Result<PathBuf, String> {
    let is_for_others = package.is_some() && files.iter().any(|file| file.module == "mod");
    let subject = match options.is_library {
        true => Subject::Library,
        false if is_for_others => Subject::Package,
        false => Subject::Modules,
    };
    let title = match package {
        _ if options.is_library => "The library of End".to_string(),
        Some(package) => package.to_string(),
        None => {
            let full = module_system::full(&options.path).map_err(|error| error.to_string())?;
            let name = if full.is_dir() { full.file_name() } else { full.file_stem() };
            name.unwrap_or_default().to_string_lossy().into_owned()
        }
    };
    let directory = options.output.clone().unwrap_or_else(|| options.path.join("target").join("doc"));
    doc::write(&directory, &title, subject, files, programs, env, analysis)
}

/// Everything that is written in C: the files next to modules, if something in there is `= c`, and those that packages have.
fn units(files: &[SourceFile], native: &[Arc<Native>], checked: &Checked, target: Option<&str>) -> Result<Units, String> {
    let system = native::system(target);
    let native = all_native(files, native);
    native.iter().try_for_each(|native| native.fetch(system))?;
    let mut units = Units::default();
    for (index, file) in files.iter().enumerate() {
        let Some((path, native)) = &file.c else { continue };
        // The library is the first module.
        let funcs = foreign::functions(checked, index + 1);
        if !funcs.is_empty() {
            let name = file.path.file_name().unwrap_or_default().to_string_lossy();
            let header = (format!("{}.h", name), foreign::header(&checked.env, index + 1, &funcs));
            units.files.push(native.module_unit(system, path, header));
        }
    }
    for native in native {
        let mut more = native.source_units(system);
        units.files.append(&mut more.files);
        units.link.append(&mut more.link);
    }
    Ok(units)
}

/// In the order of the files.
fn all_tests(env: &Env) -> Vec<FuncId> {
    let modules = env.modules.iter().enumerate();
    let functions = modules.flat_map(|(module, interface)| {
        interface.funcs.iter().enumerate().map(move |(index, func)| (FuncId { module, index }, func))
    });
    functions.filter(|(_, func)| func.is_test).map(|(id, _)| id).collect()
}

/// Such as `math: adds numbers`.
fn test_names(tests: &[FuncId], files: &[SourceFile], env: &Env) -> Vec<String> {
    let name = |id: &FuncId| {
        let module = match &files[id.module - 1].module[..] {
            "" => "main",
            module => module.strip_prefix("tests.").unwrap_or(module),
        };
        format!("{}: {}", module, env.func(*id).name.trim_matches('"'))
    };
    tests.iter().map(name).collect()
}

/// Those that somebody has asked for, with their numbers among all.
fn wanted_tests(names: Vec<String>, options: &Options) -> Vec<Test> {
    let is_wanted = |test: &Test| options.arguments.is_empty() || options.arguments.iter().any(|word| test.name.contains(word));
    names.into_iter().enumerate().map(|(number, name)| Test { name, number }).filter(is_wanted).collect()
}

/// Programs for Windows need one.
fn with_ending(path: PathBuf, options: &Options) -> PathBuf {
    match native::system(options.target.as_deref()) {
        "windows" => PathBuf::from(format!("{}.exe", path.display())),
        _ => path,
    }
}

/// `math.end` and the directory `math` give `./math`. A package has a directory for this.
fn default_output(options: &Options, package: Option<&str>) -> Result<PathBuf, String> {
    let path = &options.path;
    if let Some(package) = package {
        let directory = path.join("target").join(if options.optimize < 2 { "debug" } else { "release" });
        std::fs::create_dir_all(&directory).map_err(|error| format!("cannot write {}: {}", module_system::shown(&directory), error))?;
        return Ok(directory.join(package));
    }
    let full = module_system::full(&path).map_err(|error| error.to_string())?;
    let name = if full.is_dir() { full.file_name() } else { full.file_stem() };
    let output = name.map(PathBuf::from).ok_or("cannot tell how to name the executable, use `-o`")?;
    if output.is_dir() {
        return Err(format!("`{}` is a directory, use `-o` for another name", module_system::shown(&output)));
    }
    Ok(output)
}

fn failed(problem: &Problem, format: ErrorFormat) -> ExitCode {
    match &problem.place {
        Some((path, text, span)) => {
            report(&Diagnostic::new(&problem.message[..], span.clone()), &module_system::shown(path), text, &[], format)
        }
        None => eprintln!("error: {}", problem.message),
    }
    ExitCode::FAILURE
}

/// `dacapo new DIRECTORY [--lib]`
fn new(arguments: &[String]) -> ExitCode {
    let paths: Vec<_> = arguments.iter().filter(|argument| *argument != "--lib").collect();
    let [path] = paths[..] else {
        eprintln!("error: expected `new DIRECTORY` or `new DIRECTORY --lib`\n\n{}", USAGE);
        return ExitCode::from(2);
    };
    match packages::new(Path::new(path), arguments.len() > 1) {
        Ok(message) => {
            println!("{}", message);
            ExitCode::SUCCESS
        }
        Err(message) => failed(&message.into(), ErrorFormat::Pretty),
    }
}

/// `dacapo format [--check] [PATH]`
fn format(arguments: &[String]) -> ExitCode {
    let is_check = arguments.iter().any(|argument| argument == "--check");
    let paths: Vec<_> = arguments.iter().filter(|argument| *argument != "--check").collect();
    let path = match paths[..] {
        [] => package_here(),
        [path] if !path.starts_with('-') => Some(PathBuf::from(path)),
        _ => return wrong("expected `format`, `format PATH` or `format --check`", USAGE),
    };
    let Some(path) = path else {
        return wrong("expected a file or a directory, or a dacapo.toml here", USAGE);
    };
    let files = match module_system::load(&path) {
        Ok(files) => files,
        Err(message) => return failed(&message.into(), ErrorFormat::Pretty),
    };
    let mut is_fine = true;
    for file in &files {
        let new = match format::format(&file.text) {
            Ok(new) if new == file.text => continue,
            Ok(new) => new,
            Err(errors) => {
                errors.iter().for_each(|error| report(error, &file.shown, &file.text, &[], ErrorFormat::Pretty));
                is_fine = false;
                continue;
            }
        };
        println!("{}", file.shown);
        if is_check {
            is_fine = false;
        } else if let Err(error) = std::fs::write(&file.path, new) {
            return failed(&format!("cannot write {}: {}", file.shown, error).into(), ErrorFormat::Pretty);
        }
    }
    if is_fine { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

/// `dacapo add FROM [NAME]`
fn add(arguments: &[String]) -> ExitCode {
    let (from, name) = match arguments {
        [from] if !from.starts_with('-') => (from, None),
        [from, name] if !from.starts_with('-') => (from, Some(&name[..])),
        _ => {
            eprintln!("error: expected `add FROM`, or `add FROM NAME`\n\n{}", USAGE);
            return ExitCode::from(2);
        }
    };
    match packages::add(from, name, 8) {
        Ok(message) => {
            println!("{}", message);
            ExitCode::SUCCESS
        }
        Err(problem) => failed(&problem, ErrorFormat::Pretty),
    }
}

fn run(options: &Options) -> ExitCode {
    if options.wants_script {
        return match debugger::script() {
            Ok(path) => {
                println!("{}", module_system::shown(&path));
                ExitCode::SUCCESS
            }
            Err(message) => failed(&message.into(), options.error_format),
        };
    }
    let loaded = match options.is_library {
        true => Ok(packages::Program { name: None, files: library::all(), native: Vec::new() }),
        false => packages::load(&options.path, options.threads),
    };
    let (package, files, native) = match loaded {
        Ok(program) => (program.name, program.files, program.native),
        Err(problem) => return failed(&problem, options.error_format),
    };
    let has_tests = matches!(options.action, Action::Check | Action::Test);
    let mut files: Vec<SourceFile> = files.into_iter().filter(|file| has_tests || !file.is_for_tests()).collect();
    if !options.is_library {
        library::add(&mut files);
    }
    if files.is_empty() {
        eprintln!("error: there are only tests in {}", module_system::shown(&options.path));
        return ExitCode::FAILURE;
    }
    match compile(&files, &native, package.as_deref(), options) {
        Ok(code) => code,
        Err(Failure::Other(message)) => {
            eprintln!("error: {}", message);
            ExitCode::FAILURE
        }
        Err(Failure::Errors(errors)) => {
            let shown: Vec<_> = files.iter().map(|file| (module_system::shown(&file.path), &file.text[..])).collect();
            for (index, error) in &errors {
                let (path, text) = &shown[*index];
                report(error, path, text, &shown, options.error_format);
            }
            ExitCode::FAILURE
        }
    }
}

fn wrong(error: &str, usage: &str) -> ExitCode {
    eprintln!("error: {}\n\n{}", error, usage);
    ExitCode::from(2)
}

fn is_help(arguments: &[String]) -> bool {
    matches!(arguments.first().map(String::as_str), None | Some("help" | "--help" | "-h"))
}

/// Run something with a stack that is large enough for deeply nested programs.
fn with_large_stack(work: impl FnOnce() -> ExitCode + Send + 'static) -> ExitCode {
    let thread = thread::Builder::new().stack_size(parallel::STACK_SIZE);
    let thread = thread.spawn(work).expect("a thread should start");
    thread.join().unwrap_or_else(|_| {
        eprintln!("error: this is a bug in the compiler");
        ExitCode::from(101)
    })
}

/// The program `endc`.
pub fn endc(arguments: Vec<String>) -> ExitCode {
    if is_help(&arguments) {
        println!("{}", COMPILER_USAGE);
        return ExitCode::SUCCESS;
    }
    if is_version(&arguments) {
        return print_version("endc");
    }
    match parse_arguments(Tool::Endc, Action::Build, &arguments) {
        Ok(options) => with_large_stack(move || run(&options)),
        Err(error) => wrong(&error, COMPILER_USAGE),
    }
}

/// The program `dacapo`.
pub fn dacapo(arguments: Vec<String>) -> ExitCode {
    if is_help(&arguments) {
        println!("{}", USAGE);
        return ExitCode::SUCCESS;
    }
    if is_version(&arguments) {
        return print_version("dacapo");
    }
    let (command, rest) = (&arguments[0], &arguments[1..]);
    let action = match command.as_str() {
        "new" => return new(rest),
        "add" => return add(rest),
        "format" => return format(rest),
        "lsp" => {
            let threads = thread::available_parallelism().map_or(1, NonZeroUsize::get);
            return with_large_stack(move || match lsp::run(threads) {
                Ok(()) => ExitCode::SUCCESS,
                Err(message) => failed(&message.into(), ErrorFormat::Pretty),
            });
        }
        "check" => Action::Check,
        "build" => Action::Build,
        "run" => Action::Run,
        "debug" => Action::Debug,
        "test" => Action::Test,
        "doc" => Action::Doc,
        _ => {
            let commands = ["new", "add", "check", "build", "run", "debug", "test", "doc", "format", "lsp"];
            let near = hints::did_you_mean(command, commands);
            eprintln!("error: there is no command `{}`{}\nThere are {}. `dacapo --help` says more", command, near, commands.join(", "));
            return ExitCode::from(2);
        }
    };
    match parse_arguments(Tool::Dacapo, action, rest) {
        Ok(options) => with_large_stack(move || run(&options)),
        Err(error) => wrong(&error, USAGE),
    }
}
