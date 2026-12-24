use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::{env, thread};

mod ast;
mod checker;
mod codegen;
mod diagnostics;
mod graph;
mod ir;
mod lexer;
mod link;
mod lower;
mod module_system;
mod packages;
mod parallel;
mod parser;
mod release;

use crate::checker::Source;
use crate::diagnostics::{report, Diagnostic, ErrorFormat};
use crate::module_system::SourceFile;
use crate::packages::Problem;

const USAGE: &str = "\
usage: alg-lang [command] [options] [file.alg | directory] [-- arguments]

Without a file or directory, it is the package around the current one, which has an end.toml.

commands:
  check                   report errors in the program (this is the default)
  build                   compile it to an executable
  run                     compile it and run it, with the arguments after `--`
  add FROM [NAME]         add a dependency to end.toml: the address of a git repository, or a directory.
                          If it is there already, use the newest version

options:
  -o FILE                 with `build`: where to put the executable
  --emit-llvm=DIR         also write the LLVM code of each module to this directory
  --no-cache              compile all modules again, also those that did not change
  --opt=N                 how much LLVM optimizes, from 0 to 3 (the default is 2)
  --error-format=short    print errors as path:line:column: error: message
  --threads=N             use at most N threads
  --parse-only            stop after parsing
  --trace                 print the result of each step";

#[derive(Clone, Copy, PartialEq)]
enum Action {
    Check,
    Build,
    Run,
}

struct Options {
    action: Action,
    path: PathBuf,
    /// For the program that is run.
    arguments: Vec<String>,
    output: Option<PathBuf>,
    emit_llvm: Option<PathBuf>,
    use_cache: bool,
    optimize: u8,
    parse_only: bool,
    error_format: ErrorFormat,
    threads: usize,
    trace: bool,
}

fn parse_arguments(args: impl Iterator<Item = String>) -> Result<Options, String> {
    let mut args = args.peekable();
    let action = match args.peek().map(String::as_str) {
        Some("check") => Some(Action::Check),
        Some("build") => Some(Action::Build),
        Some("run") => Some(Action::Run),
        _ => None,
    };
    if action.is_some() {
        args.next();
    }
    let mut path = None;
    let mut options = Options {
        action: action.unwrap_or(Action::Check),
        path: PathBuf::new(),
        arguments: Vec::new(),
        output: None,
        emit_llvm: None,
        use_cache: true,
        optimize: 2,
        parse_only: false,
        error_format: ErrorFormat::Pretty,
        threads: thread::available_parallelism().map_or(1, NonZeroUsize::get),
        trace: false,
    };
    while let Some(arg) = args.next() {
        let (name, value) = match arg.split_once('=') {
            Some((name, value)) if name.starts_with("--") => (name, Some(value)),
            _ => (arg.as_str(), None),
        };
        match (name, value) {
            ("--", None) if options.action == Action::Run => options.arguments = args.by_ref().collect(),
            ("--parse-only", None) => options.parse_only = true,
            ("--error-format", Some("short")) => options.error_format = ErrorFormat::Short,
            ("--no-cache", None) => options.use_cache = false,
            ("--trace", None) => options.trace = true,
            ("--threads", Some(value)) => {
                let threads = value.parse().ok().filter(|threads| *threads > 0);
                options.threads = threads.ok_or("`--threads` needs a positive number")?;
            }
            ("--opt", Some(value)) => {
                let level = value.parse().ok().filter(|level| *level <= 3);
                options.optimize = level.ok_or("`--opt` needs a number from 0 to 3")?;
            }
            ("--emit-llvm", Some(value)) if !value.is_empty() => {
                options.emit_llvm = Some(value.into());
            }
            ("-o", None) => {
                if options.action != Action::Build {
                    return Err("`-o` is only for `build`".to_string());
                }
                options.output = Some(args.next().ok_or("`-o` needs a file")?.into());
            }
            _ if arg.starts_with('-') => return Err(format!("unknown option `{}`", arg)),
            _ if path.is_some() => return Err("expected only one path".to_string()),
            _ => path = Some(PathBuf::from(&arg)),
        }
    }
    options.path = match path {
        Some(path) => path,
        None => package_here().ok_or("expected a file or a directory, or an end.toml here")?,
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

/// Compile as far as the options ask. Returns the exit code.
fn compile(files: &[SourceFile], package: Option<&str>, options: &Options) -> Result<ExitCode, Failure> {
    let parsed = parallel::map(options.threads, files, |file| parser::parse_program(&file.text));
    let mut programs = Vec::new();
    let mut errors = Vec::new();
    for (index, result) in parsed.into_iter().enumerate() {
        match result {
            Ok(program) => programs.push(program),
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
        Source { path: file.module.clone(), imports: file.imports.clone(), program }
    };
    let sources: Vec<Source> = files.iter().zip(&programs).map(source).collect();
    let checked = checker::check(&sources, options.threads)?;
    if options.trace {
        println!("{:#?}", checked);
    }
    if options.action == Action::Check {
        return Ok(ExitCode::SUCCESS);
    }

    // Files are ordered by module, and the main module has the empty name.
    if !files[0].module.is_empty() {
        return Err(match package {
            Some(name) => format!("`{}` has no main.alg, so it can only be checked, or used by other packages", name),
            None => format!("there is no main.alg in {}", options.path.display()),
        }
        .into());
    }
    let texts: Vec<_> =
        files.iter().map(|file| (file.shown.clone(), file.text.as_str())).collect();
    let code = codegen::generate(&checked, &texts, options.threads, options.trace)?;
    let mut modules = vec![("-prelude".to_string(), code[0].as_str())];
    for (file, code) in files.iter().zip(&code[1..]) {
        let name = if file.module.is_empty() { "main" } else { &file.module };
        modules.push((name.to_string(), code));
    }
    if let Some(directory) = &options.emit_llvm {
        link::write_modules(directory, &modules)?;
    }
    let cache = if options.use_cache { link::Cache::open() } else { None };
    if options.action == Action::Build {
        let output = match &options.output {
            Some(output) => output.clone(),
            None => default_output(&options.path, package)?,
        };
        link::build(&modules, &output, options.optimize, options.threads, cache.as_ref())?;
        return Ok(ExitCode::SUCCESS);
    }
    let directory = tempfile::tempdir().map_err(|error| error.to_string())?;
    let program = directory.path().join("program");
    link::build(&modules, &program, options.optimize, options.threads, cache.as_ref())?;
    let status = Command::new(&program).args(&options.arguments).status().map_err(|error| error.to_string())?;
    match status.code() {
        // The system only keeps the last 8 bits.
        Some(code) => Ok(ExitCode::from(code as u8)),
        None => Err(format!("the program was stopped: {}", status).into()),
    }
}

/// `math.alg`, the directory `math` or a package with this name give `./math`.
fn default_output(path: &Path, package: Option<&str>) -> Result<PathBuf, String> {
    let full = path.canonicalize().map_err(|error| error.to_string())?;
    let name = if full.is_dir() { full.file_name() } else { full.file_stem() };
    let output = package.map(PathBuf::from).or(name.map(PathBuf::from));
    let output = output.ok_or("cannot tell how to name the executable, use `-o`")?;
    if output.is_dir() {
        return Err(format!("`{}` is a directory, use `-o` for another name", output.display()));
    }
    Ok(output)
}

fn failed(problem: &Problem, format: ErrorFormat) -> ExitCode {
    match &problem.place {
        Some((path, text, span)) => {
            report(&Diagnostic::new(&problem.message[..], span.clone()), &path.to_string_lossy(), text, format)
        }
        None => eprintln!("error: {}", problem.message),
    }
    ExitCode::FAILURE
}

/// `alg-lang add FROM [NAME]`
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
    let (package, files) = match packages::load(&options.path, options.threads) {
        Ok(program) => (program.name, program.files),
        Err(problem) => return failed(&problem, options.error_format),
    };
    match compile(&files, package.as_deref(), options) {
        Ok(code) => code,
        Err(Failure::Other(message)) => {
            eprintln!("error: {}", message);
            ExitCode::FAILURE
        }
        Err(Failure::Errors(errors)) => {
            for (index, error) in &errors {
                let file = &files[*index];
                report(error, &file.path.to_string_lossy(), &file.text, options.error_format);
            }
            ExitCode::FAILURE
        }
    }
}

fn main() -> ExitCode {
    let arguments: Vec<String> = env::args().skip(1).collect();
    if arguments.first().map_or(false, |first| first == "add") {
        return add(&arguments[1..]);
    }
    let options = match parse_arguments(arguments.into_iter()) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("error: {}\n\n{}", error, USAGE);
            return ExitCode::from(2);
        }
    };
    let compiler = thread::Builder::new().stack_size(parallel::STACK_SIZE);
    let compiler = compiler.spawn(move || run(&options)).expect("a thread should start");
    compiler.join().unwrap_or_else(|_| {
        eprintln!("error: this is a bug in the compiler");
        ExitCode::from(101)
    })
}
