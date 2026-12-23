use std::num::NonZeroUsize;
use std::path::Path;
use std::process::ExitCode;
use std::{env, thread};

mod ast;
mod checker;
mod diagnostics;
mod lexer;
mod module_system;
mod parallel;
mod parser;

use crate::checker::Source;
use crate::diagnostics::{report, Diagnostic, ErrorFormat};
use crate::module_system::SourceFile;

const USAGE: &str = "\
usage: alg-lang [options] <file.alg | directory>

options:
  --parse-only            stop after parsing
  --error-format=short    print errors as path:line:column: error: message
  --threads=N             use at most N threads
  --trace                 print the result of each step";

struct Options {
    path: String,
    parse_only: bool,
    error_format: ErrorFormat,
    threads: usize,
    trace: bool,
}

fn parse_arguments(args: impl Iterator<Item = String>) -> Result<Options, String> {
    let mut path = None;
    let mut options = Options {
        path: String::new(),
        parse_only: false,
        error_format: ErrorFormat::Pretty,
        threads: thread::available_parallelism().map_or(1, NonZeroUsize::get),
        trace: false,
    };
    for arg in args {
        match arg.as_str() {
            "--parse-only" => options.parse_only = true,
            "--error-format=short" => options.error_format = ErrorFormat::Short,
            "--trace" => options.trace = true,
            _ if arg.starts_with("--threads=") => {
                let threads = arg["--threads=".len()..].parse().ok().filter(|threads| *threads > 0);
                options.threads = threads.ok_or("`--threads` needs a positive number")?;
            }
            _ if arg.starts_with('-') => return Err(format!("unknown option `{}`", arg)),
            _ if path.is_some() => return Err("expected only one path".to_string()),
            _ => path = Some(arg),
        }
    }
    options.path = path.ok_or("expected a file or a directory")?;
    Ok(options)
}

/// Errors with the index of the file they are in.
type FileErrors = Vec<(usize, Diagnostic)>;

fn compile(files: &[SourceFile], options: &Options) -> Result<(), FileErrors> {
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
        return Err(errors);
    }
    if options.trace {
        println!("{:#?}", programs);
    }
    if options.parse_only {
        return Ok(());
    }

    let source = |(file, program)| {
        let file: &SourceFile = file;
        Source { path: file.module.clone(), program }
    };
    let sources: Vec<Source> = files.iter().zip(&programs).map(source).collect();
    let checked = checker::check(&sources, options.threads)?;
    if options.trace {
        println!("{:#?}", checked);
    }
    Ok(())
}

fn run(options: &Options) -> ExitCode {
    let files = match module_system::load(Path::new(&options.path)) {
        Ok(files) => files,
        Err(error) => {
            eprintln!("error: {}", error);
            return ExitCode::FAILURE;
        }
    };
    match compile(&files, options) {
        Ok(()) => ExitCode::SUCCESS,
        Err(errors) => {
            for (index, error) in &errors {
                let file = &files[*index];
                report(error, &file.path.to_string_lossy(), &file.text, options.error_format);
            }
            ExitCode::FAILURE
        }
    }
}

fn main() -> ExitCode {
    let options = match parse_arguments(env::args().skip(1)) {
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
