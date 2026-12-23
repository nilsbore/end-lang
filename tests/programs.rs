//! Runs the compiler on whole programs.
//!
//! `tests/pass` must compile. `tests/fail` must be rejected with the errors listed at the top of
//! the file, as `# error: line: text`.
//! A directory is a program with several modules, described by its `main.alg`.
//!
//! `# known-failure: reason` marks a program that the compiler gets wrong today. Such a program
//! must still go wrong, so the marker has to be removed together with the bug.
//! `cargo test --test programs -- --nocapture` lists them.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Outcome {
    code: Option<i32>,
    stderr: String,
}

fn compile(path: &Path, extra: &[&str]) -> Outcome {
    let output = Command::new(env!("CARGO_BIN_EXE_alg-lang"))
        .arg("--error-format=short")
        .args(extra)
        .arg(path)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .expect("the compiler should start");
    Outcome {
        code: output.status.code(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn programs(directory: &str) -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut paths: Vec<_> = fs::read_dir(root.join(directory))
        .expect(directory)
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.is_dir() || path.extension().map_or(false, |e| e == "alg"))
        .map(|path| path.strip_prefix(root).unwrap().to_path_buf())
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "no programs in {}", directory);
    paths
}

/// The values of the `# name: value` comments at the top of a program.
fn directives(path: &Path, name: &str) -> Vec<String> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
    let file = if path.is_dir() { path.join("main.alg") } else { path };
    let prefix = format!("# {}: ", name);
    fs::read_to_string(file)
        .unwrap()
        .lines()
        .take_while(|line| line.starts_with('#'))
        .filter_map(|line| line.strip_prefix(&prefix))
        .map(str::to_string)
        .collect()
}

fn check_pass(path: &Path) -> Result<(), String> {
    let outcome = compile(path, &[]);
    match outcome.code {
        Some(0) => Ok(()),
        code => Err(format!("exit code {:?}: {}", code, outcome.stderr)),
    }
}

fn check_fail(path: &Path) -> Result<(), String> {
    let expected = directives(path, "error");
    assert!(!expected.is_empty(), "{} lists no errors", path.display());
    let outcome = compile(path, &[]);
    match outcome.code {
        Some(1) => {}
        Some(0) => return Err("accepted".to_string()),
        code => return Err(format!("exit code {:?}: {}", code, outcome.stderr)),
    }
    for error in &expected {
        let (line, text) = error.split_once(": ").expect("`# error: line: text`");
        let place = format!("{}:{}:", path.display(), line);
        let found = outcome.stderr.lines().any(|line| {
            line.strip_prefix(&place).map_or(false, |rest| rest.contains(text))
        });
        if !found {
            return Err(format!("missing error `{}` in: {}", error, outcome.stderr));
        }
    }
    Ok(())
}

fn run(directory: &str, check: fn(&Path) -> Result<(), String>) {
    let mut problems = Vec::new();
    for path in programs(directory) {
        let known = directives(&path, "known-failure").pop();
        match (check(&path), known) {
            (Ok(()), None) => {}
            (Err(_), Some(reason)) => println!("known failure: {}: {}", path.display(), reason),
            (Err(error), None) => problems.push(format!("{}: {}", path.display(), error)),
            (Ok(()), Some(_)) => problems.push(format!(
                "{}: works now, remove its `known-failure` line",
                path.display()
            )),
        }
    }
    assert!(problems.is_empty(), "\n{}", problems.join("\n"));
}

#[test]
fn accepted_programs() {
    run("tests/pass", check_pass);
}

#[test]
fn rejected_programs() {
    run("tests/fail", check_fail);
}

#[test]
fn examples() {
    // An early sketch of a different syntax, kept for reference.
    const OLD_SYNTAX: &str = "simplified.alg";
    // Uses a library that does not exist yet: `Vec`, `tensor` and sizes as type parameters.
    const NEEDS_LIBRARY: &str = "syntax.alg";

    for path in programs("examples") {
        let name = path.file_name().unwrap().to_str().unwrap();
        if name == OLD_SYNTAX {
            continue;
        }
        let parsed = compile(&path, &["--parse-only"]);
        assert_eq!(parsed.code, Some(0), "{}: {}", path.display(), parsed.stderr);

        let checked = compile(&path, &[]);
        let expected = if name == NEEDS_LIBRARY { 1 } else { 0 };
        assert_eq!(checked.code, Some(expected), "{}: {}", path.display(), checked.stderr);
    }
}

#[test]
fn bad_command_lines_are_errors() {
    assert_eq!(compile(Path::new("does/not/exist.alg"), &[]).code, Some(1));
    assert_eq!(compile(Path::new("examples/const.alg"), &["--nonsense"]).code, Some(2));
}

#[test]
fn threads_do_not_change_the_output() {
    for path in ["examples/module_system", "examples/syntax_complete.alg", "examples/syntax.alg"] {
        let outputs = ["--threads=1", "--threads=2", "--threads=8"].map(|threads| {
            let output = Command::new(env!("CARGO_BIN_EXE_alg-lang"))
                .args(["--trace", threads, path])
                .current_dir(env!("CARGO_MANIFEST_DIR"))
                .output()
                .expect("the compiler should start");
            (output.status.code(), output.stdout, output.stderr)
        });
        assert!(outputs[0].1.len() > 1000 || !outputs[0].2.is_empty());
        assert!(outputs[0] == outputs[1] && outputs[1] == outputs[2], "{}", path);
    }
}
