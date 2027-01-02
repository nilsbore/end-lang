//! Checks the last form of programs with the checker in `proof`, which is written in Lean and proven. It has to accept what the compiler
//! accepts, and to find mistakes. That needs Lean, whose `lake` has to be in `PATH`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

/// The last form of these programs, each in a directory of its own.
fn forms(directory: &Path, programs: &[&str]) -> Vec<PathBuf> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(program) = programs.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                    let to = directory.join(program.replace('/', "_"));
                    let mut command = Command::new(env!("CARGO_BIN_EXE_dacapo"));
                    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join("cache");
                    command.args(["build", "-o"]).arg(directory.join(format!("{}.out", program.replace('/', "_")))).env("END_CACHE", cache);
                    let output = command.arg(format!("--emit-mir={}", to.display())).arg(program).current_dir(root()).output().unwrap();
                    assert!(output.status.success(), "{}: {}", program, String::from_utf8_lossy(&output.stderr));
                }
            });
        }
    });
    let mut found = Vec::new();
    let mut open: Vec<PathBuf> = programs.iter().map(|program| directory.join(program.replace('/', "_"))).collect();
    while let Some(path) = open.pop() {
        for entry in fs::read_dir(path).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() { open.push(path) } else { found.push(path) }
        }
    }
    found
}

/// What the checker prints, and its errors.
fn check(paths: &[PathBuf]) -> (String, String) {
    let output = Command::new(root().join("proof/.lake/build/bin/mircheck")).args(paths).output().unwrap();
    (String::from_utf8(output.stdout).unwrap(), String::from_utf8(output.stderr).unwrap())
}

#[test]
fn lean_agrees() {
    if Command::new("lake").arg("--version").output().is_err() {
        assert!(std::env::var_os("REQUIRE_LEAN").is_none(), "there is no `lake` in PATH");
        println!("skipped, because Lean is not installed");
        return;
    }
    // This also checks the proofs.
    let built = Command::new("lake").arg("build").current_dir(root().join("proof")).output().unwrap();
    let printed = String::from_utf8_lossy(&built.stdout);
    assert!(built.status.success() && !printed.contains("sorry"), "{}{}", printed, String::from_utf8_lossy(&built.stderr));

    let directory = tempfile::tempdir().unwrap();
    let programs = [
        "tests/mir/example.end", "tests/run/borrows.end", "tests/run/trees.end", "tests/run/unions.end", "tests/run/mut.end",
        "tests/run/changing_closures.end", "tests/run/lent_functions.end", "tests/run/borrowed_functions.end", "tests/run/cleanup.end", "tests/run/map_values.end", "tests/run/threads.end", "tests/run/weak.end",
        "tests/run/generic_unions.end", "tests/run/sizes.end", "tests/run/dyn.end", "tests/run/dyn_owners.end", "tests/run/hidden_results.end", "tests/run/generators.end", "tests/run/generator_owners.end", "tests/run/union_methods.end", "examples/shop.end", "examples/backup", "examples/runner",
    ];
    let paths = forms(directory.path(), &programs);
    // All modules of a program together also have to believe the right things about each other.
    let whole: Vec<PathBuf> = programs.iter().map(|program| directory.path().join(program.replace('/', "_"))).collect();
    let (printed, errors) = check(&whole);
    assert!(errors.is_empty(), "{}", errors);
    println!("{}", printed);

    // What a `dyn` is, which `src/mir/tests.rs` writes.
    let (printed, errors) = check(&[root().join("tests/mir/dyn.mir")]);
    assert!(errors.is_empty(), "{}", errors);
    println!("{}", printed);

    // Mistakes that nobody noticed before a rule was proven, and then one mistake in each file.
    let mut wrong: Vec<PathBuf> = fs::read_dir(root().join("tests/mir/wrong")).unwrap().map(|entry| entry.unwrap().path()).collect();
    assert!(!wrong.is_empty());
    let dyn_ = root().join("tests/mir/dyn.mir");
    for path in paths.iter().filter(|path| path.ends_with("main.mir")).chain([&dyn_]) {
        let text = fs::read_to_string(path).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        for (at, line) in lines.iter().enumerate() {
            // Where the program ends, nothing has to be released.
            let is_release = line.starts_with("  release ") && lines[at + 1..].iter().find(|line| is_end(line)).map_or(false, |end| !end.contains("unreachable") && end.trim() != "stop");
            if !(line.starts_with("  unique ") || is_release && (at % 10 == 0 || *path == dyn_)) {
                continue;
            }
            for twice in [false, true] {
                let mut lines = lines.clone();
                match (twice, is_release) {
                    (false, _) => drop(lines.remove(at)),
                    (true, true) => lines.insert(at, line),
                    // That would do nothing.
                    (true, false) => continue,
                }
                let path = directory.path().join(format!("wrong{}.mir", wrong.len()));
                fs::write(&path, lines.join("\n")).unwrap();
                wrong.push(path);
            }
        }
    }
    assert!(wrong.len() > 100, "{}", wrong.len());
    let (_, errors) = check(&wrong);
    for path in &wrong {
        assert!(errors.contains(&format!("{}: ", path.display())), "nobody notices the mistake in {}", fs::read_to_string(path).unwrap());
    }
}

fn is_end(line: &str) -> bool {
    ["goto", "branch", "switch", "return", "unreachable", "stop"].contains(&line.split_whitespace().next().unwrap_or_default())
}
