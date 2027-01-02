//! Runs the compiler on whole programs.
//!
//! `tests/pass` must compile. `tests/fail` must be rejected with the errors listed at the top of
//! the file, as `# error: line: text`.
//! A directory is a program with several modules, described by its `main.end`.
//!
//! `# args: a b` are passed to the program, and `# stdin: text` is its input.
//! `tests/run` must compile and print what is in the `.out` file with the same name. `# exit: N`
//! gives the exit code if it is not 0, and `# stderr: text` something that must be in the errors.
//! `tests/build_fail` must pass the type checker, but cannot be compiled.
//!
//! `tests/constant_fail` has constants without a value, which `check` and `run` have to find.
//!
//! `tests/messages` has mistakes of every kind, and next to each file what is drawn for it. After a change to messages, look
//! at the difference that `UPDATE_MESSAGES=1 cargo test --test programs messages` makes.
//!
//! `# known-failure: reason` marks a program that the compiler gets wrong today. Such a program
//! must still go wrong, so the marker has to be removed together with the bug.
//! `cargo test --test programs -- --nocapture` lists them.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// `dacapo`, with a cache that is only for the tests.
fn compiler() -> Command {
    with_cache(env!("CARGO_BIN_EXE_dacapo"))
}

/// `endc`, the same without packages.
fn endc() -> Command {
    with_cache(env!("CARGO_BIN_EXE_endc"))
}

fn with_cache(program: &str) -> Command {
    let mut command = Command::new(program);
    command.env("END_CACHE", Path::new(env!("CARGO_TARGET_TMPDIR")).join("cache"));
    command
}

struct Outcome {
    code: Option<i32>,
    stderr: String,
}

fn compile(path: &Path, extra: &[&str]) -> Outcome {
    let output = compiler()
        // First, because they can start with a command.
        .args(extra)
        .arg("--error-format=short")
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
        .filter(|path| path.is_dir() || path.extension().map_or(false, |e| e == "end"))
        .map(|path| path.strip_prefix(root).unwrap().to_path_buf())
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "no programs in {}", directory);
    paths
}

/// The values of the `# name: value` comments at the top of a program.
fn directives(path: &Path, name: &str) -> Vec<String> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
    let file = if path.is_dir() { path.join("main.end") } else { path };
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
    let outcome = compile(path, &["check"]);
    match outcome.code {
        Some(0) => Ok(()),
        code => Err(format!("exit code {:?}: {}", code, outcome.stderr)),
    }
}

fn check_fail(path: &Path) -> Result<(), String> {
    fails(path, &["check"])
}

fn check_build_fail(path: &Path) -> Result<(), String> {
    check_pass(path)?;
    fails(path, &["run"])
}

fn check_constant_fail(path: &Path) -> Result<(), String> {
    fails(path, &["check"])?;
    fails(path, &["run"])?;
    fails(path, &["run", "--release"])
}

/// Run a program with the arguments and the input that it asks for.
fn run_with_input(mut command: Command, path: &Path) -> std::process::Output {
    for args in directives(path, "args") {
        command.args(args.split_whitespace());
    }
    command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = command.spawn().expect("the program should start");
    let input = directives(path, "stdin").join("").replace("\\n", "\n");
    // Programs that do not read their input may be done already.
    let _ = child.stdin.take().unwrap().write_all(input.as_bytes());
    child.wait_with_output().unwrap()
}

/// Run a program, at both ends of how much LLVM changes.
fn check_run(path: &Path) -> Result<(), String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let expected = fs::read_to_string(root.join(path.with_extension("out"))).unwrap();
    let code = directives(path, "exit").pop().map_or(0, |code| code.parse().unwrap());
    for optimize in ["--opt=0", "--opt=2"] {
        let mut command = compiler();
        command.args(["run", "--error-format=short", optimize]).arg(path).arg("--").current_dir(root);
        let output = run_with_input(command, path);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        if output.status.code() != Some(code) || stdout != expected {
            return Err(format!(
                "{}: exit code {:?}, printed:\n{}\n{}",
                optimize,
                output.status.code(),
                stdout,
                stderr
            ));
        }
        for text in directives(path, "stderr") {
            if !stderr.contains(&text) {
                return Err(format!("missing `{}` in: {}", text, stderr));
            }
        }
    }
    Ok(())
}

fn fails(path: &Path, extra: &[&str]) -> Result<(), String> {
    let expected = directives(path, "error");
    assert!(!expected.is_empty(), "{} lists no errors", path.display());
    let outcome = compile(path, extra);
    match outcome.code {
        Some(1) => {}
        Some(0) => return Err("accepted".to_string()),
        code => return Err(format!("exit code {:?}: {}", code, outcome.stderr)),
    }
    for error in &expected {
        let (line, text) = error.split_once(": ").expect("`# error: line: text`");
        let place = format!("{}:{}:", if path.is_dir() { path.join("main.end") } else { path.to_path_buf() }.display(), line).replace('\\', "/");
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
    let programs = programs(directory);
    // Compiling takes a while, so check a few at a time.
    let mut results = Vec::new();
    for some in programs.chunks(4) {
        std::thread::scope(|scope| {
            let checks: Vec<_> = some.iter().map(|path| scope.spawn(move || check(path))).collect();
            results.extend(checks.into_iter().map(|check| check.join().expect("a finished check")));
        });
    }
    for (path, result) in programs.iter().zip(results) {
        let known = directives(path, "known-failure").pop();
        match (result, known) {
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
fn constants_that_cannot_be_computed() {
    run("tests/constant_fail", check_constant_fail);
}

/// What computes constants can run whole programs, as long as they need nothing outside. It has to do what the compiled ones do.
#[test]
fn programs_do_the_same_without_compiling_them() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let programs = programs("tests/run");
    let next = std::sync::atomic::AtomicUsize::new(0);
    let done = std::sync::atomic::AtomicUsize::new(0);
    let work = || {
        while let Some(path) = programs.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
            let mut command = compiler();
            command.args(["run", "--interpret"]).arg(path).arg("--").current_dir(root);
            let output = run_with_input(command, path);
            let errors = String::from_utf8_lossy(&output.stderr);
            if errors.contains("this does not work without compiling it") {
                continue;
            }
            let code = directives(path, "exit").pop().map_or(0, |code| code.parse().unwrap());
            assert_eq!(output.status.code(), Some(code), "{}: {}", path.display(), errors);
            let expected = fs::read_to_string(root.join(path.with_extension("out"))).unwrap();
            assert!(String::from_utf8_lossy(&output.stdout) == expected, "{} prints something else", path.display());
            for text in directives(path, "stderr") {
                assert!(errors.contains(&text), "{}: missing `{}` in: {}", path.display(), text, errors);
            }
            done.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
    };
    std::thread::scope(|scope| (0..4).for_each(|_| drop(scope.spawn(work))));
    let done = done.into_inner();
    assert!(done >= 45, "only {} programs were possible", done);
}

#[test]
fn rejected_programs() {
    run("tests/fail", check_fail);
}

#[test]
fn messages_look_right() {
    let mut wrong = Vec::new();
    for path in programs("tests/messages").iter().filter(|path| path.is_dir() || path.extension().map_or(false, |end| end == "end")) {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let output = compiler().arg("check").arg(path.strip_prefix(root).unwrap_or(path)).current_dir(root).output().unwrap();
        let found = String::from_utf8(output.stderr).unwrap();
        let file = path.with_extension("out");
        if std::env::var_os("UPDATE_MESSAGES").is_some() {
            fs::write(&file, &found).unwrap();
        } else if fs::read_to_string(&file).unwrap_or_default() != found {
            wrong.push(format!("{} has other messages now:\n{}", path.display(), found));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn running_programs() {
    run("tests/run", check_run);
}

/// Everything that is allocated must be released, and nothing used after that.
#[test]
fn memory_is_released() {
    if Command::new("valgrind").arg("--version").output().is_err() {
        println!("skipped, because valgrind is not installed");
        return;
    }
    run("tests/run", |path| {
        // A program that is stopped by an error releases nothing.
        if directives(path, "exit") == ["101"] {
            return Ok(());
        }
        let directory = tempfile::tempdir().unwrap();
        let executable = directory.path().join("program");
        let built = compile(path, &["build", "--opt=0", "-o", executable.to_str().unwrap()]);
        if built.code != Some(0) {
            return Err(built.stderr);
        }
        let mut command = Command::new("valgrind");
        command
            .args(["-q", "--leak-check=full", "--errors-for-leak-kinds=definite,indirect,possible"])
            .arg("--error-exitcode=99")
            .arg(&executable);
        let output = run_with_input(command, path);
        match output.status.code() {
            Some(99) | None => Err(String::from_utf8_lossy(&output.stderr).into_owned()),
            Some(_) => Ok(()),
        }
    });
}

#[test]
fn programs_that_cannot_be_compiled() {
    run("tests/build_fail", check_build_fail);
}

/// The language reference must also work, and not only pass the type checker.
#[test]
fn the_syntax_example_runs() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let example = fs::read_to_string(root.join("examples/syntax_complete.end")).unwrap();
    let main = "
def main() -> () =
    print(example1())
    print(example2())
    print(example3())
    print(example4())
    print(quadratic(1.0, 2.0, 3.0, 4.0))
    print(unwrapOrDefault(Some(3), 4))
    let p: Person = {name=\"A\", age=1, address=\"here\"}
    print(processRichEntity(p))
    print(p.greet())
";
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("example.end");
    fs::write(&path, example + main).unwrap();
    let executable = directory.path().join("example");
    let built = compile(&path, &["build", "-o", executable.to_str().unwrap()]);
    assert_eq!(built.code, Some(0), "{}", built.stderr);
    let output = Command::new(&executable).output().unwrap();
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "Alice\n5.0\n1234567890\n5.85\n27.0\n3\n\
         Processing: Person(name=A, age=1) at here\nHello, I am Person(name=A, age=1)\n"
    );
}

#[test]
fn the_module_example_runs() {
    // Its result is 22100 + 75, of which most systems keep 8 bits.
    let code = if cfg!(windows) { 22175 } else { 159 };
    let outcome = compile(Path::new("examples/module_system"), &["run"]);
    assert_eq!((outcome.code, outcome.stderr.as_str()), (Some(code), ""));
}

#[test]
fn the_word_count_example_counts() {
    let mut command = compiler();
    command.args(["run", "examples/word_count.end"]).current_dir(env!("CARGO_MANIFEST_DIR"));
    command.stdin(Stdio::piped()).stdout(Stdio::piped());
    let mut child = command.spawn().unwrap();
    child.stdin.take().unwrap().write_all(b"b a c a\n  a b\n").unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(String::from_utf8_lossy(&output.stdout), "3 a\n2 b\n1 c\n");
}

/// `tests/mir/example.mir` is there to be read. After a change, `UPDATE_MESSAGES=1` writes it again.
#[test]
fn the_last_form_of_a_program_is_shown() {
    let directory = tempfile::tempdir().unwrap();
    let mut command = compiler();
    command.args(["build", "-o"]).arg(directory.path().join("program")).arg(format!("--emit-mir={}", directory.path().display()));
    assert!(command.arg("tests/mir/example.end").current_dir(env!("CARGO_MANIFEST_DIR")).status().unwrap().success());
    let found = fs::read_to_string(directory.path().join("main.mir")).unwrap();
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/mir/example.mir");
    if std::env::var_os("UPDATE_MESSAGES").is_some() {
        fs::write(&path, &found).unwrap();
    }
    assert_eq!(fs::read_to_string(&path).unwrap_or_default(), found);
}

/// Timing must not change what these programs print.
#[test]
fn threads_give_the_same_results() {
    let directory = tempfile::tempdir().unwrap();
    let root = env!("CARGO_MANIFEST_DIR");
    for name in ["threads", "mut_params", "weak", "constants_and_threads"] {
        let executable = directory.path().join(name);
        let source = format!("tests/run/{}.end", name);
        let mut build = compiler();
        build.args(["build", "-o"]).arg(&executable).arg(&source).current_dir(root);
        assert!(build.status().unwrap().success());
        let expected = fs::read_to_string(Path::new(root).join(&source).with_extension("out")).unwrap();
        for run in 0..32 {
            let threads = (run % 8 + 1).to_string();
            let output = Command::new(&executable).env("END_THREADS", &threads).output().unwrap();
            let errors = String::from_utf8_lossy(&output.stderr);
            assert!(output.status.success(), "{}, {} threads: {}", name, threads, errors);
            assert_eq!(String::from_utf8_lossy(&output.stdout), expected, "{}, {} threads", name, threads);
        }
    }
}

#[test]
fn the_pipeline_example_counts() {
    let mut command = compiler();
    command.args(["run", "examples/pipeline.end", "--", "a.txt", "b.txt"]).current_dir(env!("CARGO_MANIFEST_DIR"));
    let directory = tempfile::tempdir().unwrap();
    for (name, text) in [("a.txt", "one two"), ("b.txt", "three\n four  five")] {
        fs::write(directory.path().join(name), text).unwrap();
    }
    command.args([directory.path().join("a.txt"), directory.path().join("b.txt")]);
    let output = command.output().unwrap();
    // The first two do not exist.
    assert_eq!(String::from_utf8_lossy(&output.stdout), "5 words\n4\n");
}

#[test]
fn files_are_closed_and_report_problems() {
    let directory = tempfile::tempdir().unwrap();
    let path = |name: &str| directory.path().join(name);
    fs::write(path("in.txt"), "an error\nfine\r\nno error here").unwrap();
    fs::write(path("bad.txt"), b"ok\n\xff\xfe\nmore\n").unwrap();
    let run = |word: &str, source: &Path, target: &Path| {
        let mut command = compiler();
        command.args(["run", "examples/log_lines.end", "--", word]).args([source, target]);
        let output = command.current_dir(env!("CARGO_MANIFEST_DIR")).output().unwrap();
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        (output.status.code().unwrap(), text(&output.stdout), text(&output.stderr))
    };
    let (code, printed, _) = run("error", &path("in.txt"), &path("out.txt"));
    assert_eq!((code, printed.as_str()), (0, "2 lines\n"));
    assert_eq!(fs::read_to_string(path("out.txt")).unwrap(), "an error\nno error here\n");
    let (code, _, errors) = run("a", &path("none"), &path("out.txt"));
    assert!(code == 1 && errors.contains("No such file"), "{}", errors);
    let (code, _, errors) = run("a", directory.path(), &path("out.txt"));
    assert!(code == 1 && errors.contains("Is a directory"), "{}", errors);
    let (code, printed, errors) = run("o", &path("bad.txt"), &path("out.txt"));
    assert_eq!((code, printed.as_str()), (1, ""));
    assert!(errors.contains("bad.txt: line 2 is not valid UTF-8"), "{}", errors);
    if Path::new("/dev/full").exists() {
        let (code, _, errors) = run("error", &path("in.txt"), Path::new("/dev/full"));
        assert!(code == 1 && errors.contains("No space left"), "{}", errors);
    }
}

/// They are printed, and the program does not end as if it had worked.
#[test]
fn problems_with_files_are_not_lost() {
    let directory = tempfile::tempdir().unwrap();
    let path = |name: &str| directory.path().join(name);
    fs::write(path("bad.txt"), b"ok\n\xff\n").unwrap();
    let run = |code: &str, test: bool| {
        fs::write(path("a.end"), code).unwrap();
        let output = compiler().arg(if test { "test" } else { "run" }).arg("a.end").current_dir(directory.path()).output().unwrap();
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        (output.status.code().unwrap(), text(&output.stdout), text(&output.stderr))
    };
    let read = "for line in File.open(path(\"bad.txt\"))?: print(line)";
    let main = |result: &str, code: &str, end: &str| format!("def main() -> {} =\n    {}\n    print(\"end\")\n    {}\n", result, code, end);
    let (code, printed, errors) = run(&main("Result[(), FileError]", read, "Ok(())"), false);
    assert_eq!((code, &printed[..], &errors[..]), (1, "ok\nend\n", "bad.txt: line 2 is not valid UTF-8\n"));
    // Another code says more.
    let read = "match File.open(path(\"bad.txt\")):\n    | Ok(file) => print(file.readLine() == file.readLine())\n    | Err(e) => print(e)";
    assert_eq!(run(&main("i32", read, "7"), false).0, 7);
    // In a task, and in a test.
    let task = "spawn(fn() => match File.open(path(\"bad.txt\")):\n        | Ok(file) => file.readLine().or(\"\") + file.readLine().or(\"\")\n        | Err(e) => e.message)";
    assert_eq!(run(&main("()", task, "()"), false).0, 1);
    let test = "def test \"reads\" -> Result[(), FileError] =\n    for line in File.open(path(\"bad.txt\"))?: print(line)\n    Ok(())\n";
    let (code, printed, _) = run(test, true);
    assert!(code == 1 && printed.contains("not valid UTF-8"), "{}", printed);
    // Somebody asked.
    let asked = "let file = File.open(path(\"bad.txt\"))?\n    for line in file: print(line)\n    print(file.give.close().isErr())";
    assert_eq!(run(&main("Result[(), FileError]", asked, "Ok(())"), false), (0, "ok\ntrue\nend\n".into(), String::new()));
    if Path::new("/dev/full").exists() {
        let write = "File.create(path(\"/dev/full\"))?.write(\"a\")";
        let (code, _, errors) = run(&main("Result[(), FileError]", write, "Ok(())"), false);
        assert!(code == 1 && errors.contains("No space left"), "{} {}", code, errors);
        let write = "print(writeTo(path(\"/dev/full\"), fn(out) => out.write(\"a\")).isErr())";
        assert_eq!(run(&main("()", write, "()"), false), (0, "true\nend\n".into(), String::new()));
    }
}

#[test]
fn directories_can_be_made_and_listed() {
    let directory = tempfile::tempdir().unwrap();
    let source = directory.path().join("directories.end");
    let program = r#"
def show(r: Result[T, FileError]) -> () for T: ToString = match r:
    | Ok(x) => print(x)
    | Err(NotFound(e)) => print("NotFound " + e.message)
    | Err(NoPermission(e)) => print("NoPermission " + e.message)
    | Err(e) => print("other " + e.message)
def main() -> () =
    let d = path(args()[0])
    show(makeDirectory(d / "a/b/c"))
    show(makeDirectory(d / "a/b/c/"))
    show(makeDirectory(d / "/a//x"))
    show(writeFile(d / "a/z.txt", ""))
    show(writeFile(d / "a/.h", ""))
    show(listDirectory(d / "a"))
    show(listDirectory(d / "a/b/c"))
    show(listDirectory(d / "a/z.txt"))
    show(makeDirectory(d / "a/z.txt"))
    show(makeDirectory(d / "a/z.txt/q"))
"#;
    fs::write(&source, program).unwrap();
    let output = compiler().arg("run").arg(&source).arg("--").arg(directory.path()).output().unwrap();
    let printed = String::from_utf8_lossy(&output.stdout).replace(&directory.path().to_str().unwrap().replace('\\', "/"), "D");
    assert_eq!(
        printed,
        "()\n()\n()\n()\n()\n[D/a/.h, D/a/b, D/a/x, D/a/z.txt]\n[]\nNotFound D/a/z.txt: Not a directory\n\
         other D/a/z.txt: File exists\nNotFound D/a/z.txt/q: Not a directory\n"
    );
}

#[test]
fn the_interface_reacts_to_commands_and_threads() {
    let directory = tempfile::tempdir().unwrap();
    let program = directory.path().join("gui");
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/todo");
    let built = compiler().args(["build", "-o"]).args([&program, &source]).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));

    // What another thread changes shows up without a command. A thread that waits for the input is not in the way,
    // also if only one can run at a time.
    for threads in ["1", "4"] {
        // A view with a timer updates itself, and the timer stops with it.
        let mut running = Command::new(&program)
            .env("END_THREADS", threads)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = running.stdin.take().unwrap();
        let mut lines = BufReader::new(running.stdout.take().unwrap()).lines().map(|line| line.unwrap());
        input.write_all(b"6\n").unwrap();
        assert!(lines.any(|line| line == "Time: 0.0"));
        assert!(lines.any(|line| line == "Time: 0.2"));
        input.write_all(b"6\nquit\n").unwrap();
        let rest: Vec<_> = lines.collect();
        assert!(rest.iter().any(|line| line.ends_with("removed 2")), "{:?}", rest);
        assert!(running.wait().unwrap().success());

        let mut running = Command::new(&program)
            .env("END_THREADS", threads)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = running.stdin.take().unwrap();
        let mut lines = BufReader::new(running.stdout.take().unwrap()).lines().map(|line| line.unwrap());
        input.write_all(b"1 milk\n2\n3\n").unwrap();
        assert!(lines.any(|line| line == "Todos (4 open), loaded 3"));
        input.write_all(b"5\nquit\n").unwrap();
        let rest: Vec<_> = lines.collect();
        assert!(rest.iter().any(|line| line == "Todos (3 open), loaded 3"), "{:?}", rest);
        assert!(rest.iter().any(|line| line.starts_with("[5] [x] done  milk (done)")), "{:?}", rest);
        assert!(running.wait().unwrap().success());
    }
}

#[test]
fn files_have_types_for_errors() {
    let directory = tempfile::tempdir().unwrap();
    let path = |name: &str| directory.path().join(name);
    fs::write(path("bad"), b"ok\n\xff\n").unwrap();
    let source = path("files.end");
    let program = r#"
def kind(e: FileError) -> String = match e:
    | NotFound(e) => "NotFound " + e.message
    | NoPermission => "NoPermission"
    | NotText(e) => "NotText " + e.message
    | IoError(e) => "IoError " + e.message
def show(r: Result[T, FileError]) -> () for T: type = match r:
    | Ok(_) => print("ok")
    | Err(e) => print(kind(e))
def closed(path: Path) -> Result[(), FileError] =
    let file = File.open(path)?
    for line in file: print(line)
    file.give.close()?
    Ok(())
def written(path: Path) -> Result[(), FileError] =
    let file = File.create(path)?
    file.write("text")
    file.give.close()?
    Ok(())
def removed(path: Path) -> Result[(), FileError] = Ok(removeFile(path)?)
def main() -> Result[(), FileError] =
    show(readFile(path("none")))
    show(readFile(path("bad")))
    show(readFile(path(".")))
    show(closed(path("none/x")))
    show(closed(path("bad")))
    show(written(path("none/x")))
    show(written(path("new")))
    show(removed(path("new")))
    show(removed(path("new")))
    if args().len() > 0: show(removed(path(args()[0])))
    print(readFile(path("last"))?)
    Ok(())
"#;
    fs::write(&source, program).unwrap();
    let mut command = compiler();
    command.current_dir(directory.path()).args(["run", "files.end", "--"]);
    let has_proc = Path::new("/proc/version").exists();
    if has_proc {
        // Nobody can remove this.
        command.arg("/proc/version");
    }
    let output = command.output().unwrap();
    let invalid = "NotText bad: line 2 is not valid UTF-8";
    let missing = "No such file or directory";
    let expected = format!(
        "NotFound none: {missing}\n{invalid}\nIoError .: Is a directory\nNotFound none/x: {missing}\nok\n{invalid}\n\
         NotFound none/x: {missing}\nok\nok\nNotFound new: {missing}\n{}",
        if has_proc { "NoPermission\n" } else { "" }
    );
    assert_eq!(String::from_utf8_lossy(&output.stdout), expected);
    assert_eq!(String::from_utf8_lossy(&output.stderr), format!("error: last: {missing}\n"));
    assert_eq!(output.status.code(), Some(1));
}

#[test]
fn files_can_be_shared_and_not_used_after_closing() {
    let directory = tempfile::tempdir().unwrap();
    let source = directory.path().join("files.end");
    fs::write(
        &source,
        "
def main() -> () =
    let path = path(args()[0])
    match File.create(path):
    | Ok(file) =>
        let tasks = collect(range(0, 4)).map(fn(i) => spawn(fn() =>
            for k in range(0, 100): file.write(\"abc\\n\")))
        for task in tasks: task.wait()
        print(file.give.close().isOk())
    | Err(error) => print(error.message)
    for i in range(0, 2000): check(File.open(path))
    match File.open(path):
    | Ok(file) =>
        # Another owner still means the same file.
        let same = file.share
        let _ = same.give.close()
        let other = File.open(path)
        print(\"before\")
        print(file.readLine())
    | Err(error) => print(error.message)
    print(\"after\")
"
        .to_string()
            + "
def check(file: Result[Reader, FileError]) -> () = match file:
    | Ok(_) => ()
    | Err(error) => panic(error.message)
",
    )
    .unwrap();
    let data = directory.path().join("data.txt");
    let output = compiler().arg("run").arg(&source).arg("--").arg(&data).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&output.stdout), "true\nbefore\n");
    assert!(String::from_utf8_lossy(&output.stderr).contains("data.txt was closed already, through another share of it"));
    assert_eq!(fs::read_to_string(&data).unwrap(), "abc\n".repeat(400));
}

#[test]
fn the_sales_pipeline_does_not_depend_on_threads() {
    let directory = tempfile::tempdir().unwrap();
    let data = directory.path().join("data");
    let program = directory.path().join("sales");
    let built = compiler()
        .args(["build", "-o"])
        .args([&program, &Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/sales")])
        .output()
        .unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let made = Command::new(&program).arg("make").arg(&data).args(["4", "5000"]).output().unwrap();
    assert!(made.status.success(), "{:?}", made);
    // One shop did not send its file. The others still count.
    fs::remove_file(data.join("shop2.csv")).unwrap();
    // One row of each kind, with a result that is easy to check.
    let rows = "order,date,product,customer,quantity,price\n\
                a,2024-02-29,P1001,\"Smith,  \"\"Al\"\"\",2,\"EUR 1,234.5\"\n\
                a,2024-02-29,P1001,x,2,1\n\
                b,29.02.2023,P1001,x,1,1\n\
                c,1/2/2024,p1000,-,1,0.05\n\
                d,1/2/2024,P1,x,1,1\n\
                e,1/2/2024,P1001,x,0,1\n\
                f,1/2/2024,P1001,x,1,\n\
                g,1/2/2024\n\
                h,1/2/2024,P1001,\"x,1,1\n";
    fs::write(data.join("shop3.csv"), rows).unwrap();

    let run = |threads: &str| {
        let output = Command::new(&program).arg("run").arg(&data).env("END_THREADS", threads).output().unwrap();
        assert!(output.status.success(), "{:?}", output);
        let warning = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(warning.contains("shop2.csv: No such file"), "{}", warning);
        ["clean.csv", "rejected.csv", "report.txt"].map(|name| fs::read_to_string(data.join(name)).unwrap())
    };
    let first = run("1");
    let ends_with = |text: &str, end: &str| assert!(text.ends_with(end), "{}", &text[text.len() - end.len()..]);
    ends_with(
        &first[0],
        "\na,2024-02-29,Shop 3,Garden,Garden item 1,\"Smith, \"\"Al\"\"\",2,2469.00\n\
         c,2024-01-02,Shop 3,Kitchen,\"Kitchen item 0, large\",(guest),1,0.05\n",
    );
    ends_with(
        &first[1],
        "\nshop3.csv,4,date is invalid: 29.02.2023\nshop3.csv,6,unknown product P1\nshop3.csv,7,quantity is invalid: 0\n\
         shop3.csv,8,price is missing\nshop3.csv,9,\"expected 6 columns, found 2\"\n\
         shop3.csv,10,quotes of field 4 are not closed\n",
    );
    assert!(first[0].lines().count() > 9000);
    assert!(run("2") == first && run("7") == first);
}

#[test]
fn examples() {
    // An early sketch of a different syntax, kept for reference.
    const OLD_SYNTAX: &str = "simplified.end";

    for path in programs("examples") {
        let name = path.file_name().unwrap().to_str().unwrap();
        if name == OLD_SYNTAX {
            continue;
        }
        if !path.join("dacapo.toml").is_file() {
            let parsed = endc().arg("--parse-only").arg(&path).current_dir(env!("CARGO_MANIFEST_DIR")).output().unwrap();
            assert!(parsed.status.success(), "{}: {:?}", path.display(), parsed);
        }

        let checked = compile(&path, &["check"]);
        assert_eq!(checked.code, Some(0), "{}: {}", path.display(), checked.stderr);
    }
}

#[test]
fn bad_command_lines_are_errors() {
    assert_eq!(compile(Path::new("does/not/exist.end"), &["check"]).code, Some(1));
    for wrong in [&["check", "--nonsense"][..], &["build", "--opt=4"], &["check", "--threads=0"], &["check", "-o", "x"], &["doc"], &["doc", "--library", "-o", "x"], &["check", "--library"], &["run", "-o", "x"], &["fly"], &[]] {
        assert_eq!(compile(Path::new("examples/const.end"), wrong).code, Some(2), "{:?}", wrong);
    }
}

#[test]
fn threads_do_not_change_the_output() {
    for path in ["examples/module_system", "examples/syntax_complete.end", "examples/syntax.end"] {
        let outputs = ["--threads=1", "--threads=2", "--threads=8"].map(|threads| {
            let output = endc()
                .args(["--check", "--trace", threads, path])
                .current_dir(env!("CARGO_MANIFEST_DIR"))
                .output()
                .expect("the compiler should start");
            (output.status.code(), output.stdout, output.stderr)
        });
        assert!(outputs[0].1.len() > 1000 || !outputs[0].2.is_empty());
        assert!(outputs[0] == outputs[1] && outputs[1] == outputs[2], "{}", path);
    }
}

#[test]
fn threads_do_not_change_the_code() {
    let code = ["--threads=1", "--threads=8"].map(|threads| {
        let directory = tempfile::tempdir().unwrap();
        let emit = format!("--emit-llvm={}", directory.path().display());
        let executable = directory.path().join("program");
        let arguments = ["build", threads, &emit, "-o", executable.to_str().unwrap()];
        let outcome = compile(Path::new("examples/module_system"), &arguments);
        assert_eq!(outcome.code, Some(0), "{}", outcome.stderr);
        let mut files: Vec<_> = fs::read_dir(directory.path())
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.extension().map_or(false, |e| e == "ll"))
            .collect();
        files.sort();
        // One for each module, and the prelude.
        assert_eq!(files.len(), 8);
        files.iter().map(|path| fs::read_to_string(path).unwrap()).collect::<Vec<_>>()
    });
    assert!(code[0] == code[1]);
}

fn objects_in(cache: &Path) -> usize {
    let files = fs::read_dir(cache).into_iter().flatten().flatten();
    files.filter(|file| file.path().extension().map_or(false, |ending| ending == "o")).count()
}

#[test]
fn only_changed_modules_are_compiled_again() {
    let directory = tempfile::tempdir().unwrap();
    let cache = directory.path().join("cache");
    let program = directory.path().join("program");
    fs::create_dir(&program).unwrap();
    let write = |name: &str, text: &str| fs::write(program.join(name), text).unwrap();
    // Builds, runs, and tells how many object files are in the cache.
    let build = |extra: &[&str], expected: &str| {
        let executable = directory.path().join("executable");
        let mut command = compiler();
        command.env("END_CACHE", &cache).args(["build", "-o"]).arg(&executable).args(extra).arg(&program);
        let built = command.output().unwrap();
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        let output = Command::new(&executable).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&output.stdout), expected);
        objects_in(&cache)
    };
    write("main.end", "from a import f\nfrom b import g\ndef main() -> () = print(f() + g())\n");
    write("a.end", "export def f() -> i32 = 1\n");
    write("b.end", "export def g() -> i32 = 10\n");
    assert_eq!(build(&["--no-cache"], "11\n"), 0);
    // Three modules, the prelude and two files of the runtime.
    assert_eq!(build(&[], "11\n"), 6);
    assert_eq!(build(&[], "11\n"), 6);
    write("a.end", "export def f() -> i32 = 2\n");
    assert_eq!(build(&[], "12\n"), 7);
    // A generic function is part of the modules that use it.
    write("a.end", "export def f() -> i32 = 2\nexport def h(x: given T) -> T for T: type = x\n");
    assert_eq!(build(&[], "12\n"), 7);
    write("b.end", "from a import h\nexport def g() -> i32 = h(20)\n");
    assert_eq!(build(&[], "22\n"), 8);
    assert_eq!(build(&["--release"], "22\n"), 14);
}

/// Programs in a directory, built with a `clang` that writes down what it is asked for.
#[cfg(unix)]
struct Watched {
    directory: tempfile::TempDir,
}

#[cfg(unix)]
impl Watched {
    fn new(files: &[(&str, &str)]) -> Watched {
        use std::os::unix::fs::PermissionsExt;
        let watched = Watched { directory: tempfile::tempdir().unwrap() };
        let clang = std::env::var("CLANG").unwrap_or("clang".to_string());
        let script = watched.path("clang.sh");
        fs::write(&script, format!("#!/bin/sh\necho \"$@\" >> '{}'\nexec {} \"$@\"\n", watched.path("calls").display(), clang)).unwrap();
        fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
        fs::create_dir(watched.path("program")).unwrap();
        files.iter().for_each(|(name, text)| watched.write(name, text));
        watched
    }

    fn path(&self, name: &str) -> PathBuf {
        self.directory.path().join(name)
    }

    fn write(&self, name: &str, text: &str) {
        fs::write(self.path("program").join(name), text).unwrap();
    }

    /// The code and output of the compiler or program, and how often `clang` has compiled and linked.
    fn run(&self, arguments: &[&str]) -> (Option<i32>, String, usize, usize) {
        let _ = fs::remove_file(self.path("calls"));
        let mut command = compiler();
        command.env("END_CACHE", self.path("cache")).env("CLANG", self.path("clang.sh"));
        let output = command.args(arguments).arg(self.path("program")).output().unwrap();
        let calls = fs::read_to_string(self.path("calls")).unwrap_or_default();
        let compiled = calls.lines().filter(|call| call.split(' ').any(|word| word == "-c")).count();
        let linked = calls.lines().filter(|call| !call.contains("--version")).count() - compiled;
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned() + &String::from_utf8_lossy(&output.stderr), compiled, linked)
    }

    fn prints(&self, expected: &str, compiled: usize, linked: usize) {
        assert_eq!(self.run(&["run"]), (Some(0), expected.to_string(), compiled, linked));
    }
}

#[test]
#[cfg(unix)]
fn nothing_is_done_if_nothing_has_changed() {
    let program = Watched::new(&[
        ("main.end", "from a import f\ndef main() -> () = print(f())\ndef test \"f\" = assert(f() > 0)\n"),
        ("a.end", "export def f() -> i32 = 1\n"),
    ]);
    // Two modules, the prelude and two files of the runtime.
    program.prints("1\n", 5, 1);
    program.prints("1\n", 0, 0);
    // A program with tests is another one.
    let (code, output, compiled, linked) = program.run(&["test"]);
    assert!(code == Some(0) && output.contains("main: f"), "{}", output);
    assert_eq!((compiled, linked), (1, 1));
    let (code, output, compiled, linked) = program.run(&["test"]);
    assert!(code == Some(0) && output.contains("main: f"), "{}", output);
    assert_eq!((compiled, linked), (0, 0));

    // The same code does not have to be linked again.
    program.write("a.end", "export def f() -> i32 = 1\n# one\n");
    program.prints("1\n", 0, 0);
    // Debuggers have to know that the function is in another line now.
    program.write("a.end", "# one\nexport def f() -> i32 = 1\n");
    program.prints("1\n", 1, 1);
    program.write("a.end", "export def f() -> i32 = 2\n");
    program.prints("2\n", 1, 1);
    program.write("a.end", "export def f() -> i32 = 1\n");
    program.prints("1\n", 0, 0);

    // Somebody has changed the program that was made. So it is made again.
    let output = program.path("output");
    fs::write(&output, "old").unwrap();
    assert_eq!(program.run(&["build", "-o", output.to_str().unwrap()]).0, Some(0));
    assert_eq!(Command::new(&output).output().unwrap().stdout, b"1\n");
    assert_eq!(program.run(&["build", "-o", "/dev/null"]).0, Some(0));
    assert!(!fs::metadata("/dev/null").unwrap().is_file());

    // Pages about a program are not the program.
    let pages = program.path("pages");
    let (code, output, ..) = program.run(&["doc", "-o", pages.to_str().unwrap()]);
    assert!(code == Some(0) && output.starts_with("wrote ") && pages.is_dir(), "{}", output);

    let (code, _, compiled, linked) = program.run(&["run", "--no-cache"]);
    assert_eq!((code, compiled, linked), (Some(0), 5, 1));
}

#[test]
#[cfg(unix)]
fn mistakes_are_found_next_to_modules_from_the_cache() {
    let program = Watched::new(&[
        ("main.end", "from a import x\ndef main() -> () = print(x)\n"),
        ("a.end", "from b import f\nexport def x: i32 = f(1)\n"),
        ("b.end", "export def y: i32 = 5 + 1\nexport def f(n: i32) -> i32 = n\n"),
    ]);
    // Three modules, the library, the constants and the runtime.
    program.prints("1\n", 7, 1);
    // Only what these two modules do together is wrong, and one of them has not changed.
    program.write("b.end", "from a import x\nexport def y: i32 = 5 + 1\nexport def f(n: i32) -> i32 = n + x\n");
    let (code, output, ..) = program.run(&["run"]);
    assert!(code == Some(1) && output.contains("the value of `x` depends on itself"), "{}", output);
    program.write("b.end", "export def y: i32 = 5 + 1\nexport def f(n: i32) -> i32 = \"a\"\n");
    assert_eq!(program.run(&["run"]).0, Some(1));
    // Mistakes are not remembered as something that works.
    assert_eq!(program.run(&["run"]).0, Some(1));
}

#[test]
#[cfg(unix)]
fn constants_change_with_the_functions_that_they_use() {
    let program = Watched::new(&[
        ("main.end", "from a import x\ndef main() -> () = print(x)\n"),
        ("a.end", "from b import f\nexport def x: i32 = f(1)\nexport def y: i32 = 2 * 3\n"),
        ("b.end", "from c import g\nexport def f(n: i32) -> i32 = n + g()\n"),
        ("c.end", "export def g() -> i32 = 1\n"),
        ("d.end", "export def h() -> i32 = 1\n"),
    ]);
    program.prints("2\n", 8, 1);
    // Only that module and the constants, and not the one with the constant, or the one that uses it
    program.write("c.end", "export def g() -> i32 = 2\n");
    program.prints("3\n", 2, 1);
    // The value is the same.
    program.write("c.end", "export def g() -> i32 = 1 + 1\n");
    program.prints("3\n", 1, 1);
    program.write("main.end", "from a import x\ndef main() -> () = print(x + 1)\n");
    program.prints("4\n", 1, 1);
    // A function in a constant, also one that belongs to another module
    program.write("c.end", "export def g() -> i32 = adders[0](5)\ndef adders: Vec[dyn (i32) -> i32] = [adder(1).dyn]\ndef adder(n: i32) -> (i32) -> i32 = fn(x) => x + n\n");
    program.prints("8\n", 2, 1);
    // Now it is computed later.
    program.write("a.end", "from b import f\nexport def lazy x: i32 = f(1)\nexport def y: i32 = 2 * 3\n");
    program.write("c.end", "export def g() -> i32 = args().len() + 5\n");
    let (code, output, ..) = program.run(&["run"]);
    assert!(code == Some(0) && output == "7\n", "{}", output);
    // Everybody sees this one, so it needs no function.
    program.write("main.end", "from a import y\ndef main() -> () = print(y)\n");
    program.prints("6\n", 1, 1);
    program.write("a.end", "from b import f\nexport def y: i32 = 2 * 3\n");
    program.write("c.end", "export def g() -> i32 = 1\n");
    assert_eq!(program.run(&["run"]).0, Some(0));
    // It is wrong, although neither its module nor any that uses it has changed.
    program.write("a.end", "from b import f\nexport def x: i32 = 10 / f(1)\nexport def y: i32 = 2 * 3\n");
    program.prints("6\n", 0, 0);
    program.write("c.end", "export def g() -> i32 = -1\n");
    for _ in 0..2 {
        let (code, output, ..) = program.run(&["run"]);
        assert!(code == Some(1) && output.contains("the constant `x` cannot be computed: division by zero"), "{}", output);
    }
}

#[test]
#[cfg(unix)]
fn sizes_change_with_the_functions_that_they_use() {
    let program = Watched::new(&[
        ("main.end", "from a import made\ndef main() -> () = print(made().len())\n"),
        ("a.end", "from b import f\ndef n: i32 = f(1)\nexport def made() -> Array[i32, n] = Array.filled(0)\n"),
        ("b.end", "export def f(n: i32) -> i32 = n + 1\n"),
    ]);
    program.prints("2\n", 5 + 1, 1);
    // The size is the same, so nobody else has to know.
    program.write("b.end", "export def f(n: i32) -> i32 = 1 + n\n");
    program.prints("2\n", 1, 1);
    // Now the types in all modules are others, although only this body has changed.
    program.write("b.end", "export def f(n: i32) -> i32 = n + 2\n");
    let (code, output, compiled, _) = program.run(&["run"]);
    assert!(code == Some(0) && output == "3\n" && compiled >= 3, "{} {}", output, compiled);
    program.write("main.end", "from a import made\ndef main() -> () =\n    let x: Array[i32, 3] = made()\n    print(x.len())\n");
    assert_eq!(program.run(&["run"]).1, "3\n");
    // So a change in one module can be a mistake in another one.
    program.write("b.end", "export def f(n: i32) -> i32 = n + 3\n");
    let (code, output, ..) = program.run(&["run"]);
    assert!(code == Some(1) && output.contains("expected `Array[i32, 3]`, found `Array[i32, 4]`"), "{}", output);
}

#[test]
#[cfg(unix)]
fn modules_that_are_not_used_are_not_compiled() {
    let program = Watched::new(&[
        ("main.end", "def main() -> () = print(1)\n"),
        ("other.end", "from more import g\nexport def f() -> i32 = g()\n"),
        ("more.end", "export def g() -> i32 = 2\n"),
    ]);
    program.prints("1\n", 4, 1);
    program.write("other.end", "from more import g\nexport def f() -> i32 = g() + 1\n");
    program.prints("1\n", 0, 0);
    // Mistakes in there are still found.
    program.write("other.end", "export def f() -> i32 = \"a\"\n");
    assert_eq!(program.run(&["run"]).0, Some(1));
    program.write("other.end", "from more import g\nexport def f() -> i32 = g()\n");
    program.write("main.end", "from other import f\ndef main() -> () = print(f())\n");
    program.prints("2\n", 3, 1);
    // A test needs its module.
    program.write("main.end", "def main() -> () = print(1)\n");
    program.write("more.end", "export def g() -> i32 = 2\ndef test \"g\" = assertEqual(g(), 2)\n");
    let (code, output, ..) = program.run(&["test"]);
    assert!(code == Some(0) && output.contains("more: g"), "{}", output);
}

#[test]
#[cfg(unix)]
fn changes_of_c_files_are_noticed() {
    let program = Watched::new(&[
        ("main.end", "from a import f\ndef main() -> () = print(f())\n"),
        ("a.end", "def number() -> i32 = c\nexport def f() -> i32 = number()\n"),
        ("a.c", "#include \"a.end.h\"\n#include \"number.h\"\nint32_t a_number(void) { return NUMBER; }\n"),
        ("number.h", "#define NUMBER 3 // \u{e9}\n"),
    ]);
    program.prints("3\n", 6, 1);
    program.prints("3\n", 0, 0);
    program.write("number.h", "#define NUMBER 4\n");
    program.prints("4\n", 1, 1);
    program.write("a.c", "#include \"a.end.h\"\nint32_t a_number(void) { return 5; }\n");
    program.prints("5\n", 1, 1);
    program.prints("5\n", 0, 0);
}

#[test]
fn a_full_stack_ends_the_program() {
    let directory = tempfile::tempdir().unwrap();
    let source = directory.path().join("deep.end");
    std::fs::write(
        &source,
        r#"
def deep(n: i32) -> i32 = deep(n + 1) + n % 3

# Each call needs more than the page after the stack.
def large(n: i32) -> i32 =
    let a: Array[i64, 60000] = Array.filled(i64(n))
    if n < 0: return i32(a[0])
    large(n + 1) + i32(a[n])

def main() -> () =
    print("before")
    match args()[0]:
    | "deep" => print(deep(1))
    | "large" => print(large(1))
    | "task" => print(spawn(fn() => deep(1)).wait())
    | _ => print(spawn(fn() => large(1)).wait())
"#,
    )
    .unwrap();
    for optimize in ["--opt=0", "--opt=2"] {
        let program = directory.path().join("deep");
        let output = compiler().args(["build", optimize, "-o"]).args([&program, &source]).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        for how in ["deep", "large", "task", "large task"] {
            let output = Command::new(&program).arg(how).output().unwrap();
            assert_eq!(output.status.code(), Some(101), "{} {}", optimize, how);
            assert_eq!(String::from_utf8_lossy(&output.stdout), "before\n");
            assert!(String::from_utf8_lossy(&output.stderr).starts_with("too many calls inside each other"));
        }
    }
}

/// `readArgs` ends the program itself.
#[test]
fn arguments_are_read_before_anything_else() {
    let directory = tempfile::tempdir().unwrap();
    let program = directory.path().join("toml");
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/toml.end");
    let built = compiler().args(["build", "-o"]).args([&program, &source]).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    fs::write(directory.path().join("a.toml"), "x = 1\n[y]\nz = 2024-05-01\n").unwrap();
    let run = |args: &[&str]| {
        let output = Command::new(&program).args(args).current_dir(directory.path()).output().unwrap();
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        (output.status.code().unwrap(), text(&output.stdout), text(&output.stderr))
    };
    assert_eq!(run(&["json", "a.toml"]), (0, "{\"x\":1,\"y\":{\"z\":\"2024-05-01\"}}\n".into(), String::new()));
    assert_eq!(run(&["show", "a.toml", "y.q"]), (1, String::new(), "error: y.q is missing\n".into()));
    let (code, printed, errors) = run(&["json", "a.toml", "--help"]);
    assert!(code == 0 && printed.contains("--pretty -p  with line breaks") && errors.is_empty(), "{}", printed);
    let (code, printed, errors) = run(&["json", "--prety"]);
    assert!(code == 2 && printed.is_empty() && errors.starts_with("there is no option `--prety`. Did you mean `--pretty`?\nFILE is missing"), "{}", errors);
}

#[test]
fn the_runner_only_does_what_is_needed() {
    let directory = tempfile::tempdir().unwrap();
    let program = directory.path().join("runner");
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/runner");
    let built = compiler().args(["build", "-o"]).args([&program, &source]).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let write = |name: &str, text: &str| fs::write(directory.path().join(name), text).unwrap();
    write("in.txt", "1");
    write("tasks.toml", "[a]\nrun = ['cp', 'in.txt', 'out.txt']\ninputs = ['in.txt']\n[b]\nrun = ['cat', 'out.txt']\nneeds = ['a']\n[c]\nrun = ['false']\n[d]\nrun = ['true']\nneeds = ['c']\n");
    let run = |args: &[&str]| {
        let output = Command::new(&program).args(args).current_dir(directory.path()).output().unwrap();
        let text = String::from_utf8_lossy(&output.stdout).into_owned() + &String::from_utf8_lossy(&output.stderr);
        // Without the times
        let lines = text.lines().map(|line| line.split("  ").map(str::trim).find(|part| !part.is_empty()).unwrap_or("").to_string());
        (output.status.code().unwrap(), lines.filter(|line| !line.starts_with("done")).collect::<Vec<_>>().join(";"))
    };
    assert_eq!(run(&["run", "b"]), (0, "ok;ok;| 1".into()));
    assert_eq!(run(&["run", "b"]), (0, "same;ok;| 1".into()));
    write("in.txt", "2");
    assert_eq!(run(&["run", "b"]), (0, "ok;ok;| 2".into()));
    assert_eq!(run(&["run", "d"]), (1, "FAILED;| ended with code 1;left out d, since c did not work;error: not all tasks worked".into()));
    assert!(run(&["history"]).1.contains("a;b;c"), "{:?}", run(&["history"]));
    write("tasks.toml", "[a]\nrun = 1");
    assert_eq!(run(&["list"]), (1, "error: tasks.toml: a.run should be a list, but is an integer".into()));
}

#[test]
fn examples_in_the_summary_are_programs() {
    let summary = fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("lang-design-summary.md")).unwrap();
    let directory = tempfile::tempdir().unwrap();
    let blocks: Vec<_> = summary.split("```python\n").skip(1).map(|rest| rest.split("```").next().unwrap()).collect();
    assert!(blocks.len() > 12);
    for block in blocks {
        let file = directory.path().join("example.end");
        fs::write(&file, block).unwrap();
        for command in [&["check"][..], &["format", "--check"]] {
            let output = compiler().args(command).arg(&file).output().unwrap();
            let text = String::from_utf8_lossy(&output.stderr);
            // Some only have definitions.
            assert!(output.status.success() || text.contains("main"), "{}\n{}", block, text);
        }
    }
}

#[test]
fn clocks_change_in_summer() {
    if cfg!(windows) {
        println!("skipped, because the time zone cannot be chosen for one program");
        return;
    }
    let directory = tempfile::tempdir().unwrap();
    let source = directory.path().join("zones.end");
    let program = r#"
from std.date import Zone, Moment, parseDateTime
def main() -> Result[(), {message: String}] =
    for text in ["2024-01-01T12:00:00", "2024-07-01T12:00:00", "2024-03-31T02:30:00", "2024-10-27T02:30:00"]:
        print(parseDateTime(text)?.moment(Local))
    print(Moment.ofUnix(1720000000).text(Local))
    Ok(())
"#;
    fs::write(&source, program).unwrap();
    // Central Europe, in a form that needs no other files.
    let output = compiler().arg("run").arg(&source).env("TZ", "CET-1CEST,M3.5.0,M10.5.0/3").output().unwrap();
    let expected = "Some(2024-01-01T11:00:00Z)\nSome(2024-07-01T10:00:00Z)\nNone\nSome(2024-10-27T00:30:00Z)\n2024-07-03T11:46:40+02:00\n";
    assert_eq!(String::from_utf8_lossy(&output.stdout), expected, "{}", String::from_utf8_lossy(&output.stderr));
}

/// Tests that are written in End, of the library and of packages.
const PACKAGES: [&str; 8] = [
    "tests/library",
    "examples/backup",
    "examples/gui",
    "examples/runner",
    "examples/settings",
    "examples/site",
    "examples/sqlite",
    "examples/todo",
];

/// These need a screen.
const WITH_WINDOWS: [&str; 2] = ["examples/gtk", "examples/gui_gtk"];

#[test]
fn packages_pass_their_tests() {
    std::thread::scope(|scope| {
        for package in PACKAGES {
            for optimize in ["--opt=0", "--release"] {
                scope.spawn(move || {
                    let mut command = compiler();
                    let output = command.args(["test", optimize, package]).current_dir(env!("CARGO_MANIFEST_DIR")).output().unwrap();
                    let printed = String::from_utf8_lossy(&output.stdout);
                    let errors = String::from_utf8_lossy(&output.stderr);
                    assert!(output.status.success(), "{} {}: {}{}", package, optimize, printed, errors);
                    // Not without any tests.
                    assert!(printed.matches("\nok ").count() > 2, "{}", printed);
                });
            }
        }
    });
}

/// The same tests in the compiler, with what computes constants. Those that need files, threads or C are skipped.
#[test]
fn packages_pass_their_tests_without_compiling_them() {
    let count = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for package in PACKAGES {
            let count = &count;
            scope.spawn(move || {
                let mut command = compiler();
                let output = command.args(["test", "--interpret", package]).current_dir(env!("CARGO_MANIFEST_DIR")).output().unwrap();
                let printed = String::from_utf8_lossy(&output.stdout);
                assert!(output.status.success(), "{}: {}{}", package, printed, String::from_utf8_lossy(&output.stderr));
                count.fetch_add(printed.matches("\nok ").count(), std::sync::atomic::Ordering::Relaxed);
            });
        }
    });
    let count = count.into_inner();
    assert!(count >= 150, "only {} tests were possible", count);
}

#[test]
fn tests_say_the_same_without_compiling_them() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("some.end");
    let source = r#"
def third(v: Vec[i32]) -> i32 = v[2]
def deep(n: i32) -> i32 = 1 + deep(n + 1)
def test "fine" = assertEqual(third([1, 2, 3]), 3)
def test "wrong" = assertEqual(third([1, 2, 3]), 4)
def test "stops" =
    print("before")
    assertEqual(third([1]), 4)
def test "has to stop" =
    shouldStop("index 2 is outside")
    third([1])
def test "stops for another reason" =
    shouldStop("overflow")
    third([1])
def test "does not stop" =
    shouldStop("overflow")
    third([1, 2, 3])
def test "too deep" =
    shouldStop("too many calls inside each other")
    print(deep(0))
def test "ends" = exit(3)
def test "is an error" -> Result[(), {message: String}] =
    printError("careful")
    Err({message = "no"})
"#;
    fs::write(&path, source).unwrap();
    let run = |arguments: &[&str]| {
        let output = compiler().arg("test").args(arguments).arg(&path).output().unwrap();
        let printed = String::from_utf8_lossy(&output.stdout).into_owned();
        // The last line has the time.
        let (results, _) = printed.trim_end().rsplit_once('\n').expect("it has several lines");
        (output.status.code(), results.to_string())
    };
    let compiled = run(&[]);
    assert_eq!(compiled, run(&["--interpret"]));
    assert!(compiled.0 == Some(1) && compiled.1.matches("FAILED").count() == 6, "{}", compiled.1);

    // What is not possible is no failure.
    fs::write(&path, "def test \"waits\" = sleep(milliseconds(1))\ndef test \"never ends\" =\n    while true: ()\n").unwrap();
    let (code, printed) = run(&["--interpret"]);
    assert!(code == Some(0) && printed.contains("skipped main: waits: this only works in a running program"), "{}", printed);
    assert!(printed.contains("skipped main: never ends: this takes too much work"), "{}", printed);
}

#[test]
fn copies_are_found() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("some.end");
    let source = r#"def grown(v: Vec[i32]) -> Vec[i32] =
    let own = v.share
    own.mut.push(1)
    own
def fixed: Vec[i32] = [1, 2, 3]
def main() -> () =
    let list = [1, 2, 3, 4]
    for _ in range(0, 5): list = grown(list)
    let before = [1, 2]
    let after = before.share
    after.mut.push(3)
    let mine = fixed.share
    mine.mut.push(4)
    let one = [7]
    one.mut.push(8)
    print(list.len() + before.len() + after.len() + mine.len() + one.len())
"#;
    fs::write(&path, source).unwrap();
    let output = compiler().args(["run", "--interpret", "--copies"]).arg(&path).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&output.stdout), "20\n");
    let expected = "
copies that nobody needed, since no other owner used the value after that:
  FILE:3:5: 5 times, 30 elements
      the other one was released in FILE:8:34

other copies:
  FILE:13:5: 1 time, 3 elements, 1 of a constant
  FILE:11:5: 1 time, 2 elements
";
    let shown = path.display().to_string().replace('\\', "/");
    assert_eq!(String::from_utf8_lossy(&output.stderr).replace(&shown, "FILE"), expected);
}

/// The tests of a new example would never run otherwise.
#[test]
fn all_packages_are_tested() {
    let examples = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("examples");
    for entry in fs::read_dir(examples).unwrap() {
        let path = entry.unwrap().path();
        let name = format!("examples/{}", path.file_name().unwrap().to_string_lossy());
        let is_known = PACKAGES.contains(&&name[..]) || WITH_WINDOWS.contains(&&name[..]);
        assert!(is_known || !path.join("tests").is_dir(), "add {} to PACKAGES", name);
    }
}

/// With a screen that nobody sees.
#[test]
fn windows_work() {
    let has = |program: &str, arguments: &[&str]| {
        Command::new(program).args(arguments).output().map_or(false, |output| output.status.success())
    };
    if !has("pkg-config", &["--exists", "gtk4"]) || !has("which", &["xvfb-run"]) {
        println!("skipped, because GTK 4 or xvfb is not installed");
        return;
    }
    for package in WITH_WINDOWS {
        let mut command = with_cache("xvfb-run");
        // Otherwise it starts again when the last program disconnects, and refuses others in the meantime.
        command.args(["-a", "-s", "-screen 0 1280x1024x24 -noreset"]);
        command.args([env!("CARGO_BIN_EXE_dacapo"), "test", package]);
        let output = command.env("GSK_RENDERER", "cairo").current_dir(env!("CARGO_MANIFEST_DIR")).output().unwrap();
        let printed = String::from_utf8_lossy(&output.stdout);
        assert!(output.status.success(), "{}{}", printed, String::from_utf8_lossy(&output.stderr));
    }
    let built = compiler().args(["build", "-o", "/dev/null", "examples/todo_gtk"]).current_dir(env!("CARGO_MANIFEST_DIR")).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
}

#[test]
fn tests_of_the_library_release_their_memory() {
    if Command::new("valgrind").arg("--version").output().is_err() {
        println!("skipped, because valgrind is not installed");
        return;
    }
    let directory = tempfile::tempdir().unwrap();
    let program = directory.path().join("tests");
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let built = compiler().args(["test", "-o"]).arg(&program).arg("tests/library").current_dir(root).status().unwrap();
    assert!(built.success());
    // The names are in the order of the numbers.
    let listed = compiler().args(["test", "tests/library"]).current_dir(root).output().unwrap();
    let listed = String::from_utf8(listed.stdout).unwrap();
    let names: Vec<_> = listed.lines().filter_map(|line| line.strip_prefix("ok      ")).collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some((index, name)) = Some(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)).and_then(|i| Some((i, names.get(i)?))) {
                    // A program that is stopped by an error releases nothing.
                    if name.starts_with("stops: ") {
                        continue;
                    }
                    // Under valgrind, a program that does not exist seems to start. The other one would take minutes.
                    if ["process: problems have types", "date: every day follows the one before"].contains(name) {
                        continue;
                    }
                    let mut command = Command::new("valgrind");
                    command.args(["-q", "--leak-check=full", "--errors-for-leak-kinds=definite,indirect,possible"]);
                    let output = command.arg("--error-exitcode=99").arg(&program).arg(index.to_string()).current_dir(root.join("tests/library")).output().unwrap();
                    assert_eq!(output.status.code(), Some(0), "{}: {}", name, String::from_utf8_lossy(&output.stderr));
                }
            });
        }
    });
}

/// The proof takes for granted that the functions of the runtime count owners right, and leave alone what others have. Here, every call is
/// checked in many programs, and there has to be one for each function.
#[test]
#[cfg(target_os = "linux")]
fn the_runtime_keeps_its_promises() {
    let directory = tempfile::tempdir().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let checked = directory.path().join("checked");
    let programs = programs("tests/run");
    let next = std::sync::atomic::AtomicUsize::new(0);
    let run = |mut command: Command| {
        let output = command.env("END_PROMISES", &checked).stdin(Stdio::null()).output().unwrap();
        let errors = String::from_utf8_lossy(&output.stdout).into_owned() + &String::from_utf8_lossy(&output.stderr);
        assert!(!errors.contains("does not keep its promise"), "{}", errors);
        (output.status.success(), errors)
    };
    std::thread::scope(|scope| {
        scope.spawn(|| {
            let mut command = compiler();
            command.args(["test", "--sanitize=promises", "tests/library"]).current_dir(root);
            let (is_fine, printed) = run(command);
            assert!(is_fine, "{}", printed);
        });
        for _ in 0..3 {
            scope.spawn(|| {
                while let Some(path) = programs.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                    // Some need files or arguments, so whatever else goes wrong is fine here.
                    let program = directory.path().join(path.file_stem().unwrap());
                    let mut command = compiler();
                    command.args(["build", "--sanitize=promises", "-o"]).arg(&program).arg(path);
                    if run(command).0 {
                        run(Command::new(&program));
                    }
                }
            });
        }
    });

    let checked = fs::read_to_string(checked).unwrap();
    let checked: std::collections::HashSet<&str> = checked.lines().collect();
    let mut modules: Vec<_> = fs::read_dir(root.join("src/library")).unwrap().map(|entry| entry.unwrap().path()).collect();
    modules.push(root.join("src/checker/prelude.end"));
    let mut missing = Vec::new();
    for path in modules.iter().filter(|path| path.extension().map_or(false, |extension| extension == "end")) {
        for line in fs::read_to_string(path).unwrap().lines().filter(|line| line.ends_with("= builtin") || line.ends_with("= c")) {
            let Some(rest) = line.strip_prefix("def ").or(line.strip_prefix("export def ")) else { continue };
            // `def (Show & Box).show(...)`
            let rest = rest.strip_prefix('(').and_then(|rest| rest.split_once(").")).map_or(rest, |(_, rest)| rest);
            let Some((name, _)) = rest.split_once('(') else { continue };
            let name = name.rsplit([' ', '.']).next().unwrap();
            if !checked.contains(name) {
                missing.push(name.to_string());
            }
        }
    }
    missing.sort();
    // These never return, or get a function that nobody can look into, or are only used when there are other threads. Those can change every count
    // at any time.
    let known = [
        "agreedProtocol", "cleanupWith", "cut", "decrypt", "encrypt", "exit", "hasNothing", "hasOutgoing", "incoming", "newServer",
        "panic", "programPath", "sayGoodbye", "sha1", "shut", "startTask", "startTimer", "stopTimer", "stopWaiting", "taskResult",
    ];
    assert_eq!(missing, known);
}

/// What `dacapo test` says about tests that fail.
#[test]
fn failed_tests_are_explained() {
    let directory = tempfile::tempdir().unwrap();
    let program = r#"
def main() -> () = ()
def test "wrong" = assertEqual(1 + 1, 3)
def test "false" =
    print("printed")
    assert(1 > 2)
def test "result" -> Result[(), FileError] =
    readFile(path("nothing.txt"))?
    Ok(())
def test "should stop" = shouldStop("overflow")
def test "ends" = exit(3)
def test "waits" =
    let (put, get) = channel()
    get.get()
    put.put(1)
def test "fine" = assert(readFile(path("math.end")).isOk())
"#;
    fs::write(directory.path().join("math.end"), program).unwrap();
    let run = |arguments: &[&str]| {
        let output = compiler().arg("test").args(arguments).current_dir(directory.path()).output().unwrap();
        (output.status.code(), String::from_utf8_lossy(&output.stdout).into_owned())
    };
    let (code, printed) = run(&["math.end"]);
    let expected = r#"running 7 tests
FAILED  main: wrong
        math.end:3:20: found 2, expected 3
            def test "wrong" = assertEqual(1 + 1, 3)
FAILED  main: false
        math.end:6:5: this is false
            assert(1 > 2)
        it printed:
        printed
FAILED  main: result
        error: nothing.txt: No such file or directory
FAILED  main: should stop
        this should have stopped the program with: overflow
FAILED  main: ends
        it ended with code 3
FAILED  main: waits
        all threads wait for each other, so none can go on
ok      main: fine

6 of 7 tests failed, in "#;
    assert!(code == Some(1) && printed.starts_with(expected), "{}", printed);
    let (code, printed) = run(&["math.end", "--", "fine", "nothing"]);
    assert!(code == Some(0) && printed.starts_with("running 1 test\nok      main: fine\n\nall fine"), "{}", printed);
    // They are not a part of the program itself.
    let output = compiler().args(["build", "--emit-llvm=code", "-o", "math", "math.end"]).current_dir(directory.path()).output().unwrap();
    assert!(output.status.success());
    let code = fs::read_to_string(directory.path().join("code/main.ll")).unwrap();
    assert!(!code.contains("wrong"), "{}", code);

    fs::write(directory.path().join("math.end"), "def test \"a\" -> i32 = 1").unwrap();
    let output = compiler().args(["test", "math.end"]).current_dir(directory.path()).output().unwrap();
    assert!(String::from_utf8_lossy(&output.stderr).contains("a test has no result, or a `Result[(), E]`"));
}

#[test]
fn the_compiler_works_alone() {
    let directory = tempfile::tempdir().unwrap();
    fs::write(directory.path().join("hello.end"), "def main() -> () = print(\"hello\")\ndef test \"a\" = nonsense").unwrap();
    fs::write(directory.path().join("fine.end"), "def main() -> () = print(\"hello\")").unwrap();
    let run = |arguments: &[&str]| {
        let output = endc().args(arguments).current_dir(directory.path()).output().unwrap();
        (output.status.code().unwrap(), String::from_utf8([output.stdout, output.stderr].concat()).unwrap())
    };
    // It says nothing if all is well.
    assert_eq!(run(&["fine.end"]), (0, String::new()));
    let output = Command::new(directory.path().join("fine")).output().unwrap();
    assert_eq!(output.stdout, b"hello\n");
    assert_eq!(run(&["--release", "fine.end", "-o", "other"]), (0, String::new()));
    assert!(directory.path().join(if cfg!(windows) { "other.exe" } else { "other" }).is_file());
    let (code, printed) = run(&["--check", "--error-format=short", "hello.end"]);
    assert!(code == 1 && printed.starts_with("hello.end:2:16: error: "), "{}", printed);
    // Packages are for the other one.
    fs::create_dir(directory.path().join("package")).unwrap();
    fs::write(directory.path().join("package/dacapo.toml"), "name = \"package\"").unwrap();
    let (code, printed) = run(&["package"]);
    assert!(code == 2 && printed.contains("use `dacapo build package`"), "{}", printed);
    for wrong in [&["--check"][..], &["fine.end", "other.end"], &["--nonsense", "fine.end"]] {
        assert_eq!(run(wrong).0, 2, "{:?}", wrong);
    }
    for (mut program, name) in [(endc(), "endc"), (compiler(), "dacapo")] {
        let output = program.arg("--help").output().unwrap();
        assert!(output.status.success() && output.stdout.starts_with(format!("usage: {} ", name).as_bytes()));
    }
}
