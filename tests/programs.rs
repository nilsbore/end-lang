//! Runs the compiler on whole programs.
//!
//! `tests/pass` must compile. `tests/fail` must be rejected with the errors listed at the top of
//! the file, as `# error: line: text`.
//! A directory is a program with several modules, described by its `main.alg`.
//!
//! `# args: a b` are passed to the program, and `# stdin: text` is its input.
//! `tests/run` must compile and print what is in the `.out` file with the same name. `# exit: N`
//! gives the exit code if it is not 0, and `# stderr: text` something that must be in the errors.
//! `tests/build_fail` must pass the type checker, but cannot be compiled.
//!
//! `# known-failure: reason` marks a program that the compiler gets wrong today. Such a program
//! must still go wrong, so the marker has to be removed together with the bug.
//! `cargo test --test programs -- --nocapture` lists them.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

/// The compiler, with a cache that is only for the tests.
fn compiler() -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_alg-lang"));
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
    fails(path, &[])
}

fn check_build_fail(path: &Path) -> Result<(), String> {
    check_pass(path)?;
    fails(path, &["run"])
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
fn rejected_programs() {
    run("tests/fail", check_fail);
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
    let example = fs::read_to_string(root.join("examples/syntax_complete.alg")).unwrap();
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
    let path = directory.path().join("example.alg");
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
    // Its result is 22100 + 75, of which the system keeps 8 bits.
    let outcome = compile(Path::new("examples/module_system"), &["run"]);
    assert_eq!((outcome.code, outcome.stderr.as_str()), (Some(159), ""));
}

#[test]
fn the_word_count_example_counts() {
    let mut command = compiler();
    command.args(["run", "examples/word_count.alg"]).current_dir(env!("CARGO_MANIFEST_DIR"));
    command.stdin(Stdio::piped()).stdout(Stdio::piped());
    let mut child = command.spawn().unwrap();
    child.stdin.take().unwrap().write_all(b"b a c a\n  a b\n").unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(String::from_utf8_lossy(&output.stdout), "3 a\n2 b\n1 c\n");
}

/// Timing must not change what these programs print.
#[test]
fn threads_give_the_same_results() {
    let directory = tempfile::tempdir().unwrap();
    let root = env!("CARGO_MANIFEST_DIR");
    for name in ["threads", "mut_params"] {
        let executable = directory.path().join(name);
        let source = format!("tests/run/{}.alg", name);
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
    command.args(["run", "examples/pipeline.alg", "--", "a.txt", "b.txt"]).current_dir(env!("CARGO_MANIFEST_DIR"));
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
        command.args(["run", "examples/log_lines.alg", "--", word]).args([source, target]);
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
    // Nobody asks for this problem, so it is printed.
    let (code, printed, errors) = run("o", &path("bad.txt"), &path("out.txt"));
    assert_eq!((code, printed.as_str()), (0, "1 lines\n"));
    assert!(errors.contains("bad.txt: line 2 is not valid UTF-8"), "{}", errors);
    if Path::new("/dev/full").exists() {
        let (code, _, errors) = run("error", &path("in.txt"), Path::new("/dev/full"));
        assert!(code == 1 && errors.contains("No space left"), "{}", errors);
    }
}

#[test]
fn directories_can_be_made_and_listed() {
    let directory = tempfile::tempdir().unwrap();
    let source = directory.path().join("directories.alg");
    let program = r#"
def show(r: Result[T, FileError]) -> () for T: ToString = match r:
    | Ok(x) => print(x)
    | Err(NotFound(e)) => print("NotFound " + e.message)
    | Err(NoPermission(e)) => print("NoPermission " + e.message)
    | Err(e) => print("other " + e.message)
def main() -> () =
    let d = args()[0]
    show(makeDirectory(d + "/a/b/c"))
    show(makeDirectory(d + "/a/b/c/"))
    show(makeDirectory(d + "//a//x"))
    show(writeFile(d + "/a/z.txt", ""))
    show(writeFile(d + "/a/.h", ""))
    show(listDirectory(d + "/a"))
    show(listDirectory(d + "/a/b/c"))
    show(listDirectory(d + "/a/z.txt"))
    show(makeDirectory(d + "/a/z.txt"))
    show(makeDirectory(d + "/a/z.txt/q"))
"#;
    fs::write(&source, program).unwrap();
    let output = compiler().arg("run").arg(&source).arg("--").arg(directory.path()).output().unwrap();
    let printed = String::from_utf8_lossy(&output.stdout).replace(directory.path().to_str().unwrap(), "D");
    assert_eq!(
        printed,
        "()\n()\n()\n()\n()\n[.h, b, x, z.txt]\n[]\nNotFound D/a/z.txt: Not a directory\n\
         other D/a/z.txt: File exists\nNotFound D/a/z.txt/q: Not a directory\n"
    );
}

#[test]
fn the_interface_only_updates_what_changed() {
    let directory = tempfile::tempdir().unwrap();
    let program = directory.path().join("gui");
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/todo");
    let built = compiler().args(["build", "-o"]).args([&program, &source]).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));

    // The same as a screen that is made anew, after each of many random changes.
    let checked = Command::new(&program).arg("check").output().unwrap();
    assert!(checked.status.success(), "{}", String::from_utf8_lossy(&checked.stderr));

    let measured = Command::new(&program).arg("bench").output().unwrap();
    let measured = String::from_utf8_lossy(&measured.stdout).into_owned();
    for expected in [
        "change one title: computed 2, made 0, changed 1, moved 0, removed 0",
        "change nothing that shows: computed 2, made 0, changed 0, moved 0, removed 0",
        "add one: computed 2, made 1, changed 1, moved 0, removed 0",
        "remove one: computed 1, made 0, changed 0, moved 0, removed 1",
        "move the last to the front: computed 1, made 0, changed 0, moved 1, removed 0",
        "turn the list around: computed 1, made 0, changed 0, moved 9999, removed 0",
    ] {
        assert!(measured.contains(expected), "{}", measured);
    }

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
    let source = path("files.alg");
    let program = r#"
def kind(e: FileError) -> String = match e:
    | NotFound(e) => "NotFound " + e.message
    | NoPermission => "NoPermission"
    | NotText(e) => "NotText " + e.message
    | IoError(e) => "IoError " + e.message
def show(r: Result[T, FileError]) -> () for T: type = match r:
    | Ok(_) => print("ok")
    | Err(e) => print(kind(e))
def closed(path: String) -> Result[(), FileError] =
    let file = File.open(path)?
    for line in file: print(line)
    file.close()?
    Ok(())
def written(path: String) -> Result[(), FileError] =
    let file = File.create(path)?
    file.write("text")
    file.close()?
    Ok(())
def removed(path: String) -> Result[(), FileError] = Ok(removeFile(path)?)
def main() -> Result[(), FileError] =
    show(readFile("none"))
    show(readFile("bad"))
    show(readFile("."))
    show(closed("none/x"))
    show(closed("bad"))
    show(written("none/x"))
    show(written("new"))
    show(removed("new"))
    show(removed("new"))
    if args().len() > 0: show(removed(args()[0]))
    print(readFile("last")?)
    Ok(())
"#;
    fs::write(&source, program).unwrap();
    let mut command = compiler();
    command.current_dir(directory.path()).args(["run", "files.alg", "--"]);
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
    let source = directory.path().join("files.alg");
    fs::write(
        &source,
        "
def main() -> () =
    let path = args()[0]
    match File.create(path):
    | Ok(file) =>
        let tasks = collect(range(0, 4)).map(fn(i) => spawn(fn() =>
            for k in range(0, 100): file.write(\"abc\\n\")))
        for task in tasks: task.wait()
        print(file.close().isOk())
    | Err(error) => print(error.message)
    for i in range(0, 2000): check(File.open(path))
    match File.open(path):
    | Ok(file) =>
        let _ = file.close()
        let other = File.open(path)
        print(\"before\")
        print(file.readLine())
    | Err(error) => print(error.message)
    print(\"after\")
"
        .to_string()
            + "
def check(file: Result[File, FileError]) -> () = match file:
    | Ok(_) => ()
    | Err(error) => panic(error.message)
",
    )
    .unwrap();
    let data = directory.path().join("data.txt");
    let output = compiler().arg("run").arg(&source).arg("--").arg(&data).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&output.stdout), "true\nbefore\n");
    assert!(String::from_utf8_lossy(&output.stderr).contains("this file was closed already"));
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
    const OLD_SYNTAX: &str = "simplified.alg";

    for path in programs("examples") {
        let name = path.file_name().unwrap().to_str().unwrap();
        if name == OLD_SYNTAX {
            continue;
        }
        let parsed = compile(&path, &["--parse-only"]);
        assert_eq!(parsed.code, Some(0), "{}: {}", path.display(), parsed.stderr);

        let checked = compile(&path, &[]);
        assert_eq!(checked.code, Some(0), "{}: {}", path.display(), checked.stderr);
    }
}

#[test]
fn bad_command_lines_are_errors() {
    assert_eq!(compile(Path::new("does/not/exist.alg"), &[]).code, Some(1));
    for wrong in [&["--nonsense"][..], &["--opt=4"], &["--threads=0"], &["-o", "x"], &["run", "-o", "x"]] {
        assert_eq!(compile(Path::new("examples/const.alg"), wrong).code, Some(2), "{:?}", wrong);
    }
}

#[test]
fn threads_do_not_change_the_output() {
    for path in ["examples/module_system", "examples/syntax_complete.alg", "examples/syntax.alg"] {
        let outputs = ["--threads=1", "--threads=2", "--threads=8"].map(|threads| {
            let output = compiler()
                .args(["check", "--trace", threads, path])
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

#[test]
fn only_changed_modules_are_compiled_again() {
    let directory = tempfile::tempdir().unwrap();
    let cache = directory.path().join("cache");
    let program = directory.path().join("program");
    fs::create_dir(&program).unwrap();
    let write = |name: &str, text: &str| fs::write(program.join(name), text).unwrap();
    // Builds, runs, and tells how many files are in the cache.
    let build = |extra: &[&str], expected: &str| {
        let executable = directory.path().join("executable");
        let mut command = compiler();
        command.env("END_CACHE", &cache).args(["build", "-o"]).arg(&executable).args(extra).arg(&program);
        let built = command.output().unwrap();
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        let output = Command::new(&executable).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&output.stdout), expected);
        fs::read_dir(&cache).map_or(0, |files| files.count())
    };
    write("main.alg", "from a import f\nfrom b import g\ndef main() -> () = print(f() + g())\n");
    write("a.alg", "export def f() -> i32 = 1\n");
    write("b.alg", "export def g() -> i32 = 10\n");
    assert_eq!(build(&["--no-cache"], "11\n"), 0);
    // Three modules, the prelude and the runtime.
    assert_eq!(build(&[], "11\n"), 5);
    assert_eq!(build(&[], "11\n"), 5);
    write("a.alg", "export def f() -> i32 = 2\n");
    assert_eq!(build(&[], "12\n"), 6);
    // A generic function is part of the modules that use it.
    write("a.alg", "export def f() -> i32 = 2\nexport def h(x: T) -> T for T: type = x\n");
    assert_eq!(build(&[], "12\n"), 6);
    write("b.alg", "from a import h\nexport def g() -> i32 = h(20)\n");
    assert_eq!(build(&[], "22\n"), 7);
    assert_eq!(build(&["--opt=0"], "22\n"), 12);
}

#[test]
fn a_full_stack_ends_the_program() {
    let directory = tempfile::tempdir().unwrap();
    let source = directory.path().join("deep.alg");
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

#[test]
fn toml_is_read_as_its_tests_say() {
    let directory = tempfile::tempdir().unwrap();
    let build = |name: &str| {
        let program = directory.path().join(name);
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples").join(name);
        let output = compiler().args(["build", "-o"]).args([&program, &source]).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        program
    };
    let (program, settings) = (build("toml"), build("settings"));
    let run = |command: &str, content: &[u8]| {
        let file = directory.path().join("file.toml");
        std::fs::write(&file, content).unwrap();
        let output = Command::new(&program).arg(command).arg(&file).output().unwrap();
        let error = String::from_utf8(output.stderr).unwrap();
        (output.status.code(), output.stdout, error.replace(&format!("error: {}: ", file.display()), ""))
    };
    let unescape = |text: &str| {
        let (mut bytes, mut parts) = (Vec::new(), text.split('\\'));
        bytes.extend(parts.next().unwrap().bytes());
        while let Some(part) = parts.next() {
            match part.as_bytes().first() {
                Some(b'n') => {
                    bytes.push(b'\n');
                    bytes.extend(part[1..].bytes());
                }
                Some(b'x') => {
                    bytes.push(u8::from_str_radix(&part[1..3], 16).unwrap());
                    bytes.extend(part[3..].bytes());
                }
                // Two of them
                _ => {
                    bytes.push(b'\\');
                    bytes.extend(parts.next().unwrap().bytes());
                }
            }
        }
        bytes
    };
    let (mut count, mut problems) = (0, Vec::new());
    for line in include_str!("toml_cases.txt").lines().filter(|line| !line.starts_with('#')) {
        let parts: Vec<_> = line.split('\t').collect();
        let (name, content, expected) = (parts[0], unescape(parts[1]), unescape(parts[2]));
        count += 1;
        let (code, json, error) = run("json", &content);
        if name.starts_with("invalid") {
            if code != Some(1) || !error.contains("line ") {
                problems.push(format!("{} should be refused: {:?} {}", name, code, error));
            }
            continue;
        }
        let expected = [&expected[..], b"\n"].concat();
        if code != Some(0) || json != expected {
            problems.push(format!("{} should be different: {}{}", name, String::from_utf8_lossy(&json), error));
        }
        // Writing it changes nothing.
        let (_, written, _) = run("format", &content);
        // The order of keys can change, since simple values have to be before what has a header.
        let sorted = |mut text: Vec<u8>| {
            text.sort();
            text
        };
        if sorted(run("json", &written).1) != sorted(expected) || run("format", &written).1 != written {
            problems.push(format!("{} is written as {}", name, String::from_utf8_lossy(&written)));
        }
    }
    assert!(count > 600 && problems.is_empty(), "{} of {} are wrong:\n{}", problems.len(), count, problems.join("\n"));

    let deep = format!("a = {}", "[".repeat(100_000));
    assert!(run("check", deep.as_bytes()).2.contains("more than 200 tables and lists"));
    let deep = format!("[{}a]", "a.".repeat(100_000));
    assert!(run("check", deep.as_bytes()).2.contains("more than 200 tables and lists"));

    // A program that uses the library.
    let servers = |text: &str| {
        let file = directory.path().join("servers.toml");
        std::fs::write(&file, text).unwrap();
        let output = Command::new(&settings).arg(&file).output().unwrap();
        (output.status.code(), output.stdout, String::from_utf8(output.stderr).unwrap())
    };
    let good = "[[server]]\nhost = 'a.org'\n[[server]]\nhost = 'b.org'\nname = 'B'\nport = 8080\ntimeout = 1\ntags = ['x', 'y']";
    assert_eq!(String::from_utf8(servers(good).1).unwrap(), "a.org: a.org:80 []\nB: b.org:8080 [x, y]\n");
    let fails = |text: &str, message: &str| assert_eq!(servers(text).2, format!("error: {}\n", message));
    fails("[[server]]\nname = 'a'", "server[0].host is missing");
    fails("[[server]]\nhost = 'a'\ntags = ['x', 1]", "server[0].tags[1] should be a text, but is an integer");
    fails("[[server]]\nhost = 'a'\nport = 70000", "server[0].port should be from 1 to 65535");
    fails("server = 1", "server should be a list, but is an integer");
}
