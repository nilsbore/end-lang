//! Runs programs in `gdb` and `lldb`, and looks at what these show. A debugger that is not there is left out, which only `--nocapture` shows,
//! unless `REQUIRE_DEBUGGERS` is set.
//!
//! `tests/debug/values.end` has comments such as `# stop in main` at the lines where the debuggers stop.

#![cfg(target_os = "linux")]

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const VALUES: &str = "tests/debug/values.end";

fn dacapo(arguments: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_dacapo"));
    command.env("END_CACHE", Path::new(env!("CARGO_TARGET_TMPDIR")).join("cache")).args(arguments);
    command.current_dir(env!("CARGO_MANIFEST_DIR")).stdin(Stdio::null());
    command
}

fn output(mut command: Command) -> String {
    let output = command.output().expect("it should start");
    String::from_utf8_lossy(&[output.stdout, output.stderr].concat()).into_owned()
}

fn is_there(debugger: &str) -> bool {
    let found = Command::new(debugger).arg("--version").output().map_or(false, |output| output.status.success());
    assert!(found || std::env::var_os("REQUIRE_DEBUGGERS").is_none(), "there is no `{}`", debugger);
    if !found {
        println!("`{}` is not there, so it is not tested", debugger);
    }
    found
}

/// Compiles a program to a file of its own.
fn build(path: &str, name: &str, options: &[&str]) -> PathBuf {
    let program = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("debug-{}", name));
    let found = output(dacapo(&[&["build", "-o", program.to_str().unwrap(), path], options].concat()));
    assert!(found.starts_with("built"), "{}", found);
    program
}

fn script() -> String {
    output(dacapo(&["debug", "--script"])).trim().to_string()
}

/// What a debugger says to these commands.
fn run(debugger: &str, program: &Path, commands: &[String]) -> String {
    let mut command = Command::new(debugger);
    command.env("LC_ALL", "C.UTF-8").stdin(Stdio::null());
    if debugger == "gdb" {
        command.args(["-q", "-nx", "-batch", "-x", &script(), "-iex", "set debuginfod enabled off"]);
        command.args(commands.iter().flat_map(|line| ["-ex", line]));
        command.arg("--args").arg(program);
    } else {
        command.args(["--no-lldbinit", "-b", "-O", &format!("command script import \"{}\"", script())]);
        command.args(commands.iter().flat_map(|line| ["-o", line]));
        command.arg("--").arg(program);
    }
    output(command)
}

/// The line with this comment.
fn line(comment: &str) -> usize {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(VALUES)).unwrap();
    text.lines().position(|line| line.ends_with(&format!("# {}", comment))).expect(comment) + 1
}

/// Each place, and what some variables are there.
const EXPECTED: &[(&str, &[(&str, &str)])] = &[
    ("stop in main", &[
        ("name", r#""Ada \"Löve\"""#),
        ("numbers", "[1, 2, 3]"),
        ("none", "[]"),
        ("ages", r#"{"Ada": 36, "Bo": 7}"#),
        ("seen", r#"{"a", "b"}"#),
        ("tree", "Tree(kids = [Tree(kids = [], value = 2)], value = 1)"),
        ("pair", "(1.5, 'x', true)"),
        ("single", r#"("Ada \"Löve\"",)"#),
        ("shapes", r#"[Empty, Circle(Point(x = 1, y = 2), 0.5), Named("dot")]"#),
        ("maybe", r#"[Some("a"), None]"#),
        ("missing", r#"[Err(Missing(path = "x")), Err("empty"), Ok(3)]"#),
        ("part", "[2, 3]"),
        ("point", "Point(x = 3, y = 4)"),
        ("grid", "[[1, 2], [3, 4]]"),
        ("counter", "Mutex(back = <Sender[i32]>, value = <Receiver[i32]>)"),
    ]),
    ("stop in a method", &[("self", "Point(x = 3, y = 4)"), ("by", "2"), ("x", "6")]),
    ("stop after another point", &[("point", "6")]),
    ("stop in an arm", &[("shape", "Circle(Point(x = 1, y = 2), 0.5)"), ("center", "Point(x = 1, y = 2)")]),
    ("stop in a tree", &[("self", "Tree(kids = [], value = 2)"), ("sum", "2")]),
    ("stop in grow", &[("numbers", "[1, 2, 3, 5]"), ("count", "5")]),
    ("stop in a function without a name", &[("n", "1"), ("more", "7"), ("count", "6"), ("point", "6")]),
    ("stop where a variable outside changes", &[("by", "2"), ("count", "6")]),
    ("stop in a generic function", &[("a", r#""a""#), ("b", r#""b""#)]),
    ("stop in a generator", &[("all", "[1, 2, 3, 5]"), ("label", r#""done""#), ("x", "1"), ("twice", "2")]),
    ("stop after a move", &[("name", "<no value here>"), ("taken", r#""Ada \"Löve\"""#), ("count", "8"), ("lengths", "[42, 48, 54]")]),
    ("stop after a release", &[("taken", "<no value here>"), ("lengths", "<no value here>"), ("numbers", "[1, 2, 3, 5]")]),
    ("stop in a round", &[("i", "0"), ("item", "10"), ("shown", r#""10""#)]),
    ("stop in a round", &[("i", "1"), ("item", "<no value here>"), ("shown", r#""b""#)]),
];

fn shows_values(debugger: &str, options: &[&str]) {
    if !is_there(debugger) {
        return;
    }
    let program = build(VALUES, debugger, options);
    let is_gdb = debugger == "gdb";
    let mut commands = Vec::new();
    for (place, _) in EXPECTED {
        let line = line(place);
        commands.push(if is_gdb { format!("tbreak values.end:{}", line) } else { format!("breakpoint set --one-shot true -f values.end -l {}", line) });
    }
    commands.dedup();
    for (index, (place, variables)) in EXPECTED.iter().enumerate() {
        // The second round is at the same line.
        if index > 0 && EXPECTED[index - 1].0 == *place {
            commands.push(if is_gdb { format!("tbreak values.end:{}", line(place)) } else { format!("breakpoint set --one-shot true -f values.end -l {}", line(place)) });
        }
        commands.push(if index == 0 { "run" } else { "continue" }.to_string());
        for (name, _) in *variables {
            // This finds the variable that the name means there, if several have the same.
            commands.push(format!("{} {}", if is_gdb { "print" } else { "frame variable" }, name));
        }
    }
    let found = run(debugger, &program, &commands);
    // `$1 = 3` or `(int) n = 3`
    let values: Vec<&str> = found.lines().filter(|line| if is_gdb { line.starts_with('$') } else { line.starts_with('(') && !line.starts_with("(lldb)") }).collect();
    let expected: Vec<(&str, &str, &str)> = EXPECTED.iter().flat_map(|(place, variables)| variables.iter().map(|(name, value)| (*place, *name, *value))).collect();
    for (number, (place, name, value)) in expected.iter().enumerate() {
        let line = values.get(number).unwrap_or(&"nothing");
        let fits = if is_gdb { *line == format!("${} = {}", number + 1, value) } else { line.ends_with(&format!(") {} = {}", name, value)) };
        assert!(fits, "{}: `{}` should be {}, and not {}\n{}", place, name, value, line, found);
    }
    assert_eq!(values.len(), expected.len(), "{}", found);
}

#[test]
fn gdb_shows_values() {
    shows_values("gdb", &[]);
}

#[test]
fn lldb_shows_values() {
    shows_values("lldb", &[]);
}

/// The program fails in its last line, and the debugger shows that one, and not the library.
fn stops_at_failures(debugger: &str) {
    if !is_there(debugger) {
        return;
    }
    let commands = ["run", if debugger == "gdb" { "print count" } else { "frame variable count" }, "bt"].map(str::to_string);
    let found = run(debugger, &build(VALUES, &format!("failure-{}", debugger), &[]), &commands);
    for text in ["is outside of the 4 elements", "numbers[count])", "= 8", "end_has_failed"] {
        assert!(found.contains(text), "no `{}` in {}", text, found);
    }
}

#[test]
fn gdb_stops_at_failures() {
    stops_at_failures("gdb");
}

#[test]
fn lldb_stops_at_failures() {
    stops_at_failures("lldb");
}

#[test]
fn stepping_follows_the_program() {
    if !is_there("gdb") {
        return;
    }
    // `main` is not what the system calls. `next` goes over calls, and does not come back to lines that are done.
    let mut commands = vec!["break main".to_string(), "run".to_string()];
    commands.extend(std::iter::repeat("next".to_string()).take(12));
    commands.extend(["break describe", "continue", "next", "next", "backtrace 2"].map(str::to_string));
    let found = run("gdb", &build(VALUES, "steps", &[]), &commands);
    let lines: Vec<usize> = found.lines().filter_map(|line| line.split_once('\t')?.0.parse().ok()).collect();
    let (first, describe) = (line("stop in main") - 16, line("stop in an arm") - 2);
    let expected: Vec<usize> = (first..first + 13).chain([describe, describe + 2]).collect();
    assert_eq!(lines[..15], expected, "{}", found);
    assert!(found.contains("describe (shape=Circle(Point(x = 1, y = 2), 0.5))"), "{}", found);
}

#[test]
fn nobody_sees_released_memory() {
    if !is_there("gdb") {
        return;
    }
    let programs = [VALUES, "tests/run/collections.end", "tests/run/generators.end", "tests/run/shares.end"];
    std::thread::scope(|scope| {
        for (index, path) in programs.into_iter().enumerate() {
            scope.spawn(move || {
                let program = build(path, &format!("everywhere-{}", index), &[]);
                let found = run("gdb", &program, &["source tests/debug/everywhere.py".to_string()]);
                assert!(found.contains("looked at") && !found.contains("looked at 0 ") && !found.contains("WRONG") && !found.contains("Error"), "{}: {}", path, found);
            });
        }
    });
}

#[test]
fn only_some_programs_have_it() {
    let has_lines = |name: &str, options: &[&str]| {
        let program = std::fs::read(build(VALUES, name, options)).unwrap();
        program.windows(11).any(|part| part == b".debug_line")
    };
    assert!(has_lines("plain", &[]));
    assert!(!has_lines("released", &["--release"]));
    assert!(has_lines("profiled", &["--release", "-g"]));
}

/// `clang` leaves all of it out if something is wrong, and only warns about that.
#[test]
fn llvm_accepts_it() {
    let directory = Path::new(env!("CARGO_TARGET_TMPDIR")).join("debug-llvm");
    for options in [&["--opt=0"][..], &["--opt=2", "-g"]] {
        let _ = std::fs::remove_dir_all(&directory);
        let found = output(dacapo(&[&["build", "-o", "/dev/null", &format!("--emit-llvm={}", directory.display()), VALUES], options].concat()));
        assert!(found.starts_with("built"), "{}", found);
        for module in ["-prelude", "main"] {
            let path = directory.join(format!("{}.ll", module));
            let mut clang = Command::new(std::env::var_os("CLANG").unwrap_or("clang".into()));
            clang.args(["-c", "-Wno-override-module", "-o", "/dev/null"]).arg(&path);
            assert!(std::fs::read_to_string(&path).unwrap().contains("DICompileUnit"), "{} has nothing", path.display());
            assert_eq!(output(clang), "", "{}", path.display());
        }
    }
}
