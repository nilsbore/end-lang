//! Programs for Windows. On Linux, they are compiled with MinGW and run by Wine, if `gcc-mingw-w64-x86-64-posix` and `wine64` are installed. Wine is not
//! the same as Windows, so GitHub runs all other tests there too.
#![cfg(any(windows, target_os = "linux"))]

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

const TARGET: &str = "x86_64-w64-mingw32";

/// Runs `dacapo` for Windows. `None` if something is missing.
fn compiler() -> Option<impl Fn(&[&str]) -> Command> {
    let home = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let mut runner = None;
    if !cfg!(windows) {
        let wine = ["/usr/lib/wine/wine64", "/usr/bin/wine64"].into_iter().find(|path| Path::new(path).is_file());
        let (true, Some(wine)) = (Path::new("/usr/x86_64-w64-mingw32/include/windows.h").is_file(), wine) else {
            println!("skipped, because MinGW or Wine is not installed");
            return None;
        };
        // Wine has settings and a disk of its own, and some variables of the environment confuse it.
        let path = home.join("wine.sh");
        let place = home.join("wine");
        let text = format!(
            "#!/bin/sh\nexec env -i HOME=/tmp USER=\"$(id -un)\" LANG=C.UTF-8 PATH=/usr/lib/wine:/usr/bin:/bin WINEPREFIX='{}' WINEDEBUG=-all END_THREADS=\"$END_THREADS\" {} \"$@\"\n",
            place.display(),
            wine
        );
        static MADE: Mutex<bool> = Mutex::new(false);
        let mut is_made = MADE.lock().unwrap();
        if !*is_made {
            fs::write(&path, text).unwrap();
            assert!(Command::new("chmod").arg("+x").arg(&path).status().unwrap().success());
            // The first program would make the disk, and others that start at the same time get in its way.
            assert!(Command::new(&path).args(["cmd", "/c", "exit"]).status().unwrap().success());
            *is_made = true;
        }
        runner = Some(path);
    }
    Some(move |arguments: &[&str]| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_dacapo"));
        command.arg(arguments[0]).env("END_CACHE", home.join("cache")).current_dir(env!("CARGO_MANIFEST_DIR"));
        if let Some(runner) = &runner {
            command.arg(format!("--target={}", TARGET)).env("END_RUNNER", runner);
        }
        command.args(&arguments[1..]);
        command
    })
}

fn finish(mut command: Command, input: &str) -> Output {
    let mut running = command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    let _ = running.stdin.take().unwrap().write_all(input.as_bytes());
    running.wait_with_output().unwrap()
}

fn shown(output: &Output) -> String {
    format!("{:?}\n{}{}", output.status.code(), String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr))
}

/// The same programs as in `programs.rs`, with the same output.
#[test]
fn programs_do_the_same() {
    let Some(dacapo) = compiler() else { return };
    let files = fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run")).unwrap();
    let paths: Vec<PathBuf> = files.map(|file| file.unwrap().path()).filter(|path| path.extension().is_some_and(|end| end == "end")).collect();
    assert!(paths.len() > 40);
    let next = AtomicUsize::new(0);
    let problems = Mutex::new(Vec::new());
    let work = || {
        while let Some(path) = paths.get(next.fetch_add(1, Ordering::Relaxed)) {
            let text = fs::read_to_string(path).unwrap();
            let said = |name: &str| text.lines().find_map(|line| line.strip_prefix(&format!("# {}: ", name)));
            let mut arguments = vec!["run", path.to_str().unwrap(), "--"];
            arguments.extend(said("args").unwrap_or("").split_whitespace());
            let input = said("stdin").unwrap_or("").replace("\\n", "\n");
            let output = finish(dacapo(&arguments), &input);
            let code = said("exit").map_or(0, |code| code.trim().parse().unwrap());
            let expected = fs::read_to_string(path.with_extension("out")).unwrap();
            let is_said = said("stderr").is_none_or(|part| String::from_utf8_lossy(&output.stderr).contains(part));
            if output.status.code() != Some(code) || String::from_utf8_lossy(&output.stdout) != expected || !is_said {
                problems.lock().unwrap().push(format!("{}: {}", path.display(), shown(&output)));
            }
        }
    };
    std::thread::scope(|scope| (0..std::thread::available_parallelism().map_or(2, |count| count.get())).for_each(|_| drop(scope.spawn(work))));
    let problems = problems.into_inner().unwrap();
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}

#[test]
fn the_library_works() {
    let Some(dacapo) = compiler() else { return };
    let output = finish(dacapo(&["test", "tests/library"]), "");
    let text = shown(&output);
    let bad: Vec<_> = text.lines().filter(|line| !line.starts_with("ok ")).collect();
    assert!(output.status.success(), "{}", bad.join("\n"));
}

/// Windows passes arguments as one text, so this is where most can go wrong.
#[test]
fn arguments_arrive() {
    let Some(dacapo) = compiler() else { return };
    let directory = tempfile::tempdir().unwrap();
    let program = directory.path().join("arguments.exe");
    let built = finish(dacapo(&["build", "-o", program.to_str().unwrap(), "tests/windows/arguments.end"]), "");
    assert!(built.status.success(), "{}", shown(&built));
    // Wine has all of Linux as the disk `Z:`.
    let (mut command, own) = match cfg!(windows) {
        true => (Command::new(&program), program.display().to_string()),
        false => (Command::new(Path::new(env!("CARGO_TARGET_TMPDIR")).join("wine.sh")), format!("Z:{}", program.display())),
    };
    if !cfg!(windows) {
        command.arg(&program);
    }
    command.arg(own);
    let output = finish(command, "");
    assert_eq!(shown(&output), "Some(0)\nall arguments arrived\n");
}
