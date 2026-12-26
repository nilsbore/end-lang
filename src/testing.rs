//! `dacapo test`: runs every `def test`. All of them are in one program, which runs the one whose number it gets. So
//! each has a process of its own, and can stop the program, or wait for something for ever, without an effect on others.

use crate::module_system::SourceFile;
use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

pub struct Test {
    /// Such as `math: adds numbers`.
    pub name: String,
    /// What the program runs it for.
    pub number: usize,
}

/// What runs programs for another system, such as `wine64` or `qemu-aarch64`. For tests of the compiler.
pub fn runner() -> Option<OsString> {
    std::env::var_os("END_RUNNER").filter(|runner| !runner.is_empty())
}

pub fn command(program: &Path) -> Command {
    let Some(runner) = runner() else { return Command::new(program) };
    let mut command = Command::new(runner);
    command.arg(program);
    command
}

/// Run them at the same time, and print the results in order. Whether all went well.
pub fn run(program: &Path, tests: &[Test], files: &[SourceFile], directory: &Path, threads: usize) -> Result<bool, String> {
    let start = Instant::now();
    println!("running {}", count(tests.len(), "test"));
    let next = AtomicUsize::new(0);
    // Results that wait for the ones before them, and how many were printed.
    let finished = Mutex::new((BTreeMap::new(), 0, 0));
    let worker = || -> Result<(), String> {
        while let Some((index, test)) = Some(next.fetch_add(1, Ordering::Relaxed)).and_then(|i| Some((i, tests.get(i)?))) {
            let output = command(program)
                .arg(test.number.to_string())
                .current_dir(directory)
                .stdin(Stdio::null())
                .output()
                .map_err(|error| format!("cannot run the tests: {}", error))?;
            let problem = (!output.status.success()).then(|| {
                let mut text = explained(&String::from_utf8_lossy(&output.stderr), files);
                match output.status.code() {
                    None => text += &format!("the test was stopped: {}\n", output.status),
                    Some(code) if text.is_empty() => text = format!("it ended with code {}\n", code),
                    _ => {}
                }
                if !output.stdout.is_empty() {
                    text += &format!("it printed:\n{}", String::from_utf8_lossy(&output.stdout));
                }
                text
            });
            let mut finished = finished.lock().expect("no thread stops while it prints");
            let (waiting, printed, failed) = &mut *finished;
            waiting.insert(index, problem);
            while let Some(problem) = waiting.remove(printed) {
                show(&tests[*printed], problem.as_deref());
                *failed += problem.is_some() as usize;
                *printed += 1;
            }
        }
        Ok(())
    };
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads.min(tests.len())).map(|_| scope.spawn(worker)).collect();
        workers.into_iter().try_for_each(|worker| worker.join().expect("a worker does not panic"))
    })?;
    let failed = finished.lock().expect("all are done").2;
    let time = start.elapsed().as_secs_f64();
    match failed {
        0 => println!("\nall fine, in {:.2} s", time),
        _ => println!("\n{} of {} failed, in {:.2} s", failed, count(tests.len(), "test"), time),
    }
    Ok(failed == 0)
}

fn show(test: &Test, problem: Option<&str>) {
    let Some(problem) = problem else {
        println!("ok      {}", test.name);
        return;
    };
    println!("FAILED  {}", test.name);
    for line in problem.lines() {
        println!("        {}", line);
    }
}

fn count(number: usize, what: &str) -> String {
    format!("{} {}{}", number, what, if number == 1 { "" } else { "s" })
}

/// With the line of the program that a message such as `math.end:3:5: ...` is about.
fn explained(message: &str, files: &[SourceFile]) -> String {
    let first = message.lines().next().unwrap_or_default();
    let line = Some(()).and_then(|()| {
        let file = files.iter().find(|file| first.starts_with(&format!("{}:", file.shown)))?;
        let number: usize = first[file.shown.len() + 1..].split(':').next()?.parse().ok()?;
        file.text.lines().nth(number.checked_sub(1)?)
    });
    match line {
        Some(line) => format!("{}\n    {}\n{}", first, line.trim(), message[first.len()..].trim_start_matches('\n')),
        None => message.to_string(),
    }
}
