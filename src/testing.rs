//! `dacapo test`: runs every `def test`. All of them are in one program, which runs the one whose number it gets. So
//! each has a process of its own, and can stop the program, or wait for something for ever, without an effect on others.

use crate::module_system::SourceFile;
use crate::parallel::STACK_SIZE;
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

/// What happened when a test ran.
pub enum Attempt {
    Done {
        /// Nothing if something else has ended it.
        code: Option<i32>,
        /// How it ended, for people.
        status: String,
        printed: Vec<u8>,
        errors: Vec<u8>,
    },
    /// It cannot run without compiling it, for this reason.
    Skipped(String),
}

/// Runs a test of a compiled program in a process of its own.
pub fn attempt(program: &Path, test: &Test, directory: &Path) -> Result<Attempt, String> {
    let output = command(program)
        .arg(test.number.to_string())
        .current_dir(directory)
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("cannot run the tests: {}", error))?;
    Ok(Attempt::Done { code: output.status.code(), status: output.status.to_string(), printed: output.stdout, errors: output.stderr })
}

enum Outcome {
    Fine,
    Failed(String),
    Skipped(String),
}

/// Run them at the same time, and print the results in order. Whether all went well.
pub fn run(tests: &[Test], files: &[SourceFile], threads: usize, attempt: impl Fn(&Test) -> Result<Attempt, String> + Sync) -> Result<bool, String> {
    let start = Instant::now();
    println!("running {}", count(tests.len(), "test"));
    let next = AtomicUsize::new(0);
    // Results that wait for the ones before them, and how many were printed.
    let finished = Mutex::new((BTreeMap::new(), 0, 0, 0));
    let worker = || -> Result<(), String> {
        while let Some((index, test)) = Some(next.fetch_add(1, Ordering::Relaxed)).and_then(|i| Some((i, tests.get(i)?))) {
            let result = match attempt(test)? {
                Attempt::Skipped(why) => Outcome::Skipped(why),
                Attempt::Done { code: Some(0), .. } => Outcome::Fine,
                Attempt::Done { code, status, printed, errors } => {
                    let mut text = explained(&String::from_utf8_lossy(&errors), files);
                    match code {
                        None => text += &format!("the test was stopped: {}\n", status),
                        Some(code) if text.is_empty() => text = format!("it ended with code {}\n", code),
                        _ => {}
                    }
                    if !printed.is_empty() {
                        text += &format!("it printed:\n{}", String::from_utf8_lossy(&printed));
                    }
                    Outcome::Failed(text)
                }
            };
            let mut finished = finished.lock().expect("no thread stops while it prints");
            let (waiting, printed, failed, skipped) = &mut *finished;
            waiting.insert(index, result);
            while let Some(result) = waiting.remove(printed) {
                show(&tests[*printed], &result);
                *failed += matches!(result, Outcome::Failed(_)) as usize;
                *skipped += matches!(result, Outcome::Skipped(_)) as usize;
                *printed += 1;
            }
        }
        Ok(())
    };
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads.min(tests.len())).map(|_| {
            // Whoever does not compile them needs as much as the compiler.
            let builder = std::thread::Builder::new().stack_size(STACK_SIZE);
            builder.spawn_scoped(scope, &worker).expect("a thread should start")
        }).collect();
        workers.into_iter().try_for_each(|worker| worker.join().expect("a worker does not panic"))
    })?;
    let (_, _, failed, skipped) = finished.into_inner().expect("all are done");
    let skipped = if skipped == 0 { String::new() } else { format!(", {} skipped", skipped) };
    let time = start.elapsed().as_secs_f64();
    match failed {
        0 => println!("\nall fine{}, in {:.2} s", skipped, time),
        _ => println!("\n{} of {} failed{}, in {:.2} s", failed, count(tests.len(), "test"), skipped, time),
    }
    Ok(failed == 0)
}

fn show(test: &Test, result: &Outcome) {
    let problem = match result {
        Outcome::Fine => return println!("ok      {}", test.name),
        Outcome::Skipped(why) => return println!("skipped {}: {}", test.name, why),
        Outcome::Failed(problem) => problem,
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
