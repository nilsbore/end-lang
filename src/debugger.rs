//! `dacapo debug`: starts `gdb` or `lldb` with a program. `codegen/debug.rs` is what these know about it.

use crate::library;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const SCRIPT: &str = include_str!("codegen/debugger.py");

/// The file that tells both of them how values look in End.
pub fn script() -> Result<PathBuf, String> {
    library::written("end_debugger.py", SCRIPT).ok_or_else(|| "there is no place for the script, which is in the cache. `END_CACHE` can name a directory for that".to_string())
}

/// The one that somebody asks for with `END_DEBUGGER`, or the first that is there.
fn debugger() -> Result<OsString, String> {
    if let Some(named) = std::env::var_os("END_DEBUGGER").filter(|name| !name.is_empty()) {
        return Ok(named);
    }
    let names = if cfg!(target_os = "macos") { ["lldb", "gdb"] } else { ["gdb", "lldb"] };
    let directories: Vec<PathBuf> = std::env::var_os("PATH").map(|path| std::env::split_paths(&path).collect()).unwrap_or_default();
    let is_there = |name: &&str| directories.iter().any(|directory| directory.join(format!("{}{}", name, std::env::consts::EXE_SUFFIX)).is_file());
    let found = names.into_iter().find(is_there).map(OsString::from);
    found.ok_or_else(|| "there is no `gdb` or `lldb`, which are packages of most systems. `END_DEBUGGER` can name one that has another name".to_string())
}

pub fn start(program: &Path, arguments: &[String]) -> Result<ExitCode, String> {
    let (debugger, script) = (debugger()?, script()?);
    let mut command = Command::new(&debugger);
    let name = Path::new(&debugger).file_name().unwrap_or_default().to_string_lossy();
    if name.contains("lldb") {
        command.arg("-O").arg(format!("command script import \"{}\"", script.display())).arg("--");
    } else {
        command.args(["-q", "-x"]).arg(script).arg("--args");
    }
    command.arg(program).args(arguments);
    leave_interrupts();
    let status = command.status().map_err(|error| format!("cannot start `{}`: {}", debugger.to_string_lossy(), error))?;
    Ok(ExitCode::from(status.code().unwrap_or(1) as u8))
}

/// Ctrl-C is for the debugger, which stops the program then. It goes to all that run in the terminal, and must not end this one.
#[cfg(unix)]
fn leave_interrupts() {
    extern "C" fn nothing(_: i32) {}
    extern "C" {
        fn signal(number: i32, action: extern "C" fn(i32)) -> usize;
    }
    const SIGINT: i32 = 2;
    // Nothing would do as well, but then the debugger and the program would ignore it too. This ends where another program starts.
    unsafe { signal(SIGINT, nothing) };
}

#[cfg(not(unix))]
fn leave_interrupts() {}
