//! Turns LLVM IR into an executable, with `clang`.

use crate::codegen::RUNTIME;
use crate::parallel;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Write each module, given as name and code, to `name.ll`.
pub fn write_modules(directory: &Path, modules: &[(String, &str)]) -> Result<Vec<PathBuf>, String> {
    let error = |path: &Path, error| format!("cannot write {}: {}", path.display(), error);
    fs::create_dir_all(directory).map_err(|e| error(directory, e))?;
    let mut paths = Vec::new();
    for (name, code) in modules {
        let path = directory.join(format!("{}.ll", name));
        fs::write(&path, code).map_err(|e| error(&path, e))?;
        paths.push(path);
    }
    Ok(paths)
}

/// Compile every module at the same time, and link them together with the runtime.
pub fn build(
    modules: &[(String, &str)],
    output: &Path,
    optimize: u8,
    threads: usize,
) -> Result<(), String> {
    let directory = tempfile::tempdir().map_err(|error| error.to_string())?;
    // Modules cannot be named like this, so it does not replace one.
    let runtime = directory.path().join("-runtime.c");
    fs::write(&runtime, RUNTIME).map_err(|error| error.to_string())?;
    let mut inputs = write_modules(directory.path(), modules)?;
    inputs.push(runtime);

    let results = parallel::map(threads, &inputs, |input| {
        let object = input.with_extension("o");
        let mut command = clang();
        command.arg(format!("-O{}", optimize)).args(["-c", "-ffunction-sections", "-fdata-sections"]);
        // The code does not say for which machine it is, which means this one.
        command.arg("-Wno-override-module").arg(input).arg("-o").arg(&object);
        run(command).map(|()| object)
    });
    let objects = results.into_iter().collect::<Result<Vec<_>, _>>()?;
    let mut command = clang();
    command.args(&objects).args(["-lm", "-Wl,--gc-sections", "-o"]).arg(output);
    run(command)
}

/// The `CLANG` variable can name another one.
fn clang() -> Command {
    Command::new(std::env::var_os("CLANG").unwrap_or_else(|| "clang".into()))
}

fn run(mut command: Command) -> Result<(), String> {
    let program = command.get_program().to_string_lossy().into_owned();
    match command.output() {
        Err(error) => Err(format!(
            "cannot run `{}`: {}. Compiling needs clang 15 or later",
            program, error
        )),
        Ok(output) if output.status.success() => Ok(()),
        Ok(output) => {
            let message = String::from_utf8_lossy(&output.stderr).into_owned();
            Err(format!("`{}` failed:\n{}", program, message.trim_end()))
        }
    }
}
