//! Turns LLVM IR into an executable, with `clang`.

use crate::codegen::RUNTIME;
use crate::parallel;
use std::collections::hash_map::DefaultHasher;
use std::fs;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime};

/// Write each module, given as name and code, to `name.ll`.
pub fn write_modules(directory: &Path, modules: &[(String, &str)]) -> Result<Vec<PathBuf>, String> {
    let error = |path: &Path, error| format!("cannot write {}: {}", path.display(), error);
    fs::create_dir_all(directory).map_err(|e| error(directory, e))?;
    let mut paths = Vec::new();
    for (name, code) in modules {
        // Those of dependencies have names such as `toml/parse`.
        let path = directory.join(format!("{}.ll", name));
        fs::create_dir_all(path.parent().unwrap_or(directory)).map_err(|e| error(&path, e))?;
        fs::write(&path, code).map_err(|e| error(&path, e))?;
        paths.push(path);
    }
    Ok(paths)
}

/// What `clang` adds to find mistakes while a program runs.
#[derive(Copy, Clone, PartialEq)]
pub enum Sanitizer {
    /// Memory that is used after it was released, or never released.
    Address,
    /// Two threads that use the same memory without waiting for each other, if one changes it.
    Thread,
}

impl Sanitizer {
    fn name(self) -> &'static str {
        match self {
            Sanitizer::Address => "address",
            Sanitizer::Thread => "thread",
        }
    }

    /// Only functions that ask for it are checked.
    fn mark(self, code: &str) -> String {
        let attribute = format!(" sanitize_{} nounwind", self.name());
        let mark = |line: &str| if line.starts_with("define") { line.replacen(" nounwind", &attribute, 1) } else { line.to_string() };
        code.lines().map(|line| mark(line) + "\n").collect()
    }
}

/// Compile every module at the same time, and link them together with the runtime.
pub fn build(
    modules: &[(String, &str)],
    output: &Path,
    optimize: u8,
    sanitize: Option<Sanitizer>,
    threads: usize,
    cache: Option<&Cache>,
) -> Result<(), String> {
    if let Some(sanitizer) = sanitize {
        let marked: Vec<_> = modules.iter().map(|(name, code)| (name.clone(), sanitizer.mark(code))).collect();
        let marked: Vec<_> = marked.iter().map(|(name, code)| (name.clone(), code.as_str())).collect();
        return compile(&marked, output, optimize, sanitize, threads, cache);
    }
    compile(modules, output, optimize, None, threads, cache)
}

fn compile(
    modules: &[(String, &str)],
    output: &Path,
    optimize: u8,
    sanitize: Option<Sanitizer>,
    threads: usize,
    cache: Option<&Cache>,
) -> Result<(), String> {
    let directory = tempfile::tempdir().map_err(|error| error.to_string())?;
    // Modules cannot be named like this, so it does not replace one.
    let runtime = directory.path().join("-runtime.c");
    fs::write(&runtime, RUNTIME).map_err(|error| error.to_string())?;
    let mut inputs = write_modules(directory.path(), modules)?;
    inputs.push(runtime);

    let mut version = clang();
    version.arg("--version");
    let version = run(version)?;
    let level = format!("-O{}", optimize);
    let sanitize = sanitize.map(|sanitizer| format!("-fsanitize={}", sanitizer.name()));
    let options: Vec<&str> =
        [&level[..], "-c", "-ffunction-sections", "-fdata-sections"].into_iter().chain(sanitize.as_deref()).collect();
    let codes = modules.iter().map(|(_, code)| *code).chain([RUNTIME]);
    let work: Vec<_> = inputs.iter().zip(codes).collect();
    let results = parallel::map(threads, &work, |(input, code)| {
        let compile = |object: &Path| {
            let mut command = clang();
            // The code does not say for which machine it is, which means this one.
            command.args(&options).arg("-Wno-override-module").arg(input).arg("-o").arg(object);
            run(command).map(|_| ())
        };
        let is_c = input.extension().map_or(false, |extension| extension == "c");
        let options = options.join(" ");
        let parts: [&str; 4] = [&version, &options, if is_c { "c" } else { "ll" }, code];
        match cache {
            Some(cache) => cache.object(&parts, compile),
            None => {
                let object = input.with_extension("o");
                compile(&object).map(|()| object)
            }
        }
    });
    let objects = results.into_iter().collect::<Result<Vec<_>, _>>()?;
    let mut command = clang();
    command.args(&objects).args(["-lm", "-pthread", "-Wl,--gc-sections"]).args(&sanitize).arg("-o").arg(output);
    run(command).map(|_| ())
}

/// Keeps compiled modules for later builds, by a hash of everything they depend on.
pub struct Cache {
    directory: PathBuf,
}

/// Also has the packages that were downloaded.
pub fn cache_directory() -> Option<PathBuf> {
    let variable = |name| std::env::var_os(name).filter(|value| !value.is_empty()).map(PathBuf::from);
    variable("END_CACHE")
        .or_else(|| Some(variable("XDG_CACHE_HOME")?.join("end-lang")))
        .or_else(|| Some(variable("HOME")?.join(".cache/end-lang")))
}

pub fn hash_of(parts: &[&str]) -> String {
    let hash = |seed: u8| {
        let mut hasher = DefaultHasher::new();
        (seed, parts).hash(&mut hasher);
        hasher.finish()
    };
    format!("{:016x}{:016x}", hash(0), hash(1))
}

/// Files that were not used for this long are removed.
const KEEP: Duration = Duration::from_secs(30 * 24 * 60 * 60);

impl Cache {
    /// In `END_CACHE`, or where the system wants caches. `None` if there is no such place, which
    /// is not an error.
    pub fn open() -> Option<Cache> {
        let directory = cache_directory()?;
        fs::create_dir_all(&directory).ok()?;
        let cache = Cache { directory };
        cache.clean();
        Some(cache)
    }

    /// The object file for these parts, made by `compile` if it is not there yet.
    fn object(
        &self,
        parts: &[&str],
        compile: impl Fn(&Path) -> Result<(), String>,
    ) -> Result<PathBuf, String> {
        let path = self.directory.join(format!("{}.o", hash_of(parts)));
        if let Ok(file) = fs::File::options().append(true).open(&path) {
            let _ = file.set_modified(SystemTime::now());
            return Ok(path);
        }
        // Another build may be making the same file, so only a finished one gets the name.
        let new = tempfile::Builder::new().suffix(".new").tempfile_in(&self.directory);
        let new = new.map_err(|error| error.to_string())?.into_temp_path();
        compile(&new)?;
        new.persist(&path).map_err(|error| error.to_string())?;
        Ok(path)
    }

    fn clean(&self) {
        for entry in fs::read_dir(&self.directory).into_iter().flatten().flatten() {
            let is_ours = entry.path().extension().map_or(false, |extension| extension == "o" || extension == "new");
            let modified = entry.metadata().and_then(|metadata| metadata.modified());
            let age = modified.ok().and_then(|modified| modified.elapsed().ok());
            if is_ours && age.map_or(false, |age| age > KEEP) {
                let _ = fs::remove_file(entry.path());
            }
        }
    }
}

/// The `CLANG` variable can name another one.
fn clang() -> Command {
    Command::new(std::env::var_os("CLANG").unwrap_or_else(|| "clang".into()))
}

/// Gives what the command printed.
fn run(mut command: Command) -> Result<String, String> {
    let program = command.get_program().to_string_lossy().into_owned();
    match command.output() {
        Err(error) => Err(format!(
            "cannot run `{}`: {}. Compiling needs clang 15 or later",
            program, error
        )),
        Ok(output) if output.status.success() => {
            Ok(String::from_utf8_lossy(&output.stdout).into_owned())
        }
        Ok(output) => {
            let message = String::from_utf8_lossy(&output.stderr).into_owned();
            Err(format!("`{}` failed:\n{}", program, message.trim_end()))
        }
    }
}
