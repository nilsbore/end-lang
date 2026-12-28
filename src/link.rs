//! Turns LLVM IR into an executable, with `clang`.

use crate::codegen::{runtime, PROMISES};
use crate::native::{self, Unit, Units};
use crate::parallel;
use std::collections::hash_map::DefaultHasher;
use std::fs;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime};

/// Write each module, given as name and code, to `name.ll`.
pub fn write_modules(directory: &Path, modules: &[(String, &str)], ending: &str) -> Result<Vec<PathBuf>, String> {
    let error = |path: &Path, error| format!("cannot write {}: {}", path.display(), error);
    fs::create_dir_all(directory).map_err(|e| error(directory, e))?;
    let mut paths = Vec::new();
    for (name, code) in modules {
        // Those of dependencies have names such as `toml/parse`.
        let path = directory.join(format!("{}.{}", name, ending));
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
    /// Functions of the runtime that count owners wrongly, or change what others have.
    Promises,
}

impl Sanitizer {
    /// What `clang` calls it, if it does that.
    fn name(self) -> Option<&'static str> {
        match self {
            Sanitizer::Address => Some("address"),
            Sanitizer::Thread => Some("thread"),
            Sanitizer::Promises => None,
        }
    }

    /// Only functions that ask for it are checked.
    fn mark(self, code: &str) -> String {
        let Some(name) = self.name() else { return code.to_string() };
        let attribute = format!(" sanitize_{} nounwind", name);
        let mark = |line: &str| if line.starts_with("define") { line.replacen(" nounwind", &attribute, 1) } else { line.to_string() };
        code.lines().map(|line| mark(line) + "\n").collect()
    }
}

/// How to build a program.
#[derive(Clone, Copy)]
pub struct Settings<'a> {
    pub optimize: u8,
    pub sanitize: Option<Sanitizer>,
    /// Another kind of computer, such as `aarch64-linux-gnu`.
    pub target: Option<&'a str>,
    pub threads: usize,
    pub cache: Option<&'a Cache>,
}

enum Input<'a> {
    Module(PathBuf, String),
    Runtime(PathBuf, &'static str),
    /// With a directory for its header, and for what is made of it.
    C(&'a Unit, PathBuf),
}

/// Compile every module and C file at the same time, and link them together with the runtime.
pub fn build(modules: &[(String, &str)], units: &Units, output: &Path, settings: Settings) -> Result<(), String> {
    let directory = tempfile::tempdir().map_err(|error| error.to_string())?;
    let error = |error: std::io::Error| error.to_string();
    let is_windows = native::system(settings.target) == "windows";
    let marked = |code: &str| {
        let code = settings.sanitize.map_or(code.to_string(), |sanitizer| sanitizer.mark(code));
        // There, LLVM always does that, and would take this as the name of a function for it.
        if is_windows { code.replace(" \"probe-stack\"=\"inline-asm\"", "") } else { code }
    };
    let codes: Vec<(String, String)> = modules.iter().map(|(name, code)| (name.clone(), marked(code))).collect();
    let paths = write_modules(directory.path(), &codes.iter().map(|(name, code)| (name.clone(), &code[..])).collect::<Vec<_>>(), "ll")?;
    let mut inputs: Vec<Input> = paths.into_iter().zip(codes).map(|(path, (_, code))| Input::Module(path, code)).collect();
    let promises = (settings.sanitize == Some(Sanitizer::Promises)).then_some(("promises", PROMISES));
    for (name, code) in runtime(native::system(settings.target)).into_iter().chain(promises) {
        // Modules cannot be named like this, so it does not replace one.
        let path = directory.path().join(format!("-{}.c", name));
        fs::write(&path, code).map_err(error)?;
        inputs.push(Input::Runtime(path, code));
    }
    for (index, unit) in units.files.iter().enumerate() {
        let made = directory.path().join(format!("-c{}", index));
        fs::create_dir(&made).map_err(error)?;
        if let Some((name, text)) = &unit.header {
            fs::write(made.join(name), text).map_err(error)?;
        }
        inputs.push(Input::C(unit, made));
    }
    // These usually take the longest.
    inputs.reverse();

    let mut version = clang();
    version.arg("--version");
    let version = run(version)?;
    if let Some(old @ ..=14) = major_version(&version) {
        return Err(too_old(old));
    }
    let level = format!("-O{}", settings.optimize);
    // There are several kinds of `clang` for Windows, which compile for something else otherwise.
    let own = cfg!(windows).then(|| format!("{}-w64-mingw32", std::env::consts::ARCH));
    let target = settings.target.map(str::to_string).or(own).map(|target| format!("--target={}", target));
    let sanitize = settings.sanitize.and_then(Sanitizer::name).map(|name| format!("-fsanitize={}", name));
    let shared: Vec<&str> = target.as_deref().into_iter().chain(sanitize.as_deref()).collect();
    let common: Vec<&str> = ["-c", "-ffunction-sections", "-fdata-sections"].into_iter().chain(shared.iter().copied()).collect();
    let objects = parallel::map(settings.threads, &inputs, |input| {
        let (path, kind, code) = match input {
            Input::Module(path, code) => (path, "ll", &code[..]),
            Input::Runtime(path, code) => (path, "c", *code),
            Input::C(unit, made) => return c_object(unit, made, &version, &common, settings),
        };
        let compile = |object: &Path| {
            let mut command = clang();
            // The code does not say for which machine it is, which means this one.
            command.arg(&level).args(&common).args(["-Wno-override-module", "-Wno-pragma-once-outside-header"]).arg(path).arg("-o").arg(object);
            run(command).map(|_| ())
        };
        let options = format!("{} {}", level, common.join(" "));
        match settings.cache {
            Some(cache) => cache.object(&[&version, &options, kind, code], compile),
            None => {
                let object = path.with_extension("o");
                compile(&object).map(|()| object)
            }
        }
    });
    let mut objects = objects.into_iter().collect::<Result<Vec<_>, _>>().map_err(|error| match is_windows && error.contains("file not found") {
        true if error.contains("'pthread.h'") => format!("this `clang` has no headers for Windows. {}", FOR_WINDOWS),
        _ => error,
    })?;
    objects.reverse();
    let mut command = clang();
    command.args(&shared).args(&objects).args(&units.link).arg("-lm");
    match native::system(settings.target) {
        // Programs should need no other files. The main thread gets as much space for calls as on other systems.
        "windows" => command.args(["-static-libgcc", "-lbcrypt", "-Wl,-Bstatic", "-lwinpthread", "-Wl,-Bdynamic", "-Wl,--stack,8388608", "-Wl,--gc-sections"]),
        "macos" => command.args(["-pthread", "-Wl,-dead_strip"]),
        _ => command.args(["-pthread", "-Wl,--gc-sections"]),
    };
    command.arg("-o").arg(output);
    run(command).map(|_| ()).map_err(|error| units.files.iter().find_map(|unit| unit.missing(&error)).unwrap_or(error))
}

/// Compile a C file, always optimized, since nobody looks for mistakes in there with each build. It is compiled again if the file or
/// something that it includes has changed.
fn c_object(unit: &Unit, made: &Path, version: &str, common: &[&str], settings: Settings) -> Result<PathBuf, String> {
    let compile = |object: &Path, list: &Path| {
        let mut command = clang();
        command.args(["-O2", "-g1", "-std=gnu17", "-fno-strict-aliasing"]).args(common);
        if unit.header.is_some() {
            command.arg("-iquote").arg(made);
        }
        command.args(&unit.options).args(["-MD", "-MF"]).arg(list).arg(&unit.path).arg("-o").arg(object);
        let shown = crate::module_system::shown(&unit.path);
        run(command).map_err(|error| match error.split_once(" failed:\n") {
            Some((_, message)) => format!("clang does not accept {}:\n{}", shown, unit.explain(message, made)),
            None => error,
        })
    };
    let Some(cache) = settings.cache else {
        let object = made.join("code.o");
        return compile(&object, &made.join("code.d")).map(|_| object);
    };
    let path = unit.path.display().to_string();
    let header = unit.header.as_ref().map_or("", |(_, text)| text);
    let own = [version, &common.join(" "), &unit.options.join("\n"), &path, header];
    // Which files it includes is only known from the last time.
    let list = cache.directory.join(format!("{}.files.o", hash_of(&own)));
    let key = |list: &str| {
        let mut key = own.map(str::to_string).to_vec();
        for file in list.lines() {
            key.push(file.to_string());
            key.push(hash_of(&[&String::from_utf8_lossy(&fs::read(file).ok()?)]));
        }
        let parts: Vec<&str> = key.iter().map(String::as_str).collect();
        Some(cache.directory.join(format!("{}.o", hash_of(&parts))))
    };
    let known = fs::read_to_string(&list).ok().and_then(|files| key(&files));
    if let Some(object) = known.filter(|object| object.is_file()) {
        for path in [&object, &list] {
            if let Ok(file) = fs::File::options().append(true).open(path) {
                let _ = file.set_modified(SystemTime::now());
            }
        }
        return Ok(object);
    }
    let error = |error: std::io::Error| error.to_string();
    let new = tempfile::tempdir_in(&cache.directory).map_err(error)?;
    let (object, included) = (new.path().join("code.o"), new.path().join("code.d"));
    compile(&object, &included)?;
    let files: String = included_files(&fs::read_to_string(&included).map_err(error)?)
        .into_iter()
        .filter(|file| !Path::new(file).starts_with(made))
        .map(|file| file + "\n")
        .collect();
    let place = key(&files).ok_or_else(|| format!("{} changed while it was compiled", crate::module_system::shown(&unit.path)))?;
    // Another build can have made the same one, and be using it.
    fs::rename(&object, &place).or_else(|problem| if place.is_file() { Ok(()) } else { Err(error(problem)) })?;
    fs::write(&included, &files).map_err(error)?;
    fs::rename(&included, &list).or_else(|problem| if list.is_file() { Ok(()) } else { Err(error(problem)) })?;
    Ok(place)
}

/// From the format of `make`: `code.o: a.c \` and more lines, with `\ ` for spaces.
fn included_files(list: &str) -> Vec<String> {
    let list = list.replace('\r', "").replace("\\\n", " ");
    let mut files = vec![String::new()];
    let mut characters = list.split_once(": ").map_or("", |(_, files)| files).chars().peekable();
    while let Some(c) = characters.next() {
        let file = files.last_mut().expect("there is always one");
        match (c, characters.peek()) {
            ('\\', Some(next @ (' ' | '#'))) => {
                file.push(*next);
                characters.next();
            }
            ('$', Some('$')) => {
                file.push('$');
                characters.next();
            }
            (' ' | '\n', _) => files.push(String::new()),
            _ => file.push(c),
        }
    }
    files.retain(|file| !file.is_empty());
    files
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
        .or_else(|| Some(variable("LOCALAPPDATA").filter(|_| cfg!(windows))?.join("end-lang").join("cache")))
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
        // Windows does not replace a file that is in use. Whoever made that one had the same code.
        if let Err(error) = new.persist(&path) {
            if !path.is_file() {
                return Err(error.to_string());
            }
        }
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

/// Where to get what programs for Windows need. Other kinds of `clang` need Visual Studio, and do not know its headers without it.
const FOR_WINDOWS: &str = if cfg!(windows) {
    "Get `llvm-mingw` from https://github.com/mstorsjo/llvm-mingw/releases, and put its directory `bin` first into `PATH`, or name its `clang` with `CLANG`"
} else {
    "Install MinGW, such as `gcc-mingw-w64-x86-64-posix` on Debian and Ubuntu"
};

/// The 18 of `Ubuntu clang version 18.1.3 (1ubuntu1)`. The `clang` of Apple counts in another way, but 15 is also the first that works.
fn major_version(printed: &str) -> Option<u32> {
    printed.split_once("clang version ")?.1.split('.').next()?.parse().ok()
}

fn too_old(version: u32) -> String {
    let advice = match std::env::consts::OS {
        "windows" => FOR_WINDOWS,
        "macos" => "A newer Xcode has one",
        _ => "Many systems also have newer ones, as in `sudo apt install clang-16`. Then `export CLANG=clang-16` uses that",
    };
    format!("this `clang` is version {}, but compiling needs 15 or later. {}", version, advice)
}

/// Gives what the command printed.
fn run(mut command: Command) -> Result<String, String> {
    let program = command.get_program().to_string_lossy().into_owned();
    match command.output() {
        Err(error) => {
            let advice = match std::env::consts::OS {
                "windows" => FOR_WINDOWS,
                "macos" => "`xcode-select --install` gets it",
                _ => "It is a package of most systems, as in `sudo apt install clang`. `CLANG` can name one that has another name",
            };
            Err(format!("cannot run `{}`: {}. Compiling needs clang 15 or later. {}", program, error, advice))
        }
        Ok(output) if output.status.success() => {
            Ok(String::from_utf8_lossy(&output.stdout).into_owned())
        }
        Ok(output) => {
            let message = String::from_utf8_lossy(&output.stderr).into_owned();
            Err(format!("`{}` failed:\n{}", program, message.trim_end()))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{included_files, major_version};

    #[test]
    fn versions_of_clang() {
        assert_eq!(major_version("Ubuntu clang version 18.1.3 (1ubuntu1)\nTarget: x"), Some(18));
        assert_eq!(major_version("Debian clang version 14.0.6\n"), Some(14));
        assert_eq!(major_version("Apple clang version 17.0.0 (clang-1700.0.13.5)"), Some(17));
        assert_eq!(major_version("clang version 23.0.0git (https://example.org)"), Some(23));
        assert_eq!(major_version("gcc 13"), None);
    }

    #[test]
    fn files_in_the_lists_of_clang() {
        assert_eq!(included_files("code.o: a.c \\\n  b\\ c.h /d/$$e.h\n"), ["a.c", "b c.h", "/d/$e.h"]);
        // On Windows
        assert_eq!(included_files("C:\\x\\code.o: C:\\work\\a.c \\\r\n  C:\\my\\ files\\b.h\r\n"), [r"C:\work\a.c", r"C:\my files\b.h"]);
    }
}
