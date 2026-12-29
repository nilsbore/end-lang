//! The C code of packages: what `[c]` in `dacapo.toml` says about it.
//!
//! ```toml
//! [c]
//! sources = ["sqlite3.c"]
//! define = { SQLITE_THREADSAFE = "1" }
//!
//! [c.linux]
//! link = ["dl"]
//! ```
//!
//! Or somewhere else, as it is, with a checksum:
//!
//! ```toml
//! [c.download]
//! url = "https://sqlite.org/2024/sqlite-amalgamation-3460000.zip"
//! sha256 = "..."
//! ```
//!
//! Packages use the source, so that they work on every system. There are no options for `clang` besides these, and nothing runs while a
//! program is built. So a dependency still cannot do anything then.

use crate::module_system;
use crate::hints;
use crate::link;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use toml_edit::Item;

pub const SYSTEMS: [&str; 3] = ["linux", "macos", "windows"];
const KEYS: [&str; 6] = ["sources", "include", "define", "link", "pkg-config", "frameworks"];

/// The C code of a package.
#[derive(Clone, Debug, Default)]
pub struct Native {
    /// Where the paths start.
    pub directory: PathBuf,
    common: Part,
    /// What is only for one system.
    systems: BTreeMap<String, Part>,
    download: Option<Download>,
    /// Where the download is, once somebody needs it. Checking a program does not.
    archive: OnceLock<PathBuf>,
    /// What `pkg-config` says: options for compiling, and for linking.
    installed: OnceLock<(Vec<String>, Vec<String>)>,
}

/// An archive with C code that is not in the package itself.
#[derive(Clone, Debug)]
struct Download {
    /// All have the same archive. The others are for when the first one cannot be reached.
    urls: Vec<String>,
    /// Without it, the error says what it is.
    sha256: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Part {
    pub sources: Vec<String>,
    pub include: Vec<String>,
    pub define: Vec<(String, String)>,
    /// Libraries that are already on the computer.
    pub link: Vec<String>,
    /// The same, for those that `pkg-config` knows more about, such as where their headers are.
    pub pkg_config: Vec<String>,
    pub frameworks: Vec<String>,
}

/// A file to compile.
#[derive(Clone, Debug)]
pub struct Unit {
    pub path: PathBuf,
    /// For the C file of a module: the name and text of what the compiler declares for it.
    pub header: Option<(String, String)>,
    pub options: Vec<String>,
}

impl Unit {
    /// The functions that the header declares, and their symbols.
    fn declared(&self) -> impl Iterator<Item = (&str, &str)> {
        let text = self.header.as_ref().map_or("", |(_, text)| text);
        text.lines().filter_map(|line| line.strip_suffix("\");")?.split_once(" END_SYMBOL(\""))
    }

    /// What clang says, without directories that are gone afterwards.
    pub fn explain(&self, message: &str, made: &Path) -> String {
        let made = made.display().to_string();
        message.replace(&format!("{}/", made), "").replace(&format!("{}\\", made), "")
    }

    /// The first function that is missing, by what the linker says.
    pub fn missing(&self, message: &str) -> Option<String> {
        let is_missing = |symbol: &str| {
            message.lines().filter(|line| line.contains("undefined") || line.contains("Undefined") || line.contains("_end_c_")).any(|line| {
                let words = line.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
                words.map(|word| word.trim_start_matches('_')).any(|word| word == symbol)
            })
        };
        let (declaration, _) = self.declared().find(|(_, symbol)| is_missing(symbol))?;
        let (header, _) = self.header.as_ref()?;
        let shown = module_system::shown(&self.path);
        Some(format!("{} does not have the function `{}`, which is `= c` in {}", shown, declaration, header.trim_end_matches(".h")))
    }
}

#[derive(Debug, Default)]
pub struct Units {
    pub files: Vec<Unit>,
    /// Options for the end.
    pub link: Vec<String>,
}

/// With where it is, in bytes.
type Wrong = (String, Option<std::ops::Range<usize>>);

impl Native {
    /// For a program without a `dacapo.toml`, whose modules can have C files.
    pub fn of(directory: &Path) -> Native {
        Native { directory: directory.to_path_buf(), ..Native::default() }
    }

    pub fn read(directory: &Path, item: &Item) -> Result<Native, Wrong> {
        let mut native = Native::of(directory);
        // Then files can also be in there.
        let download = item.as_table_like().and_then(|table| table.get("download"));
        native.download = download.map(Download::read).transpose()?;
        let has_download = native.download.is_some();
        native.common = Part::read(directory, has_download, item, &mut |key, item| {
            if key == "download" {
                return Ok(true);
            }
            let is_system = SYSTEMS.contains(&key);
            if is_system {
                let part = Part::read(directory, has_download, item, &mut |_, _| Ok(false))?;
                native.systems.insert(key.to_string(), part);
            }
            Ok(is_system)
        })?;
        Ok(native)
    }

    /// What counts for one system.
    pub fn part(&self, system: &str) -> Part {
        let mut part = self.common.clone();
        if let Some(more) = self.systems.get(system).cloned() {
            part.sources.extend(more.sources);
            part.include.extend(more.include);
            part.define.extend(more.define);
            part.link.extend(more.link);
            part.pkg_config.extend(more.pkg_config);
            part.frameworks.extend(more.frameworks);
        }
        part
    }

    /// Everything that decides how its files are compiled, apart from what is in them. `None` if some of it is not there yet, or belongs to the
    /// system, which can change at any time.
    pub fn known(&self, system: &str) -> Option<String> {
        let part = self.part(system);
        if !part.link.is_empty() || !part.pkg_config.is_empty() || !part.frameworks.is_empty() {
            return None;
        }
        let archive = match &self.download {
            Some(download) => Some(download.known()?),
            None => None,
        };
        // A file of the package is used instead of the one in the archive as soon as there is one.
        let own: Vec<bool> = part.sources.iter().chain(&part.include).map(|path| self.directory.join(path).exists()).collect();
        Some(format!("{:?}", (&self.directory, part, archive, own)))
    }

    /// Get what is not in the package, and look if everything is there then.
    pub fn fetch(&self, system: &str) -> Result<(), String> {
        let wanted = self.part(system).pkg_config;
        if !wanted.is_empty() {
            // For `isystem`, see `options`.
            let compile = pkg_config("--cflags", &wanted)?.into_iter().flat_map(|option| match option.strip_prefix("-I") {
                Some(path) => vec!["-isystem".to_string(), path.to_string()],
                None => vec![option],
            });
            let _ = self.installed.set((compile.collect(), pkg_config("--libs", &wanted)?));
        }
        let Some(download) = &self.download else { return Ok(()) };
        let archive = download.fetch()?;
        let part = self.part(system);
        for path in part.sources.iter().chain(&part.include) {
            if !self.directory.join(path).exists() && !archive.join(path).exists() {
                return Err(format!("there is no `{}` in {}, and not in {}", path, module_system::shown(&self.directory), download.urls[0]));
            }
        }
        let _ = self.archive.set(archive);
        Ok(())
    }

    /// In the package, or else in what was downloaded.
    fn find(&self, path: &str) -> PathBuf {
        let own = self.directory.join(path);
        match self.archive.get() {
            Some(archive) if !own.exists() => archive.join(path),
            _ => own,
        }
    }

    /// The options for every file of the package.
    fn options(&self, part: &Part) -> Vec<String> {
        // Mistakes in there are not those of whoever includes them.
        let include = part.include.iter().flat_map(|path| ["-isystem".to_string(), self.find(path).display().to_string()]);
        let archive = self.archive.get().into_iter().flat_map(|path| ["-isystem".to_string(), path.display().to_string()]);
        let define = part.define.iter().map(|(name, value)| format!("-D{}={}", name, value));
        include.chain(archive).chain(define).chain(self.installed.get().into_iter().flat_map(|(compile, _)| compile.clone())).collect()
    }

    pub fn source_units(&self, system: &str) -> Units {
        let part = self.part(system);
        let unit = |path: &String| Unit { path: self.find(path), header: None, options: [vec!["-w".to_string()], self.options(&part)].concat() };
        let link = part.link.iter().map(|name| format!("-l{}", name));
        let frameworks = part.frameworks.iter().flat_map(|name| ["-framework".to_string(), name.clone()]);
        Units { files: part.sources.iter().map(unit).collect(), link: link.chain(frameworks).chain(self.installed.get().into_iter().flat_map(|(_, link)| link.clone())).collect() }
    }

    /// The C file of a module. What is only a warning elsewhere would be a wrong use of memory here.
    pub fn module_unit(&self, system: &str, path: &Path, header: (String, String)) -> Unit {
        const ERRORS: [&str; 7] = [
            "incompatible-pointer-types",
            "incompatible-function-pointer-types",
            "int-conversion",
            "implicit-function-declaration",
            "return-type",
            "shorten-64-to-32",
            "format",
        ];
        let mut options: Vec<String> = ERRORS.iter().map(|name| format!("-Werror={}", name)).collect();
        options.push("-Wno-pragma-once-outside-header".to_string());
        // Every package can have a file `sqlite3.h` next to its modules.
        options.push("-iquote".to_string());
        options.push(self.directory.display().to_string());
        options.extend(self.options(&self.part(system)));
        Unit { path: path.to_path_buf(), header: Some(header), options }
    }
}

impl Part {
    fn read(directory: &Path, has_download: bool, item: &Item, other: &mut dyn FnMut(&str, &Item) -> Result<bool, Wrong>) -> Result<Part, Wrong> {
        let table = item.as_table_like().ok_or_else(|| ("this should be a table".to_string(), item.span()))?;
        let mut part = Part::default();
        for (key, item) in table.iter() {
            let texts = || {
                let list = item.as_array().ok_or_else(|| (format!("`{}` should be a list of texts, as in `{0} = [\"...\"]`", key), item.span()))?;
                let text = |value: &toml_edit::Value| value.as_str().map(|text| (text.to_string(), value.span()));
                let texts = list.iter().map(|value| text(value).ok_or_else(|| (format!("`{}` should only have texts", key), value.span())));
                texts.collect::<Result<Vec<_>, Wrong>>()
            };
            let names = || {
                let is_name = |c: char| c.is_ascii_alphanumeric() || "_+.-".contains(c);
                texts()?.into_iter().map(|(name, span)| match name.is_empty() || name.starts_with('-') || !name.chars().all(is_name) {
                    true => Err((format!("`{}` is not the name of a library. Write `ssl` for `libssl.so`", name), span)),
                    false => Ok(name),
                }).collect::<Result<Vec<_>, Wrong>>()
            };
            let paths = |is_file: bool| {
                texts()?.into_iter().map(|(path, span)| {
                    let is_inside = Path::new(&path).components().all(|part| matches!(part, Component::Normal(_) | Component::CurDir));
                    let full = directory.join(&path);
                    match () {
                        _ if !is_inside => Err((format!("`{}` is not inside of the package", path), span)),
                        _ if is_file && !full.is_file() && !has_download => Err((format!("there is no file `{}`", path), span)),
                        _ if !is_file && !full.is_dir() && !has_download => Err((format!("there is no directory `{}`", path), span)),
                        _ if is_file && full.extension().map_or(true, |extension| extension != "c") => {
                            Err((format!("`{}` is not a C file, whose name ends with `.c`", path), span))
                        }
                        _ => Ok(path),
                    }
                }).collect::<Result<Vec<_>, Wrong>>()
            };
            match key {
                "sources" => part.sources = paths(true)?,
                "include" => part.include = paths(false)?,
                "link" => part.link = names()?,
                "pkg-config" => part.pkg_config = names()?,
                "frameworks" => part.frameworks = names()?,
                "define" => {
                    let wrong = || ("`define` should be a table with texts, as in `define = { NAME = \"1\" }`".to_string(), item.span());
                    for (name, value) in item.as_table_like().ok_or_else(wrong)?.iter() {
                        let is_name = !name.starts_with(|c: char| c.is_ascii_digit()) && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
                        if name.is_empty() || !is_name {
                            return Err((format!("`{}` cannot be a name in C", name), value.span()));
                        }
                        part.define.push((name.to_string(), value.as_str().ok_or_else(wrong)?.to_string()));
                    }
                }
                _ if other(key, item)? => {}
                _ => {
                    let near = hints::did_you_mean(key, KEYS.into_iter().chain(SYSTEMS).chain(["download"]));
                    let advice = if near.is_empty() { format!(". There are `{}`", KEYS.join("`, `")) } else { near };
                    let span = table.key(key).and_then(|key| key.span());
                    return Err((format!("unknown key `{}`{}", key, advice), span));
                }
            }
        }
        Ok(part)
    }
}

impl Download {
    fn read(item: &Item) -> Result<Download, Wrong> {
        const EXAMPLE: &str = "`download` needs a `url` and a `sha256`, as in `url = \"https://...\"`";
        let wrong = || (EXAMPLE.to_string(), item.span());
        let table = item.as_table_like().ok_or_else(wrong)?;
        if let Some((key, _)) = table.iter().find(|(key, _)| !["url", "sha256"].contains(key)) {
            let span = table.key(key).and_then(|key| key.span());
            return Err((format!("unknown key `{}`. A download has a `url` and a `sha256`", key), span));
        }
        let url = table.get("url").ok_or_else(wrong)?;
        let urls: Option<Vec<String>> = match (url.as_str(), url.as_array()) {
            (Some(url), _) => Some(vec![url.to_string()]),
            (_, Some(urls)) if !urls.is_empty() => urls.iter().map(|url| url.as_str().map(str::to_string)).collect(),
            _ => None,
        };
        let urls = urls.ok_or_else(|| ("`url` should be a text, or a list of texts with the same archive".to_string(), url.span()))?;
        if let Some(wrong) = urls.iter().find(|url| !url.starts_with("https://") && !url.starts_with("file://")) {
            return Err((format!("`{}` should start with `https://`", wrong), url.span()));
        }
        let sha256 = table.get("sha256").map(|item| {
            let is_sum = |text: &&str| text.len() == 64 && text.bytes().all(|b| b.is_ascii_hexdigit());
            let sum = item.as_str().filter(is_sum).map(str::to_lowercase);
            sum.ok_or_else(|| ("a `sha256` is a text with 64 digits and letters from `a` to `f`".to_string(), item.span()))
        });
        Ok(Download { urls, sha256: sha256.transpose()? })
    }

    fn archives() -> Option<PathBuf> {
        Some(link::cache_directory()?.join("archives"))
    }

    /// The directory with what is in the archive, if it was downloaded before.
    fn known(&self) -> Option<PathBuf> {
        // The checksum was checked before it got this name.
        let directory = Self::archives()?.join(self.sha256.as_ref()?);
        directory.is_dir().then(|| inside(directory))
    }

    /// The same, but gets it if it is not there. That is only done once.
    fn fetch(&self) -> Result<PathBuf, String> {
        let archives = Self::archives().ok_or("there is no place for downloaded C code. Set `END_CACHE` to a directory")?;
        if let Some(directory) = self.known() {
            return Ok(directory);
        }
        fs::create_dir_all(&archives).map_err(|error| format!("cannot write {}: {}", module_system::shown(&archives), error))?;
        let new = tempfile::tempdir_in(&archives).map_err(|error| error.to_string())?;
        let file = new.path().join("archive");
        let mut problems = Vec::new();
        for url in &self.urls {
            eprintln!("downloading {}", url);
            if let Err(problem) = download(url, &file) {
                problems.push(format!("cannot download {}: {}", url, problem));
                continue;
            }
            let bytes = fs::read(&file).map_err(|error| error.to_string())?;
            let found: String = Sha256::digest(&bytes).iter().map(|byte| format!("{:02x}", byte)).collect();
            let Some(expected) = &self.sha256 else {
                return Err(format!("{} needs a checksum, so that it stays the same. Now it has `sha256 = \"{}\"`", url, found));
            };
            if found != *expected {
                problems.push(format!(
                    "{} is not what it was: it should have the checksum {}, but has {}. Only change it in dacapo.toml if you know why",
                    url, expected, found
                ));
                continue;
            }
            let files = new.path().join("files");
            fs::create_dir(&files).map_err(|error| error.to_string())?;
            unpack(&file, bytes.starts_with(b"PK"), &files).map_err(|problem| format!("cannot unpack {}: {}", url, problem))?;
            let directory = archives.join(expected);
            if fs::rename(&files, &directory).is_err() && !directory.is_dir() {
                return Err(format!("cannot write {}", module_system::shown(&directory)));
            }
            return Ok(inside(directory));
        }
        Err(problems.join("\n"))
    }
}

/// Most archives have one directory with everything in it.
fn inside(directory: PathBuf) -> PathBuf {
    let entries: Vec<_> = fs::read_dir(&directory).into_iter().flatten().flatten().map(|entry| entry.path()).collect();
    match &entries[..] {
        [only] if only.is_dir() => only.clone(),
        _ => directory,
    }
}

fn run(mut command: Command) -> Result<(), String> {
    let program = command.get_program().to_string_lossy().into_owned();
    let output = command.stdin(Stdio::null()).output().map_err(|error| match error.kind() {
        std::io::ErrorKind::NotFound => format!("this needs `{}`, which is not installed", program),
        _ => format!("cannot run `{}`: {}", program, error),
    })?;
    let errors = String::from_utf8_lossy(&output.stderr);
    match output.status.success() {
        true => Ok(()),
        false => Err(errors.lines().last().unwrap_or("it failed").to_string()),
    }
}

/// `PKG_CONFIG` can name another one, for another system.
fn pkg_config(what: &str, wanted: &[String]) -> Result<Vec<String>, String> {
    let program = std::env::var("PKG_CONFIG").unwrap_or_else(|_| "pkg-config".to_string());
    let output = Command::new(&program).arg(what).args(wanted).stdin(Stdio::null()).output();
    let output = output.map_err(|error| format!("cannot run `{}`, which knows where `{}` is: {}", program, wanted.join("`, `"), error))?;
    if !output.status.success() {
        let errors = String::from_utf8_lossy(&output.stderr);
        let reason = errors.lines().find(|line| line.contains("not found") || line.starts_with("No package")).unwrap_or("it failed");
        return Err(format!("`{}` has to be installed, with its headers: {}", wanted.join("`, `"), reason));
    }
    Ok(String::from_utf8_lossy(&output.stdout).split_whitespace().map(str::to_string).collect())
}

fn download(url: &str, file: &Path) -> Result<(), String> {
    let mut curl = Command::new("curl");
    // Not from an address that is not encrypted, also if the first one says so.
    curl.args(["--fail", "--silent", "--show-error", "--location", "--proto-redir", "=https", "--retry", "3", "--connect-timeout", "20", "--output"]);
    curl.arg(file).arg(url);
    run(curl)
}

fn unpack(file: &Path, is_zip: bool, directory: &Path) -> Result<(), String> {
    // That of Windows can read both. Others that could be found there take `C:` for the name of a computer.
    let own = std::env::var_os("SystemRoot").map(|root| Path::new(&root).join("System32").join("tar.exe")).filter(|_| cfg!(windows));
    let is_zip = is_zip && own.is_none();
    let mut command = Command::new(own.unwrap_or(if is_zip { "unzip" } else { "tar" }.into()));
    match is_zip {
        true => command.arg("-q").arg(file).arg("-d").arg(directory),
        false => command.arg("-xf").arg(file).arg("-C").arg(directory),
    };
    run(command)?;
    // They could point to files outside of the archive.
    remove_links(directory).map_err(|error| error.to_string())
}

fn remove_links(directory: &Path) -> std::io::Result<()> {
    for entry in fs::read_dir(directory)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        if kind.is_symlink() {
            fs::remove_file(entry.path())?;
        } else if kind.is_dir() {
            remove_links(&entry.path())?;
        }
    }
    Ok(())
}

/// `linux`, `macos` or `windows`, for a target such as `aarch64-linux-gnu`, or for this computer.
pub fn system(target: Option<&str>) -> &str {
    match target {
        None => std::env::consts::OS,
        Some(target) if target.contains("darwin") || target.contains("macos") || target.contains("apple") => "macos",
        Some(target) if target.contains("windows") || target.contains("mingw") => "windows",
        Some(_) => "linux",
    }
}

