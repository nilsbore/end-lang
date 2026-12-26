//! Finds the packages that a program is made of. Each is a directory with an `dacapo.toml`:
//!
//! ```toml
//! name = "report"
//! version = "0.1.0"
//!
//! [dependencies]
//! gui = { path = "../gui" }
//! toml = { git = "https://example.org/end-toml", version = "1.2.0" }
//! ```
//!
//! A version means "at least this one, and compatible". Of all versions that are asked for, the highest is used, and
//! never a newer one. So the result only depends on the files, and there is nothing to search for. `dacapo.lock` has the
//! commits, so that a tag that was moved is noticed.

use crate::hints;
use crate::diagnostics::Span;
use crate::lexer;
use crate::library;
use crate::link;
use crate::module_system::{self, SourceFile};
use crate::native::Native;
use crate::parallel;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;
use toml_edit::{Document, DocumentMut, InlineTable, Item, Value};

pub const MANIFEST: &str = "dacapo.toml";
const LOCK: &str = "dacapo.lock";

/// What a module can import, besides those of its own package.
#[derive(Debug, Default)]
pub struct Imports {
    /// In front of the names of all modules of the package, such as `toml/`. Empty for the program itself.
    pub prefix: String,
    /// The name of each dependency, and the prefix of its modules.
    pub dependencies: BTreeMap<String, String>,
}

/// Something is wrong, maybe at some place in an `dacapo.toml`.
#[derive(Debug)]
pub struct Problem {
    pub message: String,
    pub place: Option<(PathBuf, String, Span)>,
}

impl From<String> for Problem {
    fn from(message: String) -> Self {
        Problem { message, place: None }
    }
}

type Load<T> = Result<T, Problem>;

pub struct Program {
    /// If it is a package.
    pub name: Option<String>,
    /// Those of the program itself are first.
    pub files: Vec<SourceFile>,
    /// The packages with C code.
    pub native: Vec<Arc<Native>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Version(u64, u64, u64);

impl Version {
    fn parse(text: &str) -> Option<Version> {
        let parts: Vec<&str> = text.split('.').collect();
        let is_number = |part: &&str| {
            part.bytes().all(|b| b.is_ascii_digit()) && (*part == "0" || !part.starts_with('0'))
        };
        match &parts[..] {
            [a, b, c] if parts.iter().all(is_number) => Some(Version(a.parse().ok()?, b.parse().ok()?, c.parse().ok()?)),
            _ => None,
        }
    }

    /// Versions with the same line are compatible. Before 1.0.0, every second number starts a new one.
    fn line(self) -> (u64, u64) {
        (self.0, if self.0 == 0 { self.1 } else { 0 })
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}.{}.{}", self.0, self.1, self.2)
    }
}

#[derive(Clone, Debug)]
enum Origin {
    Folder(String),
    Git { url: String, version: Version },
}

#[derive(Clone, Debug)]
struct Dependency {
    name: String,
    origin: Origin,
    span: Span,
}

#[derive(Clone, Debug)]
struct Manifest {
    path: PathBuf,
    text: String,
    name: String,
    version: Option<Version>,
    dependencies: Vec<Dependency>,
    /// `None` if it does not say that there is C code.
    native: Option<Native>,
}

impl Manifest {
    fn read(directory: &Path) -> Load<Manifest> {
        let path = directory.join(MANIFEST);
        let text = fs::read_to_string(&path).map_err(|error| format!("cannot read {}: {}", module_system::shown(&path), error))?;
        let mut manifest = Manifest { path, text, name: String::new(), version: None, dependencies: Vec::new(), native: None };
        let text = manifest.text.clone();
        let document = Document::parse(text.as_str()).map_err(|error| {
            let message = error.message().lines().collect::<Vec<_>>().join(", ");
            manifest.problem(message, manifest.span(error.span()))
        })?;
        for (key, item) in document.iter() {
            let key_span = document.key(key).and_then(|key| key.span());
            let span = manifest.span(item.span().or(key_span.clone()));
            match key {
                "name" => {
                    let name = item.as_str().ok_or_else(|| manifest.problem("the name should be a text", span.clone()))?;
                    manifest.check_name(name, &span)?;
                    manifest.name = name.to_string();
                }
                "version" => manifest.version = Some(manifest.version_of(item, &span)?),
                "dependencies" => {
                    let table = item.as_table_like().ok_or_else(|| manifest.problem("this should be a table", span))?;
                    for (name, item) in table.iter() {
                        let name_span = table.key(name).and_then(|key| key.span());
                        let dependency = manifest.dependency(name, item, manifest.span(name_span))?;
                        manifest.dependencies.push(dependency);
                    }
                }
                "c" => {
                    let native = Native::read(directory, item);
                    let native = native.map_err(|(message, bytes)| manifest.problem(message, manifest.span(bytes.or(item.span()))))?;
                    manifest.native = Some(native);
                }
                _ => {
                    let near = hints::did_you_mean(key, ["name", "version", "dependencies"]);
                    let message = match &near[..] {
                        "" => format!("unknown key `{}`. There are `name`, `version`, `dependencies` and `c`", key),
                        near => format!("unknown key `{}`{}", key, near),
                    };
                    return Err(manifest.problem(message, manifest.span(key_span)));
                }
            }
        }
        if manifest.name.is_empty() {
            return Err(manifest.problem("the package needs a name, such as `name = \"report\"`", 0..0));
        }
        Ok(manifest)
    }

    /// From bytes to characters.
    fn span(&self, bytes: Option<std::ops::Range<usize>>) -> Span {
        let bytes = bytes.unwrap_or(0..0);
        let characters = |end: usize| self.text.char_indices().take_while(|(at, _)| *at < end).count();
        characters(bytes.start)..characters(bytes.end)
    }

    fn problem(&self, message: impl Into<String>, span: Span) -> Problem {
        Problem { message: message.into(), place: Some((self.path.clone(), self.text.clone(), span)) }
    }

    /// It is written in imports.
    fn check_name(&self, name: &str, span: &Span) -> Load<()> {
        is_name(name).map_err(|message| self.problem(message, span.clone()))
    }

    fn version_of(&self, item: &Item, span: &Span) -> Load<Version> {
        let version = item.as_str().and_then(Version::parse);
        version.ok_or_else(|| self.problem("a version is a text with three numbers, such as \"1.2.0\"", span.clone()))
    }

    fn dependency(&self, name: &str, item: &Item, span: Span) -> Load<Dependency> {
        self.check_name(name, &span)?;
        let example = "{ path = \"../name\" }` or `{ git = \"https://...\", version = \"1.2.0\" }";
        let wrong = || self.problem(format!("`{}` should be `{}`", name, example), span.clone());
        let table = item.as_table_like().ok_or_else(wrong)?;
        if let Some((key, _)) = table.iter().find(|(key, _)| !["path", "git", "version"].contains(key)) {
            let message = format!("unknown key `{}`. A dependency has a `path`, or `git` and `version`", key);
            return Err(self.problem(message, self.span(table.key(key).and_then(|key| key.span()))));
        }
        let text = |key: &str| match table.get(key) {
            None => Ok(None),
            Some(item) => item.as_str().map(|text| Some(text.to_string())).ok_or_else(wrong),
        };
        let origin = match (text("path")?, text("git")?, table.get("version")) {
            (Some(path), None, None) => Origin::Folder(path),
            (Some(_), None, Some(_)) => {
                let message = format!("`{}` is a folder, which has no versions to choose from", name);
                return Err(self.problem(message, span));
            }
            (None, Some(url), Some(version)) => {
                if !is_url(&url) {
                    let message = format!("`{}` should start with `https://`, `ssh://`, `git@` or `file://`", url);
                    return Err(self.problem(message, span));
                }
                Origin::Git { url, version: self.version_of(version, &self.span(version.span()))? }
            }
            (None, Some(_), None) => {
                let message = format!("`{}` needs a version, such as `version = \"1.2.0\"`", name);
                return Err(self.problem(message, span));
            }
            _ => return Err(wrong()),
        };
        Ok(Dependency { name: name.to_string(), origin, span })
    }
}

fn is_name(name: &str) -> Result<(), String> {
    let is_word = name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if name.is_empty() || !is_word || name.starts_with(|c: char| c.is_ascii_digit()) {
        return Err(format!("`{}` cannot be written in an import. Use letters, digits and `_`", name));
    }
    match lexer::is_reserved(name) || name == "main" || name == "mod" || name == library::NAME {
        true => Err(format!("`{}` has another meaning, so it cannot be the name of a package", name)),
        false => Ok(()),
    }
}

/// `ext::` and others would let a dependency run commands.
fn is_url(text: &str) -> bool {
    ["https://", "ssh://", "file://", "git@"].iter().any(|start| text.starts_with(start))
}

/// Without what makes no difference.
fn normal(url: &str) -> String {
    let url = url.trim_end_matches('/');
    url.strip_suffix(".git").unwrap_or(url).to_string()
}

/// What makes two packages the same.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Key {
    Folder(PathBuf),
    /// With the line of the version.
    Git(String, (u64, u64)),
}

struct Package {
    key: Key,
    manifest: Manifest,
    directory: PathBuf,
    /// The version and commit, if it was downloaded.
    chosen: Option<(String, Version, String)>,
    /// In the order of the manifest.
    dependencies: Vec<Key>,
}

#[derive(Clone, Debug, PartialEq)]
struct Locked {
    name: String,
    git: String,
    version: Version,
    commit: String,
}

/// What `dacapo.toml` and those in folders ask for: repositories and versions.
type Asked = BTreeSet<(String, Version)>;

#[derive(Debug, Default, PartialEq)]
struct Lock {
    /// The rest follows from this, since released versions do not change.
    asked: Asked,
    packages: Vec<Locked>,
}

/// Downloaded packages, and what the lock file says about them.
struct Store {
    directory: Option<PathBuf>,
    lock: Lock,
    known: HashMap<(String, Version), (PathBuf, String)>,
    threads: usize,
}

impl Store {
    fn commit_of(&self, url: &str, version: Version) -> Option<&str> {
        let locked = self.lock.packages.iter().find(|locked| normal(&locked.git) == normal(url) && locked.version == version);
        locked.map(|locked| &locked.commit[..])
    }

    /// Get all of these, at the same time.
    fn fetch(&mut self, wanted: &[(&Manifest, &Dependency)]) -> Load<()> {
        let mut missing = Vec::new();
        for (manifest, dependency) in wanted {
            let Origin::Git { url, version } = &dependency.origin else { continue };
            let known = (normal(url), *version);
            if !self.known.contains_key(&known) && !missing.iter().any(|(_, _, _, other)| *other == known) {
                missing.push((*manifest, *dependency, url, known));
            }
        }
        if missing.is_empty() {
            return Ok(());
        }
        let directory = self.directory.as_ref().ok_or_else(|| {
            "there is no place for downloaded packages. Set `END_CACHE` to a directory".to_string()
        })?;
        let threads = self.threads.min(8);
        let results = parallel::map(threads, &missing, |(manifest, dependency, url, known)| {
            let commit = self.commit_of(url, known.1);
            let result = download(directory, &dependency.name, url, known.1, commit);
            result.map_err(|message| manifest.problem(message, dependency.span.clone()))
        });
        for ((_, _, _, known), result) in missing.into_iter().zip(results) {
            self.known.insert(known, result?);
        }
        Ok(())
    }
}

/// Run git, and give what it prints.
fn git(arguments: &[&str]) -> Result<String, String> {
    let mut command = Command::new("git");
    // Links could point to files outside of the package.
    command.args(["-c", "core.symlinks=false", "-c", "core.autocrlf=false", "-c", "advice.detachedHead=false"]);
    command.args(arguments).env("GIT_TERMINAL_PROMPT", "0").stdin(Stdio::null());
    // Inside of a hook, these are about another repository.
    for variable in ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"] {
        command.env_remove(variable);
    }
    let output = command.output().map_err(|error| format!("cannot run `git`, which dependencies need: {}", error))?;
    if !output.status.success() {
        let errors = String::from_utf8_lossy(&output.stderr);
        let line = errors.lines().find(|line| line.starts_with("fatal:") || line.starts_with("error:"));
        return Err(line.or(errors.lines().last()).unwrap_or("it failed").trim_start_matches("fatal: ").to_string());
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

struct Tag {
    version: Version,
    name: String,
    commit: String,
}

/// The versions that a repository has. A tag is `v1.2.0` or `1.2.0`.
fn versions(url: &str) -> Result<Vec<Tag>, String> {
    let listed = git(&["ls-remote", "--tags", "--", url]).map_err(|error| format!("cannot read {}: {}", url, error))?;
    let mut tags: Vec<Tag> = Vec::new();
    for line in listed.lines() {
        let Some((commit, name)) = line.split_once("\trefs/tags/") else { continue };
        // The commit of a tag with a message of its own comes after it.
        let name = name.strip_suffix("^{}").unwrap_or(name);
        let Some(version) = Version::parse(name.strip_prefix('v').unwrap_or(name)) else { continue };
        match tags.iter_mut().find(|tag| tag.version == version) {
            Some(tag) if tag.name == name => tag.commit = commit.to_string(),
            Some(tag) => return Err(format!("{} has the tags `{}` and `{}`", url, tag.name, name)),
            None => tags.push(Tag { version, name: name.to_string(), commit: commit.to_string() }),
        }
    }
    tags.sort_by_key(|tag| tag.version);
    Ok(tags)
}

/// Where the package is, and its commit.
fn download(
    packages: &Path,
    name: &str,
    url: &str,
    version: Version,
    locked: Option<&str>,
) -> Result<(PathBuf, String), String> {
    let repository = packages.join(link::hash_of(&[&normal(url)]));
    if let Some(commit) = locked {
        let directory = repository.join(commit);
        if directory.is_dir() {
            return Ok((directory, commit.to_string()));
        }
    }
    let tags = versions(url)?;
    let Some(tag) = tags.iter().find(|tag| tag.version == version) else {
        let known: Vec<_> = tags.iter().rev().take(5).map(|tag| tag.version.to_string()).collect();
        let known = match &known[..] {
            [] => "It has no tags such as `v1.2.0`".to_string(),
            known => format!("It has {}", known.join(", ")),
        };
        return Err(format!("{} has no version {}. {}", url, version, known));
    };
    if let Some(commit) = locked.filter(|commit| **commit != tag.commit) {
        return Err(format!(
            "version {} of {} was changed after it was released: {} has the commit {}, but now it is {}. \
             If that is fine, remove it from {}",
            version, url, LOCK, commit, tag.commit, LOCK
        ));
    }
    let directory = repository.join(&tag.commit);
    if directory.is_dir() {
        return Ok((directory, tag.commit.clone()));
    }
    eprintln!("downloading {} {}", name, version);
    fs::create_dir_all(&repository).map_err(|error| format!("cannot write {}: {}", module_system::shown(&repository), error))?;
    // Another build may do the same, so only a finished one gets the name.
    let new = tempfile::tempdir_in(&repository).map_err(|error| error.to_string())?;
    let files = new.path().join("files");
    let target = files.to_str().ok_or("the path of the cache is not valid UTF-8")?;
    let failed = |error| format!("cannot download {}: {}", url, error);
    git(&["clone", "--quiet", "--depth", "1", "--branch", &tag.name, "--", url, target]).map_err(failed)?;
    let commit = git(&["-C", target, "rev-parse", "HEAD"]).map_err(failed)?;
    if commit.trim() != tag.commit {
        return Err(format!("{} changed while it was downloaded. Try again", url));
    }
    fs::remove_dir_all(files.join(".git")).map_err(|error| error.to_string())?;
    if fs::rename(&files, &directory).is_err() && !directory.is_dir() {
        return Err(format!("cannot write {}", module_system::shown(&directory)));
    }
    Ok((directory, tag.commit.clone()))
}

fn read_lock(path: &Path) -> Load<Lock> {
    let Ok(text) = fs::read_to_string(path) else { return Ok(Lock::default()) };
    let wrong = || format!("{} is damaged. It can be removed, and is written again then", module_system::shown(&path));
    let document = Document::parse(text.as_str()).map_err(|_| wrong())?;
    let packages = match document.get("package") {
        None => return Ok(Lock::default()),
        Some(packages) => packages.as_array_of_tables().ok_or_else(wrong)?,
    };
    let asked = document.get("asked").and_then(|asked| asked.as_array()).ok_or_else(wrong)?;
    let asked = asked.iter().map(|asked| {
        let (git, version) = asked.as_str()?.rsplit_once(' ')?;
        Some((git.to_string(), Version::parse(version)?))
    });
    let asked = asked.collect::<Option<Asked>>().ok_or_else(wrong)?;
    let read = |table: &toml_edit::Table| {
        let text = |key: &str| Some(table.get(key)?.as_str()?.to_string());
        let locked = Locked {
            name: text("name")?,
            git: text("git")?,
            version: Version::parse(&text("version")?)?,
            commit: text("commit")?,
        };
        // It becomes a part of a path.
        let is_commit = locked.commit.len() >= 40 && locked.commit.bytes().all(|b| b.is_ascii_hexdigit());
        is_commit.then_some(locked)
    };
    let packages = packages.iter().map(read).collect::<Option<_>>().ok_or_else(wrong)?;
    Ok(Lock { asked, packages })
}

fn write_lock(path: &Path, packages: &[Package], asked: Asked, before: &Lock) -> Load<()> {
    let mut locked: Vec<Locked> = packages
        .iter()
        .filter_map(|package| {
            let (git, version, commit) = package.chosen.clone()?;
            Some(Locked { name: package.manifest.name.clone(), git, version, commit })
        })
        .collect();
    locked.sort_by(|a, b| a.name.cmp(&b.name));
    let lock = Lock { asked, packages: locked };
    if lock == *before {
        return Ok(());
    }
    let quote = |text: &str| Value::from(text).to_string();
    let mut text = "# The exact dependencies, written by the compiler. Keep this file with the program.\nasked = [\n".to_string();
    for (git, version) in &lock.asked {
        text += &format!("    {},\n", quote(&format!("{} {}", git, version)));
    }
    text += "]\n";
    for package in &lock.packages {
        text += &format!(
            "\n[[package]]\nname = {}\ngit = {}\nversion = \"{}\"\ncommit = \"{}\"\n",
            quote(&package.name), quote(&package.git), package.version, package.commit
        );
    }
    fs::write(path, text).map_err(|error| format!("cannot write {}: {}", module_system::shown(&path), error).into())
}

/// Where a dependency on a folder is.
fn folder(manifest: &Manifest, directory: &Path, is_downloaded: bool, dependency: &Dependency) -> Load<PathBuf> {
    let Origin::Folder(path) = &dependency.origin else { unreachable!("only for folders") };
    let problem = |message: String| manifest.problem(message, dependency.span.clone());
    if is_downloaded {
        let message = format!("`{}` was downloaded, so its dependencies cannot be folders", manifest.name);
        return Err(problem(message));
    }
    let found = directory.join(path);
    if !found.join(MANIFEST).is_file() {
        return Err(problem(format!("there is no {} in {}", MANIFEST, module_system::shown(&found))));
    }
    module_system::full(&found).map_err(|error| problem(error.to_string()))
}

/// A version for each line of each repository.
type Chosen = BTreeMap<(String, (u64, u64)), Version>;

/// All versions that anyone asks for, also those that turn out to be too old. The highest of each line wins.
fn choose(root: &Manifest, directory: &Path, store: &mut Store) -> Load<Chosen> {
    let mut chosen = Chosen::new();
    let mut folders: HashSet<PathBuf> = HashSet::new();
    let mut seen: HashSet<(String, Version)> = HashSet::new();
    let mut next = vec![(root.clone(), directory.to_path_buf(), false)];
    while !next.is_empty() {
        let wanted: Vec<_> = next.iter().flat_map(|(manifest, ..)| manifest.dependencies.iter().map(move |d| (manifest, d))).collect();
        store.fetch(&wanted)?;
        let mut found = Vec::new();
        for (manifest, directory, is_downloaded) in &next {
            for dependency in &manifest.dependencies {
                match &dependency.origin {
                    Origin::Folder(_) => {
                        let directory = folder(manifest, directory, *is_downloaded, dependency)?;
                        if folders.insert(directory.clone()) {
                            found.push((Manifest::read(&directory)?, directory, false));
                        }
                    }
                    Origin::Git { url, version } => {
                        let highest = chosen.entry((normal(url), version.line())).or_insert(*version);
                        *highest = (*highest).max(*version);
                        if seen.insert((normal(url), *version)) {
                            let directory = store.known[&(normal(url), *version)].0.clone();
                            found.push((downloaded(manifest, dependency, *version, &directory)?, directory, true));
                        }
                    }
                }
            }
        }
        next = found;
    }
    Ok(chosen)
}

/// The manifest of a downloaded package.
fn downloaded(by: &Manifest, dependency: &Dependency, version: Version, directory: &Path) -> Load<Manifest> {
    let problem = |message: String| by.problem(message, dependency.span.clone());
    if !directory.join(MANIFEST).is_file() {
        return Err(problem(format!("version {} of `{}` has no {}", version, dependency.name, MANIFEST)));
    }
    let manifest = Manifest::read(directory)?;
    match manifest.version {
        Some(other) if other != version => Err(problem(format!(
            "the tag for version {} of `{}` has the version {} in its {}",
            version, dependency.name, other, MANIFEST
        ))),
        _ => Ok(manifest),
    }
}

/// The packages that are used with these versions, and what those that were not downloaded ask for. `None` if some
/// version is missing or too low.
fn packages(
    root: &Manifest,
    directory: &Path,
    chosen: &Chosen,
    store: &mut Store,
) -> Load<Option<(Vec<Package>, Asked)>> {
    let mut packages: Vec<Package> = vec![Package {
        key: Key::Folder(directory.to_path_buf()),
        manifest: root.clone(),
        directory: directory.to_path_buf(),
        chosen: None,
        dependencies: Vec::new(),
    }];
    let mut asked = Asked::new();
    let mut index = 0;
    while index < packages.len() {
        let manifest = packages[index].manifest.clone();
        // With the version that is used instead of the one that is written.
        let mut dependencies = manifest.dependencies.clone();
        for dependency in &mut dependencies {
            let Origin::Git { url, version } = &mut dependency.origin else { continue };
            let line = (normal(url), version.line());
            let Some(used) = chosen.get(&line).filter(|used| *used >= version) else { return Ok(None) };
            if packages[index].chosen.is_none() {
                asked.insert((normal(url), *version));
            }
            *version = *used;
        }
        let wanted: Vec<_> = dependencies.iter().map(|dependency| (&manifest, dependency)).collect();
        store.fetch(&wanted)?;
        for dependency in &dependencies {
            let is_downloaded = packages[index].chosen.is_some();
            let (key, found, chosen) = match &dependency.origin {
                Origin::Folder(_) => {
                    let found = folder(&manifest, &packages[index].directory, is_downloaded, dependency)?;
                    (Key::Folder(found.clone()), found, None)
                }
                Origin::Git { url, version } => {
                    let (found, commit) = store.known[&(normal(url), *version)].clone();
                    (Key::Git(normal(url), version.line()), found, Some((url.clone(), *version, commit)))
                }
            };
            packages[index].dependencies.push(key.clone());
            if packages.iter().any(|package| package.key == key) {
                continue;
            }
            let found_manifest = match &chosen {
                Some((_, version, _)) => downloaded(&manifest, dependency, *version, &found)?,
                None => Manifest::read(&found)?,
            };
            if !found.join("mod.end").is_file() {
                let message = format!("`{}` has no mod.end, which has what others can import", dependency.name);
                return Err(manifest.problem(message, dependency.span.clone()));
            }
            packages.push(Package { key, manifest: found_manifest, directory: found, chosen, dependencies: Vec::new() });
        }
        index += 1;
    }
    Ok(Some((packages, asked)))
}

/// Two packages with the same name would define the same symbols. That can be two versions of one.
fn check_names(packages: &[Package]) -> Load<()> {
    for (index, package) in packages.iter().enumerate().skip(1) {
        let name = &package.manifest.name;
        let same = |other: &&Package| match (&other.key, &package.key) {
            (Key::Git(a, _), Key::Git(b, _)) if a == b => true,
            _ => other.manifest.name == *name,
        };
        let Some(other) = packages[1..index].iter().find(same) else { continue };
        let who = |package: &Package| {
            let is_user = |user: &&Package| user.dependencies.contains(&package.key);
            let user = packages.iter().find(is_user).expect("something needs every package");
            let what = match &package.chosen {
                Some((_, version, _)) => format!("version {}", version),
                None => format!("the one in {}", module_system::shown(&package.directory)),
            };
            (user, format!("`{}` needs {}", user.manifest.name, what))
        };
        let ((_, first), (user, second)) = (who(other), who(package));
        let reason = match (&other.chosen, &package.chosen) {
            (Some(_), Some(_)) if other.manifest.name == *name => "which are not compatible",
            _ => "which are different packages",
        };
        let message = format!("there can only be one `{}`, but {}, and {}, {}", name, first, second, reason);
        let position = user.dependencies.iter().position(|key| *key == package.key).expect("it is needed");
        return Err(user.manifest.problem(message, user.manifest.dependencies[position].span.clone()));
    }
    Ok(())
}

/// Make a directory with a small package.
pub fn new(path: &Path, is_library: bool) -> Result<String, String> {
    let name = path.file_name().and_then(|name| name.to_str()).unwrap_or_default();
    is_name(name)?;
    let error = |error| format!("cannot make {}: {}", module_system::shown(&path), error);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(error)?;
    }
    // Fails if it is there.
    fs::create_dir(path).map_err(error)?;
    let write = |file: &str, text: String| fs::write(path.join(file), text).map_err(error);
    write(MANIFEST, format!("name = \"{}\"\nversion = \"0.1.0\"\n\n[dependencies]\n", name))?;
    write(".gitignore", "/target/\n".to_string())?;
    let greeting = "def greeting(name: String) -> String = \"Hello, \" + name + \"!\"\n";
    let test = "\ndef test \"the greeting has the name\" =\n    assertEqual(greeting(\"you\"), \"Hello, you!\")\n";
    match is_library {
        true => write("mod.end", format!("export {}{}", greeting, test))?,
        false => write("main.end", format!("def main() -> () = print(greeting(\"world\"))\n\n{}{}", greeting, test))?,
    }
    Ok(format!("made the package `{}` in {}", name, module_system::shown(&path)))
}

/// The package around this directory.
pub fn around(directory: &Path) -> Option<PathBuf> {
    directory.ancestors().find(|directory| directory.join(MANIFEST).is_file()).map(Path::to_path_buf)
}

/// Everything that belongs to the program at `path`: a file, a directory, or a package with its dependencies.
pub fn load(path: &Path, threads: usize) -> Load<Program> {
    if !path.join(MANIFEST).is_file() {
        let mut files = module_system::load(path)?;
        let directory = if path.is_dir() { path } else { path.parent().unwrap_or(path) };
        let native = Arc::new(Native::of(if directory.as_os_str().is_empty() { Path::new(".") } else { directory }));
        files.iter_mut().for_each(|file| file.find_c(&native));
        return Ok(Program { name: None, files, native: Vec::new() });
    }
    let root = Manifest::read(path)?;
    let directory = module_system::full(&path).map_err(|error| format!("cannot read {}: {}", module_system::shown(&path), error))?;
    let lock = path.join(LOCK);
    let mut store = Store {
        directory: link::cache_directory().map(|cache| cache.join("packages")),
        lock: read_lock(&lock)?,
        known: HashMap::new(),
        threads,
    };
    // Usually the lock file still fits. Then nothing else has to be looked at.
    let locked: Chosen = store.lock.packages.iter().map(|l| ((normal(&l.git), l.version.line()), l.version)).collect();
    let (packages, asked) = match packages(&root, &directory, &locked, &mut store)? {
        Some((packages, asked)) if asked == store.lock.asked => (packages, asked),
        _ => {
            let chosen = choose(&root, &directory, &mut store)?;
            packages(&root, &directory, &chosen, &mut store)?.expect("everything that is asked for was looked at")
        }
    };
    check_names(&packages)?;
    write_lock(&lock, &packages, asked, &store.lock)?;

    let prefixes: HashMap<&Key, String> = packages
        .iter()
        .enumerate()
        .map(|(index, package)| match index {
            0 => (&package.key, String::new()),
            _ => (&package.key, format!("{}/", package.manifest.name)),
        })
        .collect();
    let mut files = Vec::new();
    let mut native = Vec::new();
    for (index, package) in packages.iter().enumerate() {
        let manifest = &package.manifest;
        let c = manifest.native.clone().map(Arc::new);
        native.extend(c.clone());
        let mut own = module_system::load(if index == 0 { path } else { &package.directory })?;
        for dependency in &manifest.dependencies {
            let inside = format!("{}.", dependency.name);
            if let Some(file) = own.iter().find(|file| file.module == dependency.name || file.module.starts_with(&inside)) {
                let message = format!("`{}` is also a module of this package, in {}", dependency.name, module_system::shown(&file.path));
                return Err(manifest.problem(message, dependency.span.clone()));
            }
        }
        let names = manifest.dependencies.iter().map(|dependency| dependency.name.clone());
        let imports = Arc::new(Imports {
            prefix: prefixes[&package.key].clone(),
            dependencies: names.zip(package.dependencies.iter().map(|key| prefixes[key].clone())).collect(),
        });
        // The main module and the tests of a dependency are for working on it.
        own.retain(|file| index == 0 || !file.module.is_empty() && !file.is_for_tests());
        for file in &mut own {
            file.module = format!("{}{}", imports.prefix, file.module);
            file.imports = imports.clone();
            c.iter().for_each(|c| file.find_c(c));
            if index > 0 {
                let inside = file.path.strip_prefix(&package.directory).unwrap_or(&file.path);
                file.shown = format!("{}{}", imports.prefix, module_system::shown(&inside));
            }
        }
        files.append(&mut own);
    }
    Ok(Program { name: Some(root.name), files, native })
}

/// Add a dependency to the package around the current directory, or change it to the newest version. Gives a message.
pub fn add(from: &str, name: Option<&str>, threads: usize) -> Load<String> {
    let here = std::env::current_dir().map_err(|error| error.to_string())?;
    let directory = around(&here).ok_or_else(|| format!("there is no {} here. It needs at least `name = \"...\"`", MANIFEST))?;
    let manifest = Manifest::read(&directory)?;
    let (own, mut fields) = if is_url(from) {
        let tags = versions(from)?;
        let newest = tags.last().ok_or_else(|| format!("{} has no versions, which are tags such as `v1.2.0`", from))?;
        let packages = link::cache_directory().map(|cache| cache.join("packages"));
        let packages = packages.ok_or("there is no place for downloaded packages. Set `END_CACHE` to a directory".to_string())?;
        let (found, _) = download(&packages, from, from, newest.version, None)?;
        let mut fields = InlineTable::new();
        fields.insert("git", from.into());
        fields.insert("version", newest.version.to_string().into());
        (Manifest::read(&found)?, fields)
    } else {
        if !here.join(from).join(MANIFEST).is_file() {
            return Err(format!("there is no {} in {}. An address starts with `https://`", MANIFEST, from).into());
        }
        // The path is written as seen from the package.
        let inside = here.strip_prefix(&directory).unwrap_or(&here);
        let path = match inside.as_os_str().is_empty() {
            true => PathBuf::from(from),
            false if Path::new(from).is_absolute() => PathBuf::from(from),
            false => inside.join(from),
        };
        let mut fields = InlineTable::new();
        // The same on all systems
        let path = path.to_string_lossy().replace(std::path::MAIN_SEPARATOR, "/");
        fields.insert("path", path.into());
        (Manifest::read(&here.join(from))?, fields)
    };
    fields.fmt();
    let name = name.map_or(own.name, str::to_string);
    is_name(&name)?;
    let mut document: DocumentMut = manifest.text.parse().map_err(|error| format!("{}", error))?;
    let table = document.entry("dependencies").or_insert(toml_edit::table());
    let table = table.as_table_like_mut().ok_or("`dependencies` should be a table".to_string())?;
    let shown = fields.to_string();
    let before = table.insert(&name, Item::Value(fields.into()));
    let new = document.to_string();
    let write = |text: &str| {
        fs::write(&manifest.path, text).map_err(|error| format!("cannot write {}: {}", module_system::shown(&manifest.path), error))
    };
    write(&new)?;
    if let Err(problem) = load(&directory, threads) {
        // As if nothing happened.
        write(&manifest.text)?;
        return Err(problem);
    }
    let what = match before {
        Some(before) if before.to_string().trim() == shown.trim() => "is there already:",
        Some(_) => "is now",
        None => "was added:",
    };
    let c = match own.native {
        Some(_) => "\nIt contains C code, where the compiler cannot find wrong uses of memory",
        None => "",
    };
    Ok(format!("`{}` {} {}{}", name, what, shown.trim(), c))
}
