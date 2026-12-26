//! Finds the modules of a program and gives them their names.
//!
//! In a directory, `main.end` is the main module, `math.end` or `math/mod.end` is `math`, and
//! `math/geometry.end` or `math/geometry/mod.end` is `math.geometry`. In a package, `mod.end` is what others import.

use crate::library;
use crate::native::Native;
use crate::packages::{Imports, MANIFEST};
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

#[derive(Debug, Clone)]
pub struct SourceFile {
    /// The module's path, such as `math.geometry`. Empty for the main module.
    pub module: String,
    pub path: PathBuf,
    /// What compiled programs call it, so that it does not matter where a dependency is.
    pub shown: String,
    pub text: String,
    pub imports: Arc<Imports>,
    /// The C file next to it, for what is `= c`, and what the package says about C.
    pub c: Option<(PathBuf, Arc<Native>)>,
}

/// The file at `path`, or all modules in the directory at `path`, ordered by name.
pub fn load(path: &Path) -> Result<Vec<SourceFile>, String> {
    if !path.is_dir() {
        return Ok(vec![read(path, String::new())?]);
    }
    let mut files = Vec::new();
    load_directory(path, "", &mut files)?;
    if files.is_empty() {
        return Err(format!("no .end files in {}", shown(&path)));
    }
    files.sort_by(|a, b| (&a.module, &a.path).cmp(&(&b.module, &b.path)));
    if let Some(file) = files.iter().find(|file| file.module == "main") {
        return Err(format!("{} cannot be named `main`, which is main.end", shown(&file.path)));
    }
    let is_reserved = |file: &&SourceFile| file.module.split('.').next() == Some(library::NAME);
    if let Some(file) = files.iter().find(is_reserved) {
        return Err(format!("{} cannot be named `{}`, which is the library", shown(&file.path), library::NAME));
    }
    let mut seen: HashMap<&str, &Path> = HashMap::new();
    for file in &files {
        if let Some(other) = seen.insert(&file.module, &file.path) {
            return Err(format!(
                "{} and {} are both the module `{}`",
                shown(&other),
                shown(&file.path),
                file.module
            ));
        }
    }
    Ok(files)
}

fn read(path: &Path, module: String) -> Result<SourceFile, String> {
    let text = fs::read_to_string(path)
        .map_err(|error| format!("cannot read {}: {}", shown(&path), error))?;
    let shown = shown(path);
    Ok(SourceFile { module, path: path.to_path_buf(), shown, text, imports: Arc::default(), c: None })
}

/// Without the `./` of files in the current directory, and with `/` on all systems.
pub fn shown(path: &Path) -> String {
    let rest = path.strip_prefix(".").unwrap_or(path);
    let shown = if rest.as_os_str().is_empty() { path } else { rest }.display().to_string();
    if cfg!(windows) { shown.replace('\\', "/") } else { shown }
}

/// The whole path without links. Windows starts these with `\\?\`, which `clang` and other programs do not understand.
pub fn full(path: &Path) -> std::io::Result<PathBuf> {
    let full = path.canonicalize()?;
    let short = full.to_str().and_then(|text| text.strip_prefix(r"\\?\")).filter(|rest| rest.as_bytes().get(1) == Some(&b':'));
    Ok(short.map(PathBuf::from).unwrap_or(full))
}

impl SourceFile {
    /// Look for the C file of the module. `sqlite.c` belongs to `sqlite.end`.
    pub fn find_c(&mut self, native: &Arc<Native>) {
        let path = self.path.with_extension("c");
        self.c = path.is_file().then(|| (path, native.clone()));
    }

    /// In the directory `tests`, which only `test` and `check` look at.
    pub fn is_for_tests(&self) -> bool {
        self.module == "tests" || self.module.starts_with("tests.")
    }
}

fn load_directory(directory: &Path, module: &str, files: &mut Vec<SourceFile>) -> Result<(), String> {
    let error = |error| format!("cannot read {}: {}", shown(&directory), error);
    for entry in fs::read_dir(directory).map_err(error)? {
        let path = entry.map_err(error)?.path();
        let Some(name) = path.file_name().and_then(|name| name.to_str()) else { continue };
        let submodule = |name: &str| match module {
            "" => name.to_string(),
            module => format!("{}.{}", module, name),
        };
        if path.is_dir() {
            // Other packages are not a part of this one.
            if !name.starts_with('.') && !path.join(MANIFEST).is_file() {
                load_directory(&path, &submodule(name), files)?;
            }
        } else if let Some(name) = name.strip_suffix(".end") {
            let is_whole_module = match module {
                "" => name == "main",
                _ => name == "mod",
            };
            let name = if is_whole_module { module.to_string() } else { submodule(name) };
            files.push(read(&path, name)?);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::TempDir;

    fn project(files: &[&str]) -> TempDir {
        let directory = TempDir::new().unwrap();
        for file in files {
            let path = directory.path().join(file);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "").unwrap();
        }
        directory
    }

    #[test]
    fn files_become_modules() {
        let project = project(&[
            "main.end",
            "math/mod.end",
            "math/statistics.end",
            "math/utils/mod.end",
            "math/utils/helpers.end",
            "graphics.end",
            "math/notes.txt",
            ".hidden/mod.end",
        ]);
        let files = load(project.path()).unwrap();
        let modules: Vec<_> = files.iter().map(|file| file.module.as_str()).collect();
        let expected =
            ["", "graphics", "math", "math.statistics", "math.utils", "math.utils.helpers"];
        assert_eq!(modules, expected);
        assert!(files[2].path.ends_with("math/mod.end"));
    }

    #[test]
    fn a_module_has_one_file() {
        let error = load(project(&["math.end", "math/mod.end"]).path()).unwrap_err();
        assert!(error.contains("are both the module `math`"), "{}", error);
        assert!(load(project(&["notes.txt"]).path()).unwrap_err().contains("no .end files"));
    }

    #[test]
    fn the_library_has_its_name() {
        for file in ["std.end", "std/mod.end", "std/random.end"] {
            assert!(load(project(&["main.end", file]).path()).unwrap_err().contains("cannot be named `std`"));
        }
        assert!(load(project(&["main.end", "a/std.end", "stdx.end"]).path()).is_ok());
    }
}
