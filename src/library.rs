//! The modules of the library that have to be imported, such as `std.random`. A program that does not use them does not
//! have to check them. What every program can use without that is `checker/prelude.end`.

use crate::link;
use crate::module_system::SourceFile;
use crate::packages::Imports;
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::Arc;

/// How the names of these modules start in an import. No other module or package can be called this.
pub const NAME: &str = "std";

/// In front of their names in the compiler, like that of a package.
pub const PREFIX: &str = "std/";

const MODULES: &[(&str, &str)] = &[
    ("cli", include_str!("library/cli.end")),
    ("date", include_str!("library/date.end")),
    ("json", include_str!("library/json.end")),
    ("math", include_str!("library/math.end")),
    ("process", include_str!("library/process.end")),
    ("random", include_str!("library/random.end")),
    ("toml", include_str!("library/toml.end")),
];

/// `std.random` and so on.
pub fn modules() -> impl Iterator<Item = String> {
    MODULES.iter().map(|(name, _)| format!("{}.{}", NAME, name))
}

/// `std/random` for `std.random`.
pub fn inside(module: &str) -> Option<String> {
    Some(format!("{}{}", PREFIX, module.strip_prefix(NAME)?.strip_prefix('.')?))
}

/// Add the modules that these files import, and those that they import themselves. They come last.
pub fn add(files: &mut Vec<SourceFile>) {
    let mut known: BTreeSet<&str> = BTreeSet::new();
    let mut next = 0;
    while next < files.len() {
        for name in imported(&files[next].text) {
            if let Some((name, text)) = MODULES.iter().find(|(other, _)| *other == name) {
                if known.insert(name) {
                    files.push(source(name, text));
                }
            }
        }
        next += 1;
    }
}

/// An import starts a line, and no text or comment can look like one. One that is indented too far is a mistake anyway.
fn imported(text: &str) -> Vec<String> {
    let name = |line: &str| {
        let line = line.strip_prefix("export ").unwrap_or(line).trim_start();
        let rest = line.strip_prefix("from ").or_else(|| line.strip_prefix("import "))?.trim_start();
        let rest = rest.strip_prefix(NAME)?.trim_start().strip_prefix('.')?.trim_start();
        Some(rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect())
    };
    text.lines().filter_map(name).collect()
}

fn source(name: &str, text: &str) -> SourceFile {
    let imports = Imports { prefix: PREFIX.to_string(), ..Imports::default() };
    let path = format!("{}{}.end", PREFIX, name);
    SourceFile {
        module: format!("{}{}", PREFIX, name),
        path: PathBuf::from(&path),
        shown: path,
        text: text.to_string(),
        imports: Arc::new(imports),
        c: None,
    }
}

/// A file with this text, for editors to look at.
pub fn written(name: &str, text: &str) -> Option<PathBuf> {
    let directory = link::cache_directory()?.join("library");
    let path = directory.join(link::hash_of(&[text])).join(name);
    if !path.is_file() {
        std::fs::create_dir_all(path.parent()?).ok()?;
        std::fs::write(&path, text).ok()?;
    }
    Some(path)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn imports_are_found() {
        let text = "# from std.no import a\nfrom std.random import Random\n  from std.process import a\nexport  from  std . json import a\nimport std.cli.b\nfrom stdx.a import b\nfrom std import a";
        assert_eq!(imported(text), ["random", "process", "json", "cli"]);
    }

    #[test]
    fn modules_are_added_once() {
        let file = |text| SourceFile { module: String::new(), ..source("x", text) };
        let mut files = vec![file("from std.random import Random"), file("from std.random import Random\nfrom std.nothing import a")];
        add(&mut files);
        assert_eq!(files.iter().map(|file| &file.module[..]).collect::<Vec<_>>(), ["", "", "std/random"]);
        let mut files = vec![file("def main() -> () = ()")];
        add(&mut files);
        assert_eq!(files.len(), 1);
    }
}
