//! The modules of the library that have to be imported, such as `std.random`. A program that does not use them does not
//! have to check them. What every program can use without that is `checker/prelude.end`.

use crate::checker::PRELUDE_SOURCE;
use crate::codegen;
use crate::link;
use crate::module_system::SourceFile;
use crate::lexer::{self, Token};
use crate::native::Native;
use crate::packages::Imports;
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::Arc;

/// How the names of these modules start in an import. No other module or package can be called this.
pub const NAME: &str = "std";

/// In front of their names in the compiler, like that of a package.
pub const PREFIX: &str = "std/";

struct Module {
    name: &'static str,
    text: &'static str,
    /// For what is `= c`. Such a module has nothing that is `builtin`.
    c: Option<&'static str>,
    /// What a package would have as `[c]` in its `dacapo.toml`. Large libraries are not a part of the compiler, but downloaded when needed.
    native: &'static str,
    /// Other files next to the C file: their paths and texts.
    more: &'static [(&'static str, &'static str)],
}

macro_rules! module {
    ($name:literal) => {
        Module { name: $name, text: include_str!(concat!("library/", $name, ".end")), c: None, native: "", more: &[] }
    };
    ($name:literal, c) => {
        Module { c: Some(include_str!(concat!("library/", $name, ".c"))), ..module!($name) }
    };
    ($name:literal, c, native) => {
        Module { native: include_str!(concat!("library/", $name, ".toml")), ..module!($name, c) }
    };
}

const MODULES: &[Module] = &[
    module!("cli"),
    module!("compress", c, native),
    module!("csv"),
    module!("cycles"),
    module!("date"),
    module!("encoding"),
    Module { more: &[("files_posix.h", include_str!("library/files_posix.h")), ("files_windows.h", include_str!("library/files_windows.h"))], ..module!("files", c) },
    module!("hash", c),
    module!("headers"),
    module!("http"),
    module!("hpack"),
    module!("http2"),
    module!("https"),
    module!("json"),
    module!("log"),
    module!("math"),
    Module { more: &[("net_posix.h", include_str!("library/net_posix.h")), ("net_windows.h", include_str!("library/net_windows.h"))], ..module!("net", c, native) },
    module!("process"),
    module!("random"),
    module!("regex", c),
    module!("server"),
    module!("url"),
    module!("websocket", c),
    Module { more: &[("config/tls_config.h", include_str!("library/tls.h")), ("tls_windows.h", include_str!("library/tls_windows.h"))], ..module!("tls", c, native) },
    module!("toml"),
];

/// `std.random` and so on.
pub fn modules() -> impl Iterator<Item = String> {
    MODULES.iter().map(|module| format!("{}.{}", NAME, module.name))
}

/// `std/random` for `std.random`.
pub fn inside(module: &str) -> Option<String> {
    Some(format!("{}{}", PREFIX, module.strip_prefix(NAME)?.strip_prefix('.')?))
}

/// All of them, ordered by name.
pub fn all() -> Vec<SourceFile> {
    let mut files: Vec<SourceFile> = MODULES.iter().map(source).collect();
    files.sort_by(|a, b| a.module.cmp(&b.module));
    files
}

/// The file of a module of the library, such as `std/random.end`, and nothing for others.
pub fn name(module: &str) -> Option<String> {
    module.starts_with(PREFIX).then(|| format!("{}.end", module))
}

/// The directory with the whole library in the cache, so that a debugger can show it. Nothing if there is no place for it.
pub fn written_whole() -> Option<PathBuf> {
    let names: Vec<String> = MODULES.iter().map(|module| format!("{}{}.end", PREFIX, module.name)).collect();
    let modules = names.iter().zip(MODULES).map(|(name, module)| (&name[..], module.text));
    let files: Vec<(&str, &str)> = std::iter::once(("prelude.end", PRELUDE_SOURCE)).chain(modules).collect();
    write(&files)
}

/// Add the modules that these files import, and those that they import themselves. They come last.
pub fn add(files: &mut Vec<SourceFile>) {
    let mut known: BTreeSet<&str> = BTreeSet::new();
    let mut next = 0;
    while next < files.len() {
        for name in imported(&files[next].text) {
            if let Some(module) = MODULES.iter().find(|module| module.name == name) {
                if known.insert(module.name) {
                    files.push(source(module));
                }
            }
        }
        next += 1;
    }
}

/// An import starts a line. One that is indented too far is a mistake anyway.
fn imported(text: &str) -> Vec<String> {
    let name = |line: &str| {
        let line = line.strip_prefix("export ").unwrap_or(line).trim_start();
        let rest = line.strip_prefix("from ").or_else(|| line.strip_prefix("import "))?.trim_start();
        let rest = rest.strip_prefix(NAME)?.trim_start().strip_prefix('.')?.trim_start();
        Some(rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect())
    };
    let mut start = 0;
    let mut found: Vec<(usize, String)> = Vec::new();
    for line in text.split('\n') {
        found.extend(name(line).map(|name| (start, name)));
        start += line.len() + 1;
    }
    // A line of a text can look the same.
    if !found.is_empty() && text.contains("\"\"\"") {
        if let Ok(tokens) = lexer::lex(text) {
            let texts: Vec<_> = tokens.into_iter().filter(|(token, _)| matches!(token, Token::Str(_) | Token::TextPart(_))).map(|(_, span)| span).collect();
            found.retain(|(at, _)| {
                let at = text[..*at].chars().count();
                !texts.iter().any(|span| span.start < at && at < span.end)
            });
        }
    }
    found.into_iter().map(|(_, name)| name).collect()
}

fn source(module: &Module) -> SourceFile {
    let Module { name, text, c, native, more } = module;
    let c = c.map(|c| {
        let file = format!("{}.c", name);
        let files: Vec<(&str, &str)> = [(&file[..], c), ("system.h", codegen::SYSTEM)].into_iter().chain(more.iter().copied()).collect();
        // Without a cache, these are not files, and `clang` says so.
        let directory = write(&files).unwrap_or_default();
        let path = directory.join(&file);
        let settings: toml_edit::DocumentMut = native.parse().expect("the library has valid settings");
        let native = Native::read(&directory, settings.as_item()).map_err(|(message, _)| message);
        (path, Arc::new(native.expect("the library has valid settings")))
    });
    let imports = Imports { prefix: PREFIX.to_string(), ..Imports::default() };
    let path = format!("{}{}.end", PREFIX, name);
    SourceFile {
        module: format!("{}{}", PREFIX, name),
        path: PathBuf::from(&path),
        shown: path,
        text: text.to_string(),
        imports: Arc::new(imports),
        c,
    }
}

/// A file with this text, for editors and debuggers to look at.
pub fn written(name: &str, text: &str) -> Option<PathBuf> {
    Some(write(&[(name, text)])?.join(name))
}

/// The directory with these files in the cache.
fn write(files: &[(&str, &str)]) -> Option<PathBuf> {
    let texts: Vec<_> = files.iter().map(|(_, text)| *text).collect();
    let directory = link::cache_directory()?.join("library").join(link::hash_of(&texts));
    for (name, text) in files {
        let path = directory.join(name);
        if !path.is_file() {
            std::fs::create_dir_all(path.parent()?).ok()?;
            // Others can do the same right now, and must not see half of it.
            let part = path.with_extension(format!("{}.part", std::process::id()));
            std::fs::write(&part, text).ok()?;
            std::fs::rename(&part, &path).ok()?;
        }
    }
    Some(directory)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn imports_are_found() {
        let text = "# from std.no import a\nfrom std.random import Random\n  from std.process import a\nexport  from  std . json import a\nimport std.cli.b\nfrom stdx.a import b\nfrom std import a";
        assert_eq!(imported(text), ["random", "process", "json", "cli"]);
        assert_eq!(imported("from std.cli import Cli\ndef a: String = \"\"\"\n    ü\n    from std.tls import b\n    \"\"\"\n"), ["cli"]);
    }

    #[test]
    fn modules_are_added_once() {
        let file = |text: &'static str| SourceFile { module: String::new(), ..source(&Module { name: "x", text, c: None, native: "", more: &[] }) };
        let mut files = vec![file("from std.random import Random"), file("from std.random import Random\nfrom std.nothing import a")];
        add(&mut files);
        assert_eq!(files.iter().map(|file| &file.module[..]).collect::<Vec<_>>(), ["", "", "std/random"]);
        let mut files = vec![file("def main() -> () = ()")];
        add(&mut files);
        assert_eq!(files.len(), 1);
    }
}
