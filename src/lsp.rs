//! `dacapo lsp`: tells editors about mistakes, types and definitions, over standard input and output. The protocol is
//! https://microsoft.github.io/language-server-protocol/
//!
//! Nothing is guessed here. Each change checks the whole program again with the ordinary checker, which notes what every
//! name refers to (`checker::index`).

use crate::module_system;
use crate::codegen;
use crate::checker::index::{Analysis, Definition, Kind, Suggestion, Target, Use, MARKER};
use crate::checker::{self, Source};
use crate::diagnostics::{Diagnostic, Span};
use crate::lexer::Token;
use crate::module_system::SourceFile;
use crate::{ast, format, lexer, library, link, packages, parallel, parser};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io::{BufRead, BufReader, Read, Write};
use std::panic::AssertUnwindSafe;
use std::path::{Path, PathBuf};
use std::sync::mpsc;

/// Where lines start, and what is in them. The compiler counts characters, and editors UTF-16 units.
struct Text {
    lines: Vec<(usize, Vec<char>)>,
}

impl Text {
    fn new(text: &str) -> Text {
        let mut start = 0;
        let mut lines = Vec::new();
        for line in text.split('\n') {
            let line: Vec<char> = line.chars().collect();
            let next = start + line.len() + 1;
            lines.push((start, line));
            start = next;
        }
        Text { lines }
    }

    fn position(&self, offset: usize) -> Value {
        let index = self.lines.partition_point(|(start, _)| *start <= offset).max(1) - 1;
        let (start, line) = &self.lines[index];
        let before = &line[..(offset - start).min(line.len())];
        json!({"line": index, "character": before.iter().map(|c| c.len_utf16()).sum::<usize>()})
    }

    fn range(&self, span: &Span) -> Value {
        json!({"start": self.position(span.start), "end": self.position(span.end)})
    }

    fn offset(&self, position: &Value) -> Option<usize> {
        let units = position["character"].as_u64()? as usize;
        let (start, line) = self.lines.get(position["line"].as_u64()? as usize)?;
        let mut before = 0;
        let count = line.iter().take_while(|c| {
            before += c.len_utf16();
            before <= units
        });
        Some(start + count.count())
    }

    fn line_of(&self, offset: usize) -> usize {
        self.lines.partition_point(|(start, _)| *start <= offset).max(1) - 1
    }
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn slice(text: &str, span: &Span) -> String {
    text.chars().skip(span.start).take(span.len()).collect()
}

/// A file, directory or package that is checked as a whole.
struct Project {
    path: PathBuf,
    files: Vec<SourceFile>,
    /// With real paths, to find them again.
    paths: Vec<PathBuf>,
    texts: Vec<Text>,
    analysis: Analysis,
    /// Mistakes for each file, also in an `dacapo.toml`.
    problems: Vec<(PathBuf, Vec<Value>)>,
    is_stale: bool,
}

fn real(path: &Path) -> PathBuf {
    module_system::full(&path).unwrap_or_else(|_| path.to_path_buf())
}

/// Check these files. If any of them cannot be parsed, only that is an error, since the rest may come from it.
fn check(files: &[SourceFile], threads: usize) -> (Analysis, Vec<(usize, Diagnostic)>) {
    let mut syntax = Vec::new();
    let mut programs = Vec::new();
    let parsed = parallel::map(threads, files, |file| parser::parse_partly(&file.text));
    for (index, (mut program, errors)) in parsed.into_iter().enumerate() {
        let is_own = files[index].imports.prefix.is_empty();
        program.defs.retain(|def| is_own || !matches!(def, ast::Def::Func(func) if func.is_test));
        syntax.extend(errors.into_iter().map(|error| (index, error)));
        programs.push(program);
    }
    let source = |(file, program)| {
        let file: &SourceFile = file;
        Source { path: file.module.clone(), imports: file.imports.clone(), has_c: file.c.is_some(), program }
    };
    let sources: Vec<Source> = files.iter().zip(&programs).map(source).collect();
    // A mistake in the compiler should not end the server.
    let result = std::panic::catch_unwind(AssertUnwindSafe(|| checker::analyze(&sources, threads, |checked| codegen::mistakes(checked, cfg!(windows), threads))));
    let mut analysis = result.unwrap_or_default();
    analysis.uses.resize_with(files.len() + 1, Vec::new);
    let errors = if syntax.is_empty() { std::mem::take(&mut analysis.errors) } else { syntax };
    (analysis, errors)
}

struct Server {
    /// What is open in the editor, which may not be saved yet.
    documents: HashMap<PathBuf, String>,
    projects: Vec<Project>,
    /// The directories that are open.
    folders: Vec<PathBuf>,
    threads: usize,
}

/// A request that cannot be done, with a reason for people.
struct Refused(String);

type Answer = Result<Value, Refused>;

pub fn run(threads: usize) -> Result<(), String> {
    let (send, receive) = mpsc::channel();
    std::thread::spawn(move || {
        let mut input = BufReader::new(std::io::stdin());
        while let Some(message) = read(&mut input) {
            if send.send(message).is_err() {
                return;
            }
        }
    });
    let mut server = Server { documents: HashMap::new(), projects: Vec::new(), folders: Vec::new(), threads };
    let mut next = receive.recv().ok();
    let mut is_done = false;
    while let Some(message) = next {
        let method = message["method"].as_str().unwrap_or_default();
        if method == "exit" {
            return if is_done { Ok(()) } else { Err("the editor ended without `shutdown`".to_string()) };
        }
        is_done |= method == "shutdown";
        match message.get("id") {
            Some(id) if !method.is_empty() => {
                let answer = server.request(method, &message["params"]);
                write(&match answer {
                    Ok(Some(result)) => json!({"jsonrpc": "2.0", "id": id, "result": result}),
                    Ok(None) => json!({"jsonrpc": "2.0", "id": id, "error": {"code": -32601, "message": format!("no method {}", method)}}),
                    Err(Refused(message)) => json!({"jsonrpc": "2.0", "id": id, "error": {"code": -32803, "message": message}}),
                });
            }
            _ => server.notification(method, &message["params"]),
        }
        // Only check once everything that was typed in the meantime is there.
        next = match receive.try_recv() {
            Ok(message) => Some(message),
            Err(_) => {
                server.report();
                receive.recv().ok()
            }
        };
    }
    Ok(())
}

fn read(input: &mut impl BufRead) -> Option<Value> {
    let mut length = 0;
    loop {
        let mut line = String::new();
        if input.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some((name, value)) = line.split_once(':') {
            if name.eq_ignore_ascii_case("content-length") {
                length = value.trim().parse().ok()?;
            }
        }
    }
    let mut content = Vec::new();
    input.take(length).read_to_end(&mut content).ok()?;
    serde_json::from_slice(&content).ok()
}

fn write(message: &Value) {
    let text = message.to_string();
    let mut output = std::io::stdout().lock();
    // Without anybody who reads it, the input ends as well.
    let _ = write!(output, "Content-Length: {}\r\n\r\n{}", text.len(), text).and_then(|()| output.flush());
}

fn path_of(uri: &Value) -> Option<PathBuf> {
    let text = uri.as_str()?.strip_prefix("file://")?;
    let mut bytes = Vec::new();
    let mut rest = text.bytes();
    while let Some(byte) = rest.next() {
        bytes.push(match byte {
            b'%' => {
                let digits = [rest.next()?, rest.next()?];
                u8::from_str_radix(std::str::from_utf8(&digits).ok()?, 16).ok()?
            }
            byte => byte,
        });
    }
    let path = String::from_utf8(bytes).ok()?;
    // `/c:/work/main.end`
    let is_windows = cfg!(windows) && path.as_bytes().get(2) == Some(&b':');
    Some(real(Path::new(if is_windows { &path[1..] } else { &path })))
}

fn uri_of(path: &Path) -> String {
    let mut uri = "file://".to_string();
    let mut path = path.to_string_lossy().into_owned();
    if cfg!(windows) {
        path = format!("/{}", path.replace('\\', "/"));
        // As Visual Studio Code writes it
        path[1..2].make_ascii_lowercase();
    }
    for byte in path.bytes() {
        match byte {
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'/' | b'-' | b'_' | b'.' | b'~' => uri.push(byte as char),
            _ => uri += &format!("%{:02X}", byte),
        }
    }
    uri
}

impl Server {
    fn notification(&mut self, method: &str, params: &Value) {
        let path = path_of(&params["textDocument"]["uri"]);
        match (method, path) {
            ("textDocument/didOpen", Some(path)) => {
                let text = params["textDocument"]["text"].as_str().unwrap_or_default();
                self.documents.insert(path, text.to_string());
            }
            ("textDocument/didChange", Some(path)) => {
                // Always the whole text.
                if let Some(text) = params["contentChanges"].as_array().and_then(|all| all.last()?["text"].as_str()) {
                    self.documents.insert(path, text.to_string());
                }
            }
            ("textDocument/didClose", Some(path)) => drop(self.documents.remove(&path)),
            ("textDocument/didSave" | "workspace/didChangeWatchedFiles", _) => {}
            _ => return,
        }
        self.projects.iter_mut().for_each(|project| project.is_stale = true);
    }

    /// Check what changed, and tell the editor about the mistakes.
    fn report(&mut self) {
        let open: BTreeSet<PathBuf> = self.documents.keys().filter_map(|path| self.root(path)).collect();
        for path in &open {
            self.project(path);
        }
        // A project without open files is not looked at any more.
        let (kept, gone) = std::mem::take(&mut self.projects).into_iter().partition(|project| open.contains(&project.path));
        self.projects = kept;
        for project in gone {
            for (path, _) in project.problems {
                publish(&path, &[]);
            }
        }
    }

    /// The program that a file belongs to: a package, a directory with a `main.end`, or only the file.
    fn root(&self, path: &Path) -> Option<PathBuf> {
        // The library and downloaded packages. They are only looked at.
        if link::cache_directory().map_or(false, |cache| path.starts_with(real(&cache))) {
            return None;
        }
        let directory = path.parent()?;
        if let Some(package) = packages::around(directory) {
            return Some(package);
        }
        let is_inside = |directory: &Path| self.folders.iter().any(|folder| directory.starts_with(folder));
        let around = directory.ancestors().take_while(|directory| is_inside(directory));
        let program = around.filter(|directory| directory.join("main.end").is_file()).last();
        Some(program.unwrap_or(path).to_path_buf())
    }

    /// Checked in its current state.
    fn project(&mut self, path: &Path) -> &Project {
        let index = match self.projects.iter().position(|project| project.path == path) {
            Some(index) if !self.projects[index].is_stale => return &self.projects[index],
            Some(index) => index,
            None => {
                self.projects.push(Project {
                    path: path.to_path_buf(),
                    files: Vec::new(),
                    paths: Vec::new(),
                    texts: Vec::new(),
                    analysis: Analysis::default(),
                    problems: Vec::new(),
                    is_stale: true,
                });
                self.projects.len() - 1
            }
        };
        let mut problems: BTreeMap<PathBuf, Vec<Value>> = BTreeMap::new();
        match packages::load(path, self.threads) {
            Ok(program) => {
                let mut files = program.files;
                let mut paths: Vec<PathBuf> = files.iter().map(|file| real(&file.path)).collect();
                for (file, path) in files.iter_mut().zip(&paths) {
                    if let Some(text) = self.documents.get(path) {
                        file.text = text.clone();
                    }
                }
                // What is imported can change before it is saved.
                library::add(&mut files);
                let added = files[paths.len()..].iter();
                paths.extend(added.map(|file| library::written(&file.shown, &file.text).unwrap_or(file.path.clone())).collect::<Vec<_>>());
                let texts: Vec<Text> = files.iter().map(|file| Text::new(&file.text)).collect();
                let (analysis, errors) = check(&files, self.threads);
                for (file, error) in errors {
                    problems.entry(paths[file].clone()).or_default().push(shown(&error, file, &texts, &paths));
                }
                let project = &mut self.projects[index];
                (project.files, project.paths, project.texts, project.analysis) = (files, paths, texts, analysis);
            }
            // What was known before is still useful.
            Err(problem) => {
                let (path, text, span) = problem.place.unwrap_or((path.to_path_buf(), String::new(), 0..0));
                let path = if path.is_dir() { path.join(packages::MANIFEST) } else { path };
                let error = Diagnostic::new(problem.message, span);
                problems.insert(real(&path), vec![shown(&error, 0, &[Text::new(&text)], &[path.clone()])]);
            }
        }
        let project = &mut self.projects[index];
        for (path, errors) in &problems {
            publish(path, errors);
        }
        for (path, _) in &project.problems {
            if !problems.contains_key(path) {
                publish(path, &[]);
            }
        }
        project.problems = problems.into_iter().collect();
        project.is_stale = false;
        project
    }

    /// The project of a file, the index of the file, and a position in it.
    fn place(&mut self, params: &Value) -> Option<(&Project, usize, usize)> {
        let path = path_of(&params["textDocument"]["uri"])?;
        // Files in the cache belong to the project that is looked at.
        let project = match self.root(&path) {
            Some(root) => self.project(&root),
            None => self.projects.iter().find(|project| project.paths.contains(&path))?,
        };
        let (file, offset) = project.find(params)?;
        Some((project, file, offset))
    }

    /// All packages with this file. Those that use a library matter as much as the library itself.
    fn projects_with(&mut self, params: &Value) -> Vec<&Project> {
        let mut roots: BTreeSet<PathBuf> = BTreeSet::new();
        self.folders.iter().for_each(|folder| find_packages(folder, &mut roots));
        let path = path_of(&params["textDocument"]["uri"]);
        roots.extend(path.and_then(|path| self.root(&path)));
        for root in &roots {
            self.project(root);
        }
        self.projects.iter().filter(|project| project.find(params).is_some()).collect()
    }

    /// `None` for methods that this server does not know.
    fn request(&mut self, method: &str, params: &Value) -> Result<Option<Value>, Refused> {
        let result = match method {
            "initialize" => {
                let folders = params["workspaceFolders"].as_array().into_iter().flatten().map(|folder| &folder["uri"]);
                self.folders = folders.chain([&params["rootUri"]]).filter_map(path_of).collect();
                capabilities()
            }
            "shutdown" => Value::Null,
            "textDocument/hover" => self.place(params).and_then(|(project, file, at)| project.hover(file, at)).unwrap_or_default(),
            "textDocument/definition" => {
                self.place(params).and_then(|(project, file, at)| project.definition(file, at)).unwrap_or_default()
            }
            "textDocument/references" => {
                let with_definition = params["context"]["includeDeclaration"].as_bool().unwrap_or(true);
                let mut found = Vec::new();
                for project in self.projects_with(params) {
                    if let Some((file, at)) = project.find(params) {
                        found.extend(project.references(file, at, with_definition));
                    }
                }
                Value::Array(unique(found))
            }
            "textDocument/documentHighlight" => {
                let found = self.place(params).map(|(project, file, at)| project.highlights(file, at));
                Value::Array(found.unwrap_or_default())
            }
            "textDocument/documentSymbol" => {
                self.place(params).map(|(project, file, _)| project.outline(file)).unwrap_or_default()
            }
            "textDocument/inlayHint" => self.place(params).map(|(project, file, _)| project.hints(file, &params["range"])).unwrap_or_default(),
            "textDocument/codeAction" => {
                let problems = &params["context"]["diagnostics"];
                self.place(params).map(|(project, file, _)| project.corrections(file, problems)).unwrap_or_default()
            }
            "textDocument/formatting" => self.place(params).map(|(project, file, _)| project.formatted(file)).unwrap_or_default(),
            "textDocument/prepareRename" => match self.place(params) {
                Some((project, file, at)) => project.can_rename(file, at)?,
                None => Value::Null,
            },
            "textDocument/rename" => {
                let threads = self.threads;
                let name = params["newName"].as_str().unwrap_or_default();
                let mut changes: BTreeMap<String, Vec<Value>> = BTreeMap::new();
                for project in self.projects_with(params) {
                    if let Some((file, at)) = project.find(params) {
                        for (file, edits) in project.rename(file, at, name, threads)? {
                            changes.entry(file).or_default().extend(edits);
                        }
                    }
                }
                let changes: BTreeMap<_, _> = changes.into_iter().map(|(file, edits)| (file, unique(edits))).collect();
                if changes.is_empty() { Value::Null } else { json!({"changes": changes}) }
            }
            "textDocument/completion" => {
                let threads = self.threads;
                self.place(params).map(|(project, file, at)| project.complete(file, at, threads)).unwrap_or_default()
            }
            _ => return Ok(None),
        };
        Ok(Some(result))
    }
}

fn capabilities() -> Value {
    json!({
        "capabilities": {
            // The whole text after each change.
            "textDocumentSync": {"openClose": true, "change": 1, "save": true},
            "hoverProvider": true,
            "definitionProvider": true,
            "referencesProvider": true,
            "documentHighlightProvider": true,
            "documentSymbolProvider": true,
            "inlayHintProvider": true,
            "documentFormattingProvider": true,
            "codeActionProvider": true,
            "renameProvider": {"prepareProvider": true},
            "completionProvider": {"triggerCharacters": ["."]},
        },
        "serverInfo": {"name": "end", "version": env!("CARGO_PKG_VERSION")},
    })
}

fn publish(path: &Path, errors: &[Value]) {
    write(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/publishDiagnostics",
        "params": {"uri": uri_of(path), "diagnostics": errors},
    }));
}

fn shown(error: &Diagnostic, file: usize, texts: &[Text], paths: &[PathBuf]) -> Value {
    let notes = error.notes.iter().map(|note| {
        let file = note.file.unwrap_or(file);
        json!({"message": note.message, "location": {"uri": uri_of(&paths[file]), "range": texts[file].range(&note.span)}})
    });
    json!({
        "range": texts[file].range(&error.span),
        "severity": 1,
        "source": "end",
        "message": error.message,
        "relatedInformation": notes.collect::<Vec<_>>(),
    })
}

/// Directories with an `dacapo.toml`.
fn find_packages(directory: &Path, found: &mut BTreeSet<PathBuf>) {
    if directory.join(packages::MANIFEST).is_file() {
        found.insert(directory.to_path_buf());
    }
    for entry in std::fs::read_dir(directory).into_iter().flatten().flatten() {
        let name = entry.file_name();
        let name = name.to_string_lossy();
        // Links are not followed.
        let is_directory = entry.file_type().map_or(false, |kind| kind.is_dir());
        if is_directory && !name.starts_with('.') && !["target", "node_modules"].contains(&&name[..]) {
            find_packages(&entry.path(), found);
        }
    }
}

/// Several packages can have the same files.
fn unique(values: Vec<Value>) -> Vec<Value> {
    let mut found: Vec<Value> = Vec::new();
    for value in values {
        if !found.contains(&value) {
            found.push(value);
        }
    }
    found
}

impl Project {
    /// The file and position that a request is about.
    fn find(&self, params: &Value) -> Option<(usize, usize)> {
        let path = path_of(&params["textDocument"]["uri"])?;
        let file = self.paths.iter().position(|other| *other == path)?;
        Some((file, self.texts[file].offset(&params["position"]).unwrap_or_default()))
    }

    /// What is at a position. The end of a name still counts.
    fn used(&self, file: usize, at: usize) -> Option<&Use> {
        let uses = self.analysis.uses.get(file + 1)?.iter();
        // In `{name}`, that is the variable, and not the field.
        let here = uses.filter(|used| used.span.start <= at && at <= used.span.end);
        here.min_by_key(|used| (used.span.len(), matches!(used.target, Target::Field(..))))
    }

    fn text(&self, module: usize) -> &str {
        module.checked_sub(1).map_or(checker::PRELUDE_SOURCE, |file| &self.files[file].text)
    }

    fn hover(&self, file: usize, at: usize) -> Option<Value> {
        let used = self.used(file, at)?;
        let name = slice(&self.files[file].text, &used.span);
        let mut comment = String::new();
        let code = match self.analysis.definitions.get(&used.target) {
            // A variable
            None => format!("{}: {}", name, used.shown),
            Some(definition) => {
                let (code, text) = described(definition, self.text(definition.module));
                comment = text;
                match &used.target {
                    // With the types that it has here.
                    Target::Field(..) if !used.shown.is_empty() => format!("{}: {}", name, used.shown),
                    _ => code,
                }
            }
        };
        let place = match self.analysis.definitions.get(&used.target).and_then(|definition| definition.inside.as_ref()) {
            Some(inside) => format!("in `{}`\n\n", inside),
            None => String::new(),
        };
        let value = format!("```end\n{}\n```\n{}{}", code, place, comment);
        Some(json!({"contents": {"kind": "markdown", "value": value.trim_end()}, "range": self.texts[file].range(&used.span)}))
    }

    /// Where a name is defined: the module, and the span.
    fn defined(&self, file: usize, target: &Target) -> Option<(usize, Span)> {
        if let Target::Local(_, start) = target {
            let mut uses = self.analysis.uses[file + 1].iter();
            return uses.find(|used| used.span.start == *start && used.is_definition).map(|used| (file + 1, used.span.clone()));
        }
        self.analysis.definitions.get(target).map(|definition| (definition.module, definition.span.clone()))
    }

    fn definition(&self, file: usize, at: usize) -> Option<Value> {
        let (module, span) = self.defined(file, &self.used(file, at)?.target)?;
        match module.checked_sub(1) {
            Some(file) => Some(self.location(file, &span)),
            None => Some(json!({"uri": uri_of(&library()?), "range": Text::new(checker::PRELUDE_SOURCE).range(&span)})),
        }
    }

    fn location(&self, file: usize, span: &Span) -> Value {
        json!({"uri": uri_of(&self.paths[file]), "range": self.texts[file].range(span)})
    }

    /// All places with this name, by file. A method that a trait asks for has the ones that implement it as well.
    fn all_uses(&self, target: &Target) -> impl Iterator<Item = (usize, &Use)> {
        let target = target.clone();
        let files = self.analysis.uses.iter().skip(1).enumerate();
        files
            .flat_map(|(file, uses)| uses.iter().map(move |used| (file, used)))
            .filter(move |(_, used)| used.target == target || self.analysis.implemented.get(&used.target) == Some(&target))
    }

    fn references(&self, file: usize, at: usize, with_definition: bool) -> Vec<Value> {
        let Some(used) = self.used(file, at) else { return Vec::new() };
        let uses = self.all_uses(&used.target).filter(|(_, used)| with_definition || !used.is_definition);
        uses.map(|(file, used)| self.location(file, &used.span)).collect()
    }

    fn highlights(&self, file: usize, at: usize) -> Vec<Value> {
        let Some(used) = self.used(file, at) else { return Vec::new() };
        let uses = self.all_uses(&used.target).filter(|(other, _)| *other == file);
        uses.map(|(_, used)| json!({"range": self.texts[file].range(&used.span)})).collect()
    }

    fn outline(&self, file: usize) -> Value {
        let mut found: Vec<&Definition> = self.analysis.definitions.values().filter(|definition| definition.module == file + 1).collect();
        found.sort_by_key(|definition| definition.span.start);
        let text = &self.texts[file];
        let symbols = found.into_iter().filter_map(|definition| {
            let kind = match definition.kind {
                Kind::Function => 12,
                Kind::Method => 6,
                Kind::Test => 24,
                Kind::Type => 23,
                Kind::Trait => 11,
                Kind::Constant => 14,
                _ => return None,
            };
            let name = match &definition.inside {
                // As it is written: `(Show & Box).show`
                Some(inside) if inside.contains(" & ") => format!("({}).{}", inside, definition.name),
                Some(inside) => format!("{}.{}", inside, definition.name),
                None => definition.name.clone(),
            };
            let start = text.lines[text.line_of(definition.span.start)].0;
            let range = text.range(&(start..definition.end.max(definition.span.end)));
            Some(json!({"name": name, "kind": kind, "range": range, "selectionRange": text.range(&definition.span)}))
        });
        Value::Array(symbols.collect())
    }

    /// The types of variables in a `let` that does not say them.
    fn hints(&self, file: usize, range: &Value) -> Value {
        let text = &self.texts[file];
        let start = text.offset(&range["start"]).unwrap_or(0);
        let end = text.offset(&range["end"]).unwrap_or(usize::MAX);
        let hint = |used: &Use| {
            let (line_start, line) = &text.lines[text.line_of(used.span.start)];
            let before: String = line[..used.span.start - line_start].iter().collect();
            let after = line[(used.span.end - line_start).min(line.len())..].iter().find(|c| **c != ' ');
            let is_let = before.trim_start().starts_with("let ") && !before.contains('=');
            let is_wanted = used.is_definition && matches!(used.target, Target::Local(..)) && is_let && after != Some(&':');
            if !is_wanted || used.shown.is_empty() || used.shown.contains('?') || !(start..=end).contains(&used.span.start) {
                return None;
            }
            Some(json!({"position": text.position(used.span.end), "label": format!(": {}", used.shown), "kind": 1}))
        };
        Value::Array(self.analysis.uses[file + 1].iter().filter_map(hint).collect())
    }

    /// What the editor can do about mistakes. So far, that is only to say that the values of a type move.
    fn corrections(&self, file: usize, problems: &Value) -> Value {
        let correct = |problem: &Value| {
            if !problem["message"].as_str()?.contains("has to say `without copy`") {
                return None;
            }
            let start = self.texts[file].offset(&problem["range"]["end"])?;
            let rest: String = self.files[file].text.chars().skip(start).collect();
            // After the type parameters.
            let before = rest[..rest.find('=')?].trim_end();
            let at = self.texts[file].position(start + before.chars().count());
            let edit = json!({"range": {"start": at, "end": at}, "newText": " without copy"});
            let mut changes = serde_json::Map::new();
            changes.insert(uri_of(&self.paths[file]), json!([edit]));
            Some(json!({
                "title": "Add `without copy`",
                "kind": "quickfix",
                "isPreferred": true,
                "diagnostics": [problem],
                "edit": {"changes": changes},
            }))
        };
        Value::Array(problems.as_array().into_iter().flatten().filter_map(correct).collect())
    }

    /// Only the part that changes, so that the cursor stays where it is. Nothing with syntax errors.
    fn formatted(&self, file: usize) -> Value {
        let Ok(new) = format::format(&self.files[file].text) else { return Value::Null };
        let (old, new): (Vec<char>, Vec<char>) = (self.files[file].text.chars().collect(), new.chars().collect());
        if old == new {
            return json!([]);
        }
        let start = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
        let rest = old.len().min(new.len()) - start;
        let same = old.iter().rev().zip(new.iter().rev()).take(rest).take_while(|(a, b)| a == b).count();
        let text: String = new[start..new.len() - same].iter().collect();
        json!([{"range": self.texts[file].range(&(start..old.len() - same)), "newText": text}])
    }

    fn can_rename(&self, file: usize, at: usize) -> Answer {
        let Some(used) = self.used(file, at) else { return Ok(Value::Null) };
        // The name of such a method comes from the trait.
        let target = self.analysis.implemented.get(&used.target).unwrap_or(&used.target);
        let (module, _) = self.defined(file, target).ok_or(Refused("this has no definition".to_string()))?;
        let cache = link::cache_directory().map(|cache| real(&cache));
        let is_own = |file: usize| cache.as_ref().map_or(true, |cache| !self.paths[file].starts_with(cache));
        match module.checked_sub(1) {
            None => Err(Refused("this belongs to the library".to_string())),
            Some(file) if self.files[file].module.starts_with(library::PREFIX) => Err(Refused("this belongs to the library".to_string())),
            Some(file) if !is_own(file) => Err(Refused("this belongs to a package that was downloaded".to_string())),
            Some(_) => Ok(self.texts[file].range(&used.span)),
        }
    }

    /// Everything with this name gets another one, unless the program would not be the same any more.
    fn rename(&self, file: usize, at: usize, name: &str, threads: usize) -> Result<Vec<(String, Vec<Value>)>, Refused> {
        if self.can_rename(file, at)?.is_null() {
            return Ok(Vec::new());
        }
        let target = &self.used(file, at).expect("it can be renamed").target;
        let target = self.analysis.implemented.get(target).unwrap_or(target);
        let is_name = name.chars().all(is_word) && name.starts_with(|c: char| c.is_alphabetic() || c == '_');
        if !is_name || lexer::is_reserved(name) {
            return Err(Refused(format!("`{}` cannot be a name", name)));
        }
        let mut edits: BTreeMap<usize, Vec<Span>> = BTreeMap::new();
        for (file, used) in self.all_uses(target) {
            edits.entry(file).or_default().push(used.span.clone());
        }
        let mut files = self.files.clone();
        // `{name}` is a field and a variable, and only one of them gets another name.
        let mut edits: BTreeMap<usize, Vec<(Span, String)>> = edits
            .into_iter()
            .map(|(file, spans)| {
                let text = &self.files[file].text;
                let short = short_fields(text);
                let edit = |span: Span| {
                    let new = match (short.contains(&span.start), target) {
                        (false, _) => name.to_string(),
                        (true, Target::Field(..)) => format!("{} = {}", name, slice(text, &span)),
                        (true, _) => format!("{} = {}", slice(text, &span), name),
                    };
                    (span, new)
                };
                (file, spans.into_iter().map(edit).collect())
            })
            .collect();
        for (file, spans) in &mut edits {
            spans.sort_by_key(|(span, _)| span.start);
            // An `A | B` has the same place for the fields of both.
            spans.dedup();
            let mut text: Vec<char> = files[*file].text.chars().collect();
            for (span, new) in spans.iter().rev() {
                text.splice(span.clone(), new.chars());
            }
            files[*file].text = text.into_iter().collect();
        }
        let (_, before) = check(&self.files, threads);
        let (after, errors) = check(&files, threads);
        if errors.len() > before.len() {
            let new = errors.iter().find(|(_, error)| !before.iter().any(|(_, other)| other.message == error.message));
            let (_, error) = new.unwrap_or(&errors[0]);
            return Err(Refused(format!("this would be a mistake: {}", error.message)));
        }
        if !is_same(&self.analysis, &after) {
            return Err(Refused(format!("something else is called `{}` already, and would be used instead", name)));
        }
        let changes = edits.iter().map(|(file, spans)| {
            let edits = spans.iter().map(|(span, new)| json!({"range": self.texts[*file].range(span), "newText": new}));
            (uri_of(&self.paths[*file]), edits.collect())
        });
        Ok(changes.collect())
    }

    /// Check the program with a marker at this position, and see what the checker found there.
    fn complete(&self, file: usize, at: usize, threads: usize) -> Value {
        let text: Vec<char> = self.files[file].text.chars().collect();
        let start = at - text[..at].iter().rev().take_while(|c| is_word(**c)).count();
        let end = at + text[at..].iter().take_while(|c| is_word(**c)).count();
        let (line_start, _) = self.texts[file].lines[self.texts[file].line_of(at)];
        let line: String = text[line_start..start].iter().collect();
        let after: String = text[end..].iter().take_while(|c| **c != '\n').collect();
        if let (Some(_), false) = (line.strip_prefix("from ").or(line.strip_prefix("export from ")), line.contains(" import ")) {
            return self.modules(file, line.rsplit(' ').next().unwrap_or_default());
        }
        // What was written so far is rarely complete. The end that gives the fewest syntax errors is used.
        let marker: Vec<char> = MARKER.chars().collect();
        let closing = closing(&(line.clone() + &after));
        let indent: String = line.chars().take_while(|c| *c == ' ').collect();
        let arm = format!(":\n{}| _ => pass", indent);
        let ends = ["", ": pass", &arm, " => pass", " = pass", " -> () = pass"].map(|end| format!("{}{}", closing, end));
        let candidates = ends.map(|ending| {
            let line_end = end + after.chars().count();
            let parts = [&text[..start], &marker[..], &text[end..line_end]];
            let changed: String = parts.concat().into_iter().chain(ending.chars()).chain(text[line_end..].iter().copied()).collect();
            let errors = parser::parse_partly(&changed).1.len();
            (errors, changed)
        });
        let (_, best) = candidates.into_iter().min_by_key(|(errors, _)| *errors).expect("there are several");
        let mut files = self.files.clone();
        files[file].text = best;
        let (analysis, _) = check(&files, threads);
        let items = analysis.suggestions.into_iter().map(|found| (order(&found), found));
        let sorted: BTreeMap<(usize, String), Suggestion> = items.map(|(order, found)| ((order, found.name.clone()), found)).collect();
        let items = sorted.into_iter().map(|((order, name), found)| {
            let kind = match found.kind {
                Kind::Function => 3,
                Kind::Method => 2,
                Kind::Type => 22,
                Kind::Trait => 8,
                Kind::Constant => 21,
                Kind::Variant => 20,
                Kind::Field => 5,
                Kind::Variable => 6,
                Kind::Keyword | Kind::Test => 14,
            };
            json!({"label": name, "kind": kind, "detail": found.detail, "sortText": format!("{}{}", order, name)})
        });
        Value::Array(items.collect())
    }

    /// The names that can be after `from`.
    fn modules(&self, file: usize, written: &str) -> Value {
        let inside = written.rfind('.').map_or("", |dot| &written[..dot + 1]);
        let imports = &self.files[file].imports;
        let own = self.files.iter().filter_map(|other| other.module.strip_prefix(&imports.prefix)).filter(|name| !name.contains('/'));
        let library: Vec<String> = library::modules().collect();
        let own = own.chain(library.iter().map(|name| &name[..]));
        let all = own.chain(imports.dependencies.keys().map(|name| &name[..]));
        let names: BTreeSet<&str> = all.filter_map(|name| name.strip_prefix(inside)?.split('.').next()).filter(|name| !name.is_empty()).collect();
        Value::Array(names.into_iter().map(|name| json!({"label": name, "kind": 9})).collect())
    }
}

/// What ends all brackets and texts that are open at the end of a line.
fn closing(line: &str) -> String {
    enum Open {
        Bracket(char),
        Text { quote: &'static str, is_raw: bool, has_values: bool },
    }
    let mut open = Vec::new();
    let mut at = 0;
    while let Some(c) = line[at..].chars().next() {
        let rest = &line[at..];
        at += c.len_utf8();
        match open.last() {
            Some(Open::Text { quote, .. }) if rest.starts_with(quote) => {
                at += quote.len() - 1;
                open.pop();
            }
            Some(Open::Text { is_raw: false, .. }) if c == '\\' => at += line[at..].chars().next().map_or(0, char::len_utf8),
            Some(Open::Text { has_values: true, .. }) if rest.starts_with("{{") => at += 1,
            Some(Open::Text { has_values: true, .. }) if c == '{' => open.push(Open::Bracket('}')),
            Some(Open::Text { .. }) => {}
            _ => match c {
                '"' => {
                    let before = &line[..at - 1];
                    let has_values = before.ends_with('f');
                    let is_raw = before.trim_end_matches('f').ends_with('r');
                    let quote = if rest.starts_with("\"\"\"") { "\"\"\"" } else { "\"" };
                    at += quote.len() - 1;
                    // Its lines come after this one.
                    if quote.len() == 3 && line[at..].trim().is_empty() {
                        return String::new();
                    }
                    open.push(Open::Text { quote, is_raw, has_values });
                }
                '(' => open.push(Open::Bracket(')')),
                '[' => open.push(Open::Bracket(']')),
                '{' => open.push(Open::Bracket('}')),
                ')' | ']' | '}' => drop(open.pop()),
                _ => {}
            },
        }
    }
    let ends = open.into_iter().rev().map(|open| match open {
        Open::Bracket(close) => close.to_string(),
        Open::Text { quote, .. } => quote.to_string(),
    });
    ends.collect()
}

/// What is most likely comes first.
fn order(found: &Suggestion) -> usize {
    match found.kind {
        Kind::Field | Kind::Variable => 0,
        Kind::Method | Kind::Function | Kind::Constant | Kind::Variant => 1,
        Kind::Type | Kind::Trait | Kind::Test => 2,
        Kind::Keyword => 3,
    }
}

/// Whether names in two versions of a program mean the same things, although some are called differently.
fn is_same(a: &Analysis, b: &Analysis) -> bool {
    let (mut there, mut back) = (HashMap::new(), HashMap::new());
    a.uses.iter().skip(1).zip(b.uses.iter().skip(1)).all(|(a, b)| {
        a.len() == b.len()
            && a.iter().zip(b).all(|(a, b)| {
                let (first, second) = (there.entry(&a.target).or_insert(&b.target), back.entry(&b.target).or_insert(&a.target));
                **first == b.target && **second == a.target && a.is_definition == b.is_definition
            })
    })
}

/// Where fields are written without a value, as in `{name, children.give}`, also in patterns.
fn short_fields(text: &str) -> HashSet<usize> {
    let tokens = lexer::lex(text).unwrap_or_default();
    let mut brackets = Vec::new();
    let mut found = HashSet::new();
    for (index, (token, span)) in tokens.iter().enumerate() {
        let is_first = index > 0 && matches!(tokens[index - 1].0, Token::LBrace | Token::Comma);
        match token {
            Token::LBrace | Token::LParen | Token::LBracket => brackets.push(token),
            Token::RBrace | Token::RParen | Token::RBracket => drop(brackets.pop()),
            Token::Ident(_) if is_first && brackets.last() == Some(&&Token::LBrace) => {
                if tokens.get(index + 1).map_or(false, |(next, _)| matches!(next, Token::Comma | Token::RBrace | Token::Dot)) {
                    found.insert(span.start);
                }
            }
            _ => {}
        }
    }
    found
}

/// How a definition starts, and the comment before it.
fn described(definition: &Definition, text: &str) -> (String, String) {
    const LONGEST: usize = 20;
    let index = Text::new(text);
    let line = index.line_of(definition.span.start);
    let start = match definition.kind {
        Kind::Field | Kind::Variant => definition.span.start,
        Kind::Method if !index.lines[line].1.iter().collect::<String>().trim_start().contains("def ") => definition.span.start,
        _ => index.lines[line].0,
    };
    let code = slice(text, &(start..definition.end.max(definition.span.end)));
    let code = code.trim_start_matches("export ").trim_end();
    let mut lines: Vec<&str> = code.lines().take(LONGEST).collect();
    if code.lines().count() > LONGEST {
        lines.push("    ...");
    }
    let before = index.lines[..line].iter().rev().map(|(_, line)| line.iter().collect::<String>());
    let comments = before.map_while(|line| Some(line.trim_start().strip_prefix('#')?.trim_start_matches(' ').to_string()));
    let mut comments: Vec<String> = comments.collect();
    comments.reverse();
    (lines.join("\n"), comments.join("\n"))
}

/// The part of the library that needs no import as a file, to look at.
fn library() -> Option<PathBuf> {
    library::written("library.end", checker::PRELUDE_SOURCE)
}
