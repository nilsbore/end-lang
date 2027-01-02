//! The language server, as an editor sees it.

use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use tempfile::TempDir;

struct Editor {
    server: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    root: PathBuf,
    next: u64,
    /// For each file.
    problems: BTreeMap<String, Vec<Value>>,
}

/// On Windows, Visual Studio Code writes `C:\work` like this: `file:///c%3A/work`.
fn uri_of(path: &Path) -> String {
    let path = path.display().to_string();
    match path.split_once(':') {
        Some((disk, rest)) if cfg!(windows) => {
            let disk = disk.trim_start_matches(r"\\?\").to_lowercase();
            format!("file:///{}%3A{}", disk, rest.replace('\\', "/"))
        }
        _ => format!("file://{}", path),
    }
}

fn path_of(uri: &Value) -> String {
    let path = uri.as_str().unwrap().strip_prefix("file://").unwrap();
    if cfg!(windows) { path[1..].replacen("%3A", ":", 1).replace("%7E", "~") } else { path.to_string() }
}

impl Editor {
    fn new(root: &Path) -> Editor {
        let root = root.canonicalize().unwrap();
        let mut server = Command::new(env!("CARGO_BIN_EXE_dacapo"))
            .arg("lsp")
            .env("END_CACHE", Path::new(env!("CARGO_TARGET_TMPDIR")).join("cache"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let (input, output) = (server.stdin.take().unwrap(), BufReader::new(server.stdout.take().unwrap()));
        let mut editor = Editor { server, input, output, root, next: 0, problems: BTreeMap::new() };
        let root = uri_of(&editor.root);
        let answer = editor.request("initialize", json!({"rootUri": root, "capabilities": {}}));
        assert_eq!(answer["result"]["capabilities"]["hoverProvider"], true);
        editor.send(json!({"jsonrpc": "2.0", "method": "initialized", "params": {}}));
        editor
    }

    fn send(&mut self, message: Value) {
        let text = message.to_string();
        write!(self.input, "Content-Length: {}\r\n\r\n{}", text.len(), text).unwrap();
        self.input.flush().unwrap();
    }

    fn receive(&mut self) -> Value {
        let mut length = 0;
        loop {
            let mut line = String::new();
            assert!(self.output.read_line(&mut line).unwrap() > 0, "the server ended");
            match line.trim().split_once(": ") {
                Some((_, value)) => length = value.parse().unwrap(),
                None => break,
            }
        }
        let mut content = vec![0; length];
        self.output.read_exact(&mut content).unwrap();
        let message: Value = serde_json::from_slice(&content).unwrap();
        if message["method"] == "textDocument/publishDiagnostics" {
            let file = self.name(&message["params"]["uri"]);
            self.problems.insert(file, message["params"]["diagnostics"].as_array().unwrap().clone());
        }
        message
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        self.next += 1;
        let id = self.next;
        self.send(json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}));
        loop {
            let message = self.receive();
            if message["id"] == id {
                return message;
            }
        }
    }

    fn uri(&self, file: &str) -> String {
        uri_of(&file.split('/').fold(self.root.clone(), |path, part| path.join(part)))
    }

    fn name(&self, uri: &Value) -> String {
        let (path, root) = (path_of(uri), path_of(&json!(uri_of(&self.root))));
        path.strip_prefix(&format!("{}/", root)).unwrap_or(&path).to_string()
    }

    fn open(&mut self, file: &str, text: &str) {
        let params = json!({"textDocument": {"uri": self.uri(file), "languageId": "end", "version": 1, "text": text}});
        self.send(json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": params}));
    }

    fn change(&mut self, file: &str, text: &str) {
        let params = json!({"textDocument": {"uri": self.uri(file), "version": 2}, "contentChanges": [{"text": text}]});
        self.send(json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": params}));
    }

    /// Ask about the place that `|` marks in the text.
    fn at(&mut self, method: &str, file: &str, marked: &str, more: Value) -> Value {
        let before = &marked[..marked.find('|').expect("a mark")];
        let line = before.rsplit('\n').next().unwrap();
        let mut params = json!({
            "textDocument": {"uri": self.uri(file)},
            "position": {"line": before.matches('\n').count(), "character": line.encode_utf16().count()},
        });
        params.as_object_mut().unwrap().extend(more.as_object().unwrap().clone());
        self.request(&format!("textDocument/{}", method), params)
    }

    /// The messages for a file, once everything was looked at.
    fn problems(&mut self, file: &str) -> Vec<String> {
        self.request("textDocument/documentSymbol", json!({"textDocument": {"uri": self.uri(file)}}));
        let problems = self.problems.get(file).cloned().unwrap_or_default();
        problems.iter().map(|problem| problem["message"].as_str().unwrap().to_string()).collect()
    }
}

impl Drop for Editor {
    fn drop(&mut self) {
        let _ = self.server.kill();
        let _ = self.server.wait();
    }
}

fn world(files: &[(&str, &str)]) -> TempDir {
    let directory = tempfile::tempdir().unwrap();
    for (name, text) in files {
        let path = directory.path().join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    directory
}

const SHAPES: &str = "# How big it is.\n# In squares.\nexport def area(width: i32, height: i32) -> i32 = width * height\n\
    export def type Box = {width: i32, private secret: i32}\n\
    export def Box.new(width: i32) -> Box = {width = width, secret = 1}\n\
    export def Box.grow(self: mut Box, by: i32) -> () =\n    self.width = self.width + by\n\
    def Box.hidden(self: Box) -> i32 = self.secret\n";
const DRAW: &str = "from shapes import Box\n\
    export def type Color = | Red | Mixed(i32, i32)\n\
    export def trait Show for T: type = {show: (T) -> String}\n\
    def (Show & Color).show(self: Color) -> String = \"c\"\n\
    def (Show & Box).show(self: Box) -> String = \"b\"\n\
    export def paint(c: Color) -> String = match c:\n    | Red => \"red\"\n    | Mixed(a, b) => a.toString() + c.show()\n";
const MAIN: &str = "from shapes import area, Box\n\
    from draw import Color, Show, paint\n\
    def main() -> () =\n    let b = Box.new(3)\n    let text = \"é𝒳\" + b.width.toString()\n    \
    print(area(b.width, 2))\n    print(paint(Red) + text + b.show())\n    let list = [1, 2].map(fn(x) => x + 1)\n    print(f\"é{list.len()}{b.width:02}\")\n    \
    for item in list: print(item)\n";

fn app() -> TempDir {
    world(&[
        ("shapes/dacapo.toml", "name = \"shapes\""),
        ("shapes/mod.end", SHAPES),
        ("app/dacapo.toml", "name = \"app\"\n[dependencies]\nshapes = { path = \"../shapes\" }"),
        ("app/draw.end", DRAW),
        ("app/main.end", MAIN),
    ])
}

#[test]
fn names_are_explained_and_found() {
    let directory = app();
    let mut editor = Editor::new(directory.path());
    editor.open("app/main.end", MAIN);
    // The place, what is shown there, and where it is defined.
    let cases = [
        ("print(ar|ea(", "def area(width: i32, height: i32) -> i32\n```\nHow big it is.\nIn squares.", "shapes/mod.end:2:11"),
        ("Box.ne|w(", "def Box.new(width: i32) -> Box\n```\nin `Box`", "shapes/mod.end:4:15"),
        ("= Bo|x.new", "def type Box = {width: i32, private secret: i32}", "shapes/mod.end:3:16"),
        // After characters that are longer in UTF-16
        ("b.wid|th.to", "width: i32\n```\nin `Box`", "shapes/mod.end:3:23"),
        ("+ te|xt +", "text: String", "app/main.end:4:8"),
        ("in li|st:", "list: Vec[i32]", "app/main.end:7:8"),
        ("fn(x) => |x +", "x: i32", "app/main.end:7:29"),
        ("paint(Re|d)", "Red\n```\nin `Color`", "app/draw.end:1:26"),
        ("b.sho|w()", "def (Show & Box).show(self: Box) -> String", "app/draw.end:4:17"),
        ("import Col|or,", "def type Color = | Red | Mixed(i32, i32)", "app/draw.end:1:16"),
    ];
    for (place, expected, defined) in cases {
        let marked = MAIN.replacen(&place.replace('|', ""), place, 1);
        let shown = editor.at("hover", "app/main.end", &marked, json!({}))["result"]["contents"]["value"].clone();
        assert!(shown.as_str().unwrap_or_default().contains(expected), "{}: {}", place, shown);
        let found = editor.at("definition", "app/main.end", &marked, json!({}))["result"].clone();
        let start = &found["range"]["start"];
        assert_eq!(format!("{}:{}:{}", editor.name(&found["uri"]), start["line"], start["character"]), defined, "{}", place);
    }
    // Something of the library, whose source code can be looked at.
    let marked = MAIN.replacen("].map(", "].ma|p(", 1);
    let found = editor.at("definition", "app/main.end", &marked, json!({}))["result"].clone();
    let library = editor.name(&found["uri"]);
    let text = fs::read_to_string(&library).unwrap();
    let line = text.lines().nth(found["range"]["start"]["line"].as_u64().unwrap() as usize).unwrap();
    assert!(line.starts_with("export def Slice[T].map("), "{}", line);
    // That is not a program with mistakes.
    editor.open(&library, &text);
    assert!(editor.problems(&library).is_empty());

    let marked = SHAPES.replacen("def Box.new", "def Box.n|ew", 1);
    let found = editor.at("references", "shapes/mod.end", &marked, json!({"context": {"includeDeclaration": false}}));
    assert_eq!(found["result"].as_array().unwrap().len(), 1, "{}", found);
    let whole = json!({"start": {"line": 0, "character": 0}, "end": {"line": 99, "character": 0}});
    let params = json!({"textDocument": {"uri": editor.uri("app/main.end")}, "range": whole});
    let hints = editor.request("textDocument/inlayHint", params)["result"].clone();
    let hints: Vec<_> = hints.as_array().unwrap().iter().map(|hint| hint["label"].as_str().unwrap()).collect();
    assert_eq!(hints, [": Box", ": String", ": Vec[i32]"]);
    let params = json!({"textDocument": {"uri": editor.uri("app/draw.end")}});
    let outline = editor.request("textDocument/documentSymbol", params)["result"].clone();
    let names: Vec<_> = outline.as_array().unwrap().iter().map(|symbol| symbol["name"].as_str().unwrap()).collect();
    assert_eq!(names, ["Color", "Show", "Show.show", "(Show & Color).show", "(Show & Box).show", "paint"]);
}

#[test]
fn modules_of_the_library_are_known() {
    let directory = app();
    let mut editor = Editor::new(directory.path());
    // The import is not saved yet.
    let text = "from std.random import Random\ndef main() -> () =\n    let random = Random.new()\n    print(random.mut.within(range(1, 7)))\n";
    editor.open("app/main.end", text);
    assert_eq!(editor.problems("app/main.end"), Vec::<String>::new());
    let marked = text.replace("within", "wit|hin");
    let hover = editor.at("hover", "app/main.end", &marked, json!({}));
    assert!(hover["result"]["contents"]["value"].as_str().unwrap().contains("does not include its end"), "{}", hover);
    let place = editor.at("definition", "app/main.end", &marked, json!({}));
    let path = path_of(&place["result"]["uri"]);
    assert!(path.ends_with("std/random.end"), "{}", place);
    assert!(fs::read_to_string(path).unwrap().contains("export def Random.within"));
    let answer = editor.at("rename", "app/main.end", &marked, json!({"newName": "between"}));
    assert_eq!(answer["error"]["message"], "this belongs to the library");
}

#[test]
fn problems_link_to_definitions_in_other_files() {
    let directory = app();
    let mut editor = Editor::new(directory.path());
    editor.open("app/main.end", "from shapes import area\ndef main() -> () =\n    print(area(\"a\", 1))\n    print(min(1, \"a\"))\n");
    let uri = editor.uri("app/main.end");
    let found = loop {
        let message = editor.receive();
        if message["method"] == "textDocument/publishDiagnostics" && message["params"]["uri"] == uri[..] {
            break message["params"]["diagnostics"].clone();
        }
    };
    let related = &found[0]["relatedInformation"][0];
    assert_eq!(related["location"]["uri"], editor.uri("shapes/mod.end"), "{}", found);
    assert_eq!(related["location"]["range"]["start"], json!({"line": 2, "character": 16}));
    // The library is no file.
    assert_eq!(found[1]["relatedInformation"], json!([]), "{}", found);
}

#[test]
fn constants_that_stop_are_problems() {
    let directory = app();
    let mut editor = Editor::new(directory.path());
    editor.open("app/main.end", "def most: i32 = half(0)\ndef half(n: i32) -> i32 = 10 / n\ndef main() -> () = print(most)\n");
    assert_eq!(editor.problems("app/main.end"), ["the constant `most` cannot be computed: division by zero"]);
    assert_eq!(editor.problems["app/main.end"][0]["range"]["start"], json!({"line": 1, "character": 26}));
    editor.change("app/main.end", "def most: i32 = half(2)\ndef half(n: i32) -> i32 = 10 / n\ndef main() -> () = print(most)\n");
    assert!(editor.problems("app/main.end").is_empty());
}

#[test]
fn problems_are_reported_while_typing() {
    let directory = app();
    let mut editor = Editor::new(directory.path());
    editor.open("app/main.end", MAIN);
    assert!(editor.problems("app/main.end").is_empty());
    editor.change("app/main.end", &MAIN.replace("b.width, 2", "b.width, \"2\""));
    assert_eq!(editor.problems("app/main.end"), ["expected `i32`, found `String`"]);
    let range = &editor.problems["app/main.end"][0]["range"];
    assert_eq!(*range, json!({"start": {"line": 5, "character": 24}, "end": {"line": 5, "character": 27}}));
    // With a syntax error, everything else would only follow from that. Names in the rest are still known.
    editor.change("app/main.end", &MAIN.replace("let b =", "let ="));
    let problems = editor.problems("app/main.end");
    assert!(problems.len() == 1 && problems[0].contains("expected"), "{:?}", problems);
    let marked = MAIN.replacen("import Color", "import Co|lor", 1);
    assert!(!editor.at("hover", "app/main.end", &marked, json!({}))["result"].is_null());
    // A change in another file that is not saved.
    editor.change("app/main.end", MAIN);
    editor.open("shapes/mod.end", &SHAPES.replace("export def area(width: i32,", "export def area(width: String,").replace("width * height", "height"));
    assert_eq!(editor.problems("app/main.end"), ["expected `String`, found `i32`. Use `.toString()`"]);
    editor.change("shapes/mod.end", SHAPES);
    assert!(editor.problems("app/main.end").is_empty());
    // In the list of packages.
    let manifest = directory.path().join("app/dacapo.toml");
    let before = fs::read_to_string(&manifest).unwrap();
    fs::write(&manifest, before.replace("../shapes", "../nowhere")).unwrap();
    let saved = json!({"textDocument": {"uri": editor.uri("app/dacapo.toml")}});
    editor.send(json!({"jsonrpc": "2.0", "method": "textDocument/didSave", "params": saved}));
    editor.problems("app/main.end");
    assert!(editor.problems["app/dacapo.toml"][0]["message"].as_str().unwrap().starts_with("there is no dacapo.toml in"));
    fs::write(&manifest, before).unwrap();
    editor.send(json!({"jsonrpc": "2.0", "method": "textDocument/didSave", "params": saved}));
    editor.problems("app/main.end");
    assert!(editor.problems["app/dacapo.toml"].is_empty());
    let answer = editor.request("shutdown", json!(null));
    assert!(answer.get("result").is_some());
    editor.send(json!({"jsonrpc": "2.0", "method": "exit"}));
    assert_eq!(editor.server.wait().unwrap().code(), Some(0));
}

#[test]
fn what_fits_is_suggested_in_unfinished_code() {
    let directory = app();
    let mut editor = Editor::new(directory.path());
    editor.open("app/main.end", MAIN);
    // Added at the end of `main`: what is written, some of what fits, and something that does not.
    let cases = [
        ("b.|", "width grow show", "hidden secret new area"),
        ("let z = b.wi|", "width", "new"),
        ("print(b.|)", "width", "secret"),
        ("print(area(b.|", "width", "secret"),
        ("if b.|", "width", "secret"),
        ("for x in list.|", "map len push", "width"),
        ("match b.|", "width", "secret"),
        ("print(te|)", "text b list area paint Red Some print", "item x grow"),
        ("te|", "text let match", "width"),
        ("let c: Co|", "Color Box String Option", "text paint Red"),
        ("Box.|", "new", "grow width"),
        ("text.|", "split len chars toString", "width"),
        ("list[0].|", "toString", "width"),
        ("let f = fn(y: Box) => y.|", "width", "secret"),
        ("let {wi|} = b", "width", "secret text"),
        // In a text, whether it is finished or not
        ("print(f\"{te|} a\")", "text b area", "width"),
        ("print(f\"{{ {b.|", "width grow", "secret text"),
        ("print(f\"{1} (a {b.wi|}", "width", "secret text"),
        ("print(f\"a{f\"{b.wi|", "width", "secret text"),
        ("print(\"a) f\", b.wi|", "width", "secret text"),
        ("print(f\"{b.wi|:>8}\")", "width", "secret text"),
        ("print(r\"\\\", rf\"\\{b.wi|", "width", "secret text"),
        ("print(f\"\"\"a \" {b.wi|", "width", "secret text"),
        ("print(f\"\"\"\n        (a {b.wi|\n        \"\"\")", "width", "secret text"),
    ];
    for (code, fitting, others) in cases {
        let marked = format!("{}    {}\n\ndef after() -> () = ()\n", MAIN, code);
        editor.change("app/main.end", &marked.replace('|', ""));
        let found = editor.at("completion", "app/main.end", &marked, json!({}))["result"].clone();
        let names: Vec<_> = found.as_array().unwrap().iter().map(|item| item["label"].as_str().unwrap()).collect();
        for name in fitting.split(' ') {
            assert!(names.contains(&name), "`{}` for {}: {:?}", name, code, names);
        }
        for name in others.split(' ') {
            assert!(!names.contains(&name), "`{}` for {}: {:?}", name, code, names);
        }
        assert!(!names.iter().any(|name| name.contains("completed")), "{:?}", names);
    }
    for (line, expected) in [("from |", ["draw", "shapes", "std"].as_slice()), ("from shapes import |", ["Box", "area"].as_slice()), ("from std.|", ["cli", "compress", "csv", "cycles", "date", "encoding", "files", "hash", "headers", "hpack", "http", "http2", "https", "json", "log", "math", "net", "process", "random", "regex", "server", "tls", "toml", "url", "websocket"].as_slice()), ("from std.random import |", ["Random", "secretText"].as_slice())] {
        let marked = format!("{}\n{}", line, MAIN);
        editor.change("app/main.end", &marked.replace('|', ""));
        let found = editor.at("completion", "app/main.end", &marked, json!({}))["result"].clone();
        let mut names: Vec<_> = found.as_array().unwrap().iter().map(|item| item["label"].as_str().unwrap()).collect();
        names.sort();
        assert_eq!(names, expected);
    }
}

#[test]
fn renaming_keeps_the_meaning() {
    let directory = app();
    let mut editor = Editor::new(directory.path());
    editor.open("app/main.end", MAIN);
    let mut rename = |place: &str, name: &str| {
        let marked = MAIN.replacen(&place.replace('|', ""), place, 1);
        let answer = editor.at("rename", "app/main.end", &marked, json!({"newName": name}));
        let Some(changes) = answer["result"]["changes"].as_object() else {
            return Err(answer["error"]["message"].as_str().unwrap_or("nothing").to_string());
        };
        Ok(changes.iter().map(|(file, edits)| (editor.name(&json!(file)), edits.as_array().unwrap().len())).collect::<BTreeMap<_, _>>())
    };
    let changes = |all: &[(&str, usize)]| Ok(all.iter().map(|(file, count)| (file.to_string(), *count)).collect::<BTreeMap<_, _>>());
    assert_eq!(rename("ar|ea(b", "size"), changes(&[("app/main.end", 2), ("shapes/mod.end", 1)]));
    assert_eq!(rename("b.wid|th", "size"), changes(&[("app/main.end", 3), ("shapes/mod.end", 4)]));
    // The trait, both types that implement it, and the calls
    assert_eq!(rename("b.sh|ow", "draw"), changes(&[("app/main.end", 1), ("app/draw.end", 4)]));
    assert_eq!(rename("fn(|x)", "y"), changes(&[("app/main.end", 2)]));
    for (place, name, message) in [
        ("te|xt =", "b", "this would be a mistake"),
        ("wid|th.to", "secret", "this would be a mistake"),
        ("te|xt =", "let", "`let` cannot be a name"),
        ("te|xt =", "a-b", "`a-b` cannot be a name"),
        ("toStr|ing", "text", "this belongs to the library"),
    ] {
        let error = rename(place, name).unwrap_err();
        assert!(error.contains(message), "{}: {}", place, error);
    }
    // In a library, with the program that uses it.
    let marked = SHAPES.replacen("def area", "def ar|ea", 1);
    let answer = editor.at("rename", "shapes/mod.end", &marked, json!({"newName": "size"}));
    let edits = |file: &str| answer["result"]["changes"][editor.uri(file)].as_array().map_or(0, |edits| edits.len());
    assert_eq!((edits("shapes/mod.end"), edits("app/main.end")), (1, 2), "{}", answer);
    // Traits without a body.
    fs::write(directory.path().join("traits.end"), "").unwrap();
    editor.open(
        "traits.end",
        "def type Color = | Red | Green(i32)\ndef Equal & Color\ndef MustUse & Color\ndef f() -> Color & MustUse = Red\ndef g() -> bool = f() == Red\n",
    );
    let answer = editor.at("rename", "traits.end", "def type Co|", json!({"newName": "Paint"}));
    assert_eq!(answer["result"]["changes"][editor.uri("traits.end")].as_array().map(|edits| edits.len()), Some(4), "{}", answer);
    // Without any mistake, but it would be another variable.
    let marked = "def f(a: i32, b: i32) -> i32 =\n    let |c = a\n    c + b\n";
    editor.open("single.end", &marked.replace('|', ""));
    fs::write(directory.path().join("single.end"), "").unwrap();
    let answer = editor.at("rename", "single.end", marked, json!({"newName": "b"}));
    assert_eq!(answer["error"]["message"], "something else is called `b` already, and would be used instead");
    let answer = editor.at("rename", "single.end", marked, json!({"newName": "a"}));
    assert!(answer["error"].is_null(), "{}", answer);
    // `{name}` is a field and a variable at once.
    let source = "def type P = {name: String, n: i32}\ndef make(name: String, n: i32) -> P = {name, n = n}\ndef f(p: P) -> P =\n    let {name, n} = p\n    {name, n}\n";
    fs::write(directory.path().join("short.end"), "").unwrap();
    editor.open("short.end", source);
    let mut becomes = |marked: &str, name: &str| {
        let marked = source.replacen(&marked.replace('|', ""), marked, 1);
        let answer = editor.at("rename", "short.end", &marked, json!({"newName": name}));
        let edits = answer["result"]["changes"][editor.uri("short.end")].as_array().unwrap_or_else(|| panic!("{}", answer)).clone();
        let mut lines: Vec<String> = source.lines().map(str::to_string).collect();
        for edit in edits.iter().rev() {
            let (start, end) = (&edit["range"]["start"], &edit["range"]["end"]);
            let at = |place: &Value| place["character"].as_u64().unwrap() as usize;
            lines[start["line"].as_u64().unwrap() as usize].replace_range(at(start)..at(end), edit["newText"].as_str().unwrap());
        }
        lines.join("\n") + "\n"
    };
    assert_eq!(
        becomes("P = {na|me: S", "title"),
        "def type P = {title: String, n: i32}\ndef make(name: String, n: i32) -> P = {title = name, n = n}\ndef f(p: P) -> P =\n    let {title = name, n} = p\n    {title = name, n}\n"
    );
    assert_eq!(
        becomes("let {na|me, n}", "title"),
        "def type P = {name: String, n: i32}\ndef make(name: String, n: i32) -> P = {name, n = n}\ndef f(p: P) -> P =\n    let {name = title, n} = p\n    {name = title, n}\n"
    );
    assert_eq!(
        becomes("make(na|me: S", "title"),
        "def type P = {name: String, n: i32}\ndef make(title: String, n: i32) -> P = {name = title, n = n}\ndef f(p: P) -> P =\n    let {name, n} = p\n    {name, n}\n"
    );
}

/// The compiler has a variable for each of the patterns.
#[test]
fn variables_of_joined_patterns_can_be_renamed() {
    let directory = app();
    let mut editor = Editor::new(directory.path());
    let text = "def f(o: Result[i32, i32]) -> i32 = match o:\n    | Ok(n) | Err(n) if n > 1 => n\n    | _ => 0\ndef main() -> () = print(f(Ok(1)))\n";
    editor.open("app/main.end", text);
    for character in [9, 18, 24, 33] {
        let place = json!({"textDocument": {"uri": editor.uri("app/main.end")}, "position": {"line": 1, "character": character}, "newName": "other"});
        let answer = editor.request("textDocument/rename", place);
        let changes = answer["result"]["changes"].as_object().unwrap_or_else(|| panic!("{}: {}", character, answer));
        assert_eq!(changes.values().map(|edits| edits.as_array().unwrap().len()).sum::<usize>(), 4, "{}: {}", character, answer);
    }
}

/// The compiler has such a variable twice.
#[test]
fn variables_in_the_condition_of_an_arm_can_be_renamed() {
    let directory = app();
    let mut editor = Editor::new(directory.path());
    let text = "def f(o: Option[i32]) -> i32 = match o:\n    | Some(n) if n > 1 and let Some(k) = o => n + k\n    | Some(1 | 2) | None => 0\n    | Some(_) => 1\ndef main() -> () = print(f(None))\n";
    editor.open("app/main.end", text);
    for (character, count) in [(11, 3), (17, 3), (46, 3), (36, 2), (50, 2)] {
        let place = json!({"textDocument": {"uri": editor.uri("app/main.end")}, "position": {"line": 1, "character": character}, "newName": "other"});
        let answer = editor.request("textDocument/rename", place);
        let changes = answer["result"]["changes"].as_object().unwrap_or_else(|| panic!("{}: {}", character, answer));
        assert_eq!(changes.values().map(|edits| edits.as_array().unwrap().len()).sum::<usize>(), count, "{}: {}", character, answer);
    }
}

/// Every reference has to be known for that. The server checks the changed program itself.
#[test]
fn constants_that_are_sizes_can_be_renamed() {
    let directory = app();
    let mut editor = Editor::new(directory.path());
    let text = "def twice(n: i32) -> i32 = 2 * n\ndef width: i32 = twice(1)\ndef row() -> Array[i32, width + 1] = Array.filled(0)\n\
        def main() -> () =\n    let a: Array[i32, width] = [1, 2]\n    print(a.len() + width)\n";
    editor.open("app/main.end", text);
    for place in ["i32, wid|th + 1", "i32, wid|th] =", "def wid|th"] {
        let marked = text.replacen(&place.replace('|', ""), place, 1);
        let answer = editor.at("rename", "app/main.end", &marked, json!({"newName": "size_of_row"}));
        let changes = answer["result"]["changes"].as_object().unwrap_or_else(|| panic!("{}: {}", place, answer));
        assert_eq!(changes.values().map(|edits| edits.as_array().unwrap().len()).sum::<usize>(), 4, "{}", place);
    }
}

#[test]
fn everything_in_the_examples_can_be_renamed() {
    std::thread::scope(|scope| {
        for name in ["settings", "todo", "sales"] {
            scope.spawn(move || {
                let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples").join(name);
                let mut editor = Editor::new(&root);
                let mut count = 0;
                for entry in fs::read_dir(&root).unwrap() {
                    let file = entry.unwrap().file_name().into_string().unwrap();
                    if !file.ends_with(".end") {
                        continue;
                    }
                    editor.open(&file, &fs::read_to_string(root.join(&file)).unwrap());
                    let params = json!({"textDocument": {"uri": editor.uri(&file)}});
                    for symbol in editor.request("textDocument/documentSymbol", params)["result"].as_array().unwrap().clone() {
                        let name = symbol["name"].as_str().unwrap();
                        if name == "main" {
                            continue;
                        }
                        let new = if name.starts_with(char::is_uppercase) && !name.contains('.') { "BrandNew" } else { "brand_new" };
                        let position = &symbol["selectionRange"]["start"];
                        let params = json!({"textDocument": {"uri": editor.uri(&file)}, "position": position, "newName": new});
                        let answer = editor.request("textDocument/rename", params);
                        let error = answer["error"]["message"].as_str().unwrap_or("this belongs to the library");
                        assert_eq!(error, "this belongs to the library", "{}", name);
                        count += answer["result"].is_object() as usize;
                    }
                }
                assert!(count > 4, "{}", count);
            });
        }
    });
}

#[test]
fn only_what_changes_is_formatted() {
    let directory = world(&[("single.end", "")]);
    let mut editor = Editor::new(directory.path());
    let cases = [
        ("def a: i32 = 1\ndef f( ) -> i32 =\n  a\n\ndef b: i32 = 2\n", "def a: i32 = 1\ndef f() -> i32 =\n    a\n\ndef b: i32 = 2\n", 1),
        ("def a: i32 = 1", "def a: i32 = 1\n", 0),
        ("def a: i32 = 1\n\n\n\n", "def a: i32 = 1\n", 1),
        ("\n\ndef  𝒳: i32 =  1\n", "def 𝒳: i32 = 1\n", 0),
        ("def a: i32 = 1\n\n\n\ndef b: i32 = 1\n", "def a: i32 = 1\n\ndef b: i32 = 1\n", 1),
        ("def a: i32 =  1", "def a: i32 = 1\n", 0),
    ];
    for (index, (text, expected, first)) in cases.into_iter().enumerate() {
        match index {
            0 => editor.open("single.end", text),
            _ => editor.change("single.end", text),
        }
        let answer = editor.at("formatting", "single.end", "|", json!({"options": {}}))["result"].clone();
        let mut lines: Vec<String> = text.split('\n').map(str::to_string).collect();
        let edits = answer.as_array().unwrap();
        assert_eq!(edits.len(), 1, "{}", text);
        // As an editor does it.
        let place = |key: &str| {
            let place = &edits[0]["range"][key];
            (place["line"].as_u64().unwrap() as usize, place["character"].as_u64().unwrap() as usize)
        };
        let ((start, from), (end, to)) = (place("start"), place("end"));
        assert!(start >= first, "{}: {}", text, answer);
        let units = |line: &str| line.encode_utf16().collect::<Vec<u16>>();
        let before = String::from_utf16(&units(&lines[start])[..from]).unwrap();
        let after = String::from_utf16(&units(&lines[end])[to..]).unwrap();
        let changed = format!("{}{}{}", before, edits[0]["newText"].as_str().unwrap(), after);
        lines.splice(start..=end, [changed]);
        assert_eq!(lines.join("\n"), expected, "{}", answer);
    }
    editor.change("single.end", "def a: i32 = 1\n");
    assert_eq!(editor.at("formatting", "single.end", "|", json!({}))["result"], json!([]));
    editor.change("single.end", "def a( = 1");
    assert!(editor.at("formatting", "single.end", "|", json!({}))["result"].is_null());
}

#[test]
fn a_forgotten_without_copy_can_be_added() {
    let directory = world(&[("single.end", "")]);
    let mut editor = Editor::new(directory.path());
    let text = "def type B for T: type = {all: Vec[T], x: T}\n";
    editor.open("single.end", text);
    assert_eq!(editor.problems("single.end"), ["`B` has to say `without copy`, because its values move: `all` is `Vec[T]`"]);
    let problems = editor.problems["single.end"].clone();
    let answer = editor.at("codeAction", "single.end", "|", json!({"context": {"diagnostics": problems}}))["result"].clone();
    let edit = answer[0]["edit"]["changes"][editor.uri("single.end")][0].clone();
    let at = edit["range"]["start"]["character"].as_u64().unwrap() as usize;
    let changed = format!("{}{}{}", &text[..at], edit["newText"].as_str().unwrap(), &text[at..]);
    assert_eq!(changed, "def type B for T: type without copy = {all: Vec[T], x: T}\n");
    editor.change("single.end", &changed);
    assert!(editor.problems("single.end").is_empty());

    // Also if a trait asks for it
    let text = "def type C = {n: i32}\ndef (Iterate[i32] & C).next(self: mut C) -> Option[i32] = None\n";
    editor.change("single.end", text);
    assert_eq!(editor.problems("single.end").len(), 1);
    let problems = editor.problems["single.end"].clone();
    let answer = editor.at("codeAction", "single.end", "|", json!({"context": {"diagnostics": problems}}))["result"].clone();
    let edit = answer[0]["edit"]["changes"][editor.uri("single.end")][0].clone();
    let at = edit["range"]["start"]["character"].as_u64().unwrap() as usize;
    editor.change("single.end", &format!("{} without copy{}", &text[..at], &text[at..]));
    assert!(editor.problems("single.end").is_empty(), "{:?}", editor.problems("single.end"));
}

#[test]
fn a_loop_that_is_written_out_is_there_once() {
    let source = "def main() -> () =\n    let total = 0\n    const for (i, item) in (1, \"a\", 2.5).enumerate():\n        total = total + i\n        print(item.toString() + item.toString())\n    print(total)\n";
    let directory = world(&[("a.end", source)]);
    let mut editor = Editor::new(directory.path());
    editor.open("a.end", source);
    for (place, count) in [("(i, it|em)", 3), ("let to|tal", 4), ("+ |i", 2)] {
        let marked = source.replacen(&place.replace('|', ""), place, 1);
        let answer = editor.at("rename", "a.end", &marked, json!({"newName": "other"}));
        let changes = answer["result"]["changes"].as_object().unwrap_or_else(|| panic!("{}", answer));
        assert_eq!(changes.values().next().unwrap().as_array().unwrap().len(), count, "{}", place);
    }
}

#[test]
fn what_a_trait_offers_can_be_renamed() {
    let source = "def trait Show for T: type = {show: (T) -> String}\ndef (Show & i32).show(x: i32) -> String = x.toString()\ndef Show.show(self: T) -> String for T: fields Show =\n    let text = T.name\n    const for field in T.fields: text = text + field.name + field.of(self).show()\n    text\ndef type P = {x: i32}\ndef Show & P\ndef main() -> () = print(P(x = 1).show())\n";
    let directory = world(&[("a.end", source)]);
    let mut editor = Editor::new(directory.path());
    editor.open("a.end", source);
    // The trait, both that implement it, and both calls
    for (place, count) in [("= 1).sh|ow", 5), ("const for fi|eld", 3), ("def type |P", 3), ("def trait |Show", 5)] {
        let marked = source.replacen(&place.replace('|', ""), place, 1);
        let answer = editor.at("rename", "a.end", &marked, json!({"newName": "Other"}));
        let changes = answer["result"]["changes"].as_object().unwrap_or_else(|| panic!("{}", answer));
        assert_eq!(changes.values().next().unwrap().as_array().unwrap().len(), count, "{}", place);
    }
}

#[test]
fn an_arm_for_each_variant_can_be_renamed() {
    let source = "def trait Show for T: type = {show: (T) -> String}\ndef (Show & i32).show(x: i32) -> String = x.toString()\ndef Show.show(self: T) -> String for T: variants Show = match self:\n    const for variant in T.variants:\n        | variant(*values) =>\n            let text = variant.name\n            const for x in values: text = text + x.show()\n            if let variant(*others) = self: text else: \"\"\ndef type C = | A | B(i32)\ndef Show & C\ndef f(c: C) -> String = match c:\n    const for which in C.variants:\n        | which(*parts) =>\n            const for x in parts: print(x)\n            which.name\n";
    let directory = world(&[("a.end", source)]);
    let mut editor = Editor::new(directory.path());
    editor.open("a.end", source);
    for (place, count) in [("const for vari|ant", 4), ("*valu|es", 2), ("const for whi|ch", 3), ("*par|ts", 2), ("def type |C", 4)] {
        let (before, after) = place.split_once('|').unwrap();
        // The arms also have a `|`, which is no mark.
        let start = source.find(&format!("{}{}", before, after)).unwrap() + before.len();
        let marked = source[..start].replace('|', "-") + "|";
        let answer = editor.at("rename", "a.end", &marked, json!({"newName": "Other"}));
        let changes = answer["result"]["changes"].as_object().unwrap_or_else(|| panic!("{}: {}", place, answer));
        assert_eq!(changes.values().next().unwrap().as_array().unwrap().len(), count, "{}", place);
    }
}

#[test]
fn what_makes_a_value_can_be_renamed() {
    let source = "def trait Make for T: type = {make: (i32) -> T}\ndef (Make & i32).make(n: i32) -> i32 = n\ndef Make.make(n: i32) -> T for T: fields Make = T(const for field: F in T.fields: field = F.make(n + field.position))\ndef type P = {a: i32, b: i32}\ndef Make & P\ndef copy(p: P) -> P = P(const for which in P.fields: which = which.of(p) + which.position)\ndef all(*values: T) -> Vec[String] for T: tuple ToString = [const for one in values: one.toString() + one.toString()]\ndef two(a: (i32, i32)) -> (i32, i32) = (const for part in a: part + part)\n";
    let directory = world(&[("a.end", source)]);
    let mut editor = Editor::new(directory.path());
    editor.open("a.end", source);
    for (place, count) in [("const for fi|eld", 3), ("const for whi|ch", 4), ("const for on|e", 3), ("const for pa|rt", 3), ("*val|ues", 2), ("def type |P", 6)] {
        let marked = source.replacen(&place.replace('|', ""), place, 1);
        let answer = editor.at("rename", "a.end", &marked, json!({"newName": if place.contains("type") { "Other" } else { "other" }}));
        let changes = answer["result"]["changes"].as_object().unwrap_or_else(|| panic!("{}: {}", place, answer));
        assert_eq!(changes.values().next().unwrap().as_array().unwrap().len(), count, "{}", place);
    }
}

#[test]
fn a_variable_of_the_compiler_can_be_renamed() {
    let source = "def main() -> () =\n    const let count = 1\n    const for x in [1, 2]:\n        const if x > count: const count = count + x\n        print(count, const count * 2)\n    let f = fn(y: i32) => y + count\n    print(f(count))\n";
    let directory = world(&[("a.end", source)]);
    let mut editor = Editor::new(directory.path());
    editor.open("a.end", source);
    for place in ["const let cou|nt", "const cou|nt = ", "print(cou|nt", "y + cou|nt"] {
        let marked = source.replacen(&place.replace('|', ""), place, 1);
        let answer = editor.at("rename", "a.end", &marked, json!({"newName": "total"}));
        let changes = answer["result"]["changes"].as_object().unwrap_or_else(|| panic!("{}: {}", place, answer));
        assert_eq!(changes.values().next().unwrap().as_array().unwrap().len(), 8, "{}", place);
    }
}

#[test]
fn defaults_of_type_parameters_can_be_renamed() {
    let source = "def type Meters = {value: f64}\ndef type Box for T: type, Unit: type = Vec[Meters] = {item: T, unit: Unit}\ndef f(a: Box[i32], m: Meters) -> i32 = a.item\ndef main() -> () = ()\n";
    let directory = world(&[("a.end", source)]);
    let mut editor = Editor::new(directory.path());
    editor.open("a.end", source);
    for place in ["type Met|ers", "Vec[Met|ers]", "m: Met|ers"] {
        let marked = source.replacen(&place.replace('|', ""), place, 1);
        let answer = editor.at("rename", "a.end", &marked, json!({"newName": "Feet"}));
        let changes = answer["result"]["changes"].as_object().unwrap_or_else(|| panic!("{}: {}", place, answer));
        assert_eq!(changes.values().next().unwrap().as_array().unwrap().len(), 3, "{}", place);
    }
}

#[test]
fn a_changed_variable_is_renamed_once() {
    let source = "def main() -> () =\n    const let count = 1\n    const for x in [1, 2]:\n        const if x > count: const count += x\n        print(count, const count * 2)\n    let f = fn(y: i32) => y + count\n    print(f(count))\n";
    let directory = world(&[("a.end", source)]);
    let mut editor = Editor::new(directory.path());
    editor.open("a.end", source);
    for place in ["const let cou|nt", "const cou|nt += ", "print(cou|nt", "y + cou|nt"] {
        let marked = source.replacen(&place.replace('|', ""), place, 1);
        let answer = editor.at("rename", "a.end", &marked, json!({"newName": "total"}));
        let changes = answer["result"]["changes"].as_object().unwrap_or_else(|| panic!("{}: {}", place, answer));
        assert_eq!(changes.values().next().unwrap().as_array().unwrap().len(), 7, "{}", place);
    }
}

#[test]
fn defaults_can_be_renamed() {
    let source = "def usual: i32 = 80\ndef type Port = {number: i32 = usual}\ndef type Server = {port: Port = Port(number = usual), name: String = \"a\"}\ndef f(n: i32 = usual, p: Port = Port()) -> i32 = n\ndef main() -> () = print(Server(port = Port()).port.number)\n";
    let directory = world(&[("a.end", source)]);
    let mut editor = Editor::new(directory.path());
    editor.open("a.end", source);
    for (place, count) in [("= us|ual}", 4), ("{num|ber", 3), ("{po|rt: Port", 3), ("(num|ber", 3), ("def type Po|rt", 6), ("port: Po|rt", 6)] {
        let marked = source.replacen(&place.replace('|', ""), place, 1);
        let answer = editor.at("rename", "a.end", &marked, json!({"newName": "Other"}));
        let changes = answer["result"]["changes"].as_object().unwrap_or_else(|| panic!("{}: {}", place, answer));
        assert_eq!(changes.values().next().unwrap().as_array().unwrap().len(), count, "{}", place);
    }
    let symbols = editor.request("textDocument/documentSymbol", json!({"textDocument": {"uri": editor.uri("a.end")}}));
    assert!(!symbols.to_string().contains("default"), "{}", symbols);
}
