//! `dacapo doc`: pages about what others can use, for a browser.
//!
//! The texts are the comments in front of definitions, and the one at the start of a module. Code is shown as somebody has
//! written it, without bodies and private fields. What the names in it refer to is known from the checker, as in an editor.
//!
//! Every page is a file that needs no others, no script and no server.

use crate::ast::{Def, Func, Generics, ImportStatement, Open, Program, Type};
use crate::checker::index::{Analysis, Target};
use crate::checker::types::{Env, Symbol, PRELUDE};
use crate::checker::PRELUDE_SOURCE;
use crate::diagnostics::{sentences, Span, Spanned};
use crate::lexer::{self, lex, Token};
use crate::module_system::{shown, SourceFile};
use crate::parser;
use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};

/// Pages with this can be replaced or removed.
const MARK: &str = "<meta name=\"generator\" content=\"dacapo doc\">";

const STYLE: &str = include_str!("doc.css");

/// What the pages are about.
#[derive(Clone, Copy, PartialEq)]
pub enum Subject {
    /// Others only see what its `mod.end` exports.
    Package,
    /// Every module, with what it exports.
    Modules,
    /// The library, also what needs no import.
    Library,
}

/// A page that is not written yet: the name of its file, and what is in it.
type Page = (String, String);

struct Module<'a> {
    /// `math.geometry`. Empty for the main module.
    name: String,
    text: Vec<char>,
    /// Where each line starts.
    lines: Vec<usize>,
    /// Without those for the layout.
    tokens: Vec<Spanned<Token>>,
    program: &'a Program,
    /// It belongs to what the pages are about, and not to something that this only uses.
    is_own: bool,
}

/// Something with a heading: a definition, or a built-in type with methods.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Topic<'a> {
    Defined(Symbol),
    BuiltIn(&'a str),
}

struct Sheet<'a> {
    file: String,
    title: String,
    /// `None` for a list of modules.
    module: Option<usize>,
    topics: Vec<Topic<'a>>,
    /// What this module passes on, and another page describes.
    elsewhere: Vec<Symbol>,
}

/// `def (ToString & Digits).toString(...)`, or an `open` block.
struct Implementation<'a> {
    module: usize,
    trait_: Symbol,
    /// `None` if it is for a type parameter.
    topic: Option<Topic<'a>>,
    ty: &'a Spanned<Type>,
    generics: Option<&'a Generics>,
    /// What is said about all of it.
    comment: Vec<String>,
    /// Only those with a comment. The others do what the trait says.
    methods: Vec<&'a Func>,
}

impl Implementation<'_> {
    /// `def Trait.method(...)`, which no type has without asking for it.
    fn is_offer(&self) -> bool {
        matches!(self.ty.0, Type::Ident(_))
    }
}

/// A part of some code.
enum Piece {
    Source(Span),
    Text(&'static str),
}

struct Docs<'a> {
    env: &'a Env,
    analysis: &'a Analysis,
    /// With the same numbers as in the checker.
    modules: Vec<Module<'a>>,
    definitions: HashMap<Symbol, (usize, &'a Def)>,
    /// Methods without a trait, in their order.
    methods: HashMap<Topic<'a>, Vec<(usize, &'a Func)>>,
    implementations: Vec<Implementation<'a>>,
    sheets: Vec<Sheet<'a>>,
    /// The sheet that describes something.
    homes: HashMap<Topic<'a>, usize>,
}

/// Write the pages into this directory, and remove those of before. Gives the first one.
pub fn write(
    directory: &Path, title: &str, subject: Subject, files: &[SourceFile], programs: &[Program], env: &Env, analysis: &Analysis,
) -> Result<PathBuf, String> {
    let pages = pages(title, subject, files, programs, env, analysis);
    let failed = |path: &Path, error: std::io::Error| format!("cannot write {}: {}", shown(path), error);
    fs::create_dir_all(directory).map_err(|error| failed(directory, error))?;
    let is_page = |path: &Path| fs::read(path).map_or(false, |bytes| String::from_utf8_lossy(&bytes).contains(MARK));
    // Before anything changes
    for (name, _) in &pages {
        let path = directory.join(name);
        if path.symlink_metadata().is_ok() && !is_page(&path) {
            return Err(format!("{} was not made by `dacapo doc`, so it is not replaced. Use `-o` for another directory", shown(&path)));
        }
    }
    for entry in fs::read_dir(directory).map_err(|error| failed(directory, error))? {
        let path = entry.map_err(|error| failed(directory, error))?.path();
        if path.extension().map_or(false, |ending| ending == "html") && is_page(&path) {
            fs::remove_file(&path).map_err(|error| failed(&path, error))?;
        }
    }
    for (name, text) in &pages {
        let path = directory.join(name);
        fs::write(&path, text).map_err(|error| failed(&path, error))?;
    }
    Ok(directory.join(&pages[0].0))
}

fn pages(title: &str, subject: Subject, files: &[SourceFile], programs: &[Program], env: &Env, analysis: &Analysis) -> Vec<Page> {
    let prelude = parser::parse_program(PRELUDE_SOURCE).expect("the prelude should parse");
    let mut modules = vec![Module::new("without an import".to_string(), PRELUDE_SOURCE, &prelude, subject == Subject::Library)];
    for (file, program) in files.iter().zip(programs) {
        let is_own = subject == Subject::Library || file.imports.prefix.is_empty();
        modules.push(Module::new(file.module.replace('/', "."), &file.text, program, is_own));
    }
    let mut docs = Docs {
        env,
        analysis,
        modules,
        definitions: HashMap::new(),
        methods: HashMap::new(),
        implementations: Vec::new(),
        sheets: Vec::new(),
        homes: HashMap::new(),
    };
    docs.collect();
    docs.plan(title, subject);
    (0..docs.sheets.len()).map(|sheet| docs.page(title, sheet)).collect()
}

impl<'a> Module<'a> {
    fn new(name: String, source: &str, program: &'a Program, is_own: bool) -> Self {
        let text: Vec<char> = source.chars().collect();
        let breaks = text.iter().enumerate().filter(|(_, c)| **c == '\n').map(|(at, _)| at + 1);
        let lines = std::iter::once(0).chain(breaks).collect();
        Module { name, lines, tokens: visible_tokens(source), text, program, is_own }
    }

    fn slice(&self, span: Span) -> String {
        self.text[span].iter().collect()
    }

    fn line_of(&self, offset: usize) -> usize {
        self.lines.partition_point(|start| *start <= offset) - 1
    }

    fn line(&self, line: usize) -> String {
        let end = self.lines.get(line + 1).map_or(self.text.len(), |next| next - 1);
        self.slice(self.lines[line]..end)
    }

    /// The first token that starts here or later.
    fn token_at(&self, offset: usize) -> usize {
        self.tokens.partition_point(|(_, span)| span.start < offset)
    }

    /// The `def` or `open` in front of this.
    fn start_of(&self, offset: usize) -> usize {
        let before = self.tokens[..self.token_at(offset)].iter().rev();
        before.clone().find(|(token, _)| matches!(token, Token::Def | Token::Open)).map_or(offset, |(_, span)| span.start)
    }

    /// The lines above the definition with something at this place.
    fn comment(&self, offset: usize) -> Vec<String> {
        let line = self.line_of(self.start_of(offset));
        let mut found: Vec<String> = (0..line).rev().map_while(|line| comment_line(&self.line(line))).collect();
        found.reverse();
        found
    }

    /// The comment at the start, unless it belongs to the first definition.
    fn introduction(&self) -> Vec<String> {
        let mut lines = (0..self.lines.len()).map(|line| self.line(line)).skip_while(|line| line.trim().is_empty()).peekable();
        let mut found = Vec::new();
        while let Some(text) = lines.peek().and_then(|line| comment_line(line)) {
            found.push(text);
            lines.next();
        }
        let is_for_all = lines.next().map_or(true, |line| {
            let line = line.strip_prefix("export ").unwrap_or(&line).trim_start();
            line.is_empty() || line.starts_with("from ") || line.starts_with("import ")
        });
        if is_for_all { found } else { Vec::new() }
    }

    /// The type without its private fields, and whether there are any.
    fn public(&self, ty: &Spanned<Type>, start: usize) -> (Vec<Piece>, bool) {
        let mut pieces = Vec::new();
        let mut next = start;
        self.leave_out_private(ty, &mut next, &mut pieces);
        let is_all = pieces.is_empty();
        pieces.push(Piece::Source(next..ty.1.end));
        (pieces, !is_all)
    }

    fn leave_out_private(&self, ty: &Spanned<Type>, next: &mut usize, pieces: &mut Vec<Piece>) {
        let fields = match &ty.0 {
            Type::Intersection(a, b) => {
                self.leave_out_private(a, next, pieces);
                return self.leave_out_private(b, next, pieces);
            }
            Type::Struct(fields) if fields.iter().any(|field| field.private) => fields,
            _ => return,
        };
        let is_first_in_line = |offset: usize| {
            let start = self.lines[self.line_of(offset)];
            self.text[start..offset].iter().all(|c| c.is_whitespace())
        };
        // `private` and `lazy` are the tokens before the name.
        let before = |field: &crate::ast::Item, count: usize| self.tokens[self.token_at(field.name_span.start) - count].1.start;
        let start = |field: &crate::ast::Item| before(field, field.private as usize + field.is_lazy as usize);
        let has_public = fields.iter().any(|field| !field.private);
        let ends_alone = fields.last().map_or(false, |field| self.line_of(field.end()) < self.line_of(ty.1.end - 1));
        if has_public && ends_alone && fields.iter().all(|field| is_first_in_line(start(field))) {
            // Whole lines, with the comments above them.
            for field in fields.iter().filter(|field| field.private) {
                let mut first = self.line_of(start(field));
                while comment_line(&self.line(first - 1)).is_some() {
                    first -= 1;
                }
                let last = self.line_of(field.end());
                pieces.push(Piece::Source(*next..self.lines[first]));
                *next = self.lines[last + 1];
            }
            return;
        }
        pieces.push(Piece::Source(*next..ty.1.start));
        pieces.push(Piece::Text("{"));
        for (index, field) in fields.iter().filter(|field| !field.private).enumerate() {
            if index > 0 {
                pieces.push(Piece::Text(", "));
            }
            pieces.push(Piece::Source(start(field)..field.end()));
        }
        pieces.push(Piece::Text("}"));
        *next = ty.1.end;
    }
}

/// What is in a line that is only a comment.
fn comment_line(line: &str) -> Option<String> {
    let text = line.trim().strip_prefix('#')?;
    Some(text.strip_prefix(' ').unwrap_or(text).to_string())
}

fn visible_tokens(source: &str) -> Vec<Spanned<Token>> {
    let is_layout = |token: &Token| matches!(token, Token::Newline | Token::Indent | Token::Dedent | Token::Eof);
    lex(source).unwrap_or_default().into_iter().filter(|(token, _)| !is_layout(token)).collect()
}

fn generics_end(generics: &Option<Generics>) -> Option<usize> {
    generics.as_ref()?.args.last().map(|param| param.ty.1.end)
}

impl<'a> Docs<'a> {
    /// What a name means in a module.
    fn lookup(&self, module: usize, name: &str) -> Option<Symbol> {
        let shared = || self.env.modules[PRELUDE].scope.get(name).filter(|_| self.env.modules[PRELUDE].exported.contains(name));
        self.env.modules[module].scope.get(name).or_else(shared).copied()
    }

    /// Find all definitions, and what belongs to them.
    fn collect(&mut self) {
        for module in 0..self.modules.len() {
            let mut blocks: Vec<&'a Open> = Vec::new();
            let program = self.modules[module].program;
            for def in &program.defs {
                match def {
                    Def::Type(ty) => self.define(module, &ty.name.0, def),
                    Def::Trait(trait_) => self.define(module, &trait_.name.0, def),
                    Def::Const(const_) => self.define(module, &const_.name.0, def),
                    Def::Open(open) => {
                        self.implements(module, open);
                        blocks.push(open);
                    }
                    Def::Close(_) => {
                        blocks.pop();
                    }
                    Def::Implement(implement) => self.implements(module, &implement.open),
                    Def::Func(func) if func.is_test => {}
                    Def::Func(func) => match (&func.ty, blocks.last()) {
                        (Some(ty), _) => self.method(module, func, ty, func.generics.as_ref(), func.exported, false),
                        (None, Some(open)) => self.method(module, func, &open.ty, open.generics.as_ref(), func.exported || open.exported, true),
                        (None, None) => self.define(module, &func.ident, def),
                    },
                    Def::Import(_) => {}
                }
            }
        }
    }

    fn define(&mut self, module: usize, name: &str, def: &'a Def) {
        if let Some(symbol) = self.env.modules[module].scope.get(name) {
            self.definitions.insert(*symbol, (module, def));
        }
    }

    /// The trait, if there is one, and the type that something belongs to. That is `None` for a type parameter.
    fn owner(&self, module: usize, ty: &'a Type, generics: Option<&Generics>) -> (Option<Symbol>, Option<Topic<'a>>) {
        match ty {
            Type::Intersection(a, b) => {
                let ((left, a), (right, b)) = (self.owner(module, &a.0, generics), self.owner(module, &b.0, generics));
                (left.or(right), a.or(b))
            }
            Type::Ident(name) => {
                let name = &name.path[0].0[..];
                if generics.map_or(false, |generics| generics.args.iter().any(|param| param.name == name)) {
                    return (None, None);
                }
                match self.lookup(module, name) {
                    Some(symbol @ Symbol::Trait(_)) => (Some(symbol), None),
                    Some(symbol) => (None, Some(Topic::Defined(symbol))),
                    None => (None, Some(Topic::BuiltIn(name))),
                }
            }
            Type::Literal(literal) => (None, Some(Topic::BuiltIn(match literal {
                crate::ast::LiteralType::Bool => "bool",
                crate::ast::LiteralType::Char => "char",
                _ => return (None, None),
            }))),
            _ => (None, None),
        }
    }

    fn implements(&mut self, module: usize, open: &'a Open) {
        if let (Some(trait_), topic) = self.owner(module, &open.ty.0, open.generics.as_ref()) {
            let comment = self.modules[module].comment(open.ty.1.start);
            let (ty, generics) = (&open.ty, open.generics.as_ref());
            self.implementations.push(Implementation { module, trait_, topic, ty, generics, comment, methods: Vec::new() });
        }
    }

    fn method(&mut self, module: usize, func: &'a Func, ty: &'a Spanned<Type>, generics: Option<&'a Generics>, exported: bool, is_in_block: bool) {
        let source = &self.modules[module];
        let has_comment = !source.comment(func.ident_span.start).is_empty();
        match self.owner(module, &ty.0, generics) {
            (Some(trait_), topic) => {
                let written = source.slice(ty.1.clone());
                let is_same = |other: &Implementation| other.module == module && source.slice(other.ty.1.clone()) == written;
                if let Some(other) = self.implementations.iter_mut().rev().find(|other| is_same(other)) {
                    other.methods.extend((has_comment || other.is_offer()).then_some(func));
                } else if !is_in_block {
                    let is_offer = matches!(ty.0, Type::Ident(_));
                    let methods = Vec::from_iter((has_comment || is_offer).then_some(func));
                    self.implementations.push(Implementation { module, trait_, topic, ty, generics, comment: Vec::new(), methods });
                }
            }
            (None, Some(topic)) if exported => self.methods.entry(topic).or_default().push((module, func)),
            _ => {}
        }
    }

    /// Decide which pages there are, and what is on them.
    fn plan(&mut self, title: &str, subject: Subject) {
        let is_root = |module: &Module| match subject {
            Subject::Package => module.name == "mod",
            Subject::Modules => module.name.is_empty(),
            Subject::Library => false,
        };
        let own = self.modules.iter().enumerate().filter(|(_, module)| module.is_own);
        let (roots, others): (Vec<_>, Vec<_>) = own.partition(|(_, module)| is_root(module));
        let root = roots.first().map(|(index, _)| *index);
        let others: Vec<usize> = others.into_iter().map(|(index, _)| index).collect();
        self.sheets.push(Sheet { file: "index.html".to_string(), title: title.to_string(), module: root, topics: Vec::new(), elsewhere: Vec::new() });
        // Others cannot import the rest of a package.
        for module in others.into_iter().filter(|_| subject != Subject::Package) {
            let title = self.modules[module].name.clone();
            let file = match &title[..] {
                _ if module == PRELUDE => "library.html".to_string(),
                "index" | "library" => format!("{}-.html", title),
                _ => format!("{}.html", title),
            };
            self.sheets.push(Sheet { file, title, module: Some(module), topics: Vec::new(), elsewhere: Vec::new() });
        }
        for sheet in 0..self.sheets.len() {
            let Some(module) = self.sheets[sheet].module else { continue };
            for topic in self.topics_of(module) {
                self.homes.insert(topic, sheet);
                self.sheets[sheet].topics.push(topic);
            }
        }
        for sheet in 0..self.sheets.len() {
            let Some(module) = self.sheets[sheet].module else { continue };
            for symbol in self.passed_on(module) {
                let topic = Topic::Defined(symbol);
                if !self.homes.contains_key(&topic) {
                    self.homes.insert(topic, sheet);
                    self.sheets[sheet].topics.push(topic);
                } else if !self.sheets[sheet].topics.contains(&topic) {
                    self.sheets[sheet].elsewhere.push(symbol);
                }
            }
        }
        // Nobody can use anything of these, and they say nothing.
        let is_empty = |sheet: &Sheet| {
            let introduction = sheet.module.map_or(true, |module| self.modules[module].introduction().is_empty());
            sheet.topics.is_empty() && sheet.elsewhere.is_empty() && introduction
        };
        let is_kept: Vec<bool> = self.sheets.iter().enumerate().map(|(index, sheet)| index == 0 || !is_empty(sheet)).collect();
        let before = |sheet: usize| is_kept[..sheet].iter().filter(|kept| **kept).count();
        self.homes.values_mut().for_each(|sheet| *sheet = before(*sheet));
        let mut kept = is_kept.iter();
        self.sheets.retain(|_| *kept.next().unwrap());
    }

    /// What a module defines for others, in its order.
    fn topics_of(&self, module: usize) -> Vec<Topic<'a>> {
        let mut found = Vec::new();
        for def in &self.modules[module].program.defs {
            let topic = match def {
                Def::Type(def) if def.exported => self.defined(module, &def.name.0),
                Def::Trait(def) if def.exported => self.defined(module, &def.name.0),
                Def::Const(def) if def.exported => self.defined(module, &def.name.0),
                Def::Func(func) if func.exported => match &func.ty {
                    None => self.defined(module, &func.ident),
                    // Only the library can add methods to built-in types.
                    Some(ty) => match self.owner(module, &ty.0, func.generics.as_ref()) {
                        (None, topic @ Some(Topic::BuiltIn(_))) => topic,
                        _ => None,
                    },
                },
                _ => None,
            };
            if let Some(topic) = topic.filter(|topic| !found.contains(topic)) {
                found.push(topic);
            }
        }
        found
    }

    fn defined(&self, module: usize, name: &str) -> Option<Topic<'a>> {
        let symbol = *self.env.modules[module].scope.get(name)?;
        // A function in an `open` block can have the name of something else.
        self.definitions.contains_key(&symbol).then_some(Topic::Defined(symbol))
    }

    /// `export from circle import Circle`
    fn passed_on(&self, module: usize) -> Vec<Symbol> {
        let imports = self.modules[module].program.defs.iter().filter_map(|def| match def {
            Def::Import(ImportStatement::From(import)) if import.exported => Some(import.items.iter().collect()),
            Def::Import(ImportStatement::Direct(import)) if import.exported => Some(vec![&import.item]),
            _ => None,
        });
        let names: Vec<&String> = imports.flat_map(|names: Vec<&String>| names).collect();
        names.into_iter().filter_map(|name| self.env.modules[module].scope.get(name).copied()).collect()
    }

    fn name(&self, topic: Topic<'a>) -> &str {
        match topic {
            Topic::BuiltIn(name) => name,
            Topic::Defined(symbol) => match self.definitions[&symbol].1 {
                Def::Type(def) => &def.name.0,
                Def::Trait(def) => &def.name.0,
                Def::Const(def) => &def.name.0,
                Def::Func(func) => &func.ident,
                _ => unreachable!("only these have a name"),
            },
        }
    }

    fn kind(&self, topic: Topic<'a>) -> &'static str {
        match topic {
            Topic::BuiltIn(_) => "type",
            Topic::Defined(Symbol::Type(_)) => "type",
            Topic::Defined(Symbol::Trait(_)) => "trait",
            Topic::Defined(Symbol::Const(_)) => "constant",
            Topic::Defined(Symbol::Func(_)) => "function",
        }
    }

    /// The address of something, as seen from a page.
    fn address(&self, topic: Topic<'a>, from: usize) -> Option<String> {
        let home = *self.homes.get(&topic)?;
        let file = if home == from { String::new() } else { encoded(&self.sheets[home].file) };
        Some(format!("{}#{}", file, self.name(topic)))
    }

    fn code(&self, module: usize, pieces: &[Piece], sheet: usize) -> String {
        let source = &self.modules[module];
        let uses = &self.analysis.uses[module];
        let link = |start: usize| {
            let first = uses.partition_point(|used| used.span.start < start);
            let mut here = uses[first..].iter().take_while(|used| used.span.start == start && !used.is_definition);
            here.find_map(|used| match used.target {
                Target::Symbol(symbol) => self.address(Topic::Defined(symbol), sheet),
                _ => None,
            })
        };
        let mut result = String::new();
        for piece in pieces {
            match piece {
                Piece::Source(span) => result += &highlighted(&source.text, &source.tokens, span.clone(), &link),
                Piece::Text(text) => result += text,
            }
        }
        result
    }

    /// `Random`, `secretText`, `join(...)` and `Random.within(...)` in a comment lead to these. A word such as `path` could mean anything.
    fn prose(&self, comment: &[String], module: usize, sheet: usize) -> String {
        prose(comment, &|code: &str| {
            let (path, is_call) = match code.split_once('(') {
                Some((path, _)) => (path, true),
                None => (code, false),
            };
            let (first, method) = match path.split_once('.') {
                Some((first, method)) => (first, Some(method)),
                None => (path, None),
            };
            if !is_call && !first.contains(char::is_uppercase) {
                return None;
            }
            let topic = match self.lookup(module, first) {
                Some(symbol) => Topic::Defined(symbol),
                None => *self.homes.keys().find(|topic| matches!(topic, Topic::BuiltIn(name) if *name == first))?,
            };
            let address = self.address(topic, sheet)?;
            match method {
                None => Some(address),
                Some(name) => {
                    let is_there = self.methods.get(&topic)?.iter().any(|(_, func)| func.ident == name);
                    is_there.then(|| format!("{}.{}", address, name))
                }
            }
        })
    }

    fn function(&self, module: usize, func: &Func, sheet: usize) -> String {
        let source = &self.modules[module];
        let end = generics_end(&func.generics).unwrap_or(func.rtn.1.end);
        let code = self.code(module, &[Piece::Source(source.start_of(func.ident_span.start)..end)], sheet);
        format!("<pre class=\"signature\">{}</pre>\n{}", code, self.prose(&source.comment(func.ident_span.start), module, sheet))
    }

    fn topic(&self, topic: Topic<'a>, sheet: usize) -> String {
        let name = escaped(self.name(topic));
        let mut html = format!("<section id=\"{0}\">\n<h2><a href=\"#{0}\">{0}</a> <span class=\"kind {1}\">{1}</span></h2>\n", name, self.kind(topic));
        if let Topic::Defined(symbol) = topic {
            html += &self.definition(symbol, sheet);
        }
        for (module, func) in self.methods.get(&topic).into_iter().flatten() {
            let _ = write!(html, "<div class=\"method\" id=\"{}.{}\">\n{}</div>\n", name, escaped(&func.ident), self.function(*module, func, sheet));
        }
        let (what, found): (_, Vec<_>) = match topic {
            Topic::Defined(symbol @ Symbol::Trait(_)) => {
                ("Implemented by", self.implementations.iter().filter(|def| def.trait_ == symbol && self.is_visible(def.topic)).collect())
            }
            _ => ("Traits", self.implementations.iter().filter(|def| def.topic == Some(topic) && self.is_visible(Some(Topic::Defined(def.trait_)))).collect()),
        };
        let (offers, found): (Vec<_>, Vec<_>) = found.into_iter().partition(|def| def.is_offer());
        if !offers.is_empty() {
            let _ = write!(html, "<h3>For types that ask for it, with <code>def {} &amp; Type</code></h3>\n", name);
            for def in offers {
                html += &self.prose(&def.comment, def.module, sheet);
                def.methods.iter().for_each(|func| html += &self.function(def.module, func, sheet));
            }
        }
        if !found.is_empty() {
            let _ = write!(html, "<h3>{}</h3>\n<ul class=\"traits\">\n", what);
            found.into_iter().for_each(|def| html += &self.implementation(def, sheet));
            html += "</ul>\n";
        }
        html + "</section>\n"
    }

    /// Not if it belongs to a module here, and that keeps it for itself.
    fn is_visible(&self, topic: Option<Topic<'a>>) -> bool {
        match topic {
            Some(topic @ Topic::Defined(symbol)) => {
                self.homes.contains_key(&topic) || self.definitions.get(&symbol).map_or(true, |(module, _)| !self.modules[*module].is_own)
            }
            _ => true,
        }
    }

    fn definition(&self, symbol: Symbol, sheet: usize) -> String {
        let (module, def) = self.definitions[&symbol];
        let source = &self.modules[module];
        let mut has_private = false;
        let (name, pieces) = match def {
            Def::Func(func) => return self.function(module, func, sheet),
            Def::Type(def) => {
                let start = source.start_of(def.name.1.start);
                let is_foreign = matches!(symbol, Symbol::Type(id) if self.env.type_(id).is_foreign);
                let pieces = if is_foreign || matches!(def.ty.0, Type::Opaque) {
                    // Nothing to see, so without the `=`.
                    let equals = source.token_at(def.ty.1.start) - 1;
                    vec![Piece::Source(start..source.tokens[equals - 1].1.end)]
                } else {
                    let (pieces, private) = source.public(&def.ty, start);
                    has_private = private;
                    pieces
                };
                (&def.name, pieces)
            }
            Def::Trait(def) => {
                let last = def.members.last().map_or(def.name.1.end, |member| member.ty.1.end);
                let after = &source.tokens[source.token_at(last)..];
                let end = after.iter().find(|(token, _)| *token == Token::RBrace).map_or(last, |(_, span)| span.end);
                (&def.name, vec![Piece::Source(source.start_of(def.name.1.start)..end)])
            }
            Def::Const(def) => {
                let start = source.start_of(def.name.1.start);
                // A short value says more than its name.
                let line = source.line_of(start);
                let line_end = source.lines.get(line + 1).copied().unwrap_or(source.text.len());
                let next = source.tokens.get(source.token_at(line_end)).map(|(token, _)| token);
                let is_short = def.value.1.end <= line_end && line_end - start <= 100 && matches!(next, None | Some(Token::Def | Token::Export | Token::Open | Token::Close));
                let end = match is_short {
                    true => source.tokens[source.token_at(line_end) - 1].1.end,
                    false => generics_end(&def.generics).unwrap_or(def.ty.1.end),
                };
                (&def.name, vec![Piece::Source(start..end)])
            }
            _ => unreachable!("only these have a name"),
        };
        let mut html = format!("<pre>{}</pre>\n", self.code(module, &pieces, sheet));
        if has_private {
            html += "<p class=\"private\">It has private fields, so only its module can make one.</p>\n";
        }
        html + &self.prose(&source.comment(name.1.start), module, sheet)
    }

    fn implementation(&self, def: &Implementation, sheet: usize) -> String {
        let source = &self.modules[def.module];
        let mut code = self.code(def.module, &[Piece::Source(def.ty.1.clone())], sheet);
        // A method can have more type parameters than the type.
        let mut known: BTreeSet<String> = names_in(source, &def.ty.1);
        let params: Vec<_> = def.generics.iter().flat_map(|generics| &generics.args).collect();
        for _ in &params {
            for param in params.iter().filter(|param| known.contains(&param.name)).collect::<Vec<_>>() {
                known.extend(names_in(source, &param.ty.1));
            }
        }
        let shown = params.iter().filter(|param| known.contains(&param.name));
        for (index, param) in shown.enumerate() {
            code += if index == 0 { " <b>for</b> " } else { ", " };
            code += &self.code(def.module, &[Piece::Source(param.name_span.start..param.ty.1.end)], sheet);
        }
        let mut html = format!("<li><code>{}</code>\n{}", code, self.prose(&def.comment, def.module, sheet));
        def.methods.iter().for_each(|func| html += &self.function(def.module, func, sheet));
        html + "</li>\n"
    }

    fn page(&self, title: &str, number: usize) -> Page {
        let sheet = &self.sheets[number];
        let introduction = sheet.module.map(|module| (module, self.modules[module].introduction()));
        let mut main = format!("<h1>{}</h1>\n", escaped(&sheet.title));
        if let Some((module, comment)) = &introduction {
            main += &self.prose(comment, *module, number);
        }
        if number == 0 && self.sheets.len() > 1 {
            main += "<h2>Modules</h2>\n<dl class=\"modules\">\n";
            for (other, sheet) in self.sheets.iter().enumerate().skip(1) {
                let module = sheet.module.expect("only the first page is about no module");
                let first = self.modules[module].introduction().into_iter().take_while(|line| !line.trim().is_empty()).collect::<Vec<_>>().join(" ");
                let first = self.prose(&[sentences(&first).0.trim_end_matches(['.', ':']).to_string()], module, number);
                let _ = write!(main, "<div>\n<dt><a href=\"{}\">{}</a></dt>\n<dd>{}</dd>\n</div>\n", encoded(&self.sheets[other].file), escaped(&sheet.title), first);
            }
            main += "</dl>\n";
        }
        if !sheet.elsewhere.is_empty() {
            let links = sheet.elsewhere.iter().map(|symbol| {
                let topic = Topic::Defined(*symbol);
                format!("<a href=\"{}\"><code>{}</code></a>", self.address(topic, number).expect("it is on another page"), escaped(self.name(topic)))
            });
            let _ = write!(main, "<p>This module also has {}.</p>\n", links.collect::<Vec<_>>().join(", "));
        }
        if self.sheets.iter().all(|sheet| sheet.topics.is_empty()) {
            main += "<p>Nothing here is marked with <code>export</code>, so others cannot use anything.</p>\n";
        }
        sheet.topics.iter().for_each(|topic| main += &self.topic(*topic, number));

        let mut nav = format!("<a class=\"title\" href=\"index.html\">{}</a>\n", escaped(title));
        for (heading, kind) in [("Types", "type"), ("Traits", "trait"), ("Functions", "function"), ("Constants", "constant")] {
            let topics: Vec<_> = sheet.topics.iter().filter(|topic| self.kind(**topic) == kind).collect();
            if !topics.is_empty() {
                let _ = write!(nav, "<h2>{}</h2>\n<ul>\n", heading);
                for topic in topics {
                    let _ = write!(nav, "<li><a href=\"#{0}\">{0}</a></li>\n", escaped(self.name(*topic)));
                }
                nav += "</ul>\n";
            }
        }
        if self.sheets.len() > 1 {
            nav += "<h2>Modules</h2>\n<ul>\n";
            for (other, sheet) in self.sheets.iter().enumerate().skip(1) {
                let here = if other == number { " aria-current=\"page\"" } else { "" };
                let _ = write!(nav, "<li><a href=\"{}\"{}>{}</a></li>\n", encoded(&sheet.file), here, escaped(&sheet.title));
            }
            nav += "</ul>\n";
        }
        let whole = if number == 0 { escaped(title) } else { format!("{} - {}", escaped(&sheet.title), escaped(title)) };
        let html = format!(
            "<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n{}\n<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n\
             <title>{}</title>\n<style>\n{}</style>\n</head>\n<body>\n<nav>\n{}</nav>\n<main>\n{}</main>\n</body>\n</html>\n",
            MARK, whole, STYLE, nav, main
        );
        (sheet.file.clone(), html)
    }
}

fn names_in(source: &Module, span: &Span) -> BTreeSet<String> {
    let tokens = source.tokens[source.token_at(span.start)..].iter().take_while(|(_, token)| token.end <= span.end);
    tokens.filter_map(|(token, _)| if let Token::Ident(name) = token { Some(name.clone()) } else { None }).collect()
}

fn escaped(text: &str) -> String {
    text.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;")
}

/// The name of a file in an address.
fn encoded(file: &str) -> String {
    let is_plain = |byte: u8| byte.is_ascii_alphanumeric() || b"._-".contains(&byte);
    file.bytes().map(|byte| if is_plain(byte) { (byte as char).to_string() } else { format!("%{:02X}", byte) }).collect()
}

/// Code with marks for colors, and with links from the names that start at certain places.
fn highlighted(text: &[char], tokens: &[Spanned<Token>], span: Span, link: &dyn Fn(usize) -> Option<String>) -> String {
    // Between tokens are only spaces and comments, or everything, if it is something else than End.
    let between = |span: Span| {
        let text: String = text[span].iter().collect();
        let lines = text.split('\n').map(|line| match line.find('#') {
            Some(at) => format!("{}<i>{}</i>", escaped(&line[..at]), escaped(&line[at..])),
            None => escaped(line),
        });
        lines.collect::<Vec<_>>().join("\n")
    };
    let first = tokens.partition_point(|(_, token)| token.start < span.start);
    let mut result = String::new();
    let mut next = span.start;
    let tokens = &tokens[first..];
    for (index, (token, place)) in tokens.iter().enumerate().take_while(|(_, (_, token))| token.end <= span.end) {
        result += &between(next..place.start);
        next = place.end;
        let word: String = text[place.clone()].iter().collect();
        let is = |offset: isize, name: &str| {
            let other = index.checked_add_signed(offset).and_then(|index| tokens.get(index));
            matches!(other, Some((Token::Ident(word), _)) if word == name)
        };
        let is_keyword = match token {
            Token::Ident(_) => is(0, "without") && is(1, "copy") || is(0, "copy") && is(-1, "without")
                || is(0, "lazy") && matches!(tokens.get(index + 1), Some((Token::Ident(_), _))),
            // Some words are names after a dot, as in `File.open(path)`.
            Token::Open | Token::Close | Token::From | Token::Import if index > 0 && tokens[index - 1].0 == Token::Dot => false,
            Token::BoolType | Token::CharType | Token::Wildcard | Token::Bool(_) => false,
            _ => lexer::is_reserved(&word),
        };
        let shown = escaped(&word);
        result += &match (token, link(place.start)) {
            (_, Some(address)) => format!("<a href=\"{}\">{}</a>", escaped(&address), shown),
            (Token::Str(_) | Token::TextStart | Token::TextPart(_) | Token::TextEnd | Token::Format(_) | Token::Char(_) | Token::Int(_) | Token::Float(_) | Token::Bool(_), _) => format!("<var>{}</var>", shown),
            _ if is_keyword => format!("<b>{}</b>", shown),
            _ => shown,
        };
    }
    result + &between(next..span.end)
}

/// Comments have paragraphs, lists with `- `, code that is indented by four spaces, `code` and addresses. `link` says where some
/// `code` leads.
fn prose(comment: &[String], link: &dyn Fn(&str) -> Option<String>) -> String {
    #[derive(PartialEq)]
    enum Part {
        Paragraph,
        Item,
        Code,
    }
    let mut parts: Vec<(Part, String)> = Vec::new();
    let mut is_open = false;
    for line in comment {
        let last = parts.last_mut().filter(|_| is_open);
        let text = line.trim();
        match last {
            // An empty line is part of the code if there is more after it.
            Some((Part::Code, code)) if text.is_empty() => code.push('\n'),
            Some((Part::Code, code)) if line.starts_with("    ") => *code += &format!("{}\n", line[4..].trim_end()),
            _ if text.is_empty() => is_open = false,
            _ if text.starts_with("- ") && !line.starts_with("    ") => {
                parts.push((Part::Item, text[2..].to_string()));
                is_open = true;
            }
            Some((Part::Item, item)) => *item += &format!(" {}", text),
            _ if line.starts_with("    ") => {
                parts.push((Part::Code, format!("{}\n", line[4..].trim_end())));
                is_open = true;
            }
            Some((Part::Paragraph, paragraph)) => *paragraph += &format!(" {}", text),
            _ => {
                parts.push((Part::Paragraph, text.to_string()));
                is_open = true;
            }
        }
    }
    let mut html = String::new();
    for (index, (part, text)) in parts.iter().enumerate() {
        let is_item = |index: Option<usize>| index.and_then(|index| parts.get(index)).map_or(false, |(part, _)| *part == Part::Item);
        html += &match part {
            Part::Paragraph => format!("<p>{}</p>\n", inline(text, link)),
            Part::Code => {
                let text = text.trim_end();
                let chars: Vec<char> = text.chars().collect();
                format!("<pre>{}</pre>\n", highlighted(&chars, &visible_tokens(text), 0..chars.len(), &|_| None))
            }
            Part::Item => {
                let start = if is_item(index.checked_sub(1)) { "" } else { "<ul>\n" };
                let end = if is_item(Some(index + 1)) { "" } else { "</ul>\n" };
                format!("{}<li>{}</li>\n{}", start, inline(text, link), end)
            }
        };
    }
    html
}

fn inline(text: &str, link: &dyn Fn(&str) -> Option<String>) -> String {
    let parts: Vec<&str> = text.split('`').collect();
    let mut html = String::new();
    for (index, part) in parts.iter().enumerate() {
        html += &match index % 2 {
            0 => with_addresses(part),
            // It never ends.
            _ if index + 1 == parts.len() => format!("`{}", with_addresses(part)),
            _ => match link(part) {
                Some(address) => format!("<a href=\"{}\"><code>{}</code></a>", escaped(&address), escaped(part)),
                None => format!("<code>{}</code>", escaped(part)),
            },
        };
    }
    html
}

/// Makes links from `https://...`.
fn with_addresses(text: &str) -> String {
    let mut html = String::new();
    let mut rest = text;
    while let Some(start) = ["https://", "http://"].iter().filter_map(|start| rest.find(start)).min() {
        let address = &rest[start..];
        let end = address.find(|c: char| c.is_whitespace() || "<>\"".contains(c)).unwrap_or(address.len());
        // Those belong to the sentence.
        let address = address[..end].trim_end_matches(|c| ".,:;!?)'".contains(c));
        let _ = write!(html, "{}<a href=\"{1}\">{1}</a>", escaped(&rest[..start]), escaped(address));
        rest = &rest[start + address.len()..];
    }
    html + &escaped(rest)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::checker::{self, Source};

    /// The page about a program with one module.
    fn page(text: &str) -> String {
        let program = parser::parse_program(text).unwrap();
        let source = Source { path: String::new(), imports: Default::default(), has_c: false, program: &program };
        let (env, analysis) = checker::describe(&[source], 1).unwrap_or_else(|errors| panic!("{:?}", errors));
        let file = SourceFile {
            module: String::new(),
            path: PathBuf::new(),
            shown: String::new(),
            text: text.to_string(),
            imports: Default::default(),
            c: None,
        };
        let pages = pages("test", Subject::Modules, &[file], &[program], &env, &analysis);
        assert_eq!(pages.len(), 1);
        let (_, page) = pages.into_iter().next().unwrap();
        page.split_once("<main>\n").unwrap().1.split_once("</main>").unwrap().0.to_string()
    }

    /// Without any marks.
    fn plain(html: &str) -> String {
        let text: String = html.split('<').enumerate().map(|(index, part)| if index == 0 { part } else { part.split_once('>').unwrap().1 }).collect();
        text.replace("&lt;", "<").replace("&gt;", ">").replace("&quot;", "\"").replace("&amp;", "&")
    }

    fn markup(comment: &str) -> String {
        prose(&comment.lines().map(str::to_string).collect::<Vec<_>>(), &|code| (code == "Known").then(|| "#Known".to_string()))
    }

    #[test]
    fn comments_have_a_few_marks() {
        assert_eq!(markup("one\ntwo\n\nthree"), "<p>one two</p>\n<p>three</p>\n");
        assert_eq!(markup("- a\n  b\n- c\n\nd"), "<ul>\n<li>a b</li>\n<li>c</li>\n</ul>\n<p>d</p>\n");
        assert_eq!(markup("so:\n\n    let a = 1\n\n      b\n\nend"), "<p>so:</p>\n<pre><b>let</b> a = <var>1</var>\n\n  b</pre>\n<p>end</p>\n");
        assert_eq!(markup("`Known`, `a < b` and `"), "<p><a href=\"#Known\"><code>Known</code></a>, <code>a &lt; b</code> and `</p>\n");
        assert_eq!(markup("(see https://a.org/b?c=1&d.)"), "<p>(see <a href=\"https://a.org/b?c=1&amp;d\">https://a.org/b?c=1&amp;d</a>.)</p>\n");
        assert_eq!(markup("    File.open(x.give)"), "<pre>File.open(x.<b>give</b>)</pre>\n");
        assert_eq!(markup("<script>"), "<p>&lt;script&gt;</p>\n");
        // Code that is not in End, and cannot be read
        assert_eq!(markup("    it's \"<b>"), "<pre>it's &quot;&lt;b&gt;</pre>\n");
        assert_eq!(markup("ü\n\n    # é\n    \"ß\" + x"), "<p>ü</p>\n<pre><i># é</i>\n<var>&quot;ß&quot;</var> + x</pre>\n");
        assert_eq!(markup("    f\"#a{x.give}\""), "<pre><var>f&quot;</var><var>#a</var>{x.<b>give</b>}<var>&quot;</var></pre>\n");
    }

    #[test]
    fn only_what_is_exported_is_there() {
        let page = page(
            "# About all of it.\n\n# A house\nexport def type House = {rooms: i32}\ndef type Secret = {n: i32}\n\
             # How many\nexport def House.count(self: House) -> i32 =\n    # inside\n    self.rooms\n\
             def House.hidden(self: House) -> i32 = 1\nexport def build(n: i32) -> House = {rooms = n}\ndef helper() -> () = ()\n\
             def (ToString & House).toString(self: House) -> String = \"\"\ndef (ToString & Secret).toString(self: Secret) -> String = \"\"\n\
             def test \"nothing\" = ()\n",
        );
        for there in ["<p>About all of it.</p>", "<p>A house</p>", "id=\"House.count\"", "<p>How many</p>", "id=\"build\"", "<code>ToString &amp; <a href=\"#House\">House</a></code>"] {
            assert!(page.contains(there), "{}\n{}", there, page);
        }
        assert!(plain(&page).contains("def build(n: i32) -> House\n"), "{}", page);
        for missing in ["Secret", "hidden", "helper", "inside", "self.rooms", "nothing"] {
            assert!(!page.contains(missing), "{}\n{}", missing, page);
        }
    }

    #[test]
    fn private_fields_are_left_out() {
        let code = |ty: &str| {
            let page = page(&format!("export def type A{}\n", ty));
            let code = plain(page.split_once("<pre>").unwrap().1.split_once("</pre>").unwrap().0);
            (code.strip_prefix("def type A").unwrap().to_string(), page.contains("private fields"))
        };
        let changed = |text: &str| (text.to_string(), true);
        assert_eq!(code(" = {a: i32, b: i32}"), (" = {a: i32, b: i32}".to_string(), false));
        assert_eq!(code(" = {a: i32, private b: i32, private c: i32}"), changed(" = {a: i32}"));
        assert_eq!(code(" = {private a: i32, b: i32, private c: i32, d: i32}"), changed(" = {b: i32, d: i32}"));
        assert_eq!(code(" = {private a: i32}"), changed(" = {}"));
        assert_eq!(code(" = {\n    private a: i32,\n}"), changed(" = {}"));
        // Comments stay with the fields that they are about.
        let lines = " = {\n    # first\n    a: i32,\n    # second\n    # line\n    private b: i32, # more\n    # third\n    c: i32,\n}";
        assert_eq!(code(lines), changed(" = {\n    # first\n    a: i32,\n    # third\n    c: i32,\n}"));
        assert_eq!(code(" = {\n    a: i32,\n    private b: i32}"), changed(" = {a: i32}"));
        assert_eq!(code(" = {\n    private a: i32, b: i32,\n    c: i32\n}"), changed(" = {b: i32, c: i32}"));
    }

    #[test]
    fn definitions_are_shown_without_bodies() {
        let page = page(
            "export def limit: i32 = 5 # five\nexport def table: Vec[i32] = [\n    123,\n]\n\
             export def trait Show for T: type = {\n    # As a text\n    show: (T) -> String,\n}\n\
             open Show & i32\n# In words\ndef show(n: i32) -> String = \"\"\nclose Show & i32\n\
             def (Show & Vec[T]).show(v: Vec[T]) -> String for T: Show = \"\"\n\
             export def type Shape =\n    # Round\n    | Circle(i32)\n    | Point\ndef Equal & Shape\n",
        );
        let text = plain(&page);
        for there in [
            "def limit: i32 = 5\n",
            "def table: Vec[i32]\n",
            "def trait Show for T: type = {\n    # As a text\n    show: (T) -> String,\n}\n",
            "Show & i32\ndef show(n: i32) -> String\nIn words\n",
            "Show & Vec[T] for T: Show\n",
            "def type Shape =\n    # Round\n    | Circle(i32)\n    | Point\n",
            "Equal & Shape\n",
        ] {
            assert!(text.contains(there), "{}\n{}", there, text);
        }
        assert!(!text.contains("123"), "{}", text);
    }

    #[test]
    fn the_first_comment_can_belong_to_a_definition() {
        let page = page("# One\nexport def one() -> i32 = 1\n");
        assert_eq!(page.matches("<p>One</p>").count(), 1);
        assert!(page.find("<h2>") < page.find("<p>One</p>"));
        assert!(super::tests::page("def main() -> () = ()\n").contains("marked with <code>export</code>"));
    }
}
