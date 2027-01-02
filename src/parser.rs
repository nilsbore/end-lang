//! Recursive descent parser: tokens to syntax tree.
//!
//! An error abandons the definition it is in. Parsing resumes at the next top-level
//! definition, so one run can report several errors.

use std::collections::BTreeSet;
use crate::ast::*;
use crate::hints;
use crate::diagnostics::{Diagnostic, Span, Spanned};
use crate::lexer::{lex, Token};

/// Limits recursion, so that absurdly nested input is an error and not a stack overflow.
const MAX_NESTING: usize = 100;

pub fn parse_program(source: &str) -> Result<Program, Vec<Diagnostic>> {
    match parse_partly(source) {
        (program, errors) if errors.is_empty() => Ok(program),
        (_, errors) => Err(errors),
    }
}

/// Also gives the definitions without mistakes, which is of use in an editor.
pub fn parse_partly(source: &str) -> (Program, Vec<Diagnostic>) {
    let tokens = match lex(source) {
        Ok(tokens) => tokens,
        Err(errors) => return (Program { defs: Vec::new(), maybe_sizes: BTreeSet::new() }, errors),
    };
    let mut parser = Parser {
        columns: columns(source, &tokens),
        tokens,
        pos: 0,
        nesting: 0,
        loops: Vec::new(),
        maybe_sizes: BTreeSet::new(),
        consts: 0,
        yields: 0,
        defaults: None,
        opened: Vec::new(),
    };
    let mut defs = Vec::new();
    let mut errors = Vec::new();
    while !parser.at(&Token::Eof) {
        match parser.definition() {
            Ok(def) => {
                match &def {
                    Def::Open(open) => parser.opened.push((format!("{}.", open.ty.0), open.generics.clone())),
                    Def::Close(_) => drop(parser.opened.pop()),
                    _ => {}
                }
                defs.push(def);
            }
            Err(error) => {
                errors.push(error);
                parser.skip_to_next_definition();
            }
        }
    }
    (Program { defs, maybe_sizes: parser.maybe_sizes }, errors)
}

/// How much the line of each token is indented, and whether it is the first one there.
fn columns(source: &str, tokens: &[Spanned<Token>]) -> Vec<(usize, bool)> {
    let mut chars = source.chars().enumerate().peekable();
    let (mut line, mut indentation, mut is_first) = (0, 0, true);
    let mut before = 0;
    let columns = tokens.iter().map(|(token, span)| {
        let end = std::mem::replace(&mut before, span.end);
        while let Some((at, c)) = chars.next_if(|(at, _)| *at < span.start) {
            // The lines of a text belong to the one where it starts.
            if c == '\n' && at >= end {
                (line, is_first) = (at + 1, true);
            }
        }
        if matches!(token, Token::Newline | Token::Indent | Token::Dedent | Token::Eof) {
            return (indentation, false);
        }
        if is_first {
            indentation = span.start - line;
        }
        (indentation, std::mem::replace(&mut is_first, false))
    });
    columns.collect()
}

type Parse<T> = Result<T, Diagnostic>;

struct Parser {
    /// Always ends with `Eof`.
    tokens: Vec<Spanned<Token>>,
    /// See `columns`.
    columns: Vec<(usize, bool)>,
    /// Where the lines of the loops around this start, if those can have an `else`.
    loops: Vec<usize>,
    pos: usize,
    nesting: usize,
    /// See `Program`.
    maybe_sizes: BTreeSet<String>,
    /// How many `const` there were so far.
    consts: usize,
    /// The same for `yield`.
    yields: usize,
    /// In the definition of a type: its name and type parameters, and the defaults of fields with the place of the `{` around each.
    defaults: Option<(String, Option<Generics>, Vec<(usize, Item, Default)>)>,
    /// What the `open` blocks around this are for, and their type parameters.
    opened: Vec<(String, Option<Generics>)>,
}

// Token access
impl Parser {
    fn peek(&self) -> &Token {
        self.peek_at(0)
    }

    fn peek_at(&self, offset: usize) -> &Token {
        let index = (self.pos + offset).min(self.tokens.len() - 1);
        &self.tokens[index].0
    }

    fn at(&self, token: &Token) -> bool {
        self.peek() == token
    }

    /// Where the next token is.
    fn span(&self) -> Span {
        self.tokens[self.pos].1.clone()
    }

    fn previous(&self) -> Option<&Spanned<Token>> {
        self.pos.checked_sub(1).map(|index| &self.tokens[index])
    }

    /// From `start` to the end of the last token that has any text.
    fn span_from(&self, start: usize) -> Span {
        let end = self.tokens[..self.pos]
            .iter()
            .rev()
            .find(|(token, _)| !matches!(token, Token::Newline | Token::Indent | Token::Dedent))
            .map_or(start, |(_, span)| span.end);
        start..end.max(start)
    }

    fn advance(&mut self) -> Token {
        let token = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        token
    }

    fn eat(&mut self, token: &Token) -> bool {
        let found = self.at(token);
        if found {
            self.advance();
        }
        found
    }

    fn expect(&mut self, token: Token) -> Parse<()> {
        if self.eat(&token) {
            Ok(())
        } else {
            self.unexpected(&token.to_string())
        }
    }

    fn unexpected<T>(&self, expected: &str) -> Parse<T> {
        let advice = self.advice(expected).map_or(String::new(), |advice| format!(". {}", advice));
        let span = match self.previous() {
            // The end of a line has no text. What is missing belongs behind the last word.
            Some((_, last)) if matches!(self.peek(), Token::Newline | Token::Eof) => last.end..last.end,
            _ => self.span(),
        };
        Err(Diagnostic::new(format!("expected {}, found {}{}", expected, self.peek(), advice), span))
    }

    /// What was probably meant, if it is something from other languages.
    fn advice(&self, expected: &str) -> Option<String> {
        let before = |offset: usize| self.pos.checked_sub(offset).map(|index| &self.tokens[index].0);
        let text = |token: &Token| token.to_string().trim_matches('`').to_string();
        let found = self.peek();
        Some(match (expected, before(1), found) {
            // After a pattern
            ("`=>`", _, Token::Comma | Token::Or | Token::OrOr) if self.is_in_arm() => "For several patterns, write `| a | b => ...`".to_string(),
            ("`=>`", _, Token::Ident(word)) if word == "when" => "A condition starts with `if`".to_string(),
            ("`=>`", _, Token::Colon) if self.is_in_arm() => "What an arm does comes after a `=>`".to_string(),
            (_, _, Token::AndAnd) => "Write `and`".to_string(),
            (_, _, Token::Amp) => "Write `and` for conditions, and `a.bitAnd(b)` for the bits of numbers".to_string(),
            ("an expression", Some(Token::Less), Token::Less | Token::LessEq) => "To move the bits of a number, write `a.shiftLeft(b)`".to_string(),
            ("an expression", Some(Token::Greater), Token::Greater | Token::GreaterEq) => "To move the bits of a number, write `a.shiftRight(b)`".to_string(),
            ("`,` or `)`" | "end of line" | "`:`", Some(before), Token::Pipe) if ends_value(before) => "Write `or` for conditions, and `a.bitOr(b)` for the bits of numbers".to_string(),
            (_, _, Token::OrOr) => "Write `or`".to_string(),
            (_, _, Token::Bang) => "Write `not`".to_string(),
            ("a definition", _, Token::Slash) => "A comment starts with `#`".to_string(),
            ("a definition", _, Token::Ident(word)) => match hints::definition(word) {
                Some(advice) => advice.to_string(),
                None if *self.peek_at(1) == Token::LParen => {
                    "Definitions start with `def`. A call belongs into a function, such as `def main() -> () = ...`".to_string()
                }
                None => match hints::closest(word, ["def", "export", "from", "import", "open", "close"]) {
                    Some(meant) => format!("Did you mean `{}`?", meant),
                    None => "Definitions start with `def`".to_string(),
                },
            },
            ("a definition", _, found) => hints::definition(&text(found))?.to_string(),
            // Signatures
            ("`(` or `:` after the name", _, Token::Less) => {
                "Type parameters come last, as in `def name(x: T) -> T for T: type = ...`".to_string()
            }
            ("`->`", _, _) => "Every function says what it gives, as in `-> i32`, or `-> ()` for nothing".to_string(),
            ("`:`", Some(Token::Ident(name)), Token::Comma | Token::RParen) => {
                format!("Every parameter has a type, as in `{}: i32`", name)
            }
            ("`=`, `,` or `}` in a pattern", Some(Token::Ident(name)), Token::Colon) => {
                format!("Write `{} = x` to call the variable `x`. For a type, write `let {{...}}: T = ...`", name)
            }
            ("`=`, `,` or `}` in a pattern", _, Token::Dot) => {
                "What the whole value is followed by counts for all of them, as in `let {a, b} = value.give`".to_string()
            }
            ("`=`", Some(Token::Ident(name)), Token::Colon) if matches!(before(2), Some(Token::LBrace | Token::Comma)) => {
                format!("Write `{} = ...` for the field of a value. A `:` is for types", name)
            }
            ("`=`", _, Token::Colon | Token::Newline | Token::LBrace) => "What a function does comes after a `=`".to_string(),
            ("an expression", Some(operator @ (Token::Plus | Token::Minus | Token::Star | Token::Slash | Token::Percent)), Token::Assign) => {
                format!("Write `{}=` without a space", text(operator))
            }
            ("an expression", Some(Token::Plus), Token::Plus) => "There is no `++`. Write `a += 1`".to_string(),
            ("`=`", _, Token::AssignWith(_)) => "What is new has no value yet, so write `=`".to_string(),
            (_, _, Token::AssignWith(op)) => format!("It changes a variable, on a line of its own, and gives no value. In a value, write `a {} b`", text(&Token::AssignWith(*op)).trim_end_matches('=')),
            ("an expression", Some(Token::Slash), Token::Slash) => "A comment starts with `#`".to_string(),
            ("an expression", Some(Token::Star), Token::Star) => {
                "`**` is only for fields, as in `f(**order)`. For numbers, there is `power(a, b)` in `std.math`".to_string()
            }
            ("an expression", _, Token::Star) => {
                "`*` stands for several values, so it is only possible in brackets, as in `f(*pair)`, `(*pair, 1)` and `[*pair]`".to_string()
            }
            ("an expression", _, Token::Let) => {
                "In a condition, it is directly after `if`, `elif`, `while` or an `and` between conditions, and never next to `or`".to_string()
            }
            ("an expression", _, Token::Else | Token::Elif) => "It belongs to an `if` or a loop, in the same column. After `if a: for x in v: ...`, it can only belong to the `if`".to_string(),
            ("an expression", _, found) if is_builtin_type(found) => hints::value(&text(found))?.to_string(),
            // Conditions
            ("`:`", _, Token::Assign) => "Write `==` to compare".to_string(),
            ("`:`", Some(Token::Else), Token::If) => "Write `elif`".to_string(),
            ("end of line", Some(Token::Ident(_)), Token::Ident(word)) if word == "as" => {
                "An import keeps its name. If two modules have the same one, use them in different modules".to_string()
            }
            (_, Some(Token::Ident(word)), Token::Str(_)) if matches!(&word[..], "s" | "F" | "format") => {
                "A text with values in it is written `f\"{a} and {b}\"`".to_string()
            }
            (_, Some(Token::Ident(word)), Token::Str(_) | Token::TextStart) if matches!(&word[..], "R" | "f" | "fr") => {
                "A text without escapes is written `r\"...\"`, and with values in it `rf\"...\"`".to_string()
            }
            ("`}`", Some(Token::Ident(name)), Token::Assign) => format!("Write `{0} = {{{0}}}` to show the name too", name),
            ("end of line", Some(Token::Question), _) => "Write `if a: b else: c` to choose a value".to_string(),
            ("end of line", _, Token::Assign) => {
                "A variable is changed on a line of its own. To compare, write `==`".to_string()
            }
            ("end of line", _, Token::FatArrow) => "A function without a name starts with `fn`, as in `fn x => x + 1`".to_string(),
            ("end of line", Some(Token::Ident(word)), Token::Ident(_)) if matches!(&word[..], "var" | "val") => {
                "Write `let name = ...`".to_string()
            }
            ("`,` or `)`", Some(Token::Ident(name)), Token::Colon) => format!("Write `{} = ...` to name an argument", name),
            _ => return None,
        })
    }

    /// Whether the last line that starts with a `|` is still in front of its `=>`.
    fn is_in_arm(&self) -> bool {
        let before = self.tokens[..self.pos].iter().rev().map(|(token, _)| token);
        before.take_while(|token| !matches!(token, Token::FatArrow | Token::Indent | Token::Def)).any(|token| *token == Token::Pipe)
    }

    fn error<T>(&self, message: impl Into<String>) -> Parse<T> {
        Err(Diagnostic::new(message, self.span()))
    }

    fn name(&mut self, what: &str) -> Parse<Spanned<String>> {
        let span = self.span();
        if let Token::Ident(name) = self.peek() {
            let name = name.clone();
            self.advance();
            return Ok((name, span));
        }
        let is_word = self.peek().to_string().trim_matches('`').starts_with(char::is_alphabetic);
        if is_word && self.span().len() > 0 && !matches!(self.peek(), Token::Str(_) | Token::TextStart | Token::TextPart(_) | Token::TextEnd | Token::Format(_) | Token::Char(_)) {
            let advice = match (what, self.peek()) {
                ("a variable name", Token::Mut) => ". Every variable can get another value, so leave it out",
                _ => ". Choose another name",
            };
            return self.error(format!("expected {}, but {} is a reserved word{}", what, self.peek(), advice));
        }
        self.unexpected(what)
    }

    /// The name of a function that belongs to a type, or of a field, after a dot. Words that only have
    /// a meaning at the start of a definition can be names here, as in `File.open(path)`.
    fn member_name(&mut self, what: &str) -> Parse<Spanned<String>> {
        let is_dot = self.pos > 0 && self.tokens[self.pos - 1].0 == Token::Dot;
        let is_word = matches!(self.peek(), Token::Open | Token::Close | Token::From | Token::Import | Token::Break | Token::Continue | Token::And | Token::Or | Token::Not);
        if let (true, true) = (is_dot, is_word) {
            let (name, span) = (self.peek().to_string().trim_matches('`').to_string(), self.span());
            self.advance();
            return Ok((name, span));
        }
        self.name(what)
    }

    fn nested<T>(&mut self, parse: impl FnOnce(&mut Self) -> Parse<T>) -> Parse<T> {
        if self.nesting == MAX_NESTING {
            return self.error("code is nested too deeply");
        }
        self.nesting += 1;
        let result = parse(self);
        self.nesting -= 1;
        result
    }

    /// `item, item, item` up to `close`, which is consumed. A trailing comma is allowed.
    fn list<T>(&mut self, close: Token, mut item: impl FnMut(&mut Self) -> Parse<T>) -> Parse<Vec<T>> {
        let mut items = Vec::new();
        while !self.eat(&close) {
            items.push(item(self)?);
            if !self.eat(&Token::Comma) && !self.at(&close) {
                return self.unexpected(&format!("`,` or {}", close));
            }
        }
        Ok(items)
    }

    /// A line is over, or an indented block just ended it.
    fn end_of_line(&mut self) -> Parse<()> {
        let after_block = matches!(self.previous(), Some((Token::Dedent, _)));
        if after_block || self.eat(&Token::Newline) || matches!(self.peek(), Token::Dedent | Token::Eof) {
            Ok(())
        } else {
            self.unexpected("end of line")
        }
    }

    fn eat_block_start(&mut self) -> bool {
        let found = self.at(&Token::Newline) && *self.peek_at(1) == Token::Indent;
        if found {
            self.pos += 2;
        }
        found
    }

    /// Something on the same line, or alone in an indented block.
    fn maybe_indented<T>(&mut self, parse: impl FnOnce(&mut Self) -> Parse<T>) -> Parse<T> {
        if !self.eat_block_start() {
            return parse(self);
        }
        let value = parse(self)?;
        self.end_of_line()?;
        self.expect(Token::Dedent)?;
        Ok(value)
    }

    fn skip_to_next_definition(&mut self) {
        self.nesting = 0;
        let mut depth = 0usize;
        for (token, _) in &self.tokens[..self.pos] {
            match token {
                Token::Indent => depth += 1,
                Token::Dedent => depth -= 1,
                _ => {}
            }
        }
        while !self.at(&Token::Eof) {
            let token = self.advance();
            match token {
                Token::Indent => depth += 1,
                Token::Dedent => depth -= 1,
                _ => {}
            }
            let starts_line = matches!(token, Token::Newline | Token::Dedent);
            if depth == 0 && starts_line && !self.at(&Token::Indent) {
                return;
            }
        }
    }
}

// Definitions
impl Parser {
    fn definition(&mut self) -> Parse<Def> {
        let start = self.span().start;
        let exported = self.eat(&Token::Export);
        let mut def = match self.peek() {
            Token::Def => match self.peek_at(1) {
                Token::Type => Def::Type(self.type_definition()?),
                Token::Trait => Def::Trait(self.trait_definition()?),
                _ => self.function_or_constant()?,
            },
            Token::Open => {
                self.advance();
                Def::Open(Open {
                    ty: self.intersection_type()?,
                    generics: self.optional_generics()?,
                    exported: false,
                })
            }
            Token::Close if !exported => {
                self.advance();
                Def::Close(Close {
                    ty: self.intersection_type()?,
                })
            }
            Token::From => {
                self.advance();
                let module_start = self.span().start;
                let module_path = self.module_path()?;
                let module_span = self.span_from(module_start);
                self.expect(Token::Import)?;
                let (items, item_spans) = self.imported_items()?.into_iter().unzip();
                let span = self.span_from(start);
                Def::Import(ImportStatement::From(FromImport { module_path, module_span, items, item_spans, span, exported }))
            }
            Token::Import => {
                self.advance();
                let module_start = self.span().start;
                let mut module_path = self.module_path()?;
                let item = module_path.pop().expect("a path has at least one part");
                let item_span = self.tokens[self.pos - 1].1.clone();
                if module_path.is_empty() {
                    let message = match (self.peek(), self.peek_at(1)) {
                        (Token::From, Token::Ident(module)) => format!("the module comes first. Write `from {} import {}`", module, item),
                        _ => format!("this does not say what to import. Write `from {0} import name`, or `import {0}.name`", item),
                    };
                    return Err(Diagnostic::new(
                        message,
                        self.span_from(start),
                    ));
                }
                let span = self.span_from(start);
                let module_span = module_start..item_span.start - 1;
                Def::Import(ImportStatement::Direct(DirectImport { module_path, module_span, item, item_span, span, exported }))
            }
            _ if exported => return self.unexpected("`def`, `open` or `from` after `export`"),
            Token::Indent => return self.error("this is indented, but belongs to nothing above it"),
            _ => return self.unexpected("a definition"),
        };
        self.end_of_line()?;
        match &mut def {
            Def::Func(def) => def.exported = exported,
            Def::Type(def) => def.exported = exported,
            Def::Trait(def) => def.exported = exported,
            Def::Const(def) => def.exported = exported,
            Def::Open(def) => def.exported = exported,
            Def::Implement(_) | Def::Close(_) | Def::Import(_) => {}
        }
        Ok(def)
    }

    fn module_path(&mut self) -> Parse<Vec<String>> {
        let mut path = vec![self.name("a module name")?.0];
        while self.eat(&Token::Dot) {
            path.push(self.name("a name")?.0);
        }
        Ok(path)
    }

    fn imported_items(&mut self) -> Parse<Vec<Spanned<String>>> {
        let mut items = Vec::new();
        loop {
            let (name, span) = self.name("a name to import")?;
            // `Add & Number` is stored as `Number & Add`, with the type first.
            let name = match self.eat(&Token::Amp) {
                true => format!("{}^{}", self.name("a type name")?.0, name),
                false => name,
            };
            items.push((name, span));
            if !self.eat(&Token::Comma) {
                return Ok(items);
            }
        }
    }

    fn type_definition(&mut self) -> Parse<DefType> {
        self.advance();
        self.advance();
        let name = self.name("a type name")?;
        let generics = match self.eat(&Token::For) {
            true => {
                let mut args = vec![self.type_parameter()?];
                self.default_type(&mut args)?;
                while self.eat(&Token::Comma) {
                    args.push(self.type_parameter()?);
                    self.default_type(&mut args)?;
                }
                Some(Generics { args })
            }
            false => None,
        };
        let without_copy = self.words("without", "copy")?;
        self.expect(Token::Assign)?;
        self.defaults = Some((name.0.clone(), generics.clone(), Vec::new()));
        let ty = self.maybe_indented(|parser| {
            if parser.at(&Token::Pipe) {
                parser.enum_type()
            } else {
                parser.type_()
            }
        });
        let found = self.defaults.take().map_or(Vec::new(), |(.., found)| found);
        let ty = ty?;
        let mut own = Vec::new();
        own_fields(&ty, &mut own);
        let mut defaults = Vec::new();
        for (start, field, value) in found {
            if !own.contains(&start) {
                return Err(no_default(&field));
            }
            defaults.push((field.name, value));
        }
        Ok(DefType {
            defaults,
            name,
            generics,
            without_copy,
            ty,
            exported: false,
        })
    }

    /// Two words that only have a meaning here, such as `without copy`. Elsewhere, they are names.
    fn words(&mut self, first: &str, second: &str) -> Parse<Option<Span>> {
        let is = |token: &Token, word: &str| matches!(token, Token::Ident(name) if name == word);
        if !is(self.peek(), first) {
            return Ok(None);
        }
        let start = self.span().start;
        self.advance();
        if !is(self.peek(), second) {
            return self.unexpected(&format!("`{}` after `{}`", second, first));
        }
        self.advance();
        Ok(Some(self.span_from(start)))
    }

    /// `| None | Some(T)`, on one line or with a variant per line.
    fn enum_type(&mut self) -> Parse<Spanned<Type>> {
        let start = self.span().start;
        let mut variants = Vec::new();
        while self.eat(&Token::Pipe) {
            let name = self.name("a variant name")?;
            let values = if self.eat(&Token::LParen) {
                self.list(Token::RParen, Self::type_)?
            } else {
                Vec::new()
            };
            variants.push(EnumVariant { name, values });
            if self.at(&Token::Newline) && *self.peek_at(1) == Token::Pipe {
                self.advance();
            }
        }
        Ok((Type::Enum(variants), self.span_from(start)))
    }

    fn trait_definition(&mut self) -> Parse<Trait> {
        self.advance();
        self.advance();
        let name = self.name("a trait name")?;
        if !self.eat(&Token::For) {
            return self.error("a trait needs a type parameter, such as `for T: type`");
        }
        // The first one is the type that implements it.
        let mut args = vec![self.type_parameter()?];
        if self.has_default_type() {
            return self.error("this is the type that implements the trait, so it has no default. Those after it can have one");
        }
        let without_copy = self.words("without", "copy")?;
        while self.eat(&Token::Comma) {
            args.push(self.type_parameter()?);
            self.default_type(&mut args)?;
        }
        let generics = Generics { args };
        self.expect(Token::Assign)?;
        let members = self.maybe_indented(|parser| {
            parser.expect(Token::LBrace)?;
            parser.list(Token::RBrace, Self::trait_member)
        })?;
        let (members, others): (Vec<_>, Vec<_>) = members.into_iter().map(|(item, params, generics)| (item, (params, generics))).unzip();
        let (params, member_generics) = others.into_iter().unzip();
        Ok(Trait {
            name,
            generics,
            members,
            without_copy,
            params,
            member_generics,
            exported: false,
        })
    }

    /// `at: (C, i32) -> T`, or `at: (c: C, place: i32) -> ref[c] T`.
    fn trait_member(&mut self) -> Parse<(Item, Vec<Spanned<String>>, Option<Generics>)> {
        let (item, params) = self.trait_member_type()?;
        if !self.eat(&Token::For) {
            return Ok((item, params, None));
        }
        let mut args = vec![self.type_parameter()?];
        // After a comma can also be the next member, whose type could be a bound. So these start with a capital letter.
        let is_type = |token: &Token| matches!(token, Token::Ident(name) if name.starts_with(char::is_uppercase));
        while self.at(&Token::Comma) && is_type(self.peek_at(1)) && *self.peek_at(2) == Token::Colon {
            self.advance();
            args.push(self.type_parameter()?);
        }
        if self.at(&Token::Assign) {
            return self.error("whoever calls the method decides what this is, so it has no default");
        }
        Ok((item, params, Some(Generics { args })))
    }

    fn trait_member_type(&mut self) -> Parse<(Item, Vec<Spanned<String>>)> {
        let has_names = matches!(self.peek(), Token::Ident(_))
            && *self.peek_at(1) == Token::Colon
            && *self.peek_at(2) == Token::LParen
            && matches!(self.peek_at(3), Token::Ident(_))
            && *self.peek_at(4) == Token::Colon;
        if !has_names {
            return Ok((self.typed_name("a member name")?, Vec::new()));
        }
        let (name, name_span) = self.name("a member name")?;
        self.expect(Token::Colon)?;
        let start = self.span().start;
        self.expect(Token::LParen)?;
        let params = self.list(Token::RParen, |parser| parser.typed_name("a parameter name"))?;
        self.expect(Token::Arrow)?;
        let result = Box::new(self.type_()?);
        let (names, types) = params.into_iter().map(|param| ((param.name, param.name_span), param.ty)).unzip();
        let ty = (Type::Func(types, result), self.span_from(start));
        Ok((Item { name, name_span, ty, private: false, is_lazy: false, default: None, default_type: None }, names))
    }

    fn function_or_constant(&mut self) -> Parse<Def> {
        self.advance();
        // A name directly followed by `:` or `(` stands alone. Anything else is the type
        // that a method belongs to: `def Person.greet(...)`.
        if let Token::Ident(word) = self.peek() {
            if let ("test", Token::Str(_)) = (&word[..], self.peek_at(1)) {
                return Ok(Def::Func(self.test()?));
            }
            if let ("test", Token::TextStart) = (&word[..], self.peek_at(1)) {
                self.advance();
                return self.error("the name of a test cannot have values in it. Write it without the `f`");
            }
            // Only a special word in front of a name.
            if let ("lazy", Token::Ident(name)) = (&word[..], self.peek_at(1)) {
                if *self.peek_at(2) != Token::Colon {
                    return self.error(format!("only a constant can be `lazy`, as in `def lazy {}: i32 = ...`", name));
                }
                self.advance();
                return Ok(Def::Const(self.constant(true)?));
            }
            match self.peek_at(1) {
                Token::Colon => return Ok(Def::Const(self.constant(false)?)),
                Token::LParen => return Ok(Def::Func(self.function(None)?)),
                Token::Dot | Token::DoubleColon | Token::Amp | Token::LBracket => {}
                _ => {
                    self.advance();
                    return self.unexpected("`(` or `:` after the name");
                }
            }
        }
        if let (Token::Const, Token::Ident(name)) = (self.peek(), self.peek_at(1)) {
            return self.error(format!("every `def {}: T = ...` is a constant. Leave out the `const`", name));
        }
        // `def (Show & Box).show(...)`
        let parenthesized = self.at(&Token::LParen);
        if !parenthesized && !matches!(self.peek(), Token::Ident(_)) && !is_builtin_type(self.peek()) {
            self.name("a name")?;
        }
        let owner = match parenthesized {
            true => {
                self.advance();
                let owner = self.intersection_type()?;
                self.expect(Token::RParen)?;
                owner
            }
            false => self.intersection_type()?,
        };
        if matches!(owner.0, Type::Intersection(..)) && matches!(self.peek(), Token::Newline | Token::For | Token::Eof) {
            return Ok(Def::Implement(self.implement(owner)?));
        }
        if matches!(owner.0, Type::Intersection(..)) && !parenthesized && self.at(&Token::Dot) {
            let method = match self.peek_at(1) {
                Token::Ident(name) => name.clone(),
                _ => "name".to_string(),
            };
            return Err(Diagnostic::new(
                format!("a method of `{0}` needs parentheses around it. Write `def ({0}).{1}(...)`", owner.0, method),
                owner.1,
            ));
        }
        self.expect(Token::Dot)?;
        Ok(Def::Func(self.function(Some(owner))?))
    }

    /// `def Equal & Pair[T] for T: Equal`
    fn implement(&mut self, ty: Spanned<Type>) -> Parse<Implement> {
        let generics = self.optional_generics()?;
        Ok(Implement { open: Open { ty, generics, exported: false } })
    }

    fn constant(&mut self, is_lazy: bool) -> Parse<Const> {
        let name = self.name("a constant name")?;
        self.expect(Token::Colon)?;
        let ty = self.type_()?;
        let generics = self.optional_generics()?;
        self.expect(Token::Assign)?;
        let value = Box::new(self.maybe_indented(Self::expression)?);
        Ok(Const {
            is_lazy,
            name,
            ty,
            generics,
            value,
            exported: false,
        })
    }

    /// `def test "a name" = ...`, or with `-> Result[(), E]`.
    fn test(&mut self) -> Parse<Func> {
        self.advance();
        let ident_span = self.span();
        let Token::Str(name) = self.peek().clone() else { unreachable!("it was looked at before") };
        self.advance();
        let rtn = match self.eat(&Token::Arrow) {
            true => self.type_()?,
            false => (Type::Tuple(Vec::new()), ident_span.clone()),
        };
        self.expect(Token::Assign)?;
        let (consts, yields) = (self.consts, self.yields);
        let body = Box::new(self.function_body()?);
        Ok(Func {
            defaults: Vec::new(),
            ty: None,
            ident: format!("{:?}", name),
            ident_span,
            args: Vec::new(),
            rest: None,
            rtn,
            generics: None,
            body,
            exported: false,
            has_const: self.consts > consts,
            has_yield: self.yields > yields,
            is_test: true,
        })
    }

    fn function(&mut self, ty: Option<Spanned<Type>>) -> Parse<Func> {
        let (ident, ident_span) = self.member_name("a function name")?;
        self.expect(Token::LParen)?;
        let mut rest = None;
        let mut values: Vec<(std::ops::Range<usize>, Item, Spanned<Type>, Spanned<Expr>, bool)> = Vec::new();
        let args = self.list(Token::RParen, |parser| {
            if let Some((kind, _)) = &rest {
                return parser.error(format!("`{}` takes all other arguments, so it is the last parameter", if *kind == PartsKind::Tuple { "*" } else { "**" }));
            }
            let start = parser.span();
            if parser.eat(&Token::Star) {
                let kind = if parser.eat(&Token::Star) { PartsKind::Fields } else { PartsKind::Tuple };
                rest = Some((kind, start));
            }
            let is_lazy = rest.is_none() && parser.lazy();
            let first = parser.pos;
            let mut item = Item { is_lazy, ..parser.typed_name("a parameter name")? };
            let consts = parser.consts;
            if !parser.eat(&Token::Assign) {
                if is_lazy {
                    return Err(only_defaults_are_lazy(&item));
                }
                if let (Some((_, other, ..)), None) = (values.last(), &rest) {
                    let message = format!("`{0}` comes after `{1}`, which has a default, so it needs one too. Or write `{0}` before `{1}`", item.name, other.name);
                    return Err(Diagnostic::new(message, item.name_span));
                }
                return Ok(item);
            }
            let value = parser.expression()?;
            item.default = Some(value.1.clone());
            let ty = match (&rest, &item.ty.0) {
                (Some(_), _) => return Err(Diagnostic::new("this takes any number of arguments, also none, so it cannot have a default", value.1)),
                (_, Type::Permission(Permission { kind: PermissionKind::Mut, .. }, _)) => {
                    return Err(Diagnostic::new("a `mut` parameter changes something that the caller has, so it cannot have a default", value.1));
                }
                (_, Type::Permission(_, inner)) => (**inner).clone(),
                _ => item.ty.clone(),
            };
            values.push((first..parser.pos, item.clone(), ty, value, parser.consts > consts));
            Ok(item)
        })?;
        let rest = rest.map(|(kind, _)| kind);
        self.expect(Token::Arrow)?;
        let rtn = self.type_()?;
        let generics = self.optional_generics()?;
        let owner = match &ty {
            Some((ty, _)) => format!("{}.", ty),
            None => self.opened.last().map_or(String::new(), |(name, _)| name.clone()),
        };
        // Those of the block come first, as in the function itself.
        let around = self.opened.last().and_then(|(_, generics)| generics.clone());
        let all: Vec<Item> = [&around, &generics].into_iter().flatten().flat_map(|generics| generics.args.clone()).collect();
        let defaults = values.into_iter().map(|(tokens, item, ty, value, has_const)| {
            let open = self.mentions(tokens, &[&around, &generics]);
            let name = format!("{}{}.{} default", owner, ident, item.name);
            Ok((item.name.clone(), default_value(name, &item, ty, open, Some(Generics { args: all.clone() }), value, has_const)?))
        });
        let defaults = defaults.collect::<Parse<_>>()?;
        self.expect(Token::Assign)?;
        let (consts, yields) = (self.consts, self.yields);
        let body = Box::new(self.function_body()?);
        Ok(Func {
            defaults,
            ty,
            ident,
            ident_span,
            args,
            rest,
            rtn,
            generics,
            body,
            exported: false,
            has_const: self.consts > consts,
            has_yield: self.yields > yields,
            is_test: false,
        })
    }

    /// Whether one of these type parameters is in this part of the text.
    fn mentions(&self, tokens: std::ops::Range<usize>, generics: &[&Option<Generics>]) -> Option<String> {
        let is_param = |name: &String| generics.iter().copied().flatten().flat_map(|generics| &generics.args).any(|param| param.name == *name);
        self.tokens[tokens].iter().find_map(|(token, _)| match token {
            Token::Ident(name) if is_param(name) => Some(name.clone()),
            _ => None,
        })
    }

    /// `lazy` in front of a name that gets a default. It can still be a name itself.
    fn lazy(&mut self) -> bool {
        let found = matches!(self.peek(), Token::Ident(word) if word == "lazy") && matches!(self.peek_at(1), Token::Ident(_));
        if found {
            self.advance();
        }
        found
    }

    /// `for T: type, U: Add`
    fn optional_generics(&mut self) -> Parse<Option<Generics>> {
        if !self.eat(&Token::For) {
            return Ok(None);
        }
        let mut args = vec![self.type_parameter()?];
        while self.eat(&Token::Comma) {
            args.push(self.type_parameter()?);
        }
        Ok(Some(Generics { args }))
    }

    /// Whether the `=` here is for the type parameter before it, and not for the whole definition. Then there is a `,` or another `=` in the line.
    fn has_default_type(&self) -> bool {
        let mut depth = 0;
        let rest = self.tokens[self.pos..].iter().map(|(token, _)| token);
        self.at(&Token::Assign) && rest.skip(1).take_while(|token| !matches!(token, Token::Newline | Token::Indent | Token::Dedent | Token::Eof)).any(|token| {
            match token {
                Token::LParen | Token::LBracket | Token::LBrace => depth += 1,
                Token::RParen | Token::RBracket | Token::RBrace => depth -= 1,
                Token::Comma | Token::Assign => return depth == 0,
                _ => {}
            }
            false
        })
    }

    /// `= T` after the last of these type parameters of a type or trait
    fn default_type(&mut self, params: &mut [Item]) -> Parse<()> {
        let has_default = self.has_default_type();
        let (param, others) = params.split_last_mut().expect("there is one");
        if has_default {
            self.advance();
            param.default_type = Some(self.type_or_size()?);
        } else if let Some(other) = others.last().filter(|other| other.default_type.is_some()) {
            let message = format!("`{0}` comes after `{1}`, which has a default, so it needs one too. Or write `{0}` before `{1}`", param.name, other.name);
            return Err(Diagnostic::new(message, param.name_span.clone()));
        }
        Ok(())
    }

    fn type_parameter(&mut self) -> Parse<Item> {
        let mut item = self.typed_name("a type parameter")?;
        // Only a special word here, because it is a good name for a variable.
        if matches!(&item.ty.0, Type::Ident(name) if name.to_string() == "size") {
            item.ty.0 = Type::AnySize;
        }
        Ok(item)
    }

    /// `name: Type`
    fn typed_name(&mut self, what: &str) -> Parse<Item> {
        let (name, name_span) = self.name(what)?;
        self.expect(Token::Colon)?;
        let ty = self.type_()?;
        Ok(Item { name, name_span, ty, private: false, is_lazy: false, default: None, default_type: None })
    }

    /// `name: Type`, `private name: Type` or `name: Type = value`. The `{` is at `start`.
    fn field(&mut self, start: usize) -> Parse<Item> {
        // Only a special word in front of a name, so a field can still be called `private`.
        let is_marked = matches!(self.peek(), Token::Ident(word) if word == "private")
            && matches!(self.peek_at(1), Token::Ident(_));
        if is_marked {
            self.advance();
        }
        let is_lazy = self.lazy();
        let mut field = Item { private: is_marked, is_lazy, ..self.typed_name("a field name")? };
        if is_lazy && !self.at(&Token::Assign) {
            return Err(only_defaults_are_lazy(&field));
        }
        if self.at(&Token::Assign) {
            self.advance();
            let consts = self.consts;
            // A type in the value is not part of the definition.
            let around = self.defaults.take();
            let value = self.expression();
            self.defaults = around;
            let value = value?;
            field.default = Some(value.1.clone());
            let of = self.tokens.partition_point(|(_, span)| span.start < field.ty.1.start);
            let Some((name, generics, _)) = &self.defaults else { return Err(no_default(&field)) };
            let open = self.mentions(of..self.pos, &[generics]);
            let ident = format!("{}.{} default", name, field.name);
            let value = default_value(ident, &field, field.ty.clone(), open, generics.clone(), value, self.consts > consts)?;
            let (.., found) = self.defaults.as_mut().expect("it was just there");
            found.push((start, field.clone(), value));
        }
        Ok(field)
    }
}

/// The constant for a default, or the function if there are type parameters that it needs.
fn default_value(
    ident: String,
    item: &Item,
    ty: Spanned<Type>,
    open: Option<String>,
    generics: Option<Generics>,
    value: Spanned<Expr>,
    has_const: bool,
) -> Parse<Default> {
    if let (Some(param), false) = (&open, item.is_lazy) {
        let message = format!(
            "the compiler computes this default, and does not know what `{}` is. Write `lazy {}: ...`, and the program computes it once for each type",
            param, item.name
        );
        return Err(Diagnostic::new(message, value.1));
    }
    Ok(match generics.filter(|_| open.is_some()) {
        None => Default::Const(Const {
            is_lazy: item.is_lazy,
            name: (ident, item.name_span.clone()),
            ty,
            generics: None,
            value: Box::new(value),
            exported: false,
        }),
        generics => Default::Func(Func {
            ty: None,
            ident,
            ident_span: item.name_span.clone(),
            args: Vec::new(),
            rest: None,
            defaults: Vec::new(),
            rtn: ty,
            generics,
            body: Box::new(AssignExpr::Expr(Box::new(value))),
            exported: false,
            has_const,
            has_yield: false,
            is_test: false,
        }),
    })
}

fn only_defaults_are_lazy(item: &Item) -> Diagnostic {
    let message = format!("`lazy` is about a default, so write `lazy {}: ... = ...`, or leave it out", item.name);
    Diagnostic::new(message, item.name_span.clone())
}

/// Where the fields start that a type has itself, and not a type in it.
fn own_fields((ty, span): &Spanned<Type>, found: &mut Vec<usize>) {
    match ty {
        Type::Struct(_) => found.push(span.start),
        Type::Intersection(a, b) => {
            own_fields(a, found);
            own_fields(b, found);
        }
        _ => {}
    }
}

fn no_default(field: &Item) -> Diagnostic {
    let message = format!("only a field of a type with a name can have a default. Write `def type Name = {{{}: ... = ...}}`, and use `Name` here", field.name);
    Diagnostic::new(message, field.default.clone().unwrap_or(field.name_span.clone()))
}

fn is_builtin_type(token: &Token) -> bool {
    builtin_type(token).is_some()
}

fn builtin_type(token: &Token) -> Option<LiteralType> {
    Some(match token {
        Token::BoolType => LiteralType::Bool,
        Token::IntType => LiteralType::Int,
        Token::NatType => LiteralType::Nat,
        Token::RealType => LiteralType::Real,
        Token::CharType => LiteralType::Char,
        Token::StrType => LiteralType::Str,
        _ => return None,
    })
}

// Types. From loosest to tightest: `->`, permissions, `|`, `&`.
impl Parser {
    fn type_(&mut self) -> Parse<Spanned<Type>> {
        self.nested(|parser| {
            let start = parser.span().start;
            let parameters = if parser.at_function_type() {
                parser.advance();
                parser.list(Token::RParen, Self::type_)?
            } else {
                let ty = parser.permission_type()?;
                if !parser.at(&Token::Arrow) {
                    return Ok(ty);
                }
                vec![ty]
            };
            parser.expect(Token::Arrow)?;
            let result = Box::new(parser.type_()?);
            Ok((Type::Func(parameters, result), parser.span_from(start)))
        })
    }

    /// At `(`, with `->` after the matching `)`. The lexer has checked that brackets match.
    fn at_function_type(&self) -> bool {
        if !self.at(&Token::LParen) {
            return false;
        }
        let mut depth = 0;
        for (index, (token, _)) in self.tokens.iter().enumerate().skip(self.pos) {
            match token {
                Token::LParen | Token::LBracket | Token::LBrace => depth += 1,
                Token::RParen | Token::RBracket | Token::RBrace => depth -= 1,
                _ => {}
            }
            if depth == 0 {
                return matches!(self.tokens.get(index + 1), Some((Token::Arrow, _)));
            }
        }
        false
    }

    fn permission_type(&mut self) -> Parse<Spanned<Type>> {
        let start = self.span().start;
        let kind = match self.peek() {
            Token::Given => PermissionKind::Given,
            Token::Ref => PermissionKind::Ref,
            Token::Mut => PermissionKind::Mut,
            // Dada has it, and so did this language.
            Token::Ident(word) if word == "shared" && (matches!(self.peek_at(1), Token::Ident(_)) || is_builtin_type(self.peek_at(1))) => {
                return self.error("there is no `shared` in types. Leave it out, and write `.share` after the value");
            }
            _ => return self.union_type(),
        };
        self.advance();
        let mut origins = Vec::new();
        if self.at(&Token::LBracket) {
            if kind == PermissionKind::Given {
                return self.error("only `ref` and `mut` can name the places they borrow from");
            }
            self.advance();
            origins = self.list(Token::RBracket, Self::place)?;
            if origins.is_empty() {
                return Err(Diagnostic::new("name at least one place", self.span_from(start)));
            }
        }
        if matches!(self.peek(), Token::Given | Token::Ref | Token::Mut) {
            return self.error("a type can only have one permission");
        }
        // `given (A) -> B` is about the function, and not its parameter.
        let ty = if self.at_function_type() { self.type_()? } else { self.union_type()? };
        let ty = Box::new(ty);
        let span = self.span_from(start);
        Ok((Type::Permission(Permission { kind, origins }, ty), span))
    }

    fn place(&mut self) -> Parse<Spanned<Place>> {
        let start = self.span().start;
        let root = self.name("a variable")?.0;
        let mut fields = Vec::new();
        while self.eat(&Token::Dot) {
            fields.push(self.name("a field name")?.0);
        }
        Ok((Place { root, fields }, self.span_from(start)))
    }

    /// `A | B & C` is an `A`, or something that is both `B` and `C`.
    fn union_type(&mut self) -> Parse<Spanned<Type>> {
        let start = self.span().start;
        let first = self.intersection_type()?;
        if !self.at(&Token::Pipe) {
            return Ok(first);
        }
        let mut types = vec![first];
        while self.eat(&Token::Pipe) {
            types.push(self.intersection_type()?);
        }
        Ok((Type::Union(types), self.span_from(start)))
    }

    fn intersection_type(&mut self) -> Parse<Spanned<Type>> {
        let start = self.span().start;
        let mut ty = self.simple_type()?;
        while self.eat(&Token::Amp) {
            let right = self.simple_type()?;
            ty = (
                Type::Intersection(Box::new(ty), Box::new(right)),
                self.span_from(start),
            );
        }
        Ok(ty)
    }

    fn simple_type(&mut self) -> Parse<Spanned<Type>> {
        let start = self.span().start;
        if let Some(literal) = builtin_type(self.peek()) {
            self.advance();
            return Ok((Type::Literal(literal), self.span_from(start)));
        }
        let ty = match self.peek() {
            Token::Type => {
                self.advance();
                Type::UniverseType
            }
            Token::Int(size) => {
                let size = *size;
                self.advance();
                Type::Size(size)
            }
            // A type that is declared but not defined yet.
            Token::Ident(name) if name == "pass" => {
                self.advance();
                Type::Opaque
            }
            // Only a special word in front of something else.
            Token::Ident(name) if PartsKind::from_word(name).is_some() && matches!(self.peek_at(1), Token::Ident(_) | Token::Type | Token::LParen | Token::LBrace) => {
                let kind = PartsKind::from_word(name).expect("it was just looked at");
                self.advance();
                Type::Parts(kind, Box::new(self.simple_type()?))
            }
            Token::Ident(_) => Type::Ident(self.qualified_name("a type")?),
            Token::Dyn => {
                self.advance();
                let inner = if self.at_function_type() { self.type_()? } else { self.nested(Self::simple_type)? };
                Type::Dyn(Box::new(inner))
            }
            Token::LParen => {
                self.advance();
                let mut items = self.list(Token::RParen, Self::type_argument)?;
                if items.len() == 1 && !self.has_trailing_comma() {
                    items.remove(0).0
                } else {
                    Type::Tuple(items)
                }
            }
            Token::LBrace => {
                self.advance();
                Type::Struct(self.list(Token::RBrace, |parser| parser.field(start))?)
            }
            _ => return self.unexpected("a type"),
        };
        Ok((ty, self.span_from(start)))
    }

    /// `path::name`
    fn path(&mut self, what: &str) -> Parse<Vec<Spanned<String>>> {
        let mut path = vec![self.name(what)?];
        while self.eat(&Token::DoubleColon) {
            path.push(self.name("a name")?);
        }
        Ok(path)
    }

    /// `path::name[TypeArgument, ...]`
    fn qualified_name(&mut self, what: &str) -> Parse<QualifiedType> {
        let path = self.path(what)?;
        let type_args = if self.eat(&Token::LBracket) {
            self.list(Token::RBracket, Self::type_argument)?
        } else {
            Vec::new()
        };
        Ok(QualifiedType { path, type_args })
    }

    /// A type, or a size such as `N * M + 1`.
    fn type_argument(&mut self) -> Parse<Spanned<Type>> {
        self.arithmetic(&[(Token::Plus, '+'), (Token::Minus, '-')], |parser| parser.arithmetic(&[(Token::Star, '*')], Self::type_or_size))
    }

    fn type_or_size(&mut self) -> Parse<Spanned<Type>> {
        let ty = self.type_()?;
        if let Type::Ident(name) = &ty.0 {
            if name.path.len() == 1 && name.type_args.is_empty() {
                self.maybe_sizes.insert(name.path[0].0.clone());
            }
        }
        Ok(ty)
    }

    fn arithmetic(
        &mut self,
        operators: &[(Token, char)],
        operand: impl Fn(&mut Self) -> Parse<Spanned<Type>>,
    ) -> Parse<Spanned<Type>> {
        let start = self.span().start;
        let mut left = operand(self)?;
        while let Some((_, operator)) = operators.iter().find(|(token, _)| self.at(token)) {
            self.advance();
            let right = operand(self)?;
            left = (Type::Arithmetic(Box::new(left), *operator, Box::new(right)), self.span_from(start));
        }
        Ok(left)
    }
}

// Statements and control flow
impl Parser {
    /// What can follow `=`: an expression, control flow, or an indented block.
    fn block_or_expression(&mut self) -> Parse<AssignExpr> {
        self.nested(|parser| {
            // A block starts on a later line, so skip to the first token with any text.
            let layout = |token: &Token| matches!(token, Token::Newline | Token::Indent);
            let start = parser.tokens[parser.pos..]
                .iter()
                .find(|(token, _)| !layout(token))
                .map_or(parser.span().start, |(_, span)| span.start);
            let block = match parser.peek() {
                Token::If => BlockExpr::If(parser.if_(false)?),
                Token::Const if *parser.peek_at(1) == Token::If => BlockExpr::If(parser.const_if()?),
                Token::Match => BlockExpr::Match(parser.match_()?),
                Token::While => {
                    let start = parser.pos;
                    parser.advance();
                    let conditions = parser.conditions()?;
                    let (body, otherwise) = parser.loop_body(start)?;
                    BlockExpr::While(WhileExpr { conditions, body, otherwise })
                }
                Token::For | Token::Const if parser.at(&Token::For) || *parser.peek_at(1) == Token::For => {
                    let start = parser.pos;
                    let is_const = parser.eat(&Token::Const);
                    parser.consts += usize::from(is_const);
                    parser.advance();
                    let pattern = parser.variable()?;
                    let type_name = if is_const { parser.type_name(&pattern)? } else { None };
                    parser.expect(Token::In)?;
                    let expr = Box::new(parser.expression()?);
                    let (body, otherwise) = parser.loop_body(start)?;
                    BlockExpr::For(ForExpr { pattern, expr, body, otherwise, is_const, type_name })
                }
                Token::Newline => BlockExpr::Block(parser.block()?),
                _ => return Ok(AssignExpr::Expr(Box::new(parser.expression()?))),
            };
            let span = parser.span_from(start);
            Ok(AssignExpr::BlockExpr(Box::new(block), span))
        })
    }

    /// `: F` after the variable of a `const for`
    fn type_name(&mut self, pattern: &Pattern) -> Parse<Option<Spanned<String>>> {
        if !self.eat(&Token::Colon) {
            return Ok(None);
        }
        if !matches!(pattern, Pattern::Name(_, None)) {
            return self.error("only the type of a single variable can have a name here, as in `const for field: F in T.fields`");
        }
        Ok(Some(self.name("a name for the type, such as `F`")?))
    }

    /// `*pair` or `const for ...` in brackets
    fn several(&mut self) -> Parse<Option<Spanned<Expr>>> {
        if self.at_spread() {
            return self.error("`**` gives names to the values, so it is only possible in a call or in braces. For the values of a tuple, write `*`");
        }
        if self.at(&Token::Const) && *self.peek_at(1) == Token::For {
            return self.each_argument().map(Some);
        }
        if !self.at(&Token::Star) {
            return Ok(None);
        }
        let start = self.span().start;
        self.advance();
        let value = Box::new(self.value()?);
        Ok(Some((Expr::Unpack(value), self.span_from(start))))
    }

    /// An element of a list or tuple
    fn element(&mut self) -> Parse<Spanned<Expr>> {
        match self.several()? {
            Some((Expr::Each(each), _)) if each.field.is_some() => {
                let place = each.field.map(|(_, place)| place).unwrap_or_default();
                Err(Diagnostic::new("the values in here have no names. Leave out what is before the `=`", place))
            }
            Some(several) => Ok(several),
            None => self.value(),
        }
    }

    /// `const for field: F in T.fields: field = value`
    fn each_argument(&mut self) -> Parse<Spanned<Expr>> {
        let start = self.span().start;
        self.advance();
        self.advance();
        self.consts += 1;
        let pattern = self.variable()?;
        let type_name = self.type_name(&pattern)?;
        self.expect(Token::In)?;
        let items = self.expression()?;
        self.expect(Token::Colon)?;
        let field = if *self.peek_at(1) == Token::Assign { Some(self.field_name()?) } else { None };
        let value = self.value()?;
        Ok((Expr::Each(Box::new(EachArg { pattern, type_name, items, field, value })), self.span_from(start)))
    }

    /// The body of the loop that starts at `start`, and its `else`. After `if c: for x in v: ...`, that belongs to the `if`. So a loop only
    /// has one if its line starts with it, or gives it to something, as in `let x = for ...`.
    fn loop_body(&mut self, start: usize) -> Parse<(Box<ControlExpr>, Option<ControlExpr>)> {
        let line = self.line_start(start);
        let is_given = start > line && matches!(self.tokens[start - 1].0, Token::Assign | Token::AssignWith(_) | Token::Return | Token::Break | Token::Yield);
        let first = if self.tokens[line].0 == Token::Const { line + 1 } else { line };
        let has_other = matches!(self.tokens[first].0, Token::If | Token::Elif | Token::Else | Token::Pipe | Token::For | Token::While);
        if start != line && (!is_given || has_other) {
            return Ok((Box::new(self.body()?), None));
        }
        self.loops.push(line);
        let body = self.body();
        self.loops.pop();
        let is_outside = self.is_outside(self.columns[start].0);
        let otherwise = if body.is_ok() && !is_outside && self.eat_continuation(&Token::Else) { Some(self.body()?) } else { None };
        Ok((Box::new(body?), otherwise))
    }

    /// The first token in the line of this one.
    fn line_start(&self, at: usize) -> usize {
        let is_layout = |token: &Token| matches!(token, Token::Newline | Token::Indent | Token::Dedent);
        self.tokens[..at].iter().rposition(|(token, _)| is_layout(token)).map_or(0, |before| before + 1)
    }

    fn block(&mut self) -> Parse<Block> {
        if !self.eat_block_start() {
            self.expect(Token::Newline)?;
            return self.error("expected an indented block. Write `pass` if there is nothing to do");
        }
        let mut body = Vec::new();
        while !self.eat(&Token::Dedent) {
            body.push(self.statement()?);
            self.end_of_line()?;
        }
        Ok(Block { body })
    }

    fn statement(&mut self) -> Parse<Spanned<Statement>> {
        let start = self.span().start;
        let statement = match self.peek() {
            Token::Let => {
                self.advance();
                let pattern = self.variable()?;
                let ty = if self.eat(&Token::Colon) {
                    if self.at(&Token::Given) {
                        return self.error(
                            "a variable needs no `given`. Leave it out, and write `.give` or `.share` after a value that something else has",
                        );
                    }
                    Some(self.type_()?)
                } else {
                    None
                };
                self.expect(Token::Assign)?;
                let value = Box::new(self.block_or_expression()?);
                let otherwise = if self.eat(&Token::Else) { Some(self.body()?) } else { None };
                Statement::Let(Box::new(Let { pattern, ty, value, otherwise }))
            }
            Token::Const if *self.peek_at(1) == Token::Let => {
                self.advance();
                self.consts += 1;
                match self.statement()? {
                    (Statement::Let(let_), _) if let_.otherwise.is_some() => {
                        return Err(Diagnostic::new("a `const let` has no `else`. Use a `match` in the value, as in `const let x = match ...`", let_.pattern.span().clone()));
                    }
                    (Statement::Let(let_), _) => Statement::ConstLet(let_),
                    _ => unreachable!("it starts with a `let`"),
                }
            }
            Token::Const if matches!(self.peek_at(1), Token::Ident(_)) && matches!(self.peek_at(2), Token::Assign | Token::AssignWith(_)) => {
                self.advance();
                self.consts += 1;
                let name = self.name("a variable")?;
                let op = if let Token::AssignWith(op) = self.peek() { Some(*op) } else { None };
                self.advance();
                let mut value = self.block_or_expression()?;
                if let Some(op) = op {
                    let old = Expr::QualifiedIdent(QualifiedType { path: vec![name.clone()], type_args: Vec::new() });
                    value = combined((old, name.1.clone()), op, value, self.span_from(start));
                }
                Statement::ConstAssign(name, Box::new(value))
            }
            Token::Return => {
                self.advance();
                Statement::Return(self.optional_value()?)
            }
            Token::Break => {
                self.advance();
                Statement::Break(self.optional_value()?)
            }
            Token::Continue => {
                self.advance();
                Statement::Continue
            }
            Token::Yield => {
                self.advance();
                self.yields += 1;
                match self.peek() {
                    Token::From | Token::Star => return self.error("a `yield` gives one value. For all of another iterator, write `for x in ...: yield x`"),
                    _ => {}
                }
                match self.optional_value()? {
                    Some(value) => Statement::Yield(value),
                    None => return self.error("a `yield` needs a value. To end a generator, write `return`"),
                }
            }
            Token::Def => return self.error("functions cannot be defined inside other functions"),
            Token::Indent => return self.error("this is indented, but belongs to nothing above it"),
            _ => {
                let expr = self.block_or_expression()?;
                return self.assignment(expr, start);
            }
        };
        Ok((statement, self.span_from(start)))
    }

    /// What a `return` or `break` gives.
    fn optional_value(&mut self) -> Parse<Option<Box<AssignExpr>>> {
        Ok(match self.peek() {
            Token::Newline | Token::Dedent | Token::Eof | Token::Else | Token::Elif => None,
            // The end of a function in brackets, or of an arm
            Token::RParen | Token::RBracket | Token::RBrace | Token::Comma | Token::Pipe => None,
            _ => Some(Box::new(self.block_or_expression()?)),
        })
    }

    /// The same for a function, which can also be a single assignment, as in `fn(x) => x = 1`.
    fn function_body(&mut self) -> Parse<AssignExpr> {
        let start = self.span().start;
        if self.at(&Token::Yield) {
            let (statement, span) = self.nested(Self::statement)?;
            return Ok(AssignExpr::BlockExpr(Box::new(BlockExpr::Block(Block { body: vec![(statement, span.clone())] })), span));
        }
        let body = self.block_or_expression()?;
        if !matches!((&body, self.peek()), (AssignExpr::Expr(_), Token::Assign | Token::AssignWith(_))) {
            return Ok(body);
        }
        let assign = self.assignment(body, start)?;
        let span = assign.1.clone();
        Ok(AssignExpr::BlockExpr(Box::new(BlockExpr::Block(Block { body: vec![assign] })), span))
    }

    /// What was just parsed is the target if a `=` follows, and otherwise the whole statement.
    fn assignment(&mut self, expr: AssignExpr, start: usize) -> Parse<Spanned<Statement>> {
        let statement = match expr {
            AssignExpr::Expr(target) if matches!(self.peek(), Token::Assign | Token::AssignWith(_)) => {
                if let Expr::Const(_) = &target.0 {
                    let message = "a `const let` can only get another value as a whole. Write `const name = ...`";
                    return Err(Diagnostic::new(message, target.1));
                }
                if !is_place(&target.0) {
                    return Err(Diagnostic::new("only a variable, a field, or what a call gives as a `mut` can be assigned to", target.1));
                }
                let op = if let Token::AssignWith(op) = self.peek() { Some(*op) } else { None };
                self.advance();
                let value = Box::new(self.block_or_expression()?);
                Statement::Assign(Box::new(Assign { target: *target, op, value }))
            }
            expr => Statement::Expr(Box::new(expr)),
        };
        Ok((statement, self.span_from(start)))
    }

    /// `: expression`, or `:` and an indented block.
    fn body(&mut self) -> Parse<ControlExpr> {
        self.expect(Token::Colon)?;
        self.control_body()
    }

    fn control_body(&mut self) -> Parse<ControlExpr> {
        if self.at(&Token::Newline) {
            return Ok(ControlExpr::Block(self.nested(Self::block)?));
        }
        Ok(match self.nested(Self::statement)? {
            (Statement::Expr(expr), span) => match *expr {
                AssignExpr::Expr(expr) => ControlExpr::Expr(expr),
                expr => ControlExpr::Block(Block {
                    body: vec![(Statement::Expr(Box::new(expr)), span)],
                }),
            },
            (Statement::Let(_) | Statement::ConstLet(_), span) => {
                return Err(Diagnostic::new("this variable could never be used. A block with more lines starts after a `:` at the end of a line, and inside of brackets after a `=>`", span));
            }
            statement => ControlExpr::Block(Block {
                body: vec![statement],
            }),
        })
    }

    fn const_if(&mut self) -> Parse<IfExpr> {
        self.advance();
        self.consts += 1;
        self.if_(true)
    }

    fn if_(&mut self, is_const: bool) -> Parse<IfExpr> {
        let column = self.columns[self.pos].0;
        // After `for x in v: if c: ...`, an `else` in the next line belongs to the loop.
        let is_in_loop = self.loops.last() == Some(&self.line_start(self.pos));
        let is_over = |parser: &Self| parser.is_outside(column) || is_in_loop && parser.at(&Token::Newline);
        self.advance();
        let mut branches = vec![(self.conditions()?, self.body()?)];
        while !is_over(self) && self.eat_continuation(&Token::Elif) {
            branches.push((self.conditions()?, self.body()?));
        }
        let else_body = Box::new(if !is_over(self) && self.eat_continuation(&Token::Else) {
            Some(self.body()?)
        } else {
            None
        });
        Ok(IfExpr { branches, else_body, is_const })
    }

    /// An expression, or several and patterns as in `a and let Some(x) = b and x > 1`.
    fn conditions(&mut self) -> Parse<Vec<Condition>> {
        let mut found: Vec<Condition> = Vec::new();
        loop {
            let pattern = if self.eat(&Token::Let) {
                let pattern = self.pattern()?;
                self.expect(Token::Assign)?;
                Some(pattern)
            } else {
                None
            };
            // An `and` after a pattern belongs to the condition, and not to the value.
            let lowest = if pattern.is_some() { COMPARISON } else { 2 };
            let start = self.span().start;
            let mut value = self.nested(|parser| parser.binary(lowest))?;
            let is_or = self.at(&Token::Or) && !self.is_after_block();
            if is_or && pattern.is_none() && found.is_empty() {
                value = self.nested(|parser| parser.binary_after(value, start, 1))?;
            }
            let is_chain = !found.is_empty() || pattern.is_some() || self.at(&Token::And);
            if is_or && is_chain {
                return Err(Diagnostic::new("an `or` cannot be next to a `let`, because nothing would say if the pattern fits. Put what belongs to the `or` in parentheses", value.1));
            }
            found.push(Condition { pattern, value });
            if !self.eat(&Token::And) {
                return Ok(found);
            }
        }
    }

    /// Inside of brackets, there are no blocks. So a line that is indented less than `column` belongs to something around this.
    fn is_outside(&self, column: usize) -> bool {
        matches!(self.columns[self.pos], (indentation, true) if indentation < column)
    }

    /// Consume `token` here or at the start of the next line.
    fn eat_continuation(&mut self, token: &Token) -> bool {
        if self.at(&Token::Newline) && self.peek_at(1) == token {
            self.advance();
        }
        self.eat(token)
    }

    /// The arms may be indented, or level with the `match`.
    fn match_(&mut self) -> Parse<MatchExpr> {
        self.advance();
        let expr = Box::new(self.expression()?);
        self.expect(Token::Colon)?;
        let indented = self.eat_block_start();
        let column = match self.columns[self.pos] {
            (indentation, true) => indentation,
            _ => 0,
        };
        let mut branches = Vec::new();
        while !self.is_outside(column) {
            // On the level of the `match`, this would be the next statement.
            let line = self.pos + self.at(&Token::Newline) as usize;
            if indented && self.tokens[line].0 == Token::Const && self.tokens[line + 1].0 == Token::For {
                self.pos = line;
                branches.push(self.repeated_arm()?);
                continue;
            }
            if !self.eat_continuation(&Token::Pipe) {
                break;
            }
            branches.push(self.arm(None)?);
        }
        if branches.is_empty() {
            return self.error("expected a match arm, such as `| None => 0`");
        }
        if indented {
            self.end_of_line()?;
            if !self.eat(&Token::Dedent) {
                return self.unexpected("`|` or end of block");
            }
        }
        Ok(MatchExpr { expr, branches })
    }

    /// What comes after the `|`
    fn arm(&mut self, each: Option<(Spanned<String>, Spanned<Expr>)>) -> Parse<MatchBranch> {
        let mut pattern = self.pattern()?;
        // Each can have a line of its own.
        while self.at(&Token::Newline) && *self.peek_at(1) == Token::Pipe {
            self.pos += 2;
            pattern = either(pattern, self.pattern()?);
        }
        let conditions = if self.eat(&Token::If) { self.conditions()? } else { Vec::new() };
        self.expect(Token::FatArrow)?;
        Ok(MatchBranch { each, pattern, conditions, body: Box::new(self.control_body()?) })
    }

    /// `const for variant in T.variants: | variant(*values) => ...`
    fn repeated_arm(&mut self) -> Parse<MatchBranch> {
        self.advance();
        self.advance();
        let name = self.name("a variable for the variant")?;
        self.expect(Token::In)?;
        let variants = self.expression()?;
        self.expect(Token::Colon)?;
        let has_block = self.eat_block_start();
        if !self.eat(&Token::Pipe) {
            return self.error(format!("in a `match`, a `const for` is for one arm, such as `| {}(*values) => ...`", name.0));
        }
        let arm = self.arm(Some((name, variants)))?;
        if has_block {
            self.end_of_line()?;
            if self.at(&Token::Pipe) {
                return self.error("a `const for` is only for one arm. Write the others next to it");
            }
            if !self.eat(&Token::Dedent) {
                return self.unexpected("the end of the block");
            }
        }
        Ok(arm)
    }

    /// Also `1 | 2`
    fn pattern(&mut self) -> Parse<Pattern> {
        let mut pattern = self.single_pattern()?;
        while self.eat(&Token::Pipe) {
            pattern = either(pattern, self.single_pattern()?);
        }
        Ok(pattern)
    }

    fn single_pattern(&mut self) -> Parse<Pattern> {
        self.nested(|parser| {
            let span = parser.span();
            if parser.eat(&Token::Wildcard) {
                return Ok(Pattern::Name(("_".to_string(), span), None));
            }
            if parser.eat(&Token::LParen) {
                let mut items = parser.list(Token::RParen, Self::pattern)?;
                // Like a type or a value, `(a)` is only `a`.
                if items.len() == 1 && !parser.has_trailing_comma() {
                    return Ok(items.remove(0));
                }
                return Ok(Pattern::Tuple(items, parser.span_from(span.start)));
            }
            if parser.eat(&Token::LBrace) {
                let fields = parser.list(Token::RBrace, |parser| {
                    let name = parser.name("a field name")?;
                    let pattern = match parser.eat(&Token::Assign) {
                        true => parser.pattern()?,
                        false if matches!(parser.peek(), Token::Comma | Token::RBrace) => Pattern::Name(name.clone(), None),
                        false => return parser.unexpected("`=`, `,` or `}` in a pattern"),
                    };
                    Ok((name, pattern))
                })?;
                let span = parser.span_from(span.start);
                if fields.is_empty() {
                    return Err(Diagnostic::new("this pattern has no fields. Write `_` for any value", span));
                }
                return Ok(Pattern::Fields(fields, span));
            }
            let negative = parser.eat(&Token::Minus);
            let value = match parser.peek().clone() {
                Token::Int(value) => Some(Literal::Nat(value)),
                Token::Float(value) => Some(Literal::Real(value)),
                Token::Str(value) if !negative => Some(Literal::Str(value)),
                Token::Char(value) if !negative => Some(Literal::Char(value)),
                Token::Bool(value) if !negative => Some(Literal::Bool(value)),
                _ if negative => return parser.unexpected("a number"),
                Token::TextStart => return parser.error("a text with values in it cannot be a pattern. Compare it with `==`, after an `if`"),
                _ => None,
            };
            if let Some(value) = value {
                parser.advance();
                return Ok(Pattern::Literal { value, negative, span: parser.span_from(span.start) });
            }
            // The other built-in types are not words of their own.
            let ident = match parser.peek() {
                Token::BoolType | Token::CharType => {
                    let name = parser.peek().to_string().trim_matches('`').to_string();
                    parser.advance();
                    (name, span)
                }
                _ => parser.name("a pattern")?,
            };
            let members = if parser.eat(&Token::LParen) {
                let mut members = parser.list(Token::RParen, |parser| match parser.eat(&Token::Star) {
                    true if parser.at(&Token::Wildcard) => {
                        let span = parser.span();
                        parser.advance();
                        Ok(Pattern::Rest(("_".to_string(), span)))
                    }
                    true => Ok(Pattern::Rest(parser.name("a name for all values")?)),
                    false => parser.pattern(),
                })?;
                if let (true, Some(rest)) = (members.len() > 1, members.iter().position(|member| matches!(member, Pattern::Rest(_)))) {
                    let span = members.swap_remove(rest).span().clone();
                    return Err(Diagnostic::new("`*` stands for all values of the variant, so there cannot be others next to it", span));
                }
                Some(members)
            } else {
                None
            };
            Ok(Pattern::Name(ident, members))
        })
    }

    /// What `let` and `for` give a value to: a name, or a pattern for a tuple or fields.
    fn variable(&mut self) -> Parse<Pattern> {
        match self.peek() {
            Token::LParen | Token::LBrace | Token::Wildcard => self.pattern(),
            // `let Some(x) = value else: ...`, also for a type such as `i32(n)`
            Token::Ident(name) if name.starts_with(char::is_uppercase) || *self.peek_at(1) == Token::LParen => self.pattern(),
            _ => Ok(Pattern::Name(self.name("a variable name")?, None)),
        }
    }

    /// Whether the list that was just parsed ended in `,)`.
    fn has_trailing_comma(&self) -> bool {
        matches!(self.tokens[self.pos - 2].0, Token::Comma)
    }
}

/// How tightly a binary operator binds. All are left-associative.
fn binary_operator(token: &Token) -> Option<(BinaryOp, u8)> {
    Some(match token {
        Token::Or => (BinaryOp::Or, 1),
        Token::And => (BinaryOp::And, 2),
        Token::EqEq => (BinaryOp::Eq, COMPARISON),
        Token::NotEq => (BinaryOp::NotEq, COMPARISON),
        Token::Less => (BinaryOp::Less, COMPARISON),
        Token::LessEq => (BinaryOp::LessEq, COMPARISON),
        Token::Greater => (BinaryOp::Greater, COMPARISON),
        Token::GreaterEq => (BinaryOp::GreaterEq, COMPARISON),
        Token::Plus => (BinaryOp::Add, 5),
        Token::Minus => (BinaryOp::Sub, 5),
        Token::Star => (BinaryOp::Mul, 6),
        Token::Slash => (BinaryOp::Div, 6),
        Token::Percent => (BinaryOp::Rem, 6),
        _ => return None,
    })
}

/// `not a == b` is `not (a == b)`, as in Python, and `not a and b` is `(not a) and b`.
const NOT: u8 = 3;
const COMPARISON: u8 = 4;

fn is_place(expr: &Expr) -> bool {
    match expr {
        Expr::QualifiedIdent(name) => name.path.len() == 1,
        Expr::Member(object, _) | Expr::Index(object, _) => is_place(&object.0),
        // The type checker knows if it gives a `mut`.
        Expr::Call(..) => true,
        _ => false,
    }
}

// Expressions
impl Parser {
    fn expression(&mut self) -> Parse<Spanned<Expr>> {
        self.nested(|parser| parser.binary(1))
    }

    /// An expression inside of brackets, which can be an `if` or `match`. Outside, it would not be clear
    /// where `if a: 1 else: 2 + 3` ends.
    fn value(&mut self) -> Parse<Spanned<Expr>> {
        let start = self.span().start;
        let control = match self.peek() {
            Token::If => BlockExpr::If(self.nested(|parser| parser.if_(false))?),
            Token::Const if *self.peek_at(1) == Token::If => BlockExpr::If(self.nested(Self::const_if)?),
            Token::Match => BlockExpr::Match(self.nested(Self::match_)?),
            _ => return self.expression(),
        };
        Ok((Expr::Control(Box::new(control)), self.span_from(start)))
    }

    fn binary(&mut self, min_precedence: u8) -> Parse<Spanned<Expr>> {
        let start = self.span().start;
        let left = match self.at(&Token::Not) {
            true => self.not(min_precedence)?,
            false => self.unary()?,
        };
        self.binary_after(left, start, min_precedence)
    }

    /// `not` takes a whole comparison, so it cannot come after an operator that binds more tightly.
    fn not(&mut self, min_precedence: u8) -> Parse<Spanned<Expr>> {
        let start = self.span().start;
        if min_precedence > NOT {
            return self.error("`not` would take everything up to the next `and` or `or` here. Put it in parentheses, as in `a == (not b)`");
        }
        self.advance();
        let operand = Box::new(self.nested(|parser| parser.binary(NOT))?);
        Ok((Expr::Unary(UnaryOp::Not, operand), self.span_from(start)))
    }

    /// The operators after `left`, which starts at `start`.
    fn binary_after(&mut self, mut left: Spanned<Expr>, start: usize, min_precedence: u8) -> Parse<Spanned<Expr>> {
        while let Some((op, precedence)) = binary_operator(self.peek()) {
            // `a and let Some(x) = b` is for `conditions`.
            let is_chain = op == BinaryOp::And && *self.peek_at(1) == Token::Let;
            if precedence < min_precedence || is_chain || self.is_after_block() {
                break;
            }
            self.advance();
            let right = self.binary(precedence + 1)?;
            left = (
                Expr::Binary(Box::new(left), op, Box::new(right)),
                self.span_from(start),
            );
            if precedence == COMPARISON
                && matches!(binary_operator(self.peek()), Some((_, COMPARISON)))
            {
                return self.error("comparisons cannot be chained, combine them with `and`");
            }
        }
        Ok(left)
    }

    fn unary(&mut self) -> Parse<Spanned<Expr>> {
        let start = self.span().start;
        let op = match self.peek() {
            Token::Minus => UnaryOp::Neg,
            Token::Not => return self.not(u8::MAX),
            Token::Dyn => return self.error("`dyn` comes after a value, like `.share`. Write `value.dyn`, and `dyn` in front of a type"),
            _ => return self.postfix(),
        };
        self.advance();
        let operand = Box::new(self.nested(Self::unary)?);
        Ok((Expr::Unary(op, operand), self.span_from(start)))
    }

    /// A name, with type arguments if what is in the brackets can be types. In `v[i]`, the `i` can
    /// be, so whoever knows what `v` is has to decide.
    fn name_or_index(&mut self) -> Parse<QualifiedType> {
        let start = self.pos;
        let nesting = self.nesting;
        self.qualified_name("an expression").or_else(|_| {
            self.pos = start;
            self.nesting = nesting;
            self.path("an expression").map(|path| QualifiedType { path, type_args: Vec::new() })
        })
    }

    /// What is in the brackets of `v[i]` or `v[a..b]`
    fn index(&mut self) -> Parse<Spanned<Expr>> {
        let start = self.span().start;
        let from = if self.at(&Token::DotDot) { None } else { Some(Box::new(self.expression()?)) };
        if !self.eat(&Token::DotDot) {
            return Ok(*from.expect("only `..` comes without one"));
        }
        let to = if self.at(&Token::RBracket) { None } else { Some(Box::new(self.expression()?)) };
        let end = self.tokens[self.pos - 1].1.end;
        Ok((Expr::Range(from, to), start..end))
    }

    fn is_line_start(&self) -> bool {
        self.pos > 0 && matches!(self.tokens[self.pos - 1].0, Token::Newline | Token::Indent | Token::Dedent)
    }

    /// A function without a name can end with a block, and what follows is on a line of its own.
    fn is_after_block(&self) -> bool {
        self.pos > 0 && matches!(self.tokens[self.pos - 1].0, Token::Dedent)
    }

    fn postfix(&mut self) -> Parse<Spanned<Expr>> {
        let start = self.span().start;
        let mut expr = self.atom()?;
        loop {
            if self.is_after_block() {
                return Ok(expr);
            }
            let inner = Box::new(expr);
            let next = match self.peek() {
                Token::LParen => {
                    self.advance();
                    let args = self.list(Token::RParen, Self::argument)?;
                    let spread = args.iter().position(|(_, value)| matches!(value.0, Expr::Spread(_)));
                    let is_unnamed = |(name, value): &&(Option<_>, Spanned<Expr>)| name.is_none() && match &value.0 {
                        Expr::Spread(_) => false,
                        Expr::Each(each) => each.field.is_none(),
                        _ => true,
                    };
                    if let Some((_, value)) = spread.and_then(|first| args[first..].iter().find(is_unnamed)) {
                        return Err(Diagnostic::new("arguments without a name come before `**`", value.1.clone()));
                    }
                    Expr::Call(inner, args)
                }
                Token::LBracket => {
                    self.advance();
                    let index = self.index()?;
                    self.expect(Token::RBracket)?;
                    Expr::Index(inner, Box::new(index))
                }
                Token::Dot if *self.peek_at(1) == Token::Dyn => {
                    self.advance();
                    self.advance();
                    Expr::Dyn(inner)
                }
                Token::Dot => {
                    self.advance();
                    let access = match self.peek() {
                        Token::Give => Some(AccessOp::Give),
                        Token::Share => Some(AccessOp::Share),
                        Token::Ref => Some(AccessOp::Ref),
                        Token::Mut => Some(AccessOp::Mut),
                        _ => None,
                    };
                    match access {
                        Some(op) => {
                            self.advance();
                            Expr::Access(inner, op)
                        }
                        None => Expr::Member(inner, self.member_name("a field or method name")?),
                    }
                }
                Token::Question => {
                    self.advance();
                    Expr::Try(inner)
                }
                _ => return Ok(*inner),
            };
            expr = (next, self.span_from(start));
        }
    }

    /// `value` or `name = value`
    fn argument(&mut self) -> Parse<(Option<Spanned<String>>, Spanned<Expr>)> {
        if self.at_spread() {
            return self.spread();
        }
        if let Some(several) = self.several()? {
            return Ok((None, several));
        }
        let name = if *self.peek_at(1) == Token::Assign {
            Some(self.field_name()?)
        } else {
            None
        };
        Ok((name, self.value()?))
    }

    /// `name = value` in braces, or only `name`, `name.give`, `name.share` or `name.ref` for a variable with this name
    fn field_value(&mut self) -> Parse<(Option<Spanned<String>>, Spanned<Expr>)> {
        if self.at_spread() {
            return self.spread();
        }
        if self.at(&Token::Const) && *self.peek_at(1) == Token::For {
            let several = self.each_argument()?;
            if matches!(&several.0, Expr::Each(each) if each.field.is_none()) {
                return Err(Diagnostic::new("in braces, each value needs a name, as in `{const for field in Person.fields: field = ...}`", several.1));
            }
            return Ok((None, several));
        }
        let is_short = matches!(self.peek(), Token::Ident(_)) && matches!(self.peek_at(1), Token::Comma | Token::RBrace | Token::Dot);
        if !is_short {
            return Ok((Some(self.field_name()?), self.value()?));
        }
        let value = self.value()?;
        // `{action.dyn}` too
        let whole = if let Expr::Dyn(inner) = &value.0 { &**inner } else { &value };
        let variable = match &whole.0 {
            Expr::Access(inner, AccessOp::Give | AccessOp::Share | AccessOp::Ref) => inner,
            _ => whole,
        };
        if let Expr::QualifiedIdent(QualifiedType { path, type_args }) = &variable.0 {
            if let ([name], true) = (&path[..], type_args.is_empty()) {
                return Ok((Some(name.clone()), value));
            }
        }
        let mut inner = &value.0;
        while let Expr::Access(object, _) = inner {
            inner = &object.0;
        }
        let name = match inner {
            Expr::Member(_, (name, _)) => name,
            Expr::QualifiedIdent(QualifiedType { path, .. }) => path.last().map_or("name", |(name, _)| name),
            _ => "name",
        };
        let message = format!("only a variable can be written without the name of the field. Write `{} = ...`", name);
        Err(Diagnostic::new(message, value.1.clone()))
    }

    fn at_spread(&self) -> bool {
        self.at(&Token::Star) && *self.peek_at(1) == Token::Star
    }

    /// `**order`
    fn spread(&mut self) -> Parse<(Option<Spanned<String>>, Spanned<Expr>)> {
        let start = self.span().start;
        self.advance();
        self.advance();
        let value = Box::new(self.value()?);
        Ok((None, (Expr::Spread(value), self.span_from(start))))
    }

    /// `name =`
    fn field_name(&mut self) -> Parse<Spanned<String>> {
        let name = self.name("a field name")?;
        self.expect(Token::Assign)?;
        Ok(name)
    }

    fn atom(&mut self) -> Parse<Spanned<Expr>> {
        let start = self.span().start;
        let expr = match self.peek().clone() {
            Token::Int(value) => self.literal(Literal::Nat(value)),
            Token::Float(value) => self.literal(Literal::Real(value)),
            Token::Str(value) => self.literal(Literal::Str(value)),
            Token::TextStart => {
                self.advance();
                let mut parts = Vec::new();
                while !self.eat(&Token::TextEnd) {
                    let span = self.span();
                    if let Token::TextPart(text) = self.peek().clone() {
                        let part = self.literal(Literal::Str(text.clone()));
                        // Such as the start of a first line
                        if !text.is_empty() {
                            parts.push(((part, span), None));
                        }
                        continue;
                    }
                    self.expect(Token::Hole)?;
                    let value = self.value()?;
                    let span = self.span();
                    let format = match self.peek().clone() {
                        Token::Format(format) => {
                            self.advance();
                            Some((format, span))
                        }
                        _ => None,
                    };
                    self.expect(Token::HoleEnd)?;
                    parts.push((value, format));
                }
                Expr::Text(parts)
            }
            Token::Char(value) => self.literal(Literal::Char(value)),
            Token::Bool(value) => self.literal(Literal::Bool(value)),
            Token::Ident(_) => Expr::QualifiedIdent(self.name_or_index()?),
            // `char(x)` converts, like `i32(x)`.
            Token::CharType if *self.peek_at(1) == Token::LParen => {
                let span = self.span();
                self.advance();
                Expr::QualifiedIdent(QualifiedType {
                    path: vec![("char".to_string(), span)],
                    type_args: Vec::new(),
                })
            }
            Token::LBracket => {
                self.advance();
                Expr::List(self.list(Token::RBracket, Self::element)?)
            }
            Token::LBrace => {
                self.advance();
                Expr::Object(self.list(Token::RBrace, Self::field_value)?)
            }
            Token::LParen => {
                self.advance();
                // `()` is the only value of the type `()`, and `(a)` is only `a`.
                let mut items = self.list(Token::RParen, Self::element)?;
                let is_several = matches!(items[..], [(Expr::Unpack(_) | Expr::Each(_), _)]);
                if items.len() == 1 && !is_several && !self.has_trailing_comma() {
                    items.remove(0).0
                } else {
                    Expr::Tuple(items)
                }
            }
            Token::If | Token::Match => {
                return self.error(format!("{} needs parentheses around it inside an expression", self.peek()));
            }
            Token::While | Token::For => {
                return self.error(format!("{} cannot be used inside an expression. Give its value to a variable, as in `let x = for ...`", self.peek()));
            }
            Token::Break | Token::Continue | Token::Return | Token::Yield => {
                return self.error(format!("{} is a statement, and cannot be used inside an expression", self.peek()));
            }
            Token::Fn => {
                self.advance();
                // `fn x => ...` is short for `fn(x) => ...`.
                let params = if self.eat(&Token::LParen) {
                    self.list(Token::RParen, |parser| {
                        let pattern = parser.variable()?;
                        let ty = if parser.eat(&Token::Colon) { Some(parser.type_()?) } else { None };
                        Ok((pattern, ty))
                    })?
                } else {
                    vec![(self.variable()?, None)]
                };
                let result = if self.eat(&Token::Arrow) { Some(self.type_()?) } else { None };
                self.expect(Token::FatArrow)?;
                let yields = self.yields;
                let body = self.function_body()?;
                self.yields = yields;
                Expr::Closure(Box::new(Closure { params, result, body }))
            }
            Token::Const => {
                self.advance();
                self.consts += 1;
                // It takes everything that comes after it, like a function without a name.
                let yields = self.yields;
                let value = match self.at(&Token::Colon) {
                    true => self.body()?,
                    false => ControlExpr::Expr(Box::new(self.value()?)),
                };
                self.yields = yields;
                Expr::Const(Box::new(value))
            }
            token if binary_operator(&token).is_some() && self.is_line_start() => {
                return self.error(format!("a line that starts with {} must be indented more than the one before", token));
            }
            _ => return self.unexpected("an expression"),
        };
        Ok((expr, self.span_from(start)))
    }

    fn literal(&mut self, literal: Literal) -> Expr {
        self.advance();
        Expr::Literal(literal)
    }
}

/// `old + value`, for `old += value`
fn combined(old: Spanned<Expr>, op: BinaryOp, value: AssignExpr, span: Span) -> AssignExpr {
    let value = match value {
        AssignExpr::Expr(value) => value,
        AssignExpr::BlockExpr(block, span) => Box::new((Expr::Control(block), span)),
    };
    AssignExpr::Expr(Box::new((Expr::Binary(Box::new(old), op, value), span)))
}

fn ends_value(token: &Token) -> bool {
    matches!(token, Token::Ident(_) | Token::Int(_) | Token::RParen | Token::RBracket)
}

/// `a | b`, where `a` can be several already.
fn either(a: Pattern, b: Pattern) -> Pattern {
    let span = a.span().start..b.span().end;
    let mut all = Vec::new();
    for pattern in [a, b] {
        match pattern {
            Pattern::Or(patterns, _) => all.extend(patterns),
            pattern => all.push(pattern),
        }
    }
    Pattern::Or(all, span)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_test_program(input: &str) -> Result<Program, Vec<Diagnostic>> {
        parse_program(input)
    }

    fn parse_test_import(input: &str) -> Result<ImportStatement, Vec<Diagnostic>> {
        match parse_program(input)?.defs.remove(0) {
            Def::Import(import) => Ok(import),
            other => panic!("Expected an import, got {:?}", other),
        }
    }

    #[test]
    fn test_export_type_definition() {
        let input = "export def type Number = {value: f64}";
        let program = parse_test_program(input).expect("Should parse export type");

        match &program.defs[0] {
            Def::Type(type_def) => {
                assert_eq!(type_def.name.0, "Number");
                assert!(type_def.exported, "Type should be exported");
            }
            _ => panic!("Expected type definition"),
        }
    }

    #[test]
    fn test_private_type_definition() {
        let input = "def type LocalType = {value: i32}";
        let program = parse_test_program(input).expect("Should parse private type");

        match &program.defs[0] {
            Def::Type(type_def) => {
                assert_eq!(type_def.name.0, "LocalType");
                assert!(!type_def.exported, "Type should be private");
            }
            _ => panic!("Expected type definition"),
        }
    }

    #[test]
    fn test_export_function_definition() {
        let input = "export def add(a: i32, b: i32) -> i32 = a + b";
        let program = parse_test_program(input).expect("Should parse export function");

        match &program.defs[0] {
            Def::Func(func) => {
                assert_eq!(func.ident, "add");
                assert!(func.exported, "Function should be exported");
                assert_eq!(func.args.len(), 2);
            }
            _ => panic!("Expected function definition"),
        }
    }

    #[test]
    fn test_private_function_definition() {
        let input = "def localHelper(x: i32) -> i32 = x + 1";
        let program = parse_test_program(input).expect("Should parse private function");

        match &program.defs[0] {
            Def::Func(func) => {
                assert_eq!(func.ident, "localHelper");
                assert!(!func.exported, "Function should be private");
            }
            _ => panic!("Expected function definition"),
        }
    }

    #[test]
    fn test_export_open_block() {
        let input = "export open Print & Number";
        let program = parse_test_program(input).expect("Should parse export open");

        match &program.defs[0] {
            Def::Open(open) => {
                assert!(open.exported, "Open block should be exported");
                match &open.ty.0 {
                    Type::Intersection(_, _) => {}, // Expected intersection type
                    _ => panic!("Expected intersection type"),
                }
            }
            _ => panic!("Expected open definition"),
        }
    }

    #[test]
    fn test_private_open_block() {
        let input = "open LocalTrait & Number";
        let program = parse_test_program(input).expect("Should parse private open");

        match &program.defs[0] {
            Def::Open(open) => {
                assert!(!open.exported, "Open block should be private");
            }
            _ => panic!("Expected open definition"),
        }
    }

    #[test]
    fn test_export_const_definition() {
        let input = "export def answer: i32 = 42";
        let program = parse_test_program(input).expect("Should parse export const");

        match &program.defs[0] {
            Def::Const(const_def) => {
                assert_eq!(const_def.name.0, "answer");
                assert!(const_def.exported, "Const should be exported");
            }
            _ => panic!("Expected const definition"),
        }
    }

    #[test]
    fn lazy_is_only_a_word_in_front_of_a_constant() {
        let program = parse_program("def lazy a: i32 = 1\nexport def lazy lazy: i32 = 2\ndef lazy: i32 = 3\ndef lazy() -> i32 = 4").unwrap();
        let shown = program.defs.iter().map(|def| match def {
            Def::Const(def) => format!("{} {} {}", def.name.0, def.is_lazy, def.exported),
            Def::Func(def) => format!("{}()", def.ident),
            other => panic!("{:?}", other),
        });
        assert_eq!(shown.collect::<Vec<_>>(), ["a true false", "lazy true true", "lazy false false", "lazy()"]);
        for (source, message) in [("def lazy f() -> i32 = 1", "only a constant can be `lazy`"), ("def const a: i32 = 1", "every `def a: T = ...` is a constant. Leave out the `const`")] {
            let errors = parse_program(source).unwrap_err();
            assert!(errors[0].message.contains(message), "{}", errors[0].message);
        }
    }

    #[test]
    fn test_from_import_simple() {
        let input = "from math import Number, Vector";
        let import = parse_test_import(input).expect("Should parse from import");

        match import {
            ImportStatement::From(from_import) => {
                assert_eq!(from_import.module_path, vec!["math"]);
                assert_eq!(from_import.items, vec!["Number", "Vector"]);
            }
            _ => panic!("Expected from import"),
        }
    }

    #[test]
    fn tests_are_functions_with_a_text_as_their_name() {
        let program = parse_test_program("def test \"a b\" = f()\ndef test \"c\" -> i32 =\n    1\ndef test(n: i32) -> i32 = n\ndef test: i32 = 1").unwrap();
        let names = program.defs.iter().filter_map(|def| match def {
            Def::Func(func) => Some((func.ident.as_str(), func.is_test)),
            _ => None,
        });
        assert_eq!(names.collect::<Vec<_>>(), [("\"a b\"", true), ("\"c\"", true), ("test", false)]);
        for wrong in ["def test \"a\"() = 1", "def test \"a\" for T: type = 1", "def \"a\" = 1"] {
            assert!(parse_test_program(wrong).is_err());
        }
    }

    #[test]
    fn members_of_traits_can_name_their_parameters() {
        let parsed = parse_program("def trait A for C: type = {\n    at: (c: C, place: i32) -> ref[c] C,\n    len: (C) -> i32,\n}\n").unwrap();
        let Def::Trait(def) = &parsed.defs[0] else { panic!("not a trait") };
        let names: Vec<Vec<_>> = def.params.iter().map(|names| names.iter().map(|(name, _)| &name[..]).collect()).collect();
        assert_eq!(names, [vec!["c", "place"], vec![]]);
        assert!(parse_program("def trait A for C: type = {at: (c: C, i32) -> C}").is_err());
        assert!(def.without_copy.is_none());
        let parsed = parse_program("def trait A for C: Equal without copy, T: type = {at: (C) -> T}").unwrap();
        assert!(matches!(&parsed.defs[0], Def::Trait(def) if def.without_copy.is_some() && def.generics.args.len() == 2));
        // Only for the type that implements it
        assert!(parse_program("def trait A for C: type, T: type without copy = {at: (C) -> T}").is_err());
    }

    #[test]
    fn any_number_of_arguments() {
        let program = parse_test_program("def f(a: i32, *b: T) -> i32 for T: tuple type = a\ndef g(**b: T) -> i32 for T: fields type = 1\ndef h(a: i32) -> i32 = a").unwrap();
        let rest = program.defs.iter().map(|def| match def {
            Def::Func(def) => (def.args.len(), def.rest),
            other => panic!("{:?}", other),
        });
        assert_eq!(rest.collect::<Vec<_>>(), [(2, Some(PartsKind::Tuple)), (1, Some(PartsKind::Fields)), (1, None)]);
        assert!(error("def f(*a: T, b: i32) -> i32 for T: tuple type = b").contains("`*` takes all other arguments, so it is the last parameter"));
        assert!(error("def f(**a: T, *b: T) -> i32 for T: tuple type = b").contains("`**` takes all other arguments"));
    }

    #[test]
    fn an_arm_for_each_variant() {
        let program = parse_program("def f(x: T) -> i32 = match x:\n    | A => 1\n    const for v in T.variants:\n        | v(*a) =>\n            let b = 1\n            b\n    const for w in T.variants: | (w(*_), B(*c)) => 2\n    | _ => 3").unwrap();
        let Def::Func(def) = &program.defs[0] else { panic!("{:?}", program) };
        assert_eq!(format!("{:?}", def.body).matches("each: Some(").count(), 2);
        assert_eq!(format!("{:?}", def.body).matches("each: None").count(), 2);
        assert_eq!(format!("{:?}", def.body).matches("Rest(").count(), 3);
        // At the column of the `match`, it is the next statement.
        assert!(parse_program("def f(x: T) -> () =\n    match x:\n    | A => 1\n    const for v in T.variants: g(v)").is_ok());
        let arms = |text: &str| error(&format!("def f(x: T) -> i32 = match x:\n    {}", text));
        assert!(arms("const for v in T.variants:\n        | v(*a) => 1\n        | v(*b) => 2").contains("a `const for` is only for one arm"));
        assert!(arms("const for v in T.variants: 1").contains("a `const for` is for one arm, such as `| v(*values) => ...`"));
        assert!(arms("| A(a, *b) => 1").contains("`*` stands for all values of the variant"));
        assert!(arms("| (*b) => 1").contains("expected a pattern"));
    }

    #[test]
    fn several_values_in_brackets() {
        let body = |text: &str| format!("{:?}", parse_program(&format!("def f() -> T = {}", text)).unwrap());
        assert_eq!(body("(*a, 1, const for (x, y) in b: x, *c)").matches("Unpack").count(), 2);
        // With a single one, it is a tuple all the same.
        assert!(body("(*a)").contains("Tuple([(Unpack") && body("(const for x in b: x)").contains("Tuple([(Each") && !body("(a)").contains("Tuple"));
        assert!(body("[*a, const for x in b: x]").contains("List([(Unpack"));
        assert!(body("{**a, const for f in P.fields: f = 1}").contains("Object([(None, (Spread"));
        assert!(error("def f() -> T = [**a]").contains("only possible in a call or in braces"));
        assert!(error("def f() -> T = {*a}").contains("expected"));
        assert!(error("def f() -> T = {const for x in b: x}").contains("in braces, each value needs a name"));
        assert!(error("def f() -> T = (const for x in b: x = 1)").contains("the values in here have no names"));
    }

    #[test]
    fn an_argument_for_each_field() {
        let body = |text: &str| format!("{:?}", parse_program(&format!("def f() -> T = {}", text)).unwrap());
        let shown = body("T(const for a: F in T.fields: a = F.g(1), b = 2)");
        assert!(shown.contains("EachArg { pattern: Name((\"a\"") && shown.contains("type_name: Some((\"F\"") && shown.contains("field: Some((\"a\""));
        assert!(body("v(const for a in v.values:\n    g(a))").contains("type_name: None"));
        assert!(body("\n    const for a: F in T.fields: g(a)").contains("type_name: Some((\"F\""));
        assert!(error("def f() -> T =\n    const for (a, b): F in c: a").contains("only the type of a single variable"));
        assert!(error("def f() -> T =\n    for a: F in c: a").contains("expected `in`"));
        assert!(error("def f() -> T = g(for a in b: a)").contains("`for` cannot be used inside an expression"));
    }

    #[test]
    fn bounds_for_fields() {
        let program = parse_test_program("def S.s(x: T) -> i32 for T: Named & fields (S & {x: i32}) & {y: i32} = 1\nopen S & T for T: tuple type\nclose S & T\ndef f(fields: fields, tuple: tuple) -> T for T: fields = fields").unwrap();
        let bound = |generics: &Option<Generics>| generics.as_ref().unwrap().args[0].ty.0.to_string();
        let found: Vec<_> = program.defs.iter().map(|def| match def {
            Def::Func(def) => bound(&def.generics),
            Def::Open(def) => bound(&def.generics),
            _ => "?".to_string(),
        }).collect();
        // It is only for what comes right after it, and an ordinary name everywhere else.
        assert_eq!(found, ["Named & fields (S & {x: i32}) & {y: i32}", "tuple type", "?", "fields"]);
    }

    #[test]
    fn traits_can_be_implemented_without_a_body() {
        let program = parse_test_program(
            "def type A without copy = i32\ndef Equal & A\ndef MustUse & B[T] for T: type\ndef B & Equal\ndef without(copy: i32) -> i32 = copy\ndef (Equal & A).equals(a: A, b: A) -> bool = true",
        )
        .unwrap();
        let found = program.defs.iter().map(|def| match def {
            Def::Type(def) => format!("type {}", def.without_copy.is_some()),
            Def::Func(def) => def.ident.clone(),
            Def::Implement(def) => format!("{}", def.open.generics.is_some()),
            _ => "?".to_string(),
        });
        assert_eq!(found.collect::<Vec<_>>(), ["type true", "false", "true", "false", "without", "equals"]);
        for (wrong, message) in [
            ("def type A without = i32", "expected `copy` after `without`"),
            ("def type A = i32 without copy", "expected end of line"),
            ("def Equal & A = 1", "expected `.`"),
            ("def Equal & A.equals(a: A, b: A) -> bool = true", "a method of `Equal & A` needs parentheses around it. Write `def (Equal & A).equals(...)`"),
            ("def (Equal & A.equals(a: A, b: A) -> bool = true", "this `(` is never closed"),
            ("def Equal^A", "`^` has no meaning here. Types are put together with `&`, as in `i32 & Add`"),
            ("def A", "expected `(` or `:` after the name"),
            ("def A[i32]", "expected `.`"),
        ] {
            let errors = parse_test_program(wrong).unwrap_err();
            assert!(errors[0].message.contains(message), "{}: {:?}", wrong, errors);
        }
    }

    #[test]
    fn imports_can_be_passed_on() {
        let import = parse_test_import("export from math import Number,\n    Vector").unwrap();
        assert!(matches!(import, ImportStatement::From(FromImport { exported: true, items, .. }) if items.len() == 2));
        assert!(matches!(parse_test_import("import a.b").unwrap(), ImportStatement::Direct(import) if !import.exported));
        for wrong in ["export close Number", "export 1", "export"] {
            let errors = parse_test_program(wrong).unwrap_err();
            assert!(errors[0].message.contains("after `export`"), "{:?}", errors);
        }
    }

    #[test]
    fn test_from_import_nested_module() {
        let input = "from math.geometry.shapes import Circle, Rectangle, Triangle";
        let import = parse_test_import(input).expect("Should parse nested from import");

        match import {
            ImportStatement::From(from_import) => {
                assert_eq!(from_import.module_path, vec!["math", "geometry", "shapes"]);
                assert_eq!(from_import.items, vec!["Circle", "Rectangle", "Triangle"]);
            }
            _ => panic!("Expected from import"),
        }
    }

    #[test]
    fn test_from_import_with_enhancements() {
        let input = "from utils import Print & Number, Scale & Vector";
        let import = parse_test_import(input).expect("Should parse enhancement import");

        match import {
            ImportStatement::From(from_import) => {
                assert_eq!(from_import.module_path, vec!["utils"]);
                assert_eq!(from_import.items, vec!["Number^Print", "Vector^Scale"]);
            }
            _ => panic!("Expected from import"),
        }
    }

    #[test]
    fn test_direct_import_simple() {
        let input = "import math.Number";
        let import = parse_test_import(input).expect("Should parse direct import");

        match import {
            ImportStatement::Direct(direct_import) => {
                assert_eq!(direct_import.module_path, vec!["math"]);
                assert_eq!(direct_import.item, "Number");
            }
            _ => panic!("Expected direct import"),
        }
    }

    #[test]
    fn test_direct_import_nested() {
        let input = "import geometry.shapes.Triangle";
        let import = parse_test_import(input).expect("Should parse nested direct import");

        match import {
            ImportStatement::Direct(direct_import) => {
                assert_eq!(direct_import.module_path, vec!["geometry", "shapes"]);
                assert_eq!(direct_import.item, "Triangle");
            }
            _ => panic!("Expected direct import"),
        }
    }

    #[test]
    fn test_mixed_export_import_program() {
        let input = r#"
from math import Number
export def type Counter = {value: Number}
import geometry.Circle
export def increment(c: Counter) -> Counter = Counter(value = c.value + 1)
def localHelper() -> i32 = 42
        "#;

        let program = parse_test_program(input).expect("Should parse mixed program");
        assert_eq!(program.defs.len(), 5);

        // Check import
        match &program.defs[0] {
            Def::Import(ImportStatement::From(from_import)) => {
                assert_eq!(from_import.module_path, vec!["math"]);
                assert_eq!(from_import.items, vec!["Number"]);
            }
            _ => panic!("Expected from import"),
        }

        // Check exported type
        match &program.defs[1] {
            Def::Type(type_def) => {
                assert_eq!(type_def.name.0, "Counter");
                assert!(type_def.exported);
            }
            _ => panic!("Expected exported type"),
        }

        // Check direct import
        match &program.defs[2] {
            Def::Import(ImportStatement::Direct(direct_import)) => {
                assert_eq!(direct_import.module_path, vec!["geometry"]);
                assert_eq!(direct_import.item, "Circle");
            }
            _ => panic!("Expected direct import"),
        }

        // Check exported function
        match &program.defs[3] {
            Def::Func(func) => {
                assert_eq!(func.ident, "increment");
                assert!(func.exported);
            }
            _ => panic!("Expected exported function"),
        }

        // Check private function
        match &program.defs[4] {
            Def::Func(func) => {
                assert_eq!(func.ident, "localHelper");
                assert!(!func.exported);
            }
            _ => panic!("Expected private function"),
        }
    }

    #[test]
    fn test_complex_enhancement_imports() {
        let input = "from math.advanced import Add & Number, Multiply & Vector, Print & Circle";
        let import = parse_test_import(input).expect("Should parse complex enhancement import");

        match import {
            ImportStatement::From(from_import) => {
                assert_eq!(from_import.module_path, vec!["math", "advanced"]);
                assert_eq!(from_import.items, vec!["Number^Add", "Vector^Multiply", "Circle^Print"]);
            }
            _ => panic!("Expected from import"),
        }
    }

    #[test]
    fn test_export_trait_definition() {
        let input = "export def trait Print for T: type = { print: (T) -> String }";
        let program = parse_test_program(input).expect("Should parse export trait");

        match &program.defs[0] {
            Def::Trait(trait_def) => {
                assert_eq!(trait_def.name.0, "Print");
                assert!(trait_def.exported, "Trait should be exported");
            }
            _ => panic!("Expected trait definition"),
        }
    }

    #[test]
    fn test_invalid_import_parsing() {
        // Test that invalid syntax properly fails
        let invalid_inputs = vec![
            "from", // Incomplete
            "import", // Incomplete
            "from math", // Missing import keyword
            "import math", // Missing item (at least module.item required)
            "from math import", // Missing items
        ];

        for input in invalid_inputs {
            let result = parse_test_import(input);
            assert!(result.is_err(), "Should fail to parse: {}", input);
        }
    }

    #[test]
    fn test_export_keyword_combinations() {
        // Test that export only works with valid keywords
        let valid_inputs = vec![
            "export def type A = {x: i32}",
            "export def func() -> i32 = 42",
            "export def value: i32 = 42",
            "export open Print & A",
        ];

        for input in valid_inputs {
            let result = parse_test_program(input);
            assert!(result.is_ok(), "Should parse: {}", input);
        }
    }

    /// Expressions as fully parenthesised text, to make grouping visible.
    fn show(expr: &Expr) -> String {
        let list = |items: &[Spanned<Expr>]| {
            items.iter().map(|e| show(&e.0)).collect::<Vec<_>>().join(", ")
        };
        match expr {
            Expr::Literal(Literal::Nat(n)) => n.to_string(),
            Expr::Literal(literal) => format!("{:?}", literal),
            Expr::QualifiedIdent(name) => name.to_string(),
            Expr::Tuple(items) => format!("({},)", list(items)),
            Expr::Text(parts) => format!("f({})", parts.iter().map(|(part, format)| show(&part.0) + &format.as_ref().map_or(String::new(), |(format, _)| format!(" {:?}", format))).collect::<Vec<_>>().join(", ")),
            Expr::List(items) => format!("[{}]", list(items)),
            Expr::Unary(op, e) => format!("({:?} {})", op, show(&e.0)),
            Expr::Dyn(e) => format!("{}.Dyn", show(&e.0)),
            Expr::Binary(a, op, b) => format!("({} {:?} {})", show(&a.0), op, show(&b.0)),
            Expr::Member(e, name) => format!("{}.{}", show(&e.0), name.0),
            Expr::Access(e, op) => format!("{}.{:?}", show(&e.0), op),
            Expr::Index(e, index) => format!("{}<{}>", show(&e.0), show(&index.0)),
            Expr::Call(f, args) => {
                let args: Vec<_> = args.iter().map(|(_, e)| e.clone()).collect();
                format!("{}({})", show(&f.0), list(&args))
            }
            other => format!("{:?}", other),
        }
    }

    fn expr(source: &str) -> String {
        let program = parse_program(&format!("def x: i32 = {}", source)).expect(source);
        match &program.defs[0] {
            Def::Const(def) => show(&def.value.0),
            other => panic!("{:?}", other),
        }
    }

    fn ty(source: &str) -> String {
        let program = parse_program(&format!("def x: {} = 0", source)).expect(source);
        match &program.defs[0] {
            Def::Const(def) => match &def.ty.0 {
                Type::Func(from, to) => format!("fn/{} -> {}", from.len(), to.0),
                ty => ty.to_string(),
            },
            other => panic!("{:?}", other),
        }
    }

    /// The statements of a function whose body is `lines`.
    fn body(lines: &[&str]) -> Vec<Statement> {
        let source = format!("def f() -> i32 =\n    {}\n", lines.join("\n    "));
        match parse_program(&source).expect(&source).defs.remove(0) {
            Def::Func(func) => match *func.body {
                AssignExpr::BlockExpr(block, _) => match *block {
                    BlockExpr::Block(block) => block.body.into_iter().map(|s| s.0).collect(),
                    other => panic!("{:?}", other),
                },
                other => panic!("{:?}", other),
            },
            other => panic!("{:?}", other),
        }
    }

    fn error(source: &str) -> String {
        let error = parse_program(source).expect_err(source).remove(0);
        let text: String = source.chars().skip(error.span.start).take(error.span.len()).collect();
        format!("{} @ {}", error.message, text)
    }

    #[test]
    fn operators_group_by_precedence() {
        assert_eq!(expr("a + b * c - d"), "((a Add (b Mul c)) Sub d)");
        assert_eq!(expr("(a + b) * c % d"), "(((a Add b) Mul c) Rem d)");
        assert_eq!(expr("a or b and c == d + 1"), "(a Or (b And (c Eq (d Add 1))))");
        // As in Python, `not` takes a whole comparison, but not an `and`.
        assert_eq!(expr("not a == b + 1"), "(Not (a Eq (b Add 1)))");
        assert_eq!(expr("not a and not not b or c"), "(((Not a) And (Not (Not b))) Or c)");
        assert_eq!(expr("-a * (not b.c)"), "((Neg a) Mul (Not b.c))");
        assert_eq!(expr("o.or(1).and"), "o.or(1).and");
        assert_eq!(expr("a - -1"), "(a Sub (Neg 1))");
        assert!(error("def x: bool = a < b < c").starts_with("comparisons cannot be chained"));
        assert!(error("def x: bool = a == not b").starts_with("`not` would take everything up to the next `and` or `or` here"));
        assert!(error("def x: bool = -not b").starts_with("`not` would take everything"));
        assert_eq!(error("def x: bool = a && b"), "expected end of line, found `&&`. Write `and` @ &&");
        assert_eq!(error("def x: bool = a || b"), "expected end of line, found `||`. Write `or` @ ||");
        assert_eq!(error("def x: bool = a & b"), "expected end of line, found `&`. Write `and` for conditions, and `a.bitAnd(b)` for the bits of numbers @ &");
        assert!(error("def x: i32 = a | b").contains("`a.bitOr(b)` for the bits"));
        assert!(error("def x: i32 = (a | b)").contains("`a.bitOr(b)` for the bits"));
        assert!(error("def x: i32 = a << b").contains("write `a.shiftLeft(b)`"));
        assert!(error("def x: i32 = a >> b").contains("write `a.shiftRight(b)`"));
        assert!(error("def x: i32 = a ^ b").contains("there is `a.bitXor(b)`"));
        assert!(error("def x: i32 = ~a").contains("there is `a.bitNot()`"));
        assert_eq!(error("def x: bool = !b"), "expected an expression, found `!`. Write `not` @ !");
    }

    #[test]
    fn postfix_operations_chain() {
        assert_eq!(expr("a.inc().inc()"), "a.inc().inc()");
        assert_eq!(expr("f(1)(2).x.y(3)"), "f(1)(2).x.y(3)");
        assert_eq!(expr("a.b.mut.push(c.give, d.share)"), "a.b.Mut.push(c.Give, d.Share)");
        assert_eq!(expr("f(a.b.ref).ref"), "f(a.b.Ref).Ref");
        assert_eq!(expr("Vec3[f32].ones()"), "Vec3[f32].ones()");
        assert_eq!(expr("[]"), "[]");
        assert_eq!(expr("v[0][i + 1].x[f(2)]"), "v[0]<(i Add 1)>.x<f(2)>");
        assert_eq!(expr("f(v)[i]"), "f(v)<i>");
        // Only the type checker can tell what `v` is.
        assert_eq!(expr("v[i][j]"), "v[i]<j>");
        assert_eq!(expr("()"), "(,)");
        assert_eq!(expr("(a, b.c)"), "(a, b.c,)");
        assert_eq!(expr("((a, b), (c,), (d))"), "((a, b,), (c,), d,)");
        assert_eq!(expr("f((a, b), c)"), "f((a, b,), c)");
    }

    #[test]
    fn types() {
        assert_eq!(ty("A & B & C[T]"), "A & B & C[T]");
        assert_eq!(ty("(A | B) & C"), "(A | B) & C");
        assert_eq!(ty("A | B & C"), "A | B & C");
        assert_eq!(ty("mut Person"), "mut Person");
        assert_eq!(ty("ref[p, q.a.b] A & B"), "ref[p, q.a.b] A & B");
        assert_eq!(ty("Vec[ref Person]"), "Vec[ref Person]");
        assert_eq!(ty("(A)"), "A");
        assert_eq!(ty("(A) -> B"), "fn/1 -> B");
        assert_eq!(ty("((A, B)) -> C"), "fn/1 -> C");
        assert_eq!(ty("((A) -> B) -> C"), "fn/1 -> C");
        assert_eq!(ty("A -> B"), "fn/1 -> B");
        assert_eq!(ty("(A, B) -> ref[x] C"), "fn/2 -> ref[x] C");
        assert_eq!(ty("() -> A"), "fn/0 -> A");
        assert!(error("def x: mut given A = 0").contains("only have one permission"));
        assert!(error("def x: given[a] A = 0").contains("only `ref` and `mut`"));
        assert!(error("def f() -> () =\n    let x: given A = a").contains("a variable needs no `given`"));
        assert!(error("def f(x: shared A) -> () = ()").contains("there is no `shared` in types"));
        assert!(error("def f() -> Option[shared i32] = None").contains("there is no `shared` in types"));
        assert!(parse_program("def f(shared: i32) -> i32 = shared + 1").is_ok());
    }

    #[test]
    fn lines_that_start_with_an_operator() {
        let sum = "def f(a: i32)\n    -> i32 = a\n    + 1\n    - 2\ndef g() -> i32 =\n    a\n        .b()\n        and c\n        or d\n    -d";
        assert_eq!(parse_program(sum).expect(sum).defs.len(), 2);
        let needs = "a line that starts with `+` must be indented more than the one before";
        assert!(error("def f() -> i32 =\n    a\n    + 1").contains(needs));
        assert!(error("def f() -> i32 =\n    if a:\n        1\n    + 1").contains(needs));
        assert!(error("def f() -> i32 =\n    a\n        b").contains("belongs to nothing above it"));
        // A word that only starts with `or` is no operator.
        assert!(error("def f() -> i32 =\n    a\n        order").contains("belongs to nothing above it"));
    }

    #[test]
    fn literal_patterns_and_control_as_values() {
        assert!(parse_program("def f() -> R = match a:\n    | -1 => 1\n    | (\"b\", 'c', true) => 2\n    | D(3) => 3").is_ok());
        assert!(error("def f() -> R = match a:\n    | -b => 1").contains("expected a number"));
        assert!(parse_program("def f() -> R = g(if a: 1 elif b: 2 else: 3, [match a:\n  | 1 => 2\n  | _ => 3], x = (if a: 1 else: 2) + 1)").is_ok());
        assert!(error("def f() -> R = 1 + if a: 1 else: 2").contains("`if` needs parentheses around it"));
        assert!(error("def f() -> R = g(while a: b)").contains("`while` cannot be used inside an expression"));
    }

    #[test]
    fn arms_with_several_patterns() {
        let of = |arm: &str| format!("def f() -> R = match a:\n    {}\n    | _ => 2", arm);
        for arm in ["| 1 | 2 => 1", "| A(1 | (2, 3 | 4)) | {b = 1 | 2} => 1", "| 1\n    | 2 if a and let B = c => 1", "| a if b => match c:\n        | 1 | 2 => 3\n        | _ => 4"] {
            assert!(parse_program(&of(arm)).is_ok(), "{}", arm);
        }
        // In brackets, there are no lines.
        assert!(parse_program("def f() -> R = g(match a:\n    | 1\n    | 2 if b => 1\n    | _ => 2, 3)").is_ok());
        for (arm, message) in [
            ("| 1, 2 => 1", "For several patterns, write `| a | b => ...`"),
            ("| 1 or 2 => 1", "For several patterns, write"),
            ("| 1 || 2 => 1", "For several patterns, write"),
            ("| a when a > 1 => 1", "A condition starts with `if`"),
            ("| a if a > 1: 1", "What an arm does comes after a `=>`"),
            ("| a if => 1", "expected an expression"),
            ("| 1 |", "expected a pattern"),
        ] {
            assert!(error(&of(arm)).contains(message), "{}: {}", arm, error(&of(arm)));
        }
    }

    #[test]
    fn lines_of_a_text_have_no_columns() {
        // The `|` belongs to the outer `match`, as its line starts there.
        let of = |text: &str| format!("def f() -> R = g(match a:\n    | 1 => match b:\n        | 1 => {} + c\n        | _ => 3\n    | _ => 4)", text);
        let plain = |source: &str| {
            let shown = format!("{:?}", parse_program(source).unwrap());
            shown.chars().filter(|c| !c.is_ascii_digit()).collect::<String>()
        };
        assert_eq!(plain(&of("\"\"\"\n    x\n    \"\"\"")), plain(&of("\"x\"")));
    }

    #[test]
    fn a_function_can_be_one_assignment() {
        for start in ["def f(x: mut T) -> () =", "def test \"a\" ="] {
            for assignment in ["x = 1", "x.n = x.n + 1", "x[0] = 1", "x += 1", "x.n[i] %= 2", "x *= if a: 1 else: 2", "g(x.mut) += 1", "g(x.mut) = 1", "x.mut.at(1).n[0] = 1", "x = if a: 1 else: 2", "x =\n    let y = 1\n    y"] {
                let body = |source: &str| match parse_program(source).unwrap().defs.remove(0) {
                    Def::Func(def) => def.body,
                    other => panic!("{:?}", other),
                };
                let source = format!("{} {}\n", start, assignment);
                assert!(format!("{:?}", body(&source)).contains("Assign("), "{}", source);
            }
        }
        assert!(error("def f() -> () = a + b = 1").contains("only a variable, a field, or what a call gives as a `mut` can be assigned to"));
        assert!(error("def f() -> () = a = b = 1").contains("expected end of line"));
        assert!(error("def f() -> () = a + b += 1").contains("only a variable, a field, or what a call gives as a `mut` can be assigned to"));
        assert!(error("def f() -> () = a = b += 1").contains("In a value, write `a + b`"));
        assert!(error("def f() -> () = g(a -= 1)").contains("In a value, write `a - b`"));
        assert!(error("def f() -> () =\n    let a += 1").contains("so write `=`"));
        assert!(error("def a: i32 += 1").contains("so write `=`"));
        assert!(error("def f() -> () = a + = 1").contains("Write `+=` without a space"));
        assert!(error("def f() -> () =\n    a++").contains("Write `a += 1`"));
        assert!(error("def a: i32 = b = 1").contains("To compare, write `==`"));
    }

    #[test]
    fn type_parameters_of_members() {
        let names = |source: &str| match &parse_program(source).unwrap().defs[0] {
            Def::Trait(def) => def.members.iter().zip(&def.member_generics).map(|(member, own)| {
                let own = own.iter().flat_map(|own| &own.args).map(|param| format!(" {}", param.name));
                member.name.clone() + &own.collect::<String>()
            }).collect::<Vec<_>>(),
            other => panic!("{:?}", other),
        };
        assert_eq!(names("def trait A for T: type = {a: (T, U, V) -> U for U: type, V: (i32) -> U, b: (T) -> i32}"), ["a U V", "b"]);
        assert_eq!(names("def trait A for T: type = {\n    a: (x: T, n: Array[i32, N]) -> i32 for N: size,\n    b: (T) -> i32,\n}"), ["a N", "b"]);
        assert!(error("def trait A for T: type = {a: (T, U) -> U for U: type = i32}").contains("so it has no default"));
    }

    #[test]
    fn type_parameters_with_defaults() {
        let defaults = |source: &str| match &parse_program(source).unwrap().defs[0] {
            Def::Type(DefType { generics: Some(generics), .. }) | Def::Trait(Trait { generics, .. }) => {
                generics.args.iter().map(|param| param.default_type.as_ref().map_or("-".to_string(), |ty| ty.0.to_string())).collect::<Vec<_>>().join(" ")
            }
            other => panic!("{:?}", other),
        };
        assert_eq!(defaults("def trait A for T: type, U: type = T, N: size = 3 = {a: (T) -> U}"), "- T 3");
        assert_eq!(defaults("def type A for T: type = {a: i32, b: (T)}, U: type = Vec[T] without copy = {a: T, b: U}"), "{a: i32, b: T} Vec[T]");
        assert_eq!(defaults("def type A for T: type = i32 =\n    | B(T)"), "i32");
        // The whole definition
        for source in ["def type A for T: type = (T, i32)", "def type A for T: type = {a: T, b: i32 = 3}", "def type A for T: type =\n    | B(T, T)", "def type A for T: type = | B(T, T) | C"] {
            assert_eq!(defaults(source), "-", "{}", source);
        }
        assert!(error("def type A for T: type = i32, U: type = {a: T, b: U}").starts_with("`U` comes after `T`, which has a default"));
        assert!(error("def trait A for T: type = i32 = {a: (T) -> T}").contains("so it has no default"));
    }

    #[test]
    fn arithmetic_with_sizes() {
        let program = parse_program("def type A for N: size = {x: B[T, N + 2 * M * K + 1], y: B[(N + 1) * M, C]}").unwrap();
        let Def::Type(def) = &program.defs[0] else { panic!("{:?}", program) };
        assert_eq!(def.ty.0.to_string(), "{x: B[T, N + 2 * M * K + 1], y: B[(N + 1) * M, C]}");
        // These can be positions in a list as well.
        assert!(parse_program("def f() -> i32 = v[i + 1] + v[2 * (i + 1) - 1] + v[i % 2] + v[f(i) + 1] + v[a.b - 1]").is_ok());
        assert!(error("def f(a: N + 1) -> i32 = 1").contains("found `+`"));
    }

    #[test]
    fn fields_without_their_value() {
        let program = parse_program("def f() -> R = {a, b.give, c.share, d.ref, e = e.f, h.dyn, i.give.dyn, **g}").unwrap();
        let Def::Func(def) = &program.defs[0] else { panic!("{:?}", program) };
        let shown = format!("{:?}", def.body);
        for name in ["a", "b", "c", "d", "e", "h", "i"] {
            assert!(shown.contains(&format!("(Some((\"{}\"", name)), "{}", shown);
        }
        for (value, advice) in [("a.b", "Write `b = ...`"), ("a.b.give", "Write `b = ...`"), ("a.mut", "Write `a = ...`"), ("a.b()", "Write `name = ...`")] {
            let found = error(&format!("def f() -> R = {{x = 1, {}}}", value));
            assert!(found.contains("only a variable can be written without") && found.contains(advice), "{}", found);
        }
        assert!(error("def f() -> R = {a: 1}").contains("Write `a = ...` for the field"));
        assert!(error("def f() -> R = {a + 1}").contains("expected `=`"));
        assert!(error("def f() -> R = {_}").contains("expected a field name"));
    }

    #[test]
    fn patterns_for_fields() {
        assert!(parse_program("def f() -> R =\n    let {a, b = {c}, d = _} = x\n    for {a} in b: c\n    match x:\n    | {a = 1, b = Some((c, _)),} => fn({a}, {b}: T) => c\n    | D({a}) => a").is_ok());
        assert!(error("def f() -> R =\n    let {} = x").contains("this pattern has no fields"));
        assert!(error("def f() -> R =\n    let {a: b} = x").contains("Write `a = x` to call the variable `x`"));
        assert!(error("def f() -> R =\n    let {a.give} = x").contains("as in `let {a, b} = value.give`"));
        assert!(error("def f({a}: T) -> R = a").contains("expected a parameter name"));
    }

    #[test]
    fn one_of_several_types() {
        let program = parse_program("def type A = B | C & D |\n    E[F | G]\ndef type H = | B | C").unwrap();
        let shown = |index: usize| match &program.defs[index] {
            Def::Type(def) => def.ty.0.to_string(),
            other => panic!("{:?}", other),
        };
        assert_eq!(shown(0), "B | C & D | E[F | G]");
        // With a `|` in front, it is an enum.
        assert!(matches!(&program.defs[1], Def::Type(def) if matches!(def.ty.0, Type::Enum(_))));
        assert!(parse_program("def f(x: given A | B) -> (C | D) -> E | F = match x:\n    | bool(y) => y").is_ok());
        assert!(error("def f(x: A |) -> B = x").contains("expected a type"));
    }

    #[test]
    fn question_marks() {
        assert!(parse_program("def f() -> R = Ok(a()?.b?.c(d?)? + -e?)").is_ok());
        assert!(error("def f() -> R = ?a").contains("expected an expression"));
    }

    #[test]
    fn private_fields() {
        let program = parse_program("def type A = {x: B, private y: B, private: C, private private: D}").unwrap();
        let [Def::Type(def)] = &program.defs[..] else { panic!("{:?}", program) };
        let Type::Struct(fields) = &def.ty.0 else { panic!("{:?}", def) };
        let fields: Vec<_> = fields.iter().map(|field| (field.name.as_str(), field.private)).collect();
        assert_eq!(fields, [("x", false), ("y", true), ("private", false), ("private", true)]);
    }

    #[test]
    fn words_of_definitions_after_a_dot() {
        assert!(parse_program("def F.open(x: i32) -> F = F.close(x.from.open())").is_ok());
        assert!(error("def open(x: i32) -> i32 = x").contains("`open` is a reserved word"));
        assert!(error("def f(x: i32) -> i32 = open(x)").contains("expected an expression"));
        assert!(error("def f(x: i32) -> i32 = x.give2.match").contains("`match` is a reserved word"));
    }

    #[test]
    fn constants_in_expressions() {
        let body = |source: &str| match &parse_program(&format!("def f() -> i32 = {}", source)).unwrap().defs[0] {
            Def::Func(func) => {
                assert!(func.has_const);
                format!("{:?}", func.body)
            }
            other => panic!("{:?}", other),
        };
        // It takes everything after it.
        assert!(body("const a + b.c()").starts_with("Expr((Const(Expr((Binary("));
        assert!(body("(const a) + b").starts_with("Expr((Binary((Const("));
        assert!(body("a + const b + c").contains("Const(Expr((Binary("));
        assert!(body("f(const if a: b else: c, const [1])").contains("is_const: true"));
        assert!(body("(const (if a: b else: c))").contains("Const(Expr((Control(If("));
        assert!(body("\n    let a = const:\n        let b = 1\n        b\n    a").contains("Const(Block("));
        assert!(!matches!(&parse_program("def g() -> i32 = const 1\ndef f() -> i32 = 1").unwrap().defs[1], Def::Func(func) if func.has_const));
        assert!(body("\n    const let n: i32 = 1\n    const n = n + 1\n    const if n > 1: f(n)\n    elif b: g()\n    else: h()\n    n").contains("ConstAssign((\"n\""));
        assert!(error("def f() -> i32 =\n    const n.a = 1\n    n").contains("Write `const name = ...`"));
        assert!(error("def f() -> i32 =\n    const let Some(n) = a else: return 1\n    n").contains("a `const let` has no `else`"));
        assert!(error("def f() -> i32 =\n    if a: const let n = 1\n    1").contains("this variable could never be used"));
        // A loop, and no value
        assert!(body("\n    const for x in t: f(x)\n    1").contains("is_const: true"));
        assert!(body("const:\n        for x in t: f(x)").contains("is_const: false"));
        assert!(body("[const for x in t: x]").contains("EachArg"));
        assert!(error("def f() -> i32 = 1 + const for x in t: x").contains("`for` cannot be used inside an expression"));
        assert!(error("def const(x: i32) -> i32 = x").contains("`const` is a reserved word"));
    }

    #[test]
    fn sizes() {
        let program = parse_program("def f(a: Array[i32, 3], size: i32) -> A[N, 0] for N: size, T: type = size").unwrap();
        let [Def::Func(func)] = &program.defs[..] else { panic!("{:?}", program) };
        assert_eq!(func.args[0].ty.0.to_string(), "Array[i32, 3]");
        assert_eq!(func.rtn.0.to_string(), "A[N, 0]");
        let bounds: Vec<_> = func.generics.iter().flat_map(|generics| &generics.args).collect();
        assert!(matches!(bounds[0].ty.0, Type::AnySize) && matches!(bounds[1].ty.0, Type::UniverseType));
    }

    #[test]
    fn permissions_of_functions() {
        let program = parse_program("def f(g: given (A) -> B, h: ref () -> B, i: ref A -> B) -> ref[g] (A) -> B = g").unwrap();
        let [Def::Func(func)] = &program.defs[..] else { panic!("{:?}", program) };
        let is_permission: Vec<_> =
            func.args.iter().map(|arg| matches!(arg.ty.0, Type::Permission(..))).collect();
        assert_eq!(is_permission, [true, true, false]);
        assert!(matches!(func.rtn.0, Type::Permission(..)));
    }

    #[test]
    fn spreads() {
        for source in ["f(*a)", "f(1, *a.give, 2, *g(y), x = 1, **z)", "a.f(* b)", "f(**a)", "f(1, **a.give, x = 2, **g(y))", "{**a, x = 1}", "{**a}", "f(\n        **a,\n        x = 1,\n    )"] {
            assert!(parse_program(&format!("def f() -> A = {}", source)).is_ok(), "{}", source);
        }
        assert!(error("def a: A = f(**b, 1)").contains("come before `**`"));
        assert!(error("def a: A = 1 + *b").contains("`*` stands for several values"));
        assert!(error("def a: A = 2 ** 3").contains("`power(a, b)`"));
    }

    #[test]
    fn closures() {
        for source in [
            "f(fn(x) => x + 1, 2)",
            "f(fn x => x, 2)",
            "f(fn(x, (y, _): (i32, i32)) -> i32 => x, 2)",
            "f(fn() =>\n        g()\n        1, 2)",
            "f(\n        fn(x) =>\n            let y = x\n            y\n        , 2)",
            "f(\n        fn(x) =>\n            g(fn(z) =>\n                z)\n            1,\n        2,\n    )",
            "f(fn(x) => if x: 1\n        else: 2, 2)",
        ] {
            let statements = body(&[source, "z"]);
            assert_eq!(statements.len(), 2, "{}", source);
            let Statement::Expr(call) = &statements[0] else { panic!("{}", source) };
            let AssignExpr::Expr(call) = &**call else { panic!("{}", source) };
            assert!(matches!(&call.0, Expr::Call(_, args) if args.len() == 2), "{}: {:?}", source, call);
        }
        let statements = body(&["let f = fn(x) =>", "    let y = x", "    y", "f(1)"]);
        assert_eq!(statements.len(), 2);
        for source in ["let f = fn(x) => x = 1", "f(fn(x: mut A) => x.y[0] = x + 1, 2)", "let g: (mut A, B) -> C = f"] {
            assert_eq!(body(&[source, "z"]).len(), 2, "{}", source);
        }
        assert_eq!(error("def f() -> i32 = g(fn(x) => 1 = 2)"), "only a variable, a field, or what a call gives as a `mut` can be assigned to @ 1");
        for next in ["(1, 2)", "[1]", "-1"] {
            assert_eq!(body(&["let f = fn(x) =>", "    x", next]).len(), 2, "{}", next);
        }
        assert!(error("def f() -> i32 = g(fn(x) =>\nx)").starts_with("expected an indented block"));
    }

    #[test]
    fn a_line_break_ends_a_statement() {
        let statements = body(&["let a = g", "(a)"]);
        assert!(matches!(statements[..], [Statement::Let(_), Statement::Expr(_)]));
        let statements = body(&["let (a, _) = g", "(a, b)", "for (x, (y, z)) in w: ()"]);
        assert_eq!(statements.len(), 3);
        let statements = body(&["let a = g", "[1, 2]", "-a"]);
        assert_eq!(statements.len(), 3);
    }

    #[test]
    fn statements() {
        let statements = body(&["a = 1", "a.b.c = 2", "return a", "return"]);
        assert!(matches!(
            statements[..],
            [
                Statement::Assign(_),
                Statement::Assign(_),
                Statement::Return(Some(_)),
                Statement::Return(None)
            ]
        ));
        assert_eq!(
            error("def f() -> i32 =\n    -g = 1\n"),
            "only a variable, a field, or what a call gives as a `mut` can be assigned to @ -g"
        );
        assert!(error("def f() -> i32 =\n    a b\n").starts_with("expected end of line"));
    }

    #[test]
    fn conditions_with_patterns() {
        let conditions = |source: &str| {
            let statements = body(&[source, "z"]);
            let Statement::Expr(expr) = &statements[0] else { panic!("{}", source) };
            match &**expr {
                AssignExpr::BlockExpr(block, _) => match &**block {
                    BlockExpr::If(if_) => if_.branches[0].0.iter().map(|condition| condition.pattern.is_some()).collect::<Vec<_>>(),
                    BlockExpr::While(while_) => while_.conditions.iter().map(|condition| condition.pattern.is_some()).collect(),
                    _ => panic!("{}", source),
                },
                _ => panic!("{}", source),
            }
        };
        assert_eq!(conditions("if a and b or c: ()"), [false]);
        assert_eq!(conditions("if let A(x) = a: ()"), [true]);
        assert_eq!(conditions("if let A(x) = a and b == c and d: ()"), [true, false]);
        assert_eq!(conditions("if a and b and let A(x) = c: ()"), [false, true]);
        assert_eq!(conditions("if (a or b) and let A = c and (d or e): ()"), [false, true, false]);
        assert_eq!(conditions("while let {b = 1} = a and let (x, _) = f(b): ()"), [true, true]);
        for source in ["a or b and let A(x) = c", "a or f(b) and let A(x) = c", "let A(x) = a or b", "let A(x) = a and b or c"] {
            assert!(error(&format!("def f() -> () =\n    if {}: ()", source)).starts_with("an `or` cannot be next to a `let`"), "{}", source);
        }
        assert!(error("def f() -> bool = a and (let A(x) = b)").starts_with("expected an expression, found `let`"));

        let has_else = |lines: &[&str]| match &body(lines)[0] {
            Statement::Let(let_) => let_.otherwise.is_some(),
            _ => panic!("{:?}", lines),
        };
        assert!(has_else(&["let Some(x) = a else: return", "x"]));
        assert!(has_else(&["let i32(x) = a else:", "    f()", "    return", "x"]));
        // The first `else` belongs to the `if`.
        assert!(!has_else(&["let x = if a: b else: c", "x"]));
        assert!(has_else(&["let A(x) = if a: b else: c else: return", "x"]));
    }

    #[test]
    fn whose_else_it_is() {
        // Whether the first statement is a loop, or gives one to a variable, and how many `else` that loop and the `if` in it have.
        fn count(block: &BlockExpr) -> (usize, usize) {
            let inside = |body: &ControlExpr| match body {
                ControlExpr::Block(block) => match &block.body[0].0 {
                    Statement::Expr(expr) => match &**expr {
                        AssignExpr::BlockExpr(block, _) => count(block),
                        _ => (0, 0),
                    },
                    _ => (0, 0),
                },
                _ => (0, 0),
            };
            match block {
                BlockExpr::For(ForExpr { body, otherwise, .. }) | BlockExpr::While(WhileExpr { body, otherwise, .. }) => {
                    let (loops, ifs) = inside(body);
                    (loops + otherwise.is_some() as usize, ifs)
                }
                BlockExpr::If(if_) => {
                    let (loops, ifs) = inside(&if_.branches[0].1);
                    (loops, ifs + if_.else_body.is_some() as usize)
                }
                _ => (0, 0),
            }
        }
        let of = |value: &AssignExpr| match value {
            AssignExpr::BlockExpr(block, _) => count(block),
            _ => panic!("{:?}", value),
        };
        let owners = |lines: &[&str]| match &body(&[lines, &["z"]].concat())[0] {
            Statement::Expr(value) | Statement::Return(Some(value)) => of(value),
            Statement::Let(let_) => of(&let_.value),
            _ => panic!("{:?}", lines),
        };
        for start in ["", "let x = ", "return "] {
            for loop_ in ["for a in v:", "while c:", "while let A(b) = c:"] {
                let line = format!("{}{}", start, loop_);
                assert_eq!(owners(&[&line, "    if d: break", "else: 1"]), (1, 0), "{}", line);
                assert_eq!(owners(&[&format!("{} if d: break", line), "else: 1"]), (1, 0), "{}", line);
                assert_eq!(owners(&[&format!("{} if d: break else: 2", line), "else: 1"]), (1, 1), "{}", line);
                assert_eq!(owners(&[&format!("{} break else: 1", line)]), (1, 0), "{}", line);
            }
        }
        assert_eq!(owners(&["if c: for a in v: break", "else: 1"]), (0, 1));
        assert_eq!(owners(&["if c: for a in v: if d: break", "else: 1"]), (0, 1));
        assert_eq!(owners(&["for a in v: for b in w: break", "else: 1"]), (1, 0));
        assert_eq!(owners(&["for a in v:", "    for b in w: break", "    else: 1", "else: 2"]), (2, 0));
        assert_eq!(owners(&["for a in v:", "    if d: 1", "    else: 2"]), (0, 1));
        assert!(matches!(body(&["break", "break 1", "continue"])[..], [Statement::Break(None), Statement::Break(Some(_)), Statement::Continue]));
        assert!(error("def f() -> i32 = 1 + break").starts_with("`break` is a statement"));
    }

    #[test]
    fn generators() {
        assert!(matches!(body(&["yield 1", "yield if a: 1 else: 2", "if a: yield 1", "return"])[..], [Statement::Yield(_), Statement::Yield(_), Statement::Expr(_), Statement::Return(None)]));
        let has_yield = |source: &str| match parse_program(source).expect(source).defs.remove(0) {
            Def::Func(func) => func.has_yield,
            other => panic!("{:?}", other),
        };
        assert!(has_yield("def f() -> A = yield 1"));
        assert!(has_yield("def f() -> A = for x in v: yield x"));
        assert!(!has_yield("def f() -> A = 1\ndef g() -> A = yield 1"));
        // These belong to something else, where they are an error.
        assert!(!has_yield("def f() -> A = v.each(fn(x) => yield x)"));
        assert!(!has_yield("def f() -> A = const:\n    yield 1"));
        assert_eq!(error("def f() -> A = yield"), "a `yield` needs a value. To end a generator, write `return` @ ");
        assert!(error("def f() -> A = yield from g()").starts_with("a `yield` gives one value"));
        assert!(error("def f() -> A = yield *g()").starts_with("a `yield` gives one value"));
        assert!(error("def f() -> A = (yield 1)").starts_with("`yield` is a statement"));
        assert!(error("def yield() -> A = 1").contains("`yield` is a reserved word"));
    }

    #[test]
    fn if_layouts() {
        for source in [
            "if a: 1 else: 2",
            "if a: 1\n    elif b: 2\n    else: 3",
            "if a:\n        1\n    else:\n        2",
            "let x = if a: 1\n    else: 2",
            "if a: return 1",
            "if a: b = 1",
        ] {
            assert_eq!(body(&[source, "z"]).len(), 2, "{}", source);
        }
    }

    #[test]
    fn match_layouts() {
        let arms = |statement: &Statement| match statement {
            Statement::Expr(expr) => match &**expr {
                AssignExpr::BlockExpr(block, _) => match &**block {
                    BlockExpr::Match(m) => m.branches.len(),
                    other => panic!("{:?}", other),
                },
                other => panic!("{:?}", other),
            },
            other => panic!("{:?}", other),
        };
        for source in [
            "match a:\n    | B => 1\n    | _ => 2",
            "match a:\n        | B => 1\n        | _ => 2",
            "match a:\n    | B(C(x), _) =>\n        1\n    | D =>\n        2",
            "match a:\n        | B =>\n            1\n        | D =>\n            2",
        ] {
            let statements = body(&[source, "z"]);
            assert_eq!(statements.len(), 2, "{}", source);
            assert_eq!(arms(&statements[0]), 2, "{}", source);
        }
    }

    #[test]
    fn enum_layouts() {
        for source in [
            "def type A = | B | C(i32)",
            "def type A =\n    | B\n    | C(i32)",
            "def type A = # comment\n\n    | B # one\n    # two\n    | C(i32)\n",
        ] {
            match &parse_program(source).expect(source).defs[0] {
                Def::Type(def) => {
                    assert!(matches!(&def.ty.0, Type::Enum(v) if v.len() == 2), "{}", source)
                }
                other => panic!("{:?}", other),
            }
        }
    }

    #[test]
    fn methods_name_the_type_they_belong_to() {
        for (source, owner) in [
            ("def Person.greet(self: Person) -> () = ()", "Person"),
            ("def (Add & Vec[T]).add(a: Vec[T]) -> Vec[T] for T: Add = a", "Add & Vec[T]"),
            ("def str.len(self: str) -> i32 = 0", "str"),
        ] {
            match &parse_program(source).expect(source).defs[0] {
                Def::Func(func) => assert_eq!(func.ty.as_ref().unwrap().0.to_string(), owner),
                other => panic!("{:?}", other),
            }
        }
    }

    #[test]
    fn every_broken_definition_is_reported() {
        let source = "def f( = 1\ndef a: i32 = 1\n";
        assert_eq!(parse_program(source).unwrap_err().len(), 1);
        let source = "def f() -> i32 =\n    let = 1\n    2\ndef a: i32 = 1\ndef b i32\nclose\n";
        let errors = parse_program(source).unwrap_err();
        assert_eq!(errors.len(), 3, "{:?}", errors);
    }

    #[test]
    fn one_mistake_gives_one_error() {
        for (source, message) in [
            ("def f() -> () =\n        a\n    b\n    c\n    d", "this line belongs to no block"),
            ("    def f() -> i32 = 1\ndef g() -> i32 = 1\ndef h() -> i32 = 1", "this line belongs to no block"),
            ("def f() -> i32 = (1\ndef g() -> i32 = 2\ndef h() -> i32 = 3", "this `(` is never closed"),
            ("def f() -> i32 = g([1, 2)", "expected `]`, found `)`"),
            ("def f() -> i32 = g(\"a)", "this text has no `\"` at its end"),
        ] {
            let errors = parse_program(source).expect_err(source);
            assert_eq!(errors.len(), 1, "{}: {:?}", source, errors);
            assert!(errors[0].message.starts_with(message), "{:?}", errors);
        }
        // Each definition has its own.
        let errors = parse_program("def f() -> i32 = (1\ndef g() -> i32 = [2\n").unwrap_err();
        assert_eq!(errors.len(), 2, "{:?}", errors);
    }

    #[test]
    fn helpful_errors() {
        assert!(error("from std.json import Json as Other").contains("An import keeps its name"));
        assert_eq!(error("def ref: i32 = 1"), "expected a name, but `ref` is a reserved word. Choose another name @ ref");
        assert_eq!(error("def x: i32 = 1 +"), "expected an expression, found end of line @ ");
        assert_eq!(error("def f() -> i32 =\ndef g: i32 = 1"), "expected an indented block. Write `pass` if there is nothing to do @ def");
    }

    #[test]
    fn deep_nesting_is_an_error_not_a_crash() {
        for (open, close) in [("(", ")"), ("-", ""), ("[", "]")] {
            let source = format!("def x: i32 = {}1{}", open.repeat(20_000), close.repeat(20_000));
            assert!(error(&source).starts_with("code is nested too deeply"));
        }
        let source = format!("def x: {}i32{} = 1", "(".repeat(20_000), ")".repeat(20_000));
        assert!(error(&source).starts_with("code is nested too deeply"));
        let source = format!("def x: {}i32 = 1", "dyn ".repeat(20_000));
        assert!(error(&source).starts_with("code is nested too deeply"));
    }

    #[test]
    fn dyn_comes_after_a_value() {
        let value = |source: &str| match &parse_program(&format!("def x: Vec[dyn Show[i32]] = {}", source)).unwrap().defs[0] {
            Def::Const(def) => {
                assert_eq!(def.ty.0.to_string(), "Vec[dyn Show[i32]]");
                show(&def.value.0)
            }
            other => panic!("{:?}", other),
        };
        assert_eq!(value("Circle(2).dyn"), "Circle(2).Dyn");
        assert_eq!(value("x.give.dyn.show()"), "x.Give.Dyn.show()");
        assert_eq!(value("a + b.map(c).dyn"), "(a Add b.map(c).Dyn)");
        assert_eq!(value("[a.dyn, 1.dyn]"), "[a.Dyn, 1.Dyn]");
        assert!(error("def x: dyn A = dyn a").contains("`dyn` comes after a value"));
        // It is part of a type after a permission, and takes only what comes right after it.
        parse_program("def f(a: mut dyn A, b: given dyn A, c: dyn A | dyn B) -> ref[a] dyn A = a").unwrap();
        assert!(error("def dyn(x: i32) -> i32 = x").contains("`dyn` is a reserved word"));
    }

    #[test]
    fn spans_cover_the_source() {
        let source = "def x: i32 = foo(a + 1).b";
        match &parse_program(source).unwrap().defs[0] {
            Def::Const(def) => {
                assert_eq!(&source[def.value.1.clone()], "foo(a + 1).b");
                assert_eq!(&source[def.ty.1.clone()], "i32");
            }
            other => panic!("{:?}", other),
        }
    }
}
