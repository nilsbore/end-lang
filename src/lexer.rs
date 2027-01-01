//! Turns source text into tokens.
//!
//! Layout matters in End, so line structure is part of the token stream: `Newline` ends a
//! logical line, and `Indent`/`Dedent` surround an indented block. None of the three is
//! produced inside brackets, or after a token that cannot end a line, such as `+`. The exception
//! is a function without a name inside brackets, whose body can be a block.

use crate::ast::{BinaryOp, Format};
use crate::diagnostics::{Diagnostic, Span, Spanned};
use std::fmt;

mod text;

#[derive(Clone, Debug, PartialEq)]
pub enum Token {
    // Literals and names
    Int(u64),
    Float(f64),
    Str(String),
    /// `f"`, `rf"`, `f"""` or `rf"""` starts a text with values in it. Then come its parts, with `Hole` and `HoleEnd` around each value, and `TextEnd`.
    TextStart,
    TextPart(String),
    TextEnd,
    Hole,
    /// `:>8.2` behind a value
    Format(Format),
    HoleEnd,
    Char(char),
    Bool(bool),
    Ident(String),

    // Layout
    Newline,
    Indent,
    Dedent,
    Eof,

    // Keywords
    Def,
    Type,
    Trait,
    Export,
    From,
    Import,
    Open,
    Close,
    Let,
    Return,
    Break,
    Continue,
    Yield,
    If,
    Elif,
    Else,
    While,
    Const,
    For,
    In,
    Match,
    /// Reserved for closures.
    Fn,

    // Permissions
    Given,
    Give,
    Share,
    Dyn,
    Ref,
    Mut,

    // Built-in type names
    BoolType,
    IntType,
    NatType,
    RealType,
    CharType,
    StrType,

    // Punctuation
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Colon,
    DoubleColon,
    Pipe,
    Assign,
    /// `+=`, `-=`, `*=`, `/=` or `%=`
    AssignWith(BinaryOp),
    FatArrow,
    Arrow,
    Dot,
    DotDot,
    Amp,
    Wildcard,

    // Operators
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    EqEq,
    NotEq,
    Less,
    LessEq,
    Greater,
    GreaterEq,
    And,
    Or,
    Not,
    /// `&&`, `||` and `!` of other languages, which only the advice of the parser knows
    AndAnd,
    OrOr,
    Bang,
    Question,
}

/// Whether this can never be a name.
pub fn is_reserved(word: &str) -> bool {
    keyword(word).is_some()
}

fn keyword(word: &str) -> Option<Token> {
    Some(match word {
        "true" => Token::Bool(true),
        "false" => Token::Bool(false),
        "def" => Token::Def,
        "type" => Token::Type,
        "trait" => Token::Trait,
        "export" => Token::Export,
        "from" => Token::From,
        "import" => Token::Import,
        "open" => Token::Open,
        "close" => Token::Close,
        "let" => Token::Let,
        "return" => Token::Return,
        "break" => Token::Break,
        "continue" => Token::Continue,
        "yield" => Token::Yield,
        "if" => Token::If,
        "elif" => Token::Elif,
        "else" => Token::Else,
        "while" => Token::While,
        "for" => Token::For,
        "in" => Token::In,
        "match" => Token::Match,
        "const" => Token::Const,
        "and" => Token::And,
        "or" => Token::Or,
        "not" => Token::Not,
        "fn" => Token::Fn,
        "given" => Token::Given,
        "give" => Token::Give,
        "share" => Token::Share,
        "dyn" => Token::Dyn,
        "ref" => Token::Ref,
        "mut" => Token::Mut,
        "bool" => Token::BoolType,
        "int" => Token::IntType,
        "nat" => Token::NatType,
        "real" => Token::RealType,
        "char" => Token::CharType,
        "str" => Token::StrType,
        "_" => Token::Wildcard,
        _ => return None,
    })
}

/// How a token appears in error messages.
impl fmt::Display for Token {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let text = match self {
            Token::Int(n) => return write!(f, "`{}`", n),
            Token::Float(x) => return write!(f, "`{:?}`", x),
            Token::Bool(b) => return write!(f, "`{}`", b),
            Token::Ident(name) => return write!(f, "`{}`", name),
            Token::Str(_) | Token::TextStart | Token::TextPart(_) => return write!(f, "string"),
            Token::TextEnd => return write!(f, "the end of the text"),
            Token::Format(_) => return write!(f, "a format"),
            Token::Hole => "{",
            Token::HoleEnd => "}",
            Token::Char(_) => return write!(f, "character"),
            Token::Newline => return write!(f, "end of line"),
            Token::Indent => return write!(f, "indented block"),
            Token::Dedent => return write!(f, "end of block"),
            Token::Eof => return write!(f, "end of file"),
            Token::Def => "def",
            Token::Type => "type",
            Token::Trait => "trait",
            Token::Export => "export",
            Token::From => "from",
            Token::Import => "import",
            Token::Open => "open",
            Token::Close => "close",
            Token::Let => "let",
            Token::Return => "return",
            Token::Break => "break",
            Token::Continue => "continue",
            Token::Yield => "yield",
            Token::If => "if",
            Token::Elif => "elif",
            Token::Else => "else",
            Token::While => "while",
            Token::Const => "const",
            Token::For => "for",
            Token::In => "in",
            Token::Match => "match",
            Token::Fn => "fn",
            Token::Given => "given",
            Token::Give => "give",
            Token::Share => "share",
            Token::Dyn => "dyn",
            Token::Ref => "ref",
            Token::Mut => "mut",
            Token::BoolType => "bool",
            Token::IntType => "int",
            Token::NatType => "nat",
            Token::RealType => "real",
            Token::CharType => "char",
            Token::StrType => "str",
            Token::LParen => "(",
            Token::RParen => ")",
            Token::LBracket => "[",
            Token::RBracket => "]",
            Token::LBrace => "{",
            Token::RBrace => "}",
            Token::Comma => ",",
            Token::Colon => ":",
            Token::DoubleColon => "::",
            Token::Pipe => "|",
            Token::Assign => "=",
            Token::AssignWith(op) => match op {
                BinaryOp::Add => "+=",
                BinaryOp::Sub => "-=",
                BinaryOp::Mul => "*=",
                BinaryOp::Div => "/=",
                _ => "%=",
            },
            Token::FatArrow => "=>",
            Token::Arrow => "->",
            Token::Dot => ".",
            Token::DotDot => "..",
            Token::Amp => "&",
            Token::Wildcard => "_",
            Token::Plus => "+",
            Token::Minus => "-",
            Token::Star => "*",
            Token::Slash => "/",
            Token::Percent => "%",
            Token::EqEq => "==",
            Token::NotEq => "!=",
            Token::Less => "<",
            Token::LessEq => "<=",
            Token::Greater => ">",
            Token::GreaterEq => ">=",
            Token::And => "and",
            Token::Or => "or",
            Token::Not => "not",
            Token::AndAnd => "&&",
            Token::OrOr => "||",
            Token::Bang => "!",
            Token::Question => "?",
        };
        write!(f, "`{}`", text)
    }
}

impl Token {
    /// Whether a value can end here. After anything else, a line that is indented more is a block.
    fn ends_expression(&self) -> bool {
        matches!(
            self,
            Token::Ident(_)
                | Token::Int(_)
                | Token::Float(_)
                | Token::Str(_)
                | Token::TextEnd
                | Token::Char(_)
                | Token::Bool(_)
                | Token::RParen
                | Token::RBracket
                | Token::RBrace
                | Token::Question
                | Token::Give
                | Token::Share
                | Token::Dyn
                | Token::Ref
                | Token::Mut
        )
    }

    /// A line ending in one of these continues on the next line.
    fn continues_line(&self) -> bool {
        matches!(
            self,
            Token::Plus
                | Token::Minus
                | Token::Star
                | Token::Slash
                | Token::Percent
                | Token::EqEq
                | Token::NotEq
                | Token::Less
                | Token::LessEq
                | Token::Greater
                | Token::GreaterEq
                | Token::And
                | Token::Or
                | Token::Not
                | Token::Dot
                | Token::Amp
                | Token::Pipe
                | Token::Arrow
                | Token::Comma
        )
    }
}

/// The result always ends with `Eof`, and every `Indent` has a matching `Dedent`.
pub fn lex(source: &str) -> Result<Vec<Spanned<Token>>, Vec<Diagnostic>> {
    let mut lexer = Lexer {
        chars: source.chars().collect(),
        pos: 0,
        tokens: Vec::new(),
        errors: Vec::new(),
        indents: Vec::new(),
        brackets: Vec::new(),
        layouts: Vec::new(),
        errors_before: 0,
        texts: 0,
    };
    lexer.run();
    if lexer.errors.is_empty() {
        Ok(lexer.tokens)
    } else {
        Err(lexer.errors)
    }
}

struct Lexer {
    chars: Vec<char>,
    pos: usize,
    tokens: Vec<Spanned<Token>>,
    errors: Vec<Diagnostic>,
    /// Open indentation levels. The first is the indentation of the first line.
    indents: Vec<usize>,
    /// Brackets that have not been closed yet.
    brackets: Vec<(char, Span)>,
    /// Blocks inside brackets: how many brackets and indentation levels there were outside.
    layouts: Vec<(usize, usize)>,
    /// How many errors there were before this definition.
    errors_before: usize,
    /// How many texts with values are around this place, each in a value of the one before.
    texts: usize,
}

impl Lexer {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn peek_at(&self, offset: usize) -> Option<char> {
        self.chars.get(self.pos + offset).copied()
    }

    fn push(&mut self, token: Token, span: Span) {
        self.tokens.push((token, span));
    }

    fn error(&mut self, message: impl Into<String>, span: Span) {
        self.errors.push(Diagnostic::new(message, span));
    }

    fn run(&mut self) {
        self.start_line();
        while let Some(c) = self.peek() {
            match c {
                '\n' => {
                    let start = self.pos;
                    self.pos += 1;
                    self.end_line(start);
                }
                ' ' | '\t' | '\r' => self.pos += 1,
                '#' => self.skip_comment(),
                _ => self.token(c),
            }
        }

        self.unclosed();

        let end = self.chars.len();
        if !matches!(self.tokens.last(), None | Some((Token::Newline, _))) {
            self.push(Token::Newline, end..end);
        }
        for _ in 1..self.indents.len() {
            self.push(Token::Dedent, end..end);
        }
        self.push(Token::Eof, end..end);
    }

    fn skip_comment(&mut self) {
        while self.peek().map_or(false, |c| c != '\n') {
            self.pos += 1;
        }
    }

    fn unclosed(&mut self) {
        // Behind another mistake, such as a text without an end, that would not say anything new.
        if let (Some((bracket, span)), true) = (self.brackets.first().cloned(), self.errors.len() == self.errors_before) {
            self.error(format!("this `{}` is never closed", bracket), span);
        }
        self.errors_before = self.errors.len();
    }

    fn end_line(&mut self, newline_at: usize) {
        // No bracket goes on behind the next definition. So only this one has a problem.
        let next: String = self.chars[self.pos..].iter().take(7).collect();
        if next.starts_with("def ") || next == "export " {
            self.unclosed();
            self.brackets.clear();
            self.layouts.clear();
        }
        if !self.has_layout() {
            if !matches!(self.tokens.last(), Some((Token::FatArrow, _))) {
                return;
            }
            self.layouts.push((self.brackets.len(), self.indents.len()));
        }
        match self.tokens.last() {
            Some((token, _)) if token.continues_line() => return,
            Some((token, _)) if token.ends_expression() && self.is_continued() => return,
            Some(_) => self.push(Token::Newline, newline_at..newline_at),
            None => {}
        }
        self.start_line();
    }

    /// Whether the next line starts with an operator, a `.`, `and`, `or` or the `for` of a signature, and is indented more than this one.
    fn is_continued(&self) -> bool {
        let mut line_start = self.pos;
        let mut at = self.pos;
        loop {
            match self.chars.get(at) {
                Some('\n') => line_start = at + 1,
                Some(' ' | '\t' | '\r') => {}
                Some('#') => {
                    while self.chars.get(at + 1).map_or(false, |c| *c != '\n') {
                        at += 1;
                    }
                }
                _ => break,
            }
            at += 1;
        }
        let is_operator = match (self.chars.get(at), self.chars.get(at + 1)) {
            (Some('+' | '-' | '*' | '/' | '%' | '<' | '>' | '.'), _) => true,
            (Some('='), Some('=')) | (Some('!'), Some('=')) => true,
            // `and`, `or`, and the type parameters of a long signature. A loop never comes directly after a value.
            _ => {
                let word: String = self.chars[at..].iter().take_while(|c| c.is_alphanumeric() || **c == '_').collect();
                matches!(&word[..], "for" | "and" | "or")
            }
        };
        is_operator && self.indents.last().map_or(false, |current| at - line_start > *current)
    }

    /// Whether lines and indentation count here.
    fn has_layout(&self) -> bool {
        let layout = self.layouts.last().map_or(0, |(brackets, _)| *brackets);
        self.brackets.len() == layout
    }

    /// End a block inside brackets, because of a `,` or closing bracket that is not part of it.
    fn end_layout(&mut self) {
        let Some((brackets, indents)) = self.layouts.last().copied() else { return };
        if self.brackets.len() != brackets {
            return;
        }
        let here = self.pos..self.pos;
        if !matches!(self.tokens.last(), Some((Token::Newline | Token::Dedent, _))) {
            self.push(Token::Newline, here.clone());
        }
        while self.indents.len() > indents {
            self.indents.pop();
            self.push(Token::Dedent, here.clone());
        }
        self.layouts.pop();
    }

    /// Measure the indentation of the next line that has code on it.
    fn start_line(&mut self) {
        let mut line_start = self.pos;
        let mut tab = None;
        loop {
            match self.peek() {
                Some('\n') => {
                    self.pos += 1;
                    line_start = self.pos;
                    tab = None;
                }
                Some('\t') => {
                    tab = Some(self.pos);
                    self.pos += 1;
                }
                Some(' ') | Some('\r') => self.pos += 1,
                Some('#') => self.skip_comment(),
                Some(_) => break,
                None => return,
            }
        }
        if let Some(tab) = tab {
            self.error("tabs cannot be used for indentation. Use spaces", tab..tab + 1);
        }

        let width = self.pos - line_start;
        let widths: Vec<_> = self.indents.iter().map(|width| width.to_string()).collect();
        let here = self.pos..self.pos;
        let Some(&current) = self.indents.last() else {
            self.indents.push(width);
            return;
        };
        if width > current {
            self.indents.push(width);
            self.push(Token::Indent, here);
        } else {
            let outside = self.layouts.last().map_or(1, |(_, indents)| *indents);
            while self.indents.len() > outside && width < *self.indents.last().unwrap() {
                self.indents.pop();
                self.push(Token::Dedent, here.clone());
            }
            // Back between the brackets, where indentation has no meaning.
            if !self.layouts.is_empty() && self.indents.len() == outside {
                self.layouts.pop();
                return;
            }
            if width != *self.indents.last().unwrap() && tab.is_none() {
                let start = here.start;
                self.error(
                    format!(
                        "this line belongs to no block. It starts with {} spaces, but the lines around it with {}",
                        width,
                        widths.join(" or ")
                    ),
                    start - width..start.max(start - width + 1),
                );
                // The next lines can belong to it.
                match self.indents.last_mut() {
                    Some(first) if width < *first => *first = width,
                    _ => {
                        self.indents.push(width);
                        self.push(Token::Indent, start..start);
                    }
                }
            }
        }
    }

    fn token(&mut self, c: char) {
        if self.is_text() {
            self.text();
        } else if c.is_alphabetic() || c == '_' {
            self.word();
        } else if c.is_ascii_digit() {
            self.number();
        } else if c == '\'' {
            self.character();
        } else {
            self.symbol(c);
        }
    }

    fn take_while(&mut self, accept: impl Fn(char) -> bool) -> String {
        let start = self.pos;
        while self.peek().map_or(false, &accept) {
            self.pos += 1;
        }
        self.chars[start..self.pos].iter().collect()
    }

    fn word(&mut self) {
        let start = self.pos;
        let word = self.take_while(|c| c.is_alphanumeric() || c == '_');
        let token = keyword(&word).unwrap_or(Token::Ident(word));
        self.push(token, start..self.pos);
    }

    fn number(&mut self) {
        let start = self.pos;
        let digits = |c: char| c.is_ascii_digit() || c == '_';
        if let (Some('0'), Some(letter @ ('x' | 'X' | 'b' | 'B' | 'o' | 'O'))) = (self.peek(), self.peek_at(1)) {
            return self.number_in_base(letter);
        }
        let mut is_float = false;
        self.take_while(digits);
        // `1.5` is a number, `1.abs()` is a method call.
        if self.peek() == Some('.') && self.peek_at(1).map_or(false, |c| c.is_ascii_digit()) {
            is_float = true;
            self.pos += 1;
            self.take_while(digits);
        }
        if matches!(self.peek(), Some('e' | 'E')) {
            let sign = matches!(self.peek_at(1), Some('+' | '-')) as usize;
            if self.peek_at(1 + sign).map_or(false, |c| c.is_ascii_digit()) {
                is_float = true;
                self.pos += 1 + sign;
                self.take_while(digits);
            }
        }

        let number_end = self.pos;
        let suffix = self.take_while(|c| c.is_alphanumeric() || c == '_');
        let span = start..self.pos;
        if !suffix.is_empty() {
            self.error(format!("unexpected `{}` after a number", suffix), span);
            return;
        }
        let text: String = self.chars[start..number_end].iter().filter(|c| **c != '_').collect();
        if is_float {
            match text.parse::<f64>() {
                Ok(value) if value.is_finite() => self.push(Token::Float(value), span),
                _ => self.error("this number is too large for an `f64`", span),
            }
        } else {
            match text.parse() {
                Ok(value) => self.push(Token::Int(value), span),
                Err(_) => self.error("this number is too large. The largest is that of an `u64`, 18446744073709551615", span),
            }
        }
    }

    /// `0xff`, `0b101` or `0o755`
    fn number_in_base(&mut self, letter: char) {
        let start = self.pos;
        self.pos += 2;
        let (base, name) = match letter.to_ascii_lowercase() {
            'x' => (16, "a hexadecimal"),
            'b' => (2, "a binary"),
            _ => (8, "an octal"),
        };
        let digits = self.take_while(|c| c.is_alphanumeric() || c == '_');
        let span = start..self.pos;
        let plain: String = digits.chars().filter(|c| *c != '_').collect();
        if letter.is_uppercase() {
            self.error(format!("{} number starts with a small letter. Write `0{}{}`", name, letter.to_ascii_lowercase(), digits), span);
        } else if let Some(wrong) = digits.chars().position(|c| c != '_' && !c.is_digit(base)) {
            let at = start + 2 + wrong;
            self.error(format!("`{}` is no digit of {} number", self.chars[at], name), at..at + 1);
        } else if plain.is_empty() {
            self.error(format!("this {} number has no digits", name.split(' ').next_back().unwrap_or_default()), span);
        } else {
            match u64::from_str_radix(&plain, base) {
                Ok(value) => self.push(Token::Int(value), span),
                Err(_) => self.error("this number is too large. The largest is that of an `u64`, 0xffff_ffff_ffff_ffff", span),
            }
        }
    }

    fn character(&mut self) {
        let start = self.pos;
        self.pos += 1;
        let value = match self.peek() {
            None | Some('\n') | Some('\'') => None,
            Some(_) => self.escaped(),
        };
        if self.peek() == Some('\'') {
            self.pos += 1;
            if let Some(value) = value {
                self.push(Token::Char(value), start..self.pos);
                return;
            }
        }
        // What looks like one character can be several, such as a letter with an accent of its own.
        let end = self.chars[self.pos..].iter().take(10).position(|c| matches!(c, '\'' | '\n'));
        match end.filter(|end| *end > 0 && self.chars[self.pos + end] == '\'') {
            Some(end) => {
                self.pos += end + 1;
                let message = "this has several characters of Unicode, but a `char` is one. Use a text: \"...\"";
                self.error(message, start..self.pos);
            }
            None => self.error("a character literal must contain one character", start..self.pos),
        }
    }

    fn symbol(&mut self, c: char) {
        if let ',' | ')' | ']' | '}' = c {
            self.end_layout();
        }
        let start = self.pos;
        let (token, len) = match (c, self.peek_at(1)) {
            ('=', Some('>')) => (Token::FatArrow, 2),
            ('=', Some('=')) => (Token::EqEq, 2),
            ('-', Some('>')) => (Token::Arrow, 2),
            ('!', Some('=')) => (Token::NotEq, 2),
            ('<', Some('=')) => (Token::LessEq, 2),
            ('>', Some('=')) => (Token::GreaterEq, 2),
            ('&', Some('&')) => (Token::AndAnd, 2),
            ('|', Some('|')) => (Token::OrOr, 2),
            (':', Some(':')) => (Token::DoubleColon, 2),
            ('+', Some('=')) => (Token::AssignWith(BinaryOp::Add), 2),
            ('-', Some('=')) => (Token::AssignWith(BinaryOp::Sub), 2),
            ('*', Some('=')) => (Token::AssignWith(BinaryOp::Mul), 2),
            ('/', Some('=')) => (Token::AssignWith(BinaryOp::Div), 2),
            ('%', Some('=')) => (Token::AssignWith(BinaryOp::Rem), 2),
            ('(', _) => (Token::LParen, 1),
            (')', _) => (Token::RParen, 1),
            ('[', _) => (Token::LBracket, 1),
            (']', _) => (Token::RBracket, 1),
            ('{', _) => (Token::LBrace, 1),
            ('}', _) => (Token::RBrace, 1),
            (',', _) => (Token::Comma, 1),
            (':', _) => (Token::Colon, 1),
            ('|', _) => (Token::Pipe, 1),
            ('=', _) => (Token::Assign, 1),
            ('.', Some('.')) => (Token::DotDot, 2),
            ('.', _) => (Token::Dot, 1),
            ('&', _) => (Token::Amp, 1),
            ('+', _) => (Token::Plus, 1),
            ('-', _) => (Token::Minus, 1),
            ('*', _) => (Token::Star, 1),
            ('/', _) => (Token::Slash, 1),
            ('%', _) => (Token::Percent, 1),
            ('<', _) => (Token::Less, 1),
            ('>', _) => (Token::Greater, 1),
            ('?', _) => (Token::Question, 1),
            ('!', _) => (Token::Bang, 1),
            _ => {
                self.pos += 1;
                let advice = match c {
                    ';' => ". Lines end without one",
                    '“' | '”' | '„' => ". Texts are written with `\"`",
                    '‘' | '’' | '`' => ". Characters are written with `'`, and texts with `\"`",
                    '$' => ". A text with values in it is written `f\"{a} and {b}\"`",
                    '^' => ". Types are put together with `&`, as in `i32 & Add`. For the bits of numbers, there is `a.bitXor(b)`",
                    '~' => ". For the bits of a number, there is `a.bitNot()`",
                    '\u{a0}' => ". It looks like a space, but is one that does not break a line",
                    _ => "",
                };
                self.error(format!("`{}` has no meaning here{}", c, advice), start..self.pos);
                return;
            }
        };
        self.pos += len;
        let span = start..self.pos;
        match c {
            '(' | '[' | '{' => self.brackets.push((c, span.clone())),
            ')' | ']' | '}' => self.close_bracket(c, span.clone()),
            _ => {}
        }
        self.push(token, span);
    }

    fn close_bracket(&mut self, close: char, span: Span) {
        let closing = |bracket| match bracket {
            '(' => ')',
            '[' => ']',
            _ => '}',
        };
        let (open, open_span) = match self.brackets.pop() {
            Some(bracket) => bracket,
            None => {
                self.error(format!("`{}` has no matching opening bracket", close), span);
                return;
            }
        };
        let expected = closing(open);
        if close != expected {
            let message = format!("expected `{}`, found `{}`", expected, close);
            self.errors.push(Diagnostic::new(message, span).with_note(format!("this `{}` is still open", open), open_span));
            // Probably it is the one that is missing, and not another.
            if self.brackets.last().map_or(false, |(open, _)| closing(*open) == close) {
                self.brackets.pop();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tokens(source: &str) -> Vec<Token> {
        lex(source).unwrap().into_iter().map(|(t, _)| t).collect()
    }

    fn error(source: &str) -> (String, Span) {
        let error = lex(source).unwrap_err().remove(0);
        (error.message, error.span)
    }

    fn id(name: &str) -> Token {
        Token::Ident(name.to_string())
    }

    use Token::{Assign, Dedent, Dot, Eof, Float, Indent, Int, Minus, Newline, Plus, Str};

    #[test]
    fn numbers() {
        assert_eq!(
            tokens("3.14 1e3 2.5e-1 1_000 7"),
            vec![Float(3.14), Float(1000.0), Float(0.25), Int(1000), Int(7), Newline, Eof]
        );
        let with = |op| Token::AssignWith(op);
        assert_eq!(tokens("+=-=*=/=%===")[..6], [with(BinaryOp::Add), with(BinaryOp::Sub), with(BinaryOp::Mul), with(BinaryOp::Div), with(BinaryOp::Rem), Token::EqEq]);
        assert_eq!(tokens("1.abs"), vec![Int(1), Dot, id("abs"), Newline, Eof]);
        assert_eq!(tokens("0xfF_00 0b101 0o755 0xffffffffffffffff 0x1.abs")[..7], [Int(0xff00), Int(5), Int(0o755), Int(u64::MAX), Int(1), Dot, id("abs")]);
        // An `e` is a digit, and what stops the number otherwise.
        assert_eq!(tokens("0x1e-1")[..3], [Int(0x1e), Minus, Int(1)]);
        assert_eq!(error("0xfg"), ("`g` is no digit of a hexadecimal number".to_string(), 3..4));
        assert_eq!(error("0b102"), ("`2` is no digit of a binary number".to_string(), 4..5));
        assert_eq!(error("0o8").0, "`8` is no digit of an octal number");
        assert_eq!(error("0x_").0, "this hexadecimal number has no digits");
        assert_eq!(error("0XFF").0, "a hexadecimal number starts with a small letter. Write `0xFF`");
        assert!(error("0x1_0000_0000_0000_0000").0.starts_with("this number is too large"));
        assert_eq!(error("10x").0, "unexpected `x` after a number");
        assert_eq!(error("99999999999999999999").0, "this number is too large. The largest is that of an `u64`, 18446744073709551615");
    }

    #[test]
    fn strings_and_characters() {
        assert_eq!(tokens(r#""a\n\"b\u{e9}""#)[0], Str("a\n\"b\u{e9}".into()));
        assert_eq!(tokens(r"'x' '\''")[..2], [Token::Char('x'), Token::Char('\'')]);
        assert_eq!(tokens(r##""# not a comment""##)[0], Str("# not a comment".into()));
        assert_eq!(error("\"abc\ndef").0, "this text has no `\"` at its end. For one with several lines, use `\"\"\"`");
        let (message, span) = error(r#""a\qb""#);
        assert!(message.starts_with("there is no such escape sequence"));
        assert_eq!(span, 2..4);
        assert!(error("'ab'").0.contains("several characters"));
        // An `e` with an accent of its own.
        assert!(error("'e\u{301}'").0.contains("several characters"));
        assert!(error("''").0.contains("one character"));
        assert_eq!(tokens(r#""\x41\u{e9}""#)[..1], [Str("Aé".to_string())]);
        assert!(error(r#""\x80""#).0.contains("up to 7f"));
        assert!(error(r#""\u{d800}""#).0.contains("the number of a character"));
    }

    #[test]
    fn blocks() {
        assert_eq!(
            tokens("a\n    b\n        c\nd"),
            vec![
                id("a"), Newline, Indent, id("b"), Newline, Indent, id("c"), Newline, Dedent,
                Dedent, id("d"), Newline, Eof
            ]
        );
    }

    #[test]
    fn blank_and_comment_lines_do_not_affect_blocks() {
        assert_eq!(
            tokens("a # x\n\n# y\n    b\n\n  # z\n\n    c\n# end"),
            vec![id("a"), Newline, Indent, id("b"), Newline, id("c"), Newline, Dedent, Eof]
        );
    }

    #[test]
    fn first_line_sets_the_base_indentation() {
        assert_eq!(tokens("\n    a\n    b\n  "), vec![id("a"), Newline, id("b"), Newline, Eof]);
    }

    #[test]
    fn brackets_and_operators_continue_a_line() {
        assert!(!tokens("f(\n  a,\n      b\n)")[..6].contains(&Newline));
        assert_eq!(tokens("a +\n    b"), vec![id("a"), Plus, id("b"), Newline, Eof]);
        assert_eq!(tokens("a\n-b"), vec![id("a"), Newline, Minus, id("b"), Newline, Eof]);
        // A line that starts with one has to be indented more.
        assert_eq!(tokens("a\n  # b\n\n  -b\n  .c\nd"), vec![id("a"), Minus, id("b"), Dot, id("c"), Newline, id("d"), Newline, Eof]);
        assert_eq!(tokens("a\n  for b")[..3], [id("a"), Token::For, id("b")]);
        assert_eq!(tokens("a =\n  for b")[..3], [id("a"), Assign, Newline]);
        assert_eq!(tokens("a =\n  -b")[..4], [id("a"), Assign, Newline, Indent]);
        assert_eq!(tokens("a\n  | b")[..3], [id("a"), Newline, Indent]);
        // `=` starts a block instead.
        assert_eq!(tokens("a =\n  b")[..4], [id("a"), Assign, Newline, Indent]);
    }

    #[test]
    fn layout_errors() {
        assert!(error("a\n    b\n  c").0.contains("belongs to no block"));
        assert!(error("a\n\tb").0.contains("tabs"));
        assert_eq!(error("f(\n a"), ("this `(` is never closed".into(), 1..2));
        assert_eq!(error("(]").0, "expected `)`, found `]`");
        assert!(error("a)").0.contains("no matching"));
    }

    #[test]
    fn spans_count_characters() {
        let tokens = lex("\"é\" x").unwrap();
        assert_eq!(tokens[1].1, 4..5);
    }

    #[test]
    fn texts_have_values_in_them() {
        use Token::{Hole, HoleEnd, LBrace, RBrace, TextEnd, TextStart};
        let part = |text: &str| Token::TextPart(text.to_string());
        assert_eq!(tokens("f\"a{b}{{}}\\n\"")[..], [TextStart, part("a"), Hole, id("b"), HoleEnd, part("{}\n"), TextEnd, Newline, Eof]);
        assert_eq!(tokens("f\"\"")[..2], [TextStart, TextEnd]);
        // Braces, texts and other texts with values can be in a value.
        assert_eq!(tokens("f\"{ {} }\"")[..6], [TextStart, Hole, LBrace, RBrace, HoleEnd, TextEnd]);
        assert_eq!(tokens("f\"{\"}\"}\"")[..5], [TextStart, Hole, Str("}".to_string()), HoleEnd, TextEnd]);
        assert_eq!(tokens("f\"{f\"{a}\"}\"")[..8], [TextStart, Hole, TextStart, Hole, id("a"), HoleEnd, TextEnd, HoleEnd]);
        let format = |written: &str| match &tokens(&format!("f\"{{a:{}}}\"", written))[3] {
            Token::Format(format) => format.clone(),
            other => panic!("{:?}", other),
        };
        use crate::ast::{Digits, Side};
        let of = |digits, column| Format { digits, column };
        assert_eq!(format("<8"), of(Digits::AsTheyAre, Some((Side::Left, 8))));
        assert_eq!(format(">12.0"), of(Digits::After(0), Some((Side::Right, 12))));
        assert_eq!(format(".2"), of(Digits::After(2), None));
        assert_eq!(format("012"), of(Digits::Whole(12), None));
        // In brackets, a `:` belongs to the code.
        assert_eq!(tokens("f\"{(if a: b else: c):02}\"").iter().filter(|token| **token == Token::Colon).count(), 2);
        // Only an `f` alone
        assert_eq!(tokens("if\"{\"")[..2], [Token::If, Str("{".to_string())]);
        assert_eq!(lex("f\"é{b}\"").unwrap()[3], (id("b"), 4..5));
        // A line can go on after it, and it can go on in brackets.
        assert!(!tokens("a = f\"{b}\"\n    + c")[..].iter().take(8).any(|token| *token == Newline));
    }

    #[test]
    fn mistakes_in_texts_with_values() {
        for (source, message, span) in [
            ("a(f\"{b\")", "this `{` is never closed. A value in a text ends in its line", 4..5),
            ("a(f\"{b", "this `{` is never closed", 4..5),
            ("a(f\"b\n)", "this text has no `\"` at its end", 2..5),
            ("f\"a}\"", "this `}` belongs to no `{`", 3..4),
            ("f\"\\{a}\"", "For a brace in a text with an `f`, write `{{`", 2..4),
            ("f\"{ }\"", "there is no value in these braces", 2..5),
            ("f\"{a: b}\"", "after this `:`, there is no format", 4..5),
            ("f\"{if a: 1 else: 2}\"", "An `if` or `match` needs parentheses", 7..8),
            ("f\"{a:}\"", "after this `:`, there is no format", 4..5),
            ("f\"{a:8}\"", "Write `<8` for the left one, as for names, or `>8`", 5..6),
            ("f\"{a:>8.2f}\"", "a format has no letter at its end. Write `>8.2`", 5..10),
            ("f\"{a:>08}\"", "For whole numbers with zeros in front, write `02`", 5..8),
            ("f\"{a:.101}\"", "a number can have 0 to 100 digits after the point", 5..9),
            ("f\"{a:>8\"", "this `{` is never closed", 2..3),
            ("f\"{(a}\"", "expected `)`, found `}`", 5..6),
            ("f\"{a)}\"", "expected `}`, found `)`", 4..5),
            ("f\"{a # b}\"", "there cannot be a comment in a text", 5..6),
        ] {
            let errors = lex(source).unwrap_err();
            assert_eq!(errors.len(), 1, "{}: {:?}", source, errors);
            assert!(errors[0].message.contains(message), "{}: {:?}", source, errors);
            assert_eq!(errors[0].span, span, "{}", source);
        }
        // Whatever comes after that line is fine, also in deep ones.
        assert_eq!(lex("def a: String = g(f\"{b\")\ndef c: i32 = 1b").unwrap_err().len(), 2);
        assert_eq!(lex(&"f\"{".repeat(100000)).unwrap_err().len(), 1);
    }

    #[test]
    fn texts_with_several_lines() {
        let text = |source: &str| match &tokens(source)[..] {
            [Str(text), Newline, Eof] => text.clone(),
            other => panic!("{:?}", other),
        };
        // The indentation of the last line is left out, and so is its line break.
        assert_eq!(text("\"\"\"\n    a\n      \"b\" \n    \"\"\""), "a\n  \"b\" ");
        assert_eq!(text("\"\"\"\n    a\n\"\"\""), "    a");
        assert_eq!(text("\"\"\"  \n\n  a\n \n\n  \"\"\""), "\na\n\n");
        assert_eq!(text("\"\"\"\n  \"\"\""), "");
        assert_eq!(text("\"\"\"\r\n  a\\n\r\n\r\n  b\r\n  \"\"\""), "a\n\n\nb");
        // In one line, only a `"` is different.
        assert_eq!(text("\"\"\"a \"b\" # c\"\"\""), "a \"b\" # c");
        assert_eq!(text(r#""""\"""""#), "\"");
        assert_eq!(text("\"\"\"\"\"\""), "");
        // What comes after it belongs to the line where it starts.
        assert_eq!(tokens("a\n    \"\"\"\n  x\n  \"\"\"\nb")[..], [id("a"), Newline, Indent, Str("x".to_string()), Newline, Dedent, id("b"), Newline, Eof]);
        let part = |text: &str| Token::TextPart(text.to_string());
        use Token::{Hole, HoleEnd, TextEnd, TextStart};
        assert_eq!(
            tokens("f\"\"\"\n  {a}\n   {{\"\n  {b}\n  \"\"\"")[..],
            [TextStart, part(""), Hole, id("a"), HoleEnd, part("\n {\"\n"), Hole, id("b"), HoleEnd, part(""), TextEnd, Newline, Eof]
        );
    }

    #[test]
    fn texts_without_escapes() {
        assert_eq!(tokens(r#"r"\d\" + 1"#)[..3], [Str(r"\d\".to_string()), Plus, Int(1)]);
        assert_eq!(tokens("r\"\"\"\\\"a\"\"\"")[0], Str("\\\"a".to_string()));
        assert_eq!(tokens("r\"\"\"\n    \\n\n    \"\"\"")[0], Str("\\n".to_string()));
        use Token::{Hole, HoleEnd, TextEnd, TextStart};
        assert_eq!(tokens(r#"rf"\{a}""#)[..6], [TextStart, Token::TextPart("\\".to_string()), Hole, id("a"), HoleEnd, TextEnd]);
        assert_eq!(tokens("r + rf")[..3], [id("r"), Plus, id("rf")]);
    }

    #[test]
    fn mistakes_in_texts_with_several_lines() {
        for (source, message, span) in [
            ("a = \"\"\"\n  b\ndef c", "this text is never closed. It ends with a line that starts with `\"\"\"`", 4..7),
            ("a = \"\"\"\n  b\"\"\"\ndef c", "this text is never closed", 4..7),
            ("a = \"\"\"b\n  \"\"\"\nc", "One with several lines starts in the line after the `\"\"\"`", 4..8),
            ("\"\"\"\n  b\"\"\"\nc = \"\"\"\n  \"\"\"", "needs a line of its own", 7..10),
            ("\"\"\"\n    a\n  b\n c\n    \"\"\"", "this line is indented less than the `\"\"\"` at the end of the text", 10..12),
            ("f\"\"\"\n  {a\n  }\n  \"\"\" + 1b", "this `{` is never closed", 7..8),
            ("f\"\"\"\n  {a b: c}\n  d}'\n  \"\"\"\ne", "after this `:`, there is no format", 11..12),
            ("f\"{\"\"\"\n  a\n  \"\"\"}\"", "a text with several lines cannot be in the braces of another one", 3..6),
        ] {
            let errors = lex(source).unwrap_err();
            assert!(errors[0].message.contains(message), "{}: {:?}", source, errors);
            assert_eq!(errors[0].span, span, "{}", source);
            assert!(errors.len() == 1 || source.contains("= \"\"\"\n  \"") || source.starts_with("a = \"\"\"b") || source.starts_with("f\"{"), "{}: {:?}", source, errors);
        }
    }
}
