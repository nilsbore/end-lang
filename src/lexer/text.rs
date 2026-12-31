//! Texts: `"..."`, or `"""` for several lines. With an `r` in front, they have no escapes, and with an `f`, values in braces.

use super::{Lexer, Token};
use crate::ast::{Digits, Format, Side};
use crate::diagnostics::{Diagnostic, Span};

const MAX_TEXTS: usize = 50;

struct Text {
    /// The quotes at the start, and the letters in front of them.
    open: Span,
    is_raw: bool,
    has_values: bool,
    /// It is between `"""`. In a single line, that only means that it can have a `"`.
    is_long: bool,
    lines: Option<Lines>,
}

/// A text with several lines starts in the line after the first `"""`, and ends with the line before the last.
struct Lines {
    /// Where the last `"""` is.
    end: usize,
    /// How far that is indented, which is left out of all lines.
    indent: usize,
}

impl Lexer {
    /// Whether a text starts here, maybe with letters in front of it.
    pub(super) fn is_text(&self) -> bool {
        match (self.peek(), self.peek_at(1), self.peek_at(2)) {
            (Some('"'), ..) | (Some('f' | 'r'), Some('"'), _) => true,
            (Some('r'), Some('f'), quote) => quote == Some('"'),
            _ => false,
        }
    }

    pub(super) fn text(&mut self) {
        let start = self.pos;
        let is_raw = self.eat('r');
        let has_values = self.eat('f');
        let is_long = self.is_long_quote(self.pos);
        self.pos += if is_long { 3 } else { 1 };
        let mut text = Text { open: start..self.pos, is_raw, has_values, is_long, lines: None };
        if has_values {
            self.push(Token::TextStart, text.open.clone());
        }
        let brackets = self.brackets.len();
        self.texts += has_values as usize;
        let is_complete = self.find_lines(&mut text) && self.text_parts(&mut text);
        self.texts -= has_values as usize;
        // Nobody knows what belongs to the text after a mistake in it.
        if !is_complete {
            self.brackets.truncate(brackets);
            self.pos = text.lines.map_or(self.pos, |lines| lines.end + 3);
            self.skip_comment();
        }
    }

    fn eat(&mut self, c: char) -> bool {
        let found = self.peek() == Some(c);
        self.pos += found as usize;
        found
    }

    fn is_long_quote(&self, at: usize) -> bool {
        self.chars.get(at..at + 3) == Some(&['"'; 3])
    }

    /// Whether there is nothing in the rest of this line.
    fn is_blank(&self, at: usize) -> bool {
        self.chars[at..].iter().find(|c| !matches!(c, ' ' | '\t' | '\r')).map_or(true, |c| *c == '\n')
    }

    /// If the text has several lines, find its end, and check that all of them are indented enough. After this, only a number of spaces has
    /// to be left out of each. `false` after a mistake.
    fn find_lines(&mut self, text: &mut Text) -> bool {
        if self.texts > MAX_TEXTS {
            self.error("too many texts are in each other", text.open.clone());
            return false;
        }
        if !text.is_long || !self.is_blank(self.pos) {
            return true;
        }
        // Those with values count themselves.
        if self.texts > text.has_values as usize {
            self.error("a text with several lines cannot be in the braces of another one. Give it to a variable first", text.open.clone());
            return false;
        }
        let after_spaces = |start: usize| start + self.chars[start..].iter().take_while(|c| **c == ' ').count();
        // Up to the last line
        let mut starts = Vec::new();
        let breaks = (self.pos..self.chars.len()).filter(|at| self.chars[*at] == '\n');
        let last = breaks.map(|at| at + 1).find(|start| {
            let is_last = self.is_long_quote(after_spaces(*start));
            if !is_last {
                starts.push(*start);
            }
            is_last
        });
        let Some(last) = last else {
            self.error("this text is never closed. It ends with a line that starts with `\"\"\"`", text.open.clone());
            self.pos = self.after_long_quote().unwrap_or_else(|| self.next_definition());
            return false;
        };
        let end = after_spaces(last);
        let indent = end - last;
        // A `"""` in the middle of a line may be the end that was meant. Then the others belong to something else.
        let has_quote = |start: &&usize| (**start..).take_while(|at| self.chars[*at] != '\n').any(|at| self.is_long_quote(at));
        let own = starts.iter().take_while(|start| !has_quote(start));
        let uneven = own.copied().find(|start| after_spaces(*start) < start + indent && !self.is_blank(*start));
        if let Some(start) = uneven {
            let message = format!("this line is indented less than the `\"\"\"` at the end of the text, by which all lines are moved to the left. It needs at least {} spaces", indent);
            self.error(message, start..after_spaces(start).max(start + 1));
        }
        text.lines = Some(Lines { end, indent });
        true
    }

    /// Everything after the quotes at the start. `false` after a mistake that leaves open what belongs to the text.
    fn text_parts(&mut self, text: &mut Text) -> bool {
        // The spaces after the first `"""` belong to no line.
        if let Some(lines) = &text.lines {
            while self.peek() != Some('\n') {
                self.pos += 1;
            }
            let indent = lines.indent;
            self.pos += 1;
            self.skip_indent(indent);
        }
        let mut start = text.open.end;
        loop {
            let Some(part) = self.text_part(text) else { return false };
            let end = self.pos;
            let is_end = !text.has_values || self.peek() == Some('"');
            if is_end {
                self.pos += if text.is_long { 3 } else { 1 };
            }
            if !text.has_values {
                self.push(Token::Str(part), text.open.start..self.pos);
                return true;
            }
            if end > start {
                self.push(Token::TextPart(part), start..end);
            }
            if is_end {
                self.push(Token::TextEnd, end..self.pos);
                return true;
            }
            if !self.hole() {
                return false;
            }
            start = self.pos;
        }
    }

    /// Up to the next `{`, if there can be values, or the end of the text.
    fn text_part(&mut self, text: &mut Text) -> Option<String> {
        let mut part = String::new();
        loop {
            if text.lines.as_ref().map_or(false, |lines| lines.end == self.pos) {
                return Some(part);
            }
            match self.peek() {
                Some('"') if !text.is_long => return Some(part),
                Some('"') if self.is_long_quote(self.pos) => {
                    let Some(lines) = &mut text.lines else { return Some(part) };
                    lines.end = self.pos;
                    let message = "the `\"\"\"` after a text with several lines needs a line of its own. How far it is indented is left out of all lines";
                    let error = Diagnostic::new(message, self.pos..self.pos + 3);
                    self.errors.push(error.with_note("the text starts here", text.open.clone()));
                    return None;
                }
                Some(brace @ ('{' | '}')) if text.has_values => {
                    if self.peek_at(1) == Some(brace) {
                        self.pos += 2;
                        part.push(brace);
                    } else if brace == '{' {
                        return Some(part);
                    } else {
                        self.error("this `}` belongs to no `{`. For a brace in a text with an `f`, write `}}`", self.pos..self.pos + 1);
                        return None;
                    }
                }
                // Texts are the same with the line ends of Windows.
                Some('\r') if text.lines.is_some() && self.peek_at(1) == Some('\n') => self.pos += 1,
                None | Some('\n') => {
                    let Some(lines) = &text.lines else {
                        self.unfinished(text);
                        return None;
                    };
                    let (indent, end) = (lines.indent, lines.end);
                    self.pos += 1;
                    self.skip_indent(indent);
                    // The last line ends without a line break.
                    if self.pos != end {
                        part.push('\n');
                    }
                }
                Some('\\') if !text.is_raw => match self.peek_at(1) {
                    Some(brace @ ('{' | '}')) if text.has_values => {
                        self.error(format!("there is no such escape sequence. For a brace in a text with an `f`, write `{0}{0}`", brace), self.pos..self.pos + 2);
                        return None;
                    }
                    _ => part.extend(self.escaped()),
                },
                Some(c) => {
                    self.pos += 1;
                    part.push(c);
                }
            }
        }
    }

    /// At the start of a line. An empty one can have fewer spaces.
    fn skip_indent(&mut self, indent: usize) {
        self.pos += self.chars[self.pos..].iter().take(indent).take_while(|c| **c == ' ').count();
    }

    fn unfinished(&mut self, text: &Text) {
        let message = match text.is_long {
            true => "this text has no `\"\"\"` at its end. One with several lines starts in the line after the `\"\"\"`",
            false => "this text has no `\"` at its end. For one with several lines, use `\"\"\"`",
        };
        self.error(message, text.open.start..self.pos);
        if text.is_long {
            self.pos = self.after_long_quote().unwrap_or(self.pos);
        }
    }

    /// Behind the next `"""` in this definition.
    fn after_long_quote(&self) -> Option<usize> {
        (self.pos..self.next_definition()).find(|at| self.is_long_quote(*at)).map(|at| at + 3)
    }

    /// The end of the line before the next definition
    fn next_definition(&self) -> usize {
        let is_start = |at: &usize| {
            let rest = &self.chars[*at..];
            rest.starts_with(&['\n', 'd', 'e', 'f', ' ']) || rest.starts_with(&['\n', 'e', 'x', 'p', 'o', 'r', 't', ' '])
        };
        (self.pos..self.chars.len()).find(is_start).unwrap_or(self.chars.len())
    }

    /// A value in a text, with its braces. `false` after a mistake.
    fn hole(&mut self) -> bool {
        let open = self.pos..self.pos + 1;
        self.pos += 1;
        self.push(Token::Hole, open.clone());
        // Lines and blocks are off, as in all brackets.
        self.brackets.push(('{', open.clone()));
        let depth = self.brackets.len();
        let known = self.errors.len();
        let never_closed = "this `{` is never closed. A value in a text ends in its line. For a brace in the text, write `{{`";
        loop {
            let is_outside = self.brackets.len() == depth;
            match self.peek() {
                None | Some('\n') => {
                    self.error(never_closed, open);
                    return false;
                }
                Some(' ' | '\t' | '\r') => self.pos += 1,
                Some('#') => {
                    self.error("there cannot be a comment in a text. For a brace in front of it, write `{{`", self.pos..self.pos + 1);
                    return false;
                }
                Some('}') if is_outside => {
                    if matches!(self.tokens.last(), Some((Token::Hole, _))) {
                        self.error("there is no value in these braces. For braces in the text, write `{{}}`", open.start..self.pos + 1);
                        return false;
                    }
                    self.brackets.pop();
                    self.pos += 1;
                    self.push(Token::HoleEnd, self.pos - 1..self.pos);
                    return true;
                }
                Some(':') if is_outside => {
                    if !self.format() {
                        return false;
                    }
                }
                Some(c) => {
                    let is_short_text = c == '"' && !self.is_long_quote(self.pos);
                    self.token(c);
                    if self.errors.len() > known {
                        // This `"` was meant to be the end of the text.
                        if is_short_text && matches!(self.peek(), None | Some('\n')) {
                            self.errors.truncate(known);
                            self.error(never_closed, open);
                        }
                        return false;
                    }
                }
            }
        }
    }

    /// Everything between the `:` and the `}`. `false` after a mistake.
    fn format(&mut self) -> bool {
        let start = self.pos;
        let written: String = self.chars[start + 1..].iter().take_while(|c| !matches!(c, '}' | '"' | '\n')).collect();
        let end = start + 1 + written.chars().count();
        match read_format(&written) {
            // Without a `}` after it, that is what is missing.
            Ok(format) => {
                self.pos = end;
                self.push(Token::Format(format), start..end);
                true
            }
            Err(Some(message)) => {
                self.error(message, start + 1..end);
                false
            }
            // Probably it was not meant to be one.
            Err(None) => {
                let message = "after this `:`, there is no format such as `<8`, `>8`, `.2`, `>8.2` or `02`. \
                    An `if` or `match` needs parentheses, as in `{(if a: b else: c)}`, and a brace in the text is written `{{`";
                self.error(message, start..start + 1);
                false
            }
        }
    }

    /// One character of a string or character literal. `None` after reporting an error.
    pub(super) fn escaped(&mut self) -> Option<char> {
        let start = self.pos;
        let c = self.peek()?;
        self.pos += 1;
        if c != '\\' {
            return Some(c);
        }
        let escape = self.peek();
        if escape.map_or(false, |c| c != '\n') {
            self.pos += 1;
        }
        let value = match escape {
            Some('n') => Some('\n'),
            Some('t') => Some('\t'),
            Some('r') => Some('\r'),
            Some('0') => Some('\0'),
            Some(c @ ('\\' | '"' | '\'')) => Some(c),
            // Up to 7f, since a text has characters and not bytes.
            Some('x') => {
                let digits: String = self.chars[self.pos..].iter().take(2).filter(|c| c.is_ascii_hexdigit()).collect();
                self.pos += digits.len();
                u8::from_str_radix(&digits, 16).ok().filter(|code| digits.len() == 2 && *code < 128).map(char::from)
            }
            Some('u') if self.peek() == Some('{') => {
                self.pos += 1;
                let digits = self.take_while(|c| c.is_ascii_hexdigit());
                let closed = self.peek() == Some('}');
                self.pos += closed as usize;
                u32::from_str_radix(&digits, 16)
                    .ok()
                    .filter(|_| closed)
                    .and_then(char::from_u32)
            }
            _ => None,
        };
        if value.is_none() {
            let message = match escape {
                Some('u') => "expected the number of a character, as in `\\u{e9}`",
                Some('x') => "expected two digits up to 7f, as in `\\x41`. For others, use `\\u{...}`",
                _ => "there is no such escape sequence. Those are `\\n`, `\\t`, `\\r`, `\\0`, `\\\\`, `\\\"`, `\\'`, `\\x41` and `\\u{e9}`. For a `\\`, write two, or an `r` in front of the text",
            };
            self.error(message, start..self.pos);
        }
        value
    }
}

/// `<8`, `>8`, `.2`, `>8.2` or `02`. If there is a mistake that people from other languages make, the error says so.
fn read_format(written: &str) -> Result<Format, Option<String>> {
    let number = |text: &str| if text.starts_with('0') && text.len() > 1 { None } else { text.parse::<u32>().ok().filter(|n| *n <= i32::MAX as u32) };
    let side = match written.chars().next() {
        Some('<') => Some(Side::Left),
        Some('>') => Some(Side::Right),
        _ => None,
    };
    let rest = if side.is_some() { &written[1..] } else { written };
    let (width, after) = match rest.split_once('.') {
        Some((width, after)) => (width, Some(after)),
        None => (rest, None),
    };
    let is_number = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
    // `.2f` and `8d`
    let plain = written.trim_end_matches(|c: char| c.is_ascii_alphabetic());
    if plain.len() + 1 == written.len() && read_format(plain).is_ok() {
        return Err(Some(format!("a format has no letter at its end. Write `{}`", plain)));
    }
    let digits = match after {
        Some(after) if !is_number(after) => return Err(None),
        Some(after) => match number(after) {
            Some(count @ 0..=100) => Digits::After(count),
            _ => return Err(Some("a number can have 0 to 100 digits after the point".to_string())),
        },
        None => Digits::AsTheyAre,
    };
    match side {
        None if width.is_empty() && after.is_some() => Ok(Format { digits, column: None }),
        _ if !is_number(width) => Err(None),
        None => match (width.strip_prefix('0').and_then(number), after) {
            (Some(count @ 1..), None) => Ok(Format { digits: Digits::Whole(count), column: None }),
            // In Python, the side depends on the type.
            _ if !width.starts_with('0') => Err(Some(format!("a column needs a side. Write `<{0}` for the left one, as for names, or `>{0}` for the right one, as for numbers", written))),
            _ => Err(None),
        },
        Some(side) => match number(width) {
            Some(width @ 1..) => Ok(Format { digits, column: Some((side, width)) }),
            _ if width.starts_with('0') => Err(Some("a column has no zeros. For whole numbers with zeros in front, write `02`".to_string())),
            _ => Err(None),
        },
    }
}
