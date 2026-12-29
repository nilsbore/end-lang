//! Source locations, error messages, and how they are printed.

use ariadne::{Color, Config, Label, Report, ReportKind};
use std::io::IsTerminal;
use std::ops::Range;

/// A range of character (not byte) offsets into a source file.
pub type Span = Range<usize>;
pub type Spanned<T> = (T, Span);

/// An error the user can act on.
#[derive(Clone, Debug, PartialEq)]
pub struct Diagnostic {
    /// What is wrong. More sentences say why, or what to do.
    pub message: String,
    pub span: Span,
    /// What is at the place, if that says more than the message.
    pub label: Option<String>,
    /// Other places that explain the error.
    pub notes: Vec<Note>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Note {
    pub message: String,
    pub span: Span,
    /// The index of the file, if it is not the one with the error. While types are checked, that is any module.
    pub file: Option<usize>,
}

impl Note {
    /// In the same file.
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Note { message: message.into(), span, file: None }
    }

    pub fn within(message: impl Into<String>, span: Span, module: usize) -> Self {
        Note { file: Some(module), ..Note::new(message, span) }
    }
}

impl Diagnostic {
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Diagnostic { message: message.into(), span, label: None, notes: Vec::new() }
    }

    pub fn with_label(mut self, label: impl Into<String>) -> Self {
        self.label = Some(label.into());
        self
    }

    pub fn with_note(mut self, message: impl Into<String>, span: Span) -> Self {
        self.notes.push(Note::new(message, span));
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ErrorFormat {
    /// The source line with the problem underlined.
    Pretty,
    /// `path:line:column: error: message`, for tools and tests.
    Short,
}

/// The path of a file, as it is shown, and its text.
pub type Shown<'a> = (String, &'a str);

/// Print a diagnostic to stderr. Its notes can be in one of the `files`.
pub fn report(diagnostic: &Diagnostic, path: &str, source: &str, files: &[Shown], format: ErrorFormat) {
    match format {
        ErrorFormat::Short => {
            let (line, column) = line_and_column(source, diagnostic.span.start);
            eprintln!("{}:{}:{}: error: {}", path, line, column, diagnostic.message);
        }
        ErrorFormat::Pretty => eprintln!("{}", drawn(diagnostic, path, source, files, std::io::stderr().is_terminal())),
    }
}

/// The lines around the places, with what is said about them.
pub fn drawn(diagnostic: &Diagnostic, path: &str, source: &str, files: &[Shown], color: bool) -> String {
    let chars: Vec<char> = source.chars().collect();
    let (problem, advice) = sentences(&diagnostic.message);
    let label = |message: &str, path: &str, place: Span, priority: i32, paint: Color| {
        let label = Label::new((path.to_string(), place)).with_priority(priority).with_message(message);
        if color { label.with_color(paint) } else { label }
    };
    // A place without a text would not be marked.
    let found = problem.starts_with("expected ").then(|| problem.split_once(", found ")).flatten();
    let here = match (&diagnostic.label, found) {
        (Some(label), _) => label.clone(),
        (None, Some((_, found))) if found.starts_with(['`', 'a']) => format!("this is {}", found),
        _ => "here".to_string(),
    };
    let place = on_one_line(&chars, &diagnostic.span);
    let mut labels = vec![((None, place.start), label(&here, path, place.clone(), 1, Color::Red))];
    let mut texts = vec![(path.to_string(), source.to_string())];
    for note in &diagnostic.notes {
        let (path, chars) = match note.file.map(|file| &files[file]) {
            None => (path, chars.clone()),
            Some((path, text)) => {
                if !texts.iter().any(|(other, _)| other == path) {
                    texts.push((path.clone(), text.to_string()));
                }
                (&path[..], text.chars().collect())
            }
        };
        let place = on_one_line(&chars, &note.span);
        labels.push(((note.file, place.start), label(&note.message, path, place, 0, Color::Yellow)));
    }
    // The file with the error comes first. Those of a file have to be in their order, or it would be drawn several times.
    labels.sort_by_key(|(at, _)| *at);
    let mut report = Report::build(ReportKind::Error, (path.to_string(), place))
        .with_config(Config::default().with_color(color))
        .with_message(problem)
        .with_labels(labels.into_iter().map(|(_, label)| label));
    if let Some(advice) = advice {
        report = report.with_help(advice);
    }
    let mut text = Vec::new();
    match report.finish().write(ariadne::sources(texts), &mut text) {
        Ok(()) => {
            let text = String::from_utf8_lossy(&text);
            text.lines().map(str::trim_end).collect::<Vec<_>>().join("\n") + "\n"
        }
        Err(_) => format!("{}: error: {}", path, diagnostic.message),
    }
}

/// The first sentence, and the others. A `.` in code does not end one.
pub fn sentences(message: &str) -> (&str, Option<&str>) {
    let mut is_code = false;
    for (at, c) in message.char_indices() {
        is_code ^= c == '`';
        if !is_code && message[at..].starts_with(". ") {
            return (&message[..at], Some(&message[at + 2..]));
        }
    }
    (message, None)
}

/// Something long, such as a block, is marked where it starts. Nothing, as at the end of a line, is one character.
fn on_one_line(chars: &[char], span: &Span) -> Span {
    let start = span.start.min(chars.len());
    let end = span.end.clamp(start, chars.len());
    let line = chars[start..end].iter().position(|c| *c == '\n').map_or(end, |length| start + length);
    start..line.max(start + 1).min(chars.len().max(start))
}

/// One-based line and column of a character offset.
pub fn line_and_column(source: &str, offset: usize) -> (usize, usize) {
    let mut line = 1;
    let mut column = 1;
    for c in source.chars().take(offset) {
        if c == '\n' {
            line += 1;
            column = 1;
        } else {
            column += 1;
        }
    }
    (line, column)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn errors_are_drawn() {
        let source = "def main() -> () =\n    let b = a.give\n    print(a)\n";
        let error = Diagnostic::new("`a` is used after it was moved. Use `a.share`. That is another owner", 48..49)
            .with_label("here is `a`")
            .with_note("moved here", 31..37);
        let text = drawn(&error, "a.end", source, &[], false);
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines[0], "Error: `a` is used after it was moved", "{}", text);
        for part in ["a.end:3:11", "let b = a.give", "moved here", "print(a)", "here is `a`", "Help: Use `a.share`. That is another owner"] {
            assert!(text.contains(part), "{}: {}", part, text);
        }
        assert!(text.lines().all(|line| line == line.trim_end()));
    }

    #[test]
    fn every_place_can_be_drawn() {
        for source in ["", "a", "a\n", "\n\n", "é𝒳\tb\n  日本", "a\r\nb\r\n"] {
            let length = source.chars().count();
            for start in 0..=length + 1 {
                for end in start..=length + 2 {
                    drawn(&Diagnostic::new("no", start..end).with_note("note", 0..end), "a", source, &[], false);
                    let mut error = Diagnostic::new("no", 0..1);
                    error.notes.push(Note::within("note", start..end, 0));
                    let text = drawn(&error, "a", "x", &[("b".to_string(), source)], false);
                    assert!(length == 0 || start >= length || text.contains("b:"), "{:?} {}..{}: {}", source, start, end, text);
                }
            }
        }
    }

    #[test]
    fn code_does_not_end_a_sentence() {
        assert_eq!(sentences("use `a. b`. Or not. Fine"), ("use `a. b`", Some("Or not. Fine")));
        assert_eq!(sentences("only one"), ("only one", None));
    }
}
