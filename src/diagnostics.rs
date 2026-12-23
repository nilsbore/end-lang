//! Source locations, error messages, and how they are printed.

use ariadne::{Color, Config, Label, Report, ReportKind, Source};
use std::io::IsTerminal;
use std::ops::Range;

/// A range of character (not byte) offsets into a source file.
pub type Span = Range<usize>;
pub type Spanned<T> = (T, Span);

/// An error the user can act on.
#[derive(Clone, Debug, PartialEq)]
pub struct Diagnostic {
    pub message: String,
    pub span: Span,
    /// Another place that explains the error.
    pub note: Option<Spanned<String>>,
}

impl Diagnostic {
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Diagnostic {
            message: message.into(),
            span,
            note: None,
        }
    }

    pub fn with_note(mut self, message: impl Into<String>, span: Span) -> Self {
        self.note = Some((message.into(), span));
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

/// Print a diagnostic to stderr.
pub fn report(diagnostic: &Diagnostic, path: &str, source: &str, format: ErrorFormat) {
    match format {
        ErrorFormat::Short => {
            let (line, column) = line_and_column(source, diagnostic.span.start);
            eprintln!("{}:{}:{}: error: {}", path, line, column, diagnostic.message);
        }
        ErrorFormat::Pretty => {
            let color = std::io::stderr().is_terminal();
            let mut label = Label::new((path, diagnostic.span.clone())).with_message("here");
            if color {
                label = label.with_color(Color::Red);
            }
            let mut report = Report::build(ReportKind::Error, path, diagnostic.span.start)
                .with_config(Config::default().with_color(color))
                .with_message(&diagnostic.message)
                .with_label(label);
            if let Some((message, span)) = &diagnostic.note {
                let mut label = Label::new((path, span.clone())).with_message(message);
                if color {
                    label = label.with_color(Color::Yellow);
                }
                report = report.with_label(label);
            }
            let result = report.finish().eprint((path, Source::from(source)));
            if result.is_err() {
                eprintln!("{}: error: {}", path, diagnostic.message);
            }
        }
    }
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
