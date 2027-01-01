//! `dacapo format`: gives every program the same layout. Where lines end is up to whoever writes them. Indentation, spaces
//! and empty lines are not.
//!
//! This only looks at tokens. The result has to have the same ones, with the same comments, so it means the same.

use crate::ast::PartsKind;
use crate::diagnostics::{Diagnostic, Spanned};
use crate::lexer::{lex, Token};
use crate::parser;

const STEP: usize = 4;

/// A line with code or a comment.
struct Line {
    /// How many spaces it has now.
    indent: usize,
    /// Empty lines before it.
    is_apart: bool,
    /// The tokens, as indices.
    tokens: std::ops::Range<usize>,
    comment: Option<String>,
    /// Where the comment is now.
    column: usize,
}

/// What the indentation of a line depends on.
enum Around {
    /// An indented block, with this indentation.
    Block(usize),
    /// Between brackets, which were opened in a line with this indentation. Then the old and new ones of the lines in there that can have
    /// others below them, since an arm or `else` belongs to what is in its column.
    Brackets(usize, Vec<(usize, usize)>),
}

fn is_layout(token: &Token) -> bool {
    matches!(token, Token::Newline | Token::Indent | Token::Dedent | Token::Eof)
}

/// The program in its final layout, or its syntax errors.
pub fn format(source: &str) -> Result<String, Vec<Diagnostic>> {
    // Whoever has files with the line ends of Windows keeps them.
    if source.contains("\r\n") {
        let formatted = format(&source.replace("\r\n", "\n")).map(|text| text.replace('\n', "\r\n"));
        // Places are those of the file as it is.
        return formatted.or_else(|errors| Err(parser::parse_program(source).err().unwrap_or(errors)));
    }
    parser::parse_program(source)?;
    let tokens = lex(source)?;
    let result = Formatter { chars: source.chars().collect(), tokens }.run();
    let is_same = |other: &[Spanned<Token>]| {
        let plain = |tokens: &[Spanned<Token>]| tokens.iter().map(|(token, _)| token.clone()).collect::<Vec<_>>();
        lex(source).map_or(false, |tokens| plain(&tokens) == plain(other))
    };
    match lex(&result) {
        Ok(other) if is_same(&other) && shape(source) == shape(&result) && comments(source, &lex(source)?) == comments(&result, &other) => Ok(result),
        _ => Err(vec![Diagnostic::new("the formatter would change what this means, which is a bug in it. Nothing was changed", 0..0)]),
    }
}

/// The program without its places. Inside of brackets, columns can have a meaning that tokens do not show.
fn shape(source: &str) -> String {
    let shown = parser::parse_program(source).map_or(String::new(), |program| format!("{:?}", program));
    let mut result = String::with_capacity(shown.len() / 2);
    let mut rest = &shown[..];
    while let Some(at) = rest.find("..") {
        let is_digit = |c: char| c.is_ascii_digit();
        let start = rest[..at].trim_end_matches(is_digit);
        result += start;
        rest = rest[at + 2..].trim_start_matches(is_digit);
    }
    result + rest
}

/// Without the spaces at their ends.
fn comments(source: &str, tokens: &[Spanned<Token>]) -> Vec<String> {
    let chars = source.chars().collect();
    let formatter = Formatter { chars, tokens: tokens.to_vec() };
    formatter.lines().into_iter().filter_map(|line| line.comment).collect()
}

struct Formatter {
    chars: Vec<char>,
    tokens: Vec<Spanned<Token>>,
}

impl Formatter {
    /// Without those in a text.
    fn line_ends(&self) -> Vec<usize> {
        let mut next = 0;
        let is_end = |at: &usize| {
            while self.tokens.get(next).map_or(false, |(_, span)| span.end <= *at) {
                next += 1;
            }
            *at == self.chars.len() || self.chars[*at] == '\n' && self.tokens.get(next).map_or(true, |(_, span)| *at < span.start || is_layout(&self.tokens[next].0))
        };
        (0..=self.chars.len()).filter(is_end).collect()
    }

    /// A token as it is written. The lines of a text move as far as the line where it starts, so that nothing changes in it.
    fn written(&self, at: usize, before: usize, after: usize) -> String {
        let (token, span) = &self.tokens[at];
        let text: String = self.chars[span.clone()].iter().collect();
        if !text.contains('\n') {
            return text;
        }
        let quote = match token {
            Token::Str(_) => span.end - 3,
            // Other texts can be in the values of this one.
            _ => {
                let mut depth = 0;
                let is_end = |(token, _): &&Spanned<Token>| {
                    depth += (*token == Token::TextStart) as usize;
                    let is_end = *token == Token::TextEnd && depth == 0;
                    depth -= (*token == Token::TextEnd && depth > 0) as usize;
                    is_end
                };
                self.tokens[at..].iter().find(is_end).map_or(span.end, |(_, span)| span.start)
            }
        };
        let old = self.chars[..quote].iter().rev().take_while(|c| **c == ' ').count();
        let new = (old + after).saturating_sub(before);
        let mut lines = text.split('\n');
        let first = lines.next().unwrap_or_default();
        // What is directly after the first `"""` is not a part of it.
        let is_start = matches!(token, Token::Str(_)) || self.tokens[at - 1].0 == Token::TextStart;
        let mut result = if is_start { first.trim_end() } else { first }.to_string();
        for line in lines {
            let spaces = line.chars().take(old).take_while(|c| *c == ' ').count();
            result.push('\n');
            if spaces == old || line.len() > spaces {
                result.extend(std::iter::repeat(' ').take(new));
            }
            result += &line[spaces..];
        }
        result
    }

    fn lines(&self) -> Vec<Line> {
        let mut lines = Vec::new();
        let mut next = 0;
        let mut start = 0;
        let mut is_apart = false;
        for end in self.line_ends() {
            let text = &self.chars[start..end];
            let first = next;
            // Those that only say something about layout are at the start of the next one.
            let mut code_end = start;
            while next < self.tokens.len() {
                let (token, span) = &self.tokens[next];
                if span.start >= end && !(is_layout(token) && span.start == end && end == self.chars.len()) {
                    break;
                }
                if !is_layout(token) {
                    code_end = span.end;
                }
                next += 1;
            }
            let comment = self.chars[code_end..end].iter().position(|c| *c == '#').map(|at| code_end + at);
            if code_end == start && comment.is_none() {
                is_apart = true;
            } else {
                lines.push(Line {
                    indent: text.iter().take_while(|c| **c == ' ').count(),
                    is_apart: std::mem::take(&mut is_apart),
                    tokens: first..next,
                    comment: comment.map(|at| self.chars[at..end].iter().collect::<String>().trim_end().to_string()),
                    // In the last line, if there is a text with several.
                    column: comment.map_or(0, |at| self.chars[start..at].iter().rev().take_while(|c| **c != '\n').count()),
                });
            }
            // Nothing is lost if an empty line had something about layout.
            if code_end == start && comment.is_none() {
                next = first;
            }
            start = end + 1;
        }
        lines
    }

    fn run(&self) -> String {
        let lines = self.lines();
        // The start of each new line, its code, and if it only has a comment.
        let mut code: Vec<(usize, String)> = Vec::new();
        let mut around = vec![Around::Block(0)];
        // The old and the new indentation of the blocks around, for comments.
        let mut levels: Vec<(usize, usize)> = vec![(0, 0)];
        // Of the line that a statement starts in, and of the current one.
        let (mut first, mut current) = (0, 0);
        // Everything about layout between the lines belongs to the next one with code.
        let mut seen = 0;
        let mut waiting: Vec<usize> = Vec::new();
        for (index, line) in lines.iter().enumerate() {
            let real: Vec<usize> = line.tokens.clone().filter(|at| !is_layout(&self.tokens[*at].0)).collect();
            let Some(&start) = real.first() else {
                waiting.push(index);
                code.push((0, String::new()));
                continue;
            };
            let before = levels.clone();
            let mut is_new = index == 0 || code.iter().all(|(_, text)| text.is_empty());
            for at in seen..start {
                self.layout(at, &mut around, first, current);
                is_new = true;
            }
            let token = &self.tokens[start].0;
            let is_closing = matches!(token, Token::RParen | Token::RBracket | Token::RBrace);
            let indent = match around.last_mut().expect("the program is around everything") {
                Around::Block(indent) if is_new => *indent,
                Around::Block(_) => first + STEP,
                Around::Brackets(outside, _) if is_closing => *outside,
                Around::Brackets(outside, levels) => {
                    let is_part = matches!(token, Token::Pipe | Token::If | Token::Elif | Token::Else | Token::Match);
                    let is_inside = start > 0 && self.tokens[start - 1].0 == Token::Colon;
                    levels.retain(|(old, _)| *old <= line.indent);
                    let new = match levels.last() {
                        None => *outside + STEP,
                        Some((old, new)) if *old == line.indent || !(is_part || is_inside) => *new,
                        Some((_, new)) => new + STEP,
                    };
                    levels.push((line.indent, new));
                    new
                }
            };
            if is_new && matches!(around.last(), Some(Around::Block(_))) {
                first = indent;
            }
            current = indent;
            levels.retain(|(old, new)| *old < line.indent && *new < indent);
            levels.push((line.indent, indent));
            // A comment belongs to the code before or after it, which its old indentation says.
            for comment in waiting.drain(..) {
                let old = lines[comment].indent;
                let known = before.iter().copied().chain([(line.indent, indent)]).filter(|(level, _)| *level <= old);
                let inside = if is_closing { indent + STEP } else { indent };
                code[comment].0 = match around.last() {
                    Some(Around::Block(_)) => known.max().map_or(indent, |(_, new)| new),
                    _ => inside,
                };
            }

            let mut text = String::new();
            for (position, at) in real.iter().enumerate() {
                if position > 0 {
                    // A block in brackets can end in the middle of a line.
                    for layout in real[position - 1] + 1..*at {
                        self.layout(layout, &mut around, first, current);
                    }
                    if self.has_space(real[position - 1], *at) {
                        text.push(' ');
                    }
                }
                text += &self.written(*at, line.indent, indent);
                match &self.tokens[*at].0 {
                    Token::LParen | Token::LBracket | Token::LBrace => around.push(Around::Brackets(current, Vec::new())),
                    Token::RParen | Token::RBracket | Token::RBrace => drop(around.pop()),
                    _ => {}
                }
            }
            seen = real[real.len() - 1] + 1;
            code.push((indent, text));
        }
        // After all code.
        for comment in waiting {
            let known = levels.iter().filter(|(level, _)| *level <= lines[comment].indent);
            code[comment].0 = known.max_by_key(|(level, _)| *level).map_or(0, |(_, new)| *new);
        }
        self.print(&lines, &code)
    }

    /// Follow the start or end of a block.
    fn layout(&self, at: usize, around: &mut Vec<Around>, first: usize, current: usize) {
        match self.tokens[at].0 {
            Token::Indent => around.push(match around.last() {
                Some(Around::Brackets(..)) => Around::Block(current + STEP),
                _ => Around::Block(first + STEP),
            }),
            Token::Dedent => drop(around.pop()),
            _ => {}
        }
    }

    fn print(&self, lines: &[Line], code: &[(usize, String)]) -> String {
        let mut result = String::new();
        let width = |index: usize| match code[index].1.rsplit_once('\n') {
            Some((_, last)) => last.chars().count(),
            None => code[index].0 + code[index].1.chars().count(),
        };
        let has_both = |index: usize| lines[index].comment.is_some() && !code[index].1.is_empty();
        let mut column = 0;
        for (index, line) in lines.iter().enumerate() {
            if line.is_apart && index > 0 {
                result.push('\n');
            }
            let (indent, text) = &code[index];
            result.extend(std::iter::repeat(' ').take(*indent));
            result += text;
            if let Some(comment) = &line.comment {
                if has_both(index) {
                    // Comments below each other stay like that.
                    let is_same = |other: usize| has_both(other) && lines[other].column == line.column;
                    if index == 0 || line.is_apart || !is_same(index - 1) {
                        let rest = (index + 1..lines.len()).take_while(|other| is_same(*other) && !lines[*other].is_apart);
                        column = rest.map(width).fold(width(index), usize::max) + 2;
                    }
                    result.extend(std::iter::repeat(' ').take(column - width(index)));
                }
                result += comment;
            }
            result.push('\n');
        }
        result
    }

    /// Whether a token is a value or name, also `mut` in `x.mut`.
    fn is_value(&self, at: usize) -> bool {
        let is_member = at > 0 && self.tokens[at - 1].0 == Token::Dot;
        is_member
            || matches!(
                self.tokens[at].0,
                Token::Ident(_)
                    | Token::Wildcard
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
                    | Token::BoolType
                    | Token::IntType
                    | Token::NatType
                    | Token::RealType
                    | Token::CharType
                    | Token::StrType
            )
    }

    /// Whether there is a space between two tokens in the same line.
    /// Whether this is at the start of a bound, as in `for T: fields (A & B)`, or after a `&`.
    fn is_bound(&self, at: usize) -> bool {
        let before = |count: usize| at.checked_sub(count).map(|at| &self.tokens[at].0);
        match before(1) {
            Some(Token::Amp) => true,
            Some(Token::Colon) => matches!((before(2), before(3)), (Some(Token::Ident(_)), Some(Token::For | Token::Comma))),
            _ => false,
        }
    }

    fn has_space(&self, left: usize, right: usize) -> bool {
        let is_unary = |at: usize| match self.tokens[at].0 {
            // At the start of a statement as well.
            Token::Minus => at == 0 || !self.is_value(at - 1),
            // Both of `**order`
            Token::Star => at > 0 && !self.is_value(at - 1),
            _ => false,
        };
        match (&self.tokens[left].0, &self.tokens[right].0) {
            // `{{` would be a brace in the text.
            (Token::Hole, Token::LBrace) => true,
            (Token::TextStart | Token::TextPart(_) | Token::Hole | Token::HoleEnd, _) => false,
            (_, Token::HoleEnd | Token::Format(_)) => false,
            (Token::LParen | Token::LBracket | Token::LBrace, _) => false,
            (_, Token::RParen | Token::RBracket | Token::RBrace | Token::Comma | Token::Colon | Token::Question) => false,
            (Token::Dot | Token::DotDot | Token::DoubleColon, _) | (_, Token::Dot | Token::DotDot | Token::DoubleColon) => false,
            (Token::Minus | Token::Star, _) if is_unary(left) => false,
            (Token::Ident(word), Token::LParen) if PartsKind::from_word(word).is_some() && self.is_bound(left) => true,
            (Token::Fn, Token::LParen) => false,
            // `ref[a] T`
            (Token::Ref | Token::Mut | Token::Given, Token::LBracket) => false,
            (_, Token::LParen | Token::LBracket) => !self.is_value(left),
            _ => true,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::format;

    #[track_caller]
    fn becomes(source: &str, expected: &str) {
        assert_eq!(format(source).unwrap(), expected);
        assert_eq!(format(expected).unwrap(), expected);
    }

    #[test]
    fn line_ends_of_windows_stay() {
        becomes("def f() -> i32  =\r\n  1 # one\r\n", "def f() -> i32 =\r\n    1  # one\r\n");
        // The place of a mistake is that in the file.
        let place = |source: &str| format(source).unwrap_err()[0].span.clone();
        assert_eq!(place("\r\n\r\ndef 1\r\n"), 8..9);
    }

    #[test]
    fn spaces_are_where_they_should_be() {
        becomes(
            "def f( a:i32 ,b : Vec[ i32 ] )->i32=- a+b [0]*( -1 )- -a\n",
            "def f(a: i32, b: Vec[i32]) -> i32 = -a + b[0] * (-1) - -a\n",
        );
        becomes(
            "def f(a:i32,* b:T)->i32 for T:tuple  type=g( * b,a*2, ** c )\ndef g( ** b:T)->i32 for T:fields (A&B)=1\n",
            "def f(a: i32, *b: T) -> i32 for T: tuple type = g(*b, a * 2, **c)\ndef g(**b: T) -> i32 for T: fields (A & B) = 1\n",
        );
        becomes(
            "def f(a: T) -> i32 for T: variants( A&B) = match a:\n  const   for v in T.variants:\n    | v( * a )=>1\n",
            "def f(a: T) -> i32 for T: variants (A & B) = match a:\n    const for v in T.variants:\n        | v(*a) => 1\n",
        );
        becomes(
            "def f()->T for T:fields A=T( const  for a :F in T.fields :a=F.b( ) )\n",
            "def f() -> T for T: fields A = T(const for a: F in T.fields: a = F.b())\n",
        );
        becomes(
            "def f()->T=g([ * a,b * c, * d ],( * a ,1),(const for x in b :x *2))\n",
            "def f() -> T = g([*a, b * c, *d], (*a, 1), (const for x in b: x * 2))\n",
        );
        becomes(
            "def f()->T=\n  const  let n:i32=1\n  const n=n+1\n  const if n>1:g( n )\n  else :  h()\n",
            "def f() -> T =\n    const let n: i32 = 1\n    const n = n + 1\n    const if n > 1: g(n)\n    else: h()\n",
        );
        becomes(
            "def type P={ x : i32,private y:{ z:i32 } }\ndef type E=|A|B( i32,(i32,i32) )",
            "def type P = {x: i32, private y: {z: i32}}\ndef type E = | A | B(i32, (i32, i32))\n",
        );
        becomes(
            "def ( Show&P ) . show(self:ref P)->ref [self] String=if not self.a and x<-1:f (x) . y?else:( a, )",
            "def (Show & P).show(self: ref P) -> ref[self] String = if not self.a and x < -1: f(x).y? else: (a,)\n",
        );
        becomes(
            "def f(g:mut (i32)->(),h:(mut T)->())->() for T:type=h (x . mut )",
            "def f(g: mut (i32) -> (), h: (mut T) -> ()) -> () for T: type = h(x.mut)\n",
        );
        becomes("def a: i32 = f(fn ( x )=>x , fn y=>y , [ [1],[] ])", "def a: i32 = f(fn(x) => x, fn y => y, [[1], []])\n");
        becomes("def f() -> P = g( * * a,x = b*c , ** d . give)", "def f() -> P = g(**a, x = b * c, **d.give)\n");
        becomes("def f() -> P = { a ,b . give,c={ d } }", "def f() -> P = {a, b.give, c = {d}}\n");
        becomes(
            "def f() -> i32 = match a:\n    |{ b,c=1 }=>b\n    | D( {b} )=>fn( {b} )=>b",
            "def f() -> i32 = match a:\n    | {b, c = 1} => b\n    | D({b}) => fn({b}) => b\n",
        );
        becomes("def f() -> i32 =\n  let (a,Some (b))=c  else :return -1\n", "def f() -> i32 =\n    let (a, Some(b)) = c else: return -1\n");
        becomes("def f() -> () = if let A (x)=a and let ( b,_ )=c :g()", "def f() -> () = if let A(x) = a and let (b, _) = c: g()\n");
        becomes("def f() -> P = { ** a,x=1 }", "def f() -> P = {**a, x = 1}\n");
        becomes("def f() -> i32 =\n    a()\n    -1\n", "def f() -> i32 =\n    a()\n    -1\n");
        becomes("def f() -> i32 =\n    a\n      -1\n", "def f() -> i32 =\n    a\n        - 1\n");
        // How a number or text is written stays the same.
        becomes("def a: (f64, String) = (1_000.50,\"a  b\\u{e9}\")", "def a: (f64, String) = (1_000.50, \"a  b\\u{e9}\")\n");
        becomes("def a: String = f\"a  {b+ c}{d ( 1,2 )}  {{ { {e=1} . e }\\n{-f}\" +g", "def a: String = f\"a  {b + c}{d(1, 2)}  {{ { {e = 1}.e}\\n{-f}\" + g\n");
        becomes("def a: i32 = f\"{ f\"{ a }\" }\" .len( )", "def a: i32 = f\"{f\"{a}\"}\".len()\n");
        becomes("def a: String = f\"{ b+c :>8.2}{ (if d :1 else :2) :02}\"", "def a: String = f\"{b + c:>8.2}{(if d: 1 else: 2):02}\"\n");
        becomes("def f() -> i32 = match a:\n    |1|A( 2|3 )if b>1=>1\n    |_=>2", "def f() -> i32 = match a:\n    | 1 | A(2 | 3) if b > 1 => 1\n    | _ => 2\n");
        // The lines of a text move with the one where it starts.
        becomes(
            "def f() -> () =\n  g( \"\"\"\n     a  # b\n\n    \t\n      c\n     \"\"\" ,1 )# d\n  h()  # e\n",
            "def f() -> () =\n    g(\"\"\"\n       a  # b\n\n       \t\n        c\n       \"\"\", 1)  # d\n    h()  # e\n",
        );
        becomes(
            "def a: String =\n        f\"\"\"   \n  { b+c }  \n    {f\"{ d}\"}\n  \"\"\"\n",
            "def a: String =\n    f\"\"\"\n{b + c}  \n  {f\"{d}\"}\n\"\"\"\n",
        );
        becomes("export  from  a . b   import C ,d", "export from a.b import C, d\n");
    }

    #[test]
    fn blocks_and_brackets_are_indented_by_four() {
        becomes(
            "def f(x: i32) -> i32 =\n  let y = [\n        1,\n   2\n     ]\n  match x:\n  | 1 =>\n     let z = 2\n     z\n  | _ =>\n       if x > 2:\n         3\n       else: 4\n",
            "def f(x: i32) -> i32 =\n    let y = [\n        1,\n        2\n    ]\n    match x:\n    | 1 =>\n        let z = 2\n        z\n    | _ =>\n        if x > 2:\n            3\n        else: 4\n",
        );
        // Functions without a name have blocks between brackets.
        becomes(
            "def f() -> () =\n  a(1, b([c, fn(x) =>\n     let y = x\n     y, match x:\n       | 1 =>\n         2\n       | _ => 3,\n     d\n   ]))\n  e()\n",
            "def f() -> () =\n    a(1, b([c, fn(x) =>\n        let y = x\n        y, match x:\n        | 1 =>\n            2\n        | _ => 3,\n        d\n    ]))\n    e()\n",
        );
        // In brackets, an arm or `else` belongs to what is in its column.
        becomes(
            "def f() -> () = g(match a:\n  | A => match b:\n      | B => 1\n      | C => 2\n  | D => h(\n     if x:\n       if y: 1\n     else: 2))\n",
            "def f() -> () = g(match a:\n    | A => match b:\n        | B => 1\n        | C => 2\n    | D => h(\n        if x:\n            if y: 1\n        else: 2))\n",
        );
        // Lines that go on
        becomes(
            "def f(a: i32,\n      b: i32)\n   -> i32 = a\n  + b\n            .c()\n",
            "def f(a: i32,\n    b: i32)\n    -> i32 = a\n    + b\n    .c()\n",
        );
    }

    #[test]
    fn comments_stay_where_they_belong() {
        becomes(
            "\n\n#  one  \n\n\n\ndef f() -> () =\n  # in it\n  a()   # x\n  bcd() # y\n  e() # z\n  # at the end of f\n# about g\ndef g() -> () =\n   if a:\n      b\n      # in the if\n   # in g\n   c\n     # last\n\n\n",
            "#  one\n\ndef f() -> () =\n    # in it\n    a()    # x\n    bcd()  # y\n    e()  # z\n    # at the end of f\n# about g\ndef g() -> () =\n    if a:\n        b\n        # in the if\n    # in g\n    c\n    # last\n",
        );
        becomes("def a: Vec[i32] = [\n  # first\n  1, # one\n  # last\n]", "def a: Vec[i32] = [\n    # first\n    1,  # one\n    # last\n]\n");
        becomes("# only this", "# only this\n");
    }

    fn programs(directory: &std::path::Path, found: &mut Vec<(String, String)>) {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                programs(&path, found);
            } else if path.extension().map_or(false, |extension| extension == "end") {
                found.push((path.display().to_string(), std::fs::read_to_string(&path).unwrap()));
            }
        }
    }

    /// Whatever the layout of a program was, the result is the same, and `format` checks that it means the same.
    #[test]
    fn every_program_has_one_layout() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut all = Vec::new();
        ["src", "examples", "tests"].iter().for_each(|directory| programs(&root.join(directory), &mut all));
        let mut seed = 1u64;
        let mut random = |limit: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % limit
        };
        // Where comments are aligned depends on where they were.
        let plain = |text: &str| {
            let lines = text.lines().map(|line| match line.split_once(" # ") {
                Some((code, comment)) if !code.trim().is_empty() => format!("{}  # {}", code.trim_end(), comment),
                _ => line.to_string(),
            });
            lines.collect::<Vec<_>>().join("\n")
        };
        let mut count = 0;
        for (name, text) in &all {
            if crate::parser::parse_program(text).is_err() {
                continue;
            }
            count += 1;
            let expected = format(text).unwrap_or_else(|errors| panic!("{}: {:?}", name, errors));
            assert_eq!(format(&expected).unwrap(), expected, "{}", name);
            // Spaces mean something in the lines of a text.
            if text.contains("\"\"\"") {
                continue;
            }
            for step in [1, 2, 3, 7] {
                let mut other = String::new();
                for line in expected.lines() {
                    let code = line.trim_start();
                    other.extend(std::iter::repeat(' ').take((line.len() - code.len()) / 4 * step));
                    if code.contains(['"', '#', '\'']) {
                        other += code;
                    } else {
                        code.chars().for_each(|c| {
                            other.push(c);
                            other.extend((c == ' ').then_some(" ".repeat(random(3) as usize)));
                        });
                    }
                    other += &" ".repeat(random(3) as usize);
                    other += if line.is_empty() && random(2) == 0 { "\n  \n\n" } else { "\n" };
                }
                let found = format(&other).unwrap_or_else(|errors| panic!("{} with {}: {:?}\n{}", name, step, errors, other));
                assert_eq!(plain(&found), plain(&expected), "{} with {}", name, step);
            }
        }
        assert!(count > 100, "{}", count);
    }

    #[test]
    fn mistakes_are_reported() {
        assert!(format("def f( = 1").is_err());
        assert!(format("def a: i32 = (").is_err());
        assert_eq!(format("").unwrap(), "");
    }
}
