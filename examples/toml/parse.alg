# Reads TOML 1.1, https://toml.io/en/v1.1.0
from value import Value, Date, Time
from scalar import scalar

export def type TomlError = {line: i32, column: i32, message: String}
def ToString^TomlError.toString(self: TomlError) -> String =
    "line " + self.line.toString() + ", column " + self.column.toString() + ": " + self.message

# How a table came to be decides what can be added to it later.
def type Origin =
    # `[a.b]` also makes an `a`, which can still get a header of its own
    | Implied
    | Header
    # `a.b = 1` makes an `a` that nothing else can define
    | Dotted

def Equal^Origin.equals(a: Origin, b: Origin) -> bool = match (a, b):
    | (Implied, Implied) => true
    | (Header, Header) => true
    | (Dotted, Dotted) => true
    | _ => false

def type Branch = {entries: Map[String, Node], origin: Origin}

def type Node =
    # Complete, also if it is a list or table that was written as a value
    | Leaf(Value)
    | Tree(Branch)
    # `[[a]]`
    | Group(Vec[Branch])

def branch(origin: Origin) -> Branch = {entries = Map.new(), origin = origin}

export def parseToml(text: String) -> Result[Value, TomlError] =
    let parser = Parser(text = text, chars = text.chars(), depth = 0)
    let root = branch(Header)
    # The table that keys go into
    let current: given Vec[String] = []
    while true:
        parser.mut.skip_lines()?
        match parser.chars.peek():
        | None => return Ok(finished(root.give))
        | Some('[') =>
            let start = parser.chars.offset()
            parser.depth = 0
            parser.chars.mut.next()
            let is_group = parser.mut.eat('[')
            let path = parser.mut.key()?
            parser.mut.expect(']')?
            if is_group:
                # Without a space between them
                parser.mut.expect_here(']')?
            parser.mut.end_of_line()?
            add_header(root.mut, path, 0, is_group).mapErr(fn(message) => parser.error_at(start, message))?
            current = path.give
            parser.depth = current.len()
        | Some(_) =>
            let start = parser.chars.offset()
            let path = parser.mut.key()?
            parser.mut.expect('=')?
            parser.mut.skip_spaces()
            let value = parser.mut.value_in(path.len())?
            parser.mut.end_of_line()?
            add_to(root.mut, current, 0, path, value.give).mapErr(fn(message) => parser.error_at(start, message))?
    Ok(finished(root.give))

# Building the document

def add_header(table: mut Branch, path: Vec[String], at: i32, is_group: bool) -> Result[(), String] =
    let name = path[at]
    let is_last = at == path.len() - 1
    if !table.entries.contains(name):
        table.entries[name] = if !is_last: Tree(branch(Implied))
        elif is_group: Group([])
        else: Tree(branch(Implied))
    match table.entries[name].mut:
    | Leaf(_) => Err(shown(path, at) + " has a value already")
    | Tree(inner) =>
        if !is_last: return add_header(inner.mut, path, at + 1, is_group)
        if is_group: return Err(shown(path, at) + " is a table already, and not a list of tables")
        if inner.origin != Implied: return Err(shown(path, at) + " is defined twice")
        inner.origin = Header
        Ok(())
    | Group(all) =>
        if is_last:
            if !is_group: return Err(shown(path, at) + " is a list of tables, so it needs [[...]]")
            all.mut.push(branch(Header))
            return Ok(())
        let last = all.len() - 1
        add_header(all[last].mut, path, at + 1, is_group)

# Goes to the current table first, where everything is allowed.
def add_to(table: mut Branch, current: Vec[String], at: i32, path: Vec[String], value: given Value) -> Result[(), String] =
    if at == current.len(): return add_value(table.mut, path, 0, value.give)
    match table.entries[current[at]].mut:
    | Tree(inner) => add_to(inner.mut, current, at + 1, path, value.give)
    | Group(all) =>
        let last = all.len() - 1
        add_to(all[last].mut, current, at + 1, path, value.give)
    | Leaf(_) => panic("the current table exists")

def add_value(table: mut Branch, path: Vec[String], at: i32, value: given Value) -> Result[(), String] =
    let name = path[at]
    let is_known = table.entries.contains(name)
    if at == path.len() - 1:
        if is_known: return Err(shown(path, at) + " is defined twice")
        table.entries[name] = Leaf(value.give)
        return Ok(())
    if !is_known: table.entries[name] = Tree(branch(Dotted))
    match table.entries[name].mut:
    | Tree(inner) =>
        if inner.origin != Dotted: return Err(shown(path, at) + " has a header, so nothing can be added to it here")
        add_value(inner.mut, path, at + 1, value.give)
    | Leaf(_) => Err(shown(path, at) + " has a value already")
    | Group(_) => Err(shown(path, at) + " is a list of tables already")

def shown(path: Vec[String], last: i32) -> String = "`" + join(path.slice(0, last + 1), ".") + "`"

def finished(table: given Branch) -> Value =
    let entries: given Map[String, Value] = Map.new()
    for (name, node) in table.entries:
        entries[name] = match node:
            | Leaf(value) => value.share
            | Tree(inner) => finished(inner.share)
            | Group(all) => List(all.map(fn(inner) => finished(inner.share)))
    Table(entries)

# Reading the text

# `depth` says how many tables and lists are around the current position.
def type Parser = {text: String, chars: Chars, depth: i32}

# Every level needs some of the stack, and a text from somewhere else must not be able to use it up.
def most_levels: i32 = 200

def Parser.check_depth(self: Parser, more: i32) -> Result[(), TomlError] =
    if self.depth + more <= most_levels: Ok(())
    else: Err(self.error("more than " + most_levels.toString() + " tables and lists inside each other"))

def Parser.error(self: Parser, message: String) -> TomlError = self.error_at(self.chars.offset(), message)

def Parser.error_at(self: Parser, at: i32, message: String) -> TomlError =
    let before = self.text.slice(0, at).split("\n")
    {line = before.len(), column = before[before.len() - 1].graphemes().count() + 1, message = message}

# What comes next, for messages.
def Parser.next_shown(self: Parser) -> String = match self.chars.peek():
    | None => "the end of the file"
    | Some('\n') => "the end of the line"
    | Some('\r') => "the end of the line"
    | Some(c) => "`" + c.toString() + "`"

def Parser.eat(self: mut Parser, expected: char) -> bool = match self.chars.peek():
    | Some(c) =>
        if c != expected: return false
        self.chars.mut.next()
        true
    | None => false

def Parser.expect_here(self: mut Parser, expected: char) -> Result[(), TomlError] =
    if self.mut.eat(expected): Ok(())
    else: Err(self.error("expected `" + expected.toString() + "`, found " + self.next_shown()))

def Parser.expect(self: mut Parser, expected: char) -> Result[(), TomlError] =
    self.mut.skip_spaces()
    self.mut.expect_here(expected)

def Parser.skip_spaces(self: mut Parser) -> () =
    while self.mut.eat(' ') || self.mut.eat('\t'): pass

# A line break, if there is one. A `\r` alone is not.
def Parser.line_break(self: mut Parser) -> bool =
    if self.mut.eat('\n'): return true
    let ahead = self.chars
    if ahead.mut.next() == Some('\r') && ahead.mut.next() == Some('\n'):
        self.chars = ahead
        return true
    false

def Parser.comment(self: mut Parser) -> Result[(), TomlError] =
    if !self.mut.eat('#'): return Ok(())
    while true:
        match self.chars.peek():
        | None => return Ok(())
        | Some('\n') => return Ok(())
        | Some('\r') =>
            let ahead = self.copy()
            if ahead.mut.line_break(): return Ok(())
            return Err(self.error("a comment cannot have a `\\r` without a `\\n`"))
        | Some(c) =>
            if is_forbidden(c): return Err(self.error("a comment cannot have control characters"))
            self.chars.mut.next()
    Ok(())

def Parser.copy(self: Parser) -> Parser = {text = self.text, chars = self.chars, depth = self.depth}

def Parser.end_of_line(self: mut Parser) -> Result[(), TomlError] =
    self.mut.skip_spaces()
    self.mut.comment()?
    if self.chars.peek().isNone() || self.mut.line_break(): Ok(())
    else: Err(self.error("expected the end of the line, found " + self.next_shown()))

# Spaces, line breaks and comments.
def Parser.skip_lines(self: mut Parser) -> Result[(), TomlError] =
    while true:
        self.mut.skip_spaces()
        self.mut.comment()?
        if !self.mut.line_break(): return Ok(())
    Ok(())

def is_forbidden(c: char) -> bool = c < ' ' && c != '\t' || c == '\x7f'

def is_bare(c: char) -> bool = c.isAscii() && c.isAlphanumeric() || c == '_' || c == '-'

# Keys

def Parser.key(self: mut Parser) -> Result[Vec[String], TomlError] =
    let parts: given Vec[String] = []
    while true:
        self.mut.skip_spaces()
        parts.mut.push(match self.chars.peek():
            | Some('"') =>
                if self.mut.eat_quotes('"'): return Err(self.error("a key cannot have several lines"))
                self.chars.mut.next()
                self.mut.basic(false)?
            | Some('\'') =>
                if self.mut.eat_quotes('\''): return Err(self.error("a key cannot have several lines"))
                self.chars.mut.next()
                self.mut.literal(false)?
            | _ => self.mut.while_(fn(c) => is_bare(c)))
        let last = parts[parts.len() - 1]
        # Only one in quotes can be empty
        if last.isEmpty() && !self.is_after_quote(): return Err(self.error("expected a key, found " + self.next_shown()))
        self.check_depth(parts.len())?
        self.mut.skip_spaces()
        if !self.mut.eat('.'): return Ok(parts)
    Ok(parts)

def Parser.is_after_quote(self: Parser) -> bool =
    let at = self.chars.offset()
    let before = self.text.get(at - 1, at)
    before == Some("\"") || before == Some("'")

def Parser.while_(self: mut Parser, test: (char) -> bool) -> String =
    let start = self.chars.offset()
    while self.chars.peek().map(test).or(false): self.chars.mut.next()
    self.text.slice(start, self.chars.offset())

# Values

# A value that is this many levels further inside.
def Parser.value_in(self: mut Parser, levels: i32) -> Result[Value, TomlError] =
    self.check_depth(levels)?
    self.depth = self.depth + levels
    let value = self.mut.value()?
    self.depth = self.depth - levels
    Ok(value)

def Parser.value(self: mut Parser) -> Result[Value, TomlError] = match self.chars.peek():
    | Some('"') =>
        if self.mut.eat_quotes('"'): return Ok(Text(self.mut.basic(true)?))
        self.chars.mut.next()
        Ok(Text(self.mut.basic(false)?))
    | Some('\'') =>
        if self.mut.eat_quotes('\''): return Ok(Text(self.mut.literal(true)?))
        self.chars.mut.next()
        Ok(Text(self.mut.literal(false)?))
    | Some('[') => self.mut.list()
    | Some('{') => self.mut.inline_table()
    | _ =>
        let start = self.chars.offset()
        let word = self.mut.while_(fn(c) => is_bare(c) || c == '+' || c == '.' || c == ':')
        if word.isEmpty(): return Err(self.error("expected a value, found " + self.next_shown()))
        # A date and a time can have a space between them
        let ahead = self.chars
        if word.len() == 10 && word.get(4, 5) == Some("-") && ahead.mut.next() == Some(' ')
            && ahead.peek().map(fn(c) => c.isDigit()).or(false):
            self.chars = ahead
            word = word + "T" + self.mut.while_(fn(c) => is_bare(c) || c == '+' || c == '.' || c == ':')
        scalar(word).mapErr(fn(message) => self.error_at(start, message))

def Parser.list(self: mut Parser) -> Result[Value, TomlError] =
    self.mut.expect_here('[')?
    let items: given Vec[Value] = []
    while true:
        self.mut.skip_lines()?
        if self.mut.eat(']'): return Ok(List(items))
        items.mut.push(self.mut.value_in(1)?)
        self.mut.skip_lines()?
        if !self.mut.eat(','):
            if self.mut.eat(']'): return Ok(List(items))
            return Err(self.error("expected `,` or `]`, found " + self.next_shown()))
    Ok(List(items))

def Parser.inline_table(self: mut Parser) -> Result[Value, TomlError] =
    self.mut.expect_here('{')?
    let table = branch(Header)
    while true:
        self.mut.skip_lines()?
        if self.mut.eat('}'): return Ok(finished(table.give))
        let start = self.chars.offset()
        let path = self.mut.key()?
        self.mut.expect('=')?
        self.mut.skip_spaces()
        let value = self.mut.value_in(path.len())?
        add_value(table.mut, path, 0, value.give).mapErr(fn(message) => self.error_at(start, message))?
        self.mut.skip_lines()?
        if !self.mut.eat(','):
            if self.mut.eat('}'): return Ok(finished(table.give))
            return Err(self.error("expected `,` or `}`, found " + self.next_shown()))
    Ok(finished(table.give))

# Texts

# Three quotes, which start a text with several lines.
def Parser.eat_quotes(self: mut Parser, quote: char) -> bool =
    let ahead = self.chars
    for _ in range(0, 3):
        if ahead.mut.next() != Some(quote): return false
    self.chars = ahead
    true

# The end of a text with several lines, which can have one or two quotes directly before it.
def Parser.last_quotes(self: mut Parser, quote: char) -> Option[String] =
    let ahead = self.chars
    let count = 0
    while count < 5 && ahead.peek() == Some(quote):
        ahead.mut.next()
        count = count + 1
    if count < 3: return None
    self.chars = ahead
    Some(quote.toString().repeat(count - 3))

# After the first quote.
def Parser.literal(self: mut Parser, has_lines: bool) -> Result[String, TomlError] =
    if has_lines: self.mut.line_break()
    let start = self.chars.offset()
    while true:
        let end = self.chars.offset()
        match self.chars.peek():
        | Some('\'') =>
            if !has_lines:
                self.chars.mut.next()
                return Ok(self.text.slice(start, end))
            match self.mut.last_quotes('\''):
            | Some(quotes) => return Ok(self.text.slice(start, end) + quotes)
            | None => self.chars.mut.next()
        | _ => self.mut.text_char(has_lines)?
    Ok("")

# After the first quote, with escapes.
def Parser.basic(self: mut Parser, has_lines: bool) -> Result[String, TomlError] =
    if has_lines: self.mut.line_break()
    let parts: given Vec[String] = []
    # The part since the last escape
    let start = self.chars.offset()
    while true:
        let end = self.chars.offset()
        match self.chars.peek():
        | Some('"') =>
            if !has_lines:
                self.chars.mut.next()
                parts.mut.push(self.text.slice(start, end))
                return Ok(join(parts, ""))
            match self.mut.last_quotes('"'):
            | Some(quotes) =>
                parts.mut.push(self.text.slice(start, end) + quotes)
                return Ok(join(parts, ""))
            | None => self.chars.mut.next()
        | Some('\\') =>
            parts.mut.push(self.text.slice(start, end))
            self.chars.mut.next()
            if has_lines && self.mut.continues(): pass
            else: parts.mut.push(self.mut.escape()?)
            start = self.chars.offset()
        | _ => self.mut.text_char(has_lines)?
    Ok("")

# A character that is not special, or a line break.
def Parser.text_char(self: mut Parser, has_lines: bool) -> Result[(), TomlError] = match self.chars.peek():
    | None => Err(self.error("this text has no end"))
    | Some(c) =>
        if has_lines && self.mut.line_break(): return Ok(())
        if c == '\n' || c == '\r': return Err(self.error("this text has no end in its line"))
        if is_forbidden(c): return Err(self.error("a text cannot have control characters. Use an escape such as `\\u0000`"))
        self.chars.mut.next()
        Ok(())

# A `\` at the end of a line leaves out everything up to the next character.
def Parser.continues(self: mut Parser) -> bool =
    let ahead = self.copy()
    ahead.mut.skip_spaces()
    if !ahead.mut.line_break(): return false
    while true:
        ahead.mut.skip_spaces()
        if !ahead.mut.line_break():
            self.chars = ahead.chars
            return true
    true

def Parser.escape(self: mut Parser) -> Result[String, TomlError] =
    let error = self.error("unknown escape, as " + self.next_shown() + " after a `\\`")
    Ok(match self.chars.mut.next():
        | Some('b') => "\x08"
        | Some('t') => "\t"
        | Some('n') => "\n"
        | Some('f') => "\x0c"
        | Some('r') => "\r"
        | Some('e') => "\x1b"
        | Some('"') => "\""
        | Some('\\') => "\\"
        | Some('x') => self.mut.code(2)?
        | Some('u') => self.mut.code(4)?
        | Some('U') => self.mut.code(8)?
        | _ => return Err(error))

def Parser.code(self: mut Parser, length: i32) -> Result[String, TomlError] =
    let error = self.error("expected the number of a character, with " + length.toString() + " hexadecimal digits")
    let code = u32(0)
    for _ in range(0, length):
        let digit = hexDigit(self.chars.mut.next().okOr(error)?).okOr(error)?
        # Too large for a character, but not yet for the type
        if code > 1114111: return Err(error)
        code = code * 16 + digit
    Ok(toChar(code).okOr(error)?.toString())

export def hexDigit(c: char) -> Option[u32] =
    if c >= '0' && c <= '9': Some(u32(c) - 48)
    elif c >= 'a' && c <= 'f': Some(u32(c) - 87)
    elif c >= 'A' && c <= 'F': Some(u32(c) - 55)
    else: None
