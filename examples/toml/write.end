# Writes documents, as TOML again or as JSON.
from value import Value, Date, Time, offsetText

export def toToml(document: Value) -> String =
    let lines: given Vec[String] = []
    write_table(document, [], lines.mut)
    join(lines, "\n") + (if lines.isEmpty(): "" else: "\n")

# First the entries of the table itself, since everything after a header belongs to that.
def write_table(table: Value, path: Vec[String], lines: mut Vec[String]) -> () = match table:
    | Table(entries) =>
        for (key, value) in entries:
            if !has_header(value): lines.mut.push(keyText(key) + " = " + inline(value))
        for (key, value) in entries:
            if has_header(value):
                let inner: given Vec[String] = path.share
                inner.mut.push(keyText(key))
                match value:
                | List(items) =>
                    for item in items:
                        header("[[" + join(inner, ".") + "]]", lines.mut)
                        write_table(item, inner, lines.mut)
                | _ =>
                    header("[" + join(inner, ".") + "]", lines.mut)
                    write_table(value, inner, lines.mut)
    | _ => panic("only a table can be a document")

def header(text: String, lines: mut Vec[String]) -> () =
    if !lines.isEmpty(): lines.mut.push("")
    lines.mut.push(text)

def has_header(value: Value) -> bool = match value:
    | Table(_) => true
    | List(items) => !items.isEmpty() && items.all(fn(item) => match item:
        | Table(_) => true
        | _ => false)
    | _ => false

def keyText(key: String) -> String =
    let is_bare = !key.isEmpty() && key.chars().all(fn(c) => c.isAscii() && c.isAlphanumeric() || c == '_' || c == '-')
    if is_bare: key else: quoted(key)

def inline(value: Value) -> String = match value:
    | Text(text) => quoted(text)
    | Float(x) => floatText(x)
    | List(items) => "[" + join(items.map(fn(item) => inline(item)), ", ") + "]"
    | Table(entries) =>
        let parts: given Vec[String] = []
        for (key, value) in entries: parts.mut.push(keyText(key) + " = " + inline(value))
        if parts.isEmpty(): "{}" else: "{ " + join(parts, ", ") + " }"
    | other => plain(other)

# Everything that is written in the same way in both formats.
def plain(value: Value) -> String = match value:
    | Integer(n) => n.toString()
    | Boolean(b) => b.toString()
    | Moment(date, time, offset) => date.toString() + "T" + time.toString() + offsetText(offset)
    | LocalDateTime(date, time) => date.toString() + "T" + time.toString()
    | LocalDate(date) => date.toString()
    | LocalTime(time) => time.toString()
    | _ => panic("this has parts")

def floatText(x: f64) -> String = x.toString()

# With escapes that both formats have.
def quoted(text: String) -> String =
    "\"" + join(text.chars().map(fn(c) => match c:
        | '"' => "\\\""
        | '\\' => "\\\\"
        | '\n' => "\\n"
        | '\r' => "\\r"
        | '\t' => "\\t"
        | _ => if c < ' ' || c == '\x7f': "\\u00" + hex(u32(c) / 16) + hex(u32(c) % 16) else: c.toString()), "") + "\""

def hex(digit: u32) -> String = "0123456789abcdef".slice(i32(digit), i32(digit) + 1)

# As the tests of TOML want it, with a type for each value: https://github.com/toml-lang/toml-test
export def toTaggedJson(value: Value) -> String =
    let tagged = fn(kind: String, text: String) => "{\"type\": \"" + kind + "\", \"value\": " + quoted(text) + "}"
    match value:
    | Table(entries) =>
        let parts: given Vec[String] = []
        for (key, value) in entries: parts.mut.push(quoted(key) + ": " + toTaggedJson(value))
        "{" + join(parts, ", ") + "}"
    | List(items) => "[" + join(items.map(fn(item) => toTaggedJson(item)), ", ") + "]"
    | Text(text) => tagged("string", text)
    | Integer(_) => tagged("integer", plain(value))
    | Float(x) => tagged("float", floatText(x))
    | Boolean(_) => tagged("bool", plain(value))
    | Moment(_, _, _) => tagged("datetime", plain(value))
    | LocalDateTime(_, _) => tagged("datetime-local", plain(value))
    | LocalDate(_) => tagged("date-local", plain(value))
    | LocalTime(_) => tagged("time-local", plain(value))
