# Reads and writes rows of CSV. A field in quotes can contain commas, and `""` for a quote, but no line breaks.

# A quote was opened and never closed.
export def type BadQuotes = {field: i32}
def ToString^BadQuotes.toString(self: BadQuotes) -> String = "quotes of field " + self.field.toString() + " are not closed"

export def fields(line: String) -> Result[Vec[String], BadQuotes] =
    # Most rows have no quotes, and this is much faster
    if !line.contains("\""): return Ok(line.split(",").map(fn(field) => field.trim()))
    let found: given Vec[String] = []
    let field: given Vec[char] = []
    let quoted = false
    # A quote inside of quotes ends them, unless another one follows
    let after_quote = false
    for c in line.chars():
        if after_quote && c == '"':
            field.mut.push('"')
            quoted = true
            after_quote = false
        elif c == '"':
            after_quote = quoted
            quoted = !quoted
        elif c == ',' && !quoted:
            found.mut.push(fromChars(field).trim())
            field = []
            after_quote = false
        else:
            field.mut.push(c)
            after_quote = false
    if quoted: return Err({field = found.len() + 1})
    found.mut.push(fromChars(field).trim())
    Ok(found.give)

export def row(values: Vec[String]) -> String = join(values.map(fn(value) => quote(value)), ",")

def quote(value: String) -> String =
    if value.contains(",") || value.contains("\""): "\"" + join(value.split("\""), "\"\"") + "\""
    else: value
