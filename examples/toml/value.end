# What a TOML file contains, and how to read it.

export def type Date = {year: i32, month: i32, day: i32}
export def type Time = {hour: i32, minute: i32, second: i32, nanosecond: i32}

export def type Value =
    | Text(String)
    | Integer(i64)
    | Float(f64)
    | Boolean(bool)
    # With minutes from UTC
    | Moment(Date, Time, i32)
    | LocalDateTime(Date, Time)
    | LocalDate(Date)
    | LocalTime(Time)
    | List(Vec[Value])
    | Table(Map[String, Value])

export def type Missing = {path: String, message: String}
export def type WrongType = {path: String, message: String}
def ToString^Missing.toString(self: Missing) -> String = self.message
def ToString^WrongType.toString(self: WrongType) -> String = self.message

# A part of a document, which knows where it is, so that errors can say it.
export def type Part = {value: Value, path: String}

export def Value.root(self: Value) -> Part = {value = self.share, path = ""}

def Part.inside(self: Part, key: String) -> String = if self.path.isEmpty(): key
else: self.path + "." + key

# What is in a table with this key.
export def Part.get(self: Part, key: String) -> Result[Part, Missing | WrongType] =
    let path = self.inside(key)
    match self.value:
    | Table(entries) =>
        match entries.get(key):
        | Some(value) => Ok({value = value.share, path = path})
        | None => Err(Missing(path = path, message = path + " is missing"))
    | _ => Err(self.wrong("a table"))

# The same, for something that does not have to be there.
export def Part.find(self: Part, key: String) -> Result[Option[Part], WrongType] = match self.get(key):
    | Ok(part) => Ok(Some(part.give))
    | Err(Missing) => Ok(None)
    | Err(wrong) => Err(wrong)

def Part.wrong(self: Part, expected: String) -> WrongType =
    let name = if self.path.isEmpty(): "the document"
    else: self.path
    {path = self.path, message = name + " should be " + expected + ", but is " + self.value.kind()}

export def Part.text(self: Part) -> Result[String, WrongType] = match self.value:
    | Text(text) => Ok(text)
    | _ => Err(self.wrong("a text"))

export def Part.integer(self: Part) -> Result[i64, WrongType] = match self.value:
    | Integer(n) => Ok(n)
    | _ => Err(self.wrong("an integer"))

# Integers are fine as well.
export def Part.number(self: Part) -> Result[f64, WrongType] = match self.value:
    | Float(x) => Ok(x)
    | Integer(n) => Ok(f64(n))
    | _ => Err(self.wrong("a number"))

export def Part.boolean(self: Part) -> Result[bool, WrongType] = match self.value:
    | Boolean(b) => Ok(b)
    | _ => Err(self.wrong("true or false"))

export def Part.list(self: Part) -> Result[Vec[Part], WrongType] = match self.value:
    | List(items) =>
        let parts: given Vec[Part] = []
        for item in items: parts.mut.push({value = item.share, path = self.path + "[" + parts.len().toString() + "]"})
        Ok(parts)
    | _ => Err(self.wrong("a list"))

# The entries of a table, in the order of the file.
export def Part.entries(self: Part) -> Result[Vec[(String, Part)], WrongType] = match self.value:
    | Table(entries) =>
        let parts: given Vec[(String, Part)] = []
        for (key, value) in entries: parts.mut.push((key, {value = value.share, path = self.inside(key)}))
        Ok(parts)
    | _ => Err(self.wrong("a table"))

export def Value.kind(self: Value) -> String = match self:
    | Text(_) => "a text"
    | Integer(_) => "an integer"
    | Float(_) => "a number"
    | Boolean(_) => "true or false"
    | Moment(_, _, _) => "a date and time"
    | LocalDateTime(_, _) => "a date and time"
    | LocalDate(_) => "a date"
    | LocalTime(_) => "a time"
    | List(_) => "a list"
    | Table(_) => "a table"

def padded(n: i32, width: i32) -> String =
    let text = n.toString()
    "0".repeat(width - text.len()) + text

def ToString^Date.toString(self: Date) -> String =
    padded(self.year, 4) + "-" + padded(self.month, 2) + "-" + padded(self.day, 2)

def ToString^Time.toString(self: Time) -> String =
    let whole = padded(self.hour, 2) + ":" + padded(self.minute, 2) + ":" + padded(self.second, 2)
    let fraction = padded(self.nanosecond, 9)
    while fraction.endsWith("0"): fraction = fraction.slice(0, fraction.len() - 1)
    if fraction.isEmpty(): whole else: whole + "." + fraction

export def offsetText(minutes: i32) -> String =
    if minutes == 0: return "Z"
    let size = if minutes < 0: -minutes else: minutes
    (if minutes < 0: "-" else: "+") + padded(size / 60, 2) + ":" + padded(size % 60, 2)
