# Numbers, dates and times, which are words without quotes.
from value import Value, Date, Time
from parse import hexDigit

export def scalar(word: String) -> Result[Value, String] =
    match word:
    | "true" => return Ok(Boolean(true))
    | "false" => return Ok(Boolean(false))
    | "inf" => return Ok(Float(infinity))
    | "+inf" => return Ok(Float(infinity))
    | "-inf" => return Ok(Float(-infinity))
    | "nan" => return Ok(Float(infinity - infinity))
    | "+nan" => return Ok(Float(infinity - infinity))
    | "-nan" => return Ok(Float(infinity - infinity))
    | _ => pass
    if word.get(4, 5) == Some("-") && all_digits(word.slice(0, 4)): return date_time(word)
    if word.get(2, 3) == Some(":"): return Ok(LocalTime(time(word)?))
    let is_number = word.chars().peek().map(fn(c) => c.isDigit() || c == '+' || c == '-').or(false)
    if !is_number: return Err("`" + word + "` is not a value. A text needs quotes")
    number(word)

def infinity: f64 = 1.0 / 0.0

def all_digits(text: String) -> bool = !text.isEmpty() && text.chars().all(fn(c) => c.isDigit())

# Numbers

def number(word: String) -> Result[Value, String] =
    for (prefix, base) in [("0x", 16), ("0o", 8), ("0b", 2)]:
        match word.stripPrefix(prefix):
        | Some(digits) => return in_base(digits, i64(base)).map(fn(n) => Integer(n))
        | None => pass
    let invalid = "`" + word + "` is not a number"
    let unsigned = word.stripPrefix("+").or(word.stripPrefix("-").or(word))
    let (mantissa, exponent) = match unsigned.replace("E", "e").splitOnce("e"):
        | Some((mantissa, exponent)) => (mantissa, Some(exponent))
        | None => (unsigned, None)
    let (whole, fraction) = match mantissa.splitOnce("."):
        | Some((whole, fraction)) => (whole, Some(fraction))
        | None => (mantissa, None)
    let digits = without_underscores(whole).okOr(invalid)?
    if digits.len() > 1 && digits.startsWith("0"): return Err(invalid + ", since it starts with a 0")
    let sign = if word.startsWith("-"): "-" else: ""
    if fraction.isNone() && exponent.isNone():
        return match (sign + digits).toInt():
            | Some(n) => Ok(Integer(n))
            | None => Err("`" + word + "` does not fit into 64 bits")
    let text = sign + digits
    match fraction:
    | Some(fraction) => text = text + "." + without_underscores(fraction).okOr(invalid)?
    | None => pass
    match exponent:
    | Some(exponent) =>
        let size = exponent.stripPrefix("+").or(exponent.stripPrefix("-").or(exponent))
        text = text + "e" + (if exponent.startsWith("-"): "-" else: "") + without_underscores(size).okOr(invalid)?
    | None => pass
    Ok(Float(text.toFloat().okOr(invalid)?))

# Digits with single underscores between them.
def without_underscores(text: String) -> Option[String] =
    for part in text.split("_"):
        if !all_digits(part): return None
    Some(text.replace("_", ""))

def in_base(text: String, base: i64) -> Result[i64, String] =
    let invalid = "`" + text + "` is not a number in base " + base.toString()
    let n = i64(0)
    for part in text.split("_"):
        if part.isEmpty(): return Err(invalid)
        for c in part.chars():
            let digit = i64(hexDigit(c).okOr(invalid)?)
            if digit >= base: return Err(invalid)
            if n > (9223372036854775807 - digit) / base: return Err("`" + text + "` does not fit into 64 bits")
            n = n * base + digit
    Ok(n)

# Dates and times

def date_time(word: String) -> Result[Value, String] =
    let day = date(word.get(0, 10).okOr("`" + word + "` is not a date")?)?
    if word.len() == 10: return Ok(LocalDate(day))
    let separator = word.get(10, 11).or("")
    if separator != "T" && separator != "t": return Err("`" + word + "` is not a date and time")
    let rest = word.slice(11, word.len())
    match rest.toUpper().stripSuffix("Z"):
    | Some(rest) => return Ok(Moment(day, time(rest)?, 0))
    | None => pass
    # An offset always has the same length
    let cut = rest.len() - 6
    let sign = rest.get(cut, cut + 1).or("")
    if sign != "+" && sign != "-": return Ok(LocalDateTime(day, time(rest)?))
    let offset = rest.slice(cut + 1, rest.len())
    let hours = two_digits(offset, 0, 23).okOr("the offset of `" + word + "` is not valid")?
    let minutes = two_digits(offset, 3, 59).okOr("the offset of `" + word + "` is not valid")?
    if offset.get(2, 3) != Some(":"): return Err("the offset of `" + word + "` is not valid")
    let size = hours * 60 + minutes
    Ok(Moment(day, time(rest.slice(0, cut))?, if sign == "-": -size else: size))

def date(text: String) -> Result[Date, String] =
    let invalid = "`" + text + "` is not a date"
    if text.get(4, 5) != Some("-") || text.get(7, 8) != Some("-") || !all_digits(text.get(0, 4).or("")): return Err(invalid)
    let year = i32(text.slice(0, 4).toInt().okOr(invalid)?)
    let month = two_digits(text, 5, 12).okOr(invalid)?
    let day = two_digits(text, 8, 31).okOr(invalid)?
    if month == 0 || day == 0 || day > days_in(year, month): return Err(invalid + ", since there is no such day")
    Ok({year = year, month = month, day = day})

def days_in(year: i32, month: i32) -> i32 = match month:
    | 2 => if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0): 29 else: 28
    | 4 => 30
    | 6 => 30
    | 9 => 30
    | 11 => 30
    | _ => 31

# `07:32`, `07:32:05` or `07:32:05.25`
def time(text: String) -> Result[Time, String] =
    let invalid = "`" + text + "` is not a time"
    let hour = two_digits(text, 0, 23).okOr(invalid)?
    let minute = two_digits(text, 3, 59).okOr(invalid)?
    if text.get(2, 3) != Some(":"): return Err(invalid)
    if text.len() == 5: return Ok({hour = hour, minute = minute, second = 0, nanosecond = 0})
    # 60 is for leap seconds
    let second = two_digits(text, 6, 60).okOr(invalid)?
    if text.get(5, 6) != Some(":"): return Err(invalid)
    let nanosecond = 0
    if text.len() > 8:
        let fraction = text.slice(8, text.len()).stripPrefix(".").okOr(invalid)?
        if !all_digits(fraction): return Err(invalid)
        # More digits are left out
        let nine = (fraction + "00000000").slice(0, 9)
        nanosecond = i32(nine.toInt().okOr(invalid)?)
    Ok({hour = hour, minute = minute, second = second, nanosecond = nanosecond})

def two_digits(text: String, at: i32, most: i32) -> Option[i32] =
    let digits = text.get(at, at + 2)?
    if !all_digits(digits): return None
    let n = i32(digits.toInt()?)
    if n > most: None else: Some(n)
