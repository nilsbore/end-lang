//! Advice for errors: names that look alike, and what people write in other languages.

/// The name that was probably meant. Without a difference in case and `_`, or with only a few letters.
pub fn closest<'a>(name: &str, others: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    let plain = |name: &str| name.chars().filter(|c| *c != '_').flat_map(char::to_lowercase).collect::<Vec<_>>();
    let wanted = plain(name);
    let limit = match wanted.len() {
        0..=2 => 0,
        3..=5 => 1,
        6..=8 => 2,
        _ => 3,
    };
    let is_upper = |name: &str| name.starts_with(char::is_uppercase);
    let near = others.into_iter().filter(|other| *other != name).filter_map(|other| {
        let plain = plain(other);
        // Equally near ones are in the order of the alphabet.
        (plain.len().abs_diff(wanted.len()) <= limit).then(|| (distance(&wanted, &plain), other))
    });
    // Types and variables do not look alike, unless only that is wrong.
    near.filter(|(distance, other)| *distance <= if is_upper(other) == is_upper(name) { limit } else { 0 }).min().map(|(_, other)| other)
}

/// `. Did you mean ...?`, to put after a message.
pub fn did_you_mean<'a>(name: &str, others: impl IntoIterator<Item = &'a str>) -> String {
    closest(name, others).map_or(String::new(), |other| format!(". Did you mean `{}`?", other))
}

/// How many letters have to be added, removed, replaced, or swapped with the next one.
fn distance(a: &[char], b: &[char]) -> usize {
    let mut rows = vec![(0..=b.len()).collect::<Vec<_>>()];
    for i in 1..=a.len() {
        let mut row = vec![i];
        for j in 1..=b.len() {
            let replaced = rows[i - 1][j - 1] + (a[i - 1] != b[j - 1]) as usize;
            let mut least = replaced.min(rows[i - 1][j] + 1).min(row[j - 1] + 1);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                least = least.min(rows[i - 2][j - 2] + 1);
            }
            row.push(least);
        }
        rows.push(row);
    }
    rows[a.len()][b.len()]
}

/// At the start of a definition.
pub fn definition(word: &str) -> Option<&'static str> {
    Some(match word {
        "fn" | "func" | "fun" | "function" | "proc" => "Write `def name(x: i32) -> i32 = ...` for a function",
        "class" | "struct" | "record" | "data" | "object" => "Write `def type Name = {field: i32}`, and methods as `def Name.method(self: Name) -> ...`",
        "enum" | "union" => "Write `def type Name = | First | Second(i32)`",
        "type" | "typedef" | "newtype" => "Write `def type Name = ...`",
        "trait" | "interface" | "protocol" | "typeclass" => "Write `def trait Name for T: type = {method: (T) -> i32}`",
        "impl" | "instance" | "extend" | "extension" => "Write `def (Trait & Type).method(self: Type) -> ... = ...` for each method",
        "let" | "const" | "var" | "val" | "static" => "Write `def name: i32 = ...` for a constant. Variables belong into a function",
        "use" | "include" | "using" | "require" => "Write `from module import name`",
        "pub" | "public" => "Write `export def ...`",
        "mod" | "module" | "namespace" | "package" => "Every file is a module, named like the file",
        "async" => "Every function can wait, and `spawn(fn() => ...)` runs one at the same time",
        "test" => "Write `def test \"what it is about\" = ...`",
        "if" | "for" | "while" | "match" | "return" | "break" | "continue" | "yield" => "Statements belong into a function, such as `def main() -> () = ...`",
        _ => return None,
    })
}

/// Names of values and functions that do not exist here.
pub fn value(name: &str) -> Option<&'static str> {
    Some(match name {
        "null" | "nil" | "undefined" | "nullptr" | "Nothing" => "Write `None`, in an `Option[T]`",
        "True" | "TRUE" => "Write `true`",
        "False" | "FALSE" => "Write `false`",
        "println" | "printf" | "echo" | "puts" | "console" | "putStrLn" | "printLine" => "Use `print(...)`, which ends the line",
        "len" | "length" | "size" => "Use the method, as in `x.len()`",
        "str" | "repr" | "format" => "Use `x.toString()`, or `f\"{x} and {y}\"` for a text with several values",
        "int" | "Int" | "integer" | "parseInt" => "Use `text.toInt()` for a text, and `i32(x)` for a number",
        "float" | "Float" | "double" | "parseFloat" => "Use `text.toFloat()` for a text, and `f64(x)` for a number",
        "self" | "this" => "A method has it as a parameter: `def Name.method(self: Name) -> ...`",
        "raise" | "throw" => "Return an error with `Err(...)`, or stop the program with `panic(...)`",
        "input" | "gets" => "Use `readLine()`",
        "open" => "Use `File.open(path(\"a.txt\"))` or `readFile(path(\"a.txt\"))`",
        "dict" | "HashMap" => "Use `Map.new()`",
        "list" => "Write `[]`, or `collect(...)` for something that can be looped over",
        "lambda" => "Write `fn x => ...`",
        "now" | "time" | "clock" => "Use `Instant.now()`, and `start.elapsed()` for the time since then",
        "ms" | "millis" | "msecs" => "Use `milliseconds(...)`",
        "secs" => "Use `seconds(...)`",
        "Path" => "Use `path(...)`",
        "del" => "Values are released after their last use",
        "pass" => "Write `()`",
        _ => return None,
    })
}

pub fn type_(name: &str) -> Option<&'static str> {
    Some(match name {
        "str" | "text" | "Text" | "Str" => "Use `String`",
        "boolean" | "Boolean" | "Bool" => "Use `bool`",
        "Int" | "Integer" | "integer" | "Number" | "number" | "long" | "short" | "usize" | "isize" => "Use a type like `i32` or `i64`",
        "float" | "Float" | "double" | "Double" => "Use `f64`",
        "Char" | "byte" | "Byte" => "Use `char` for a character, or `u8` for a byte",
        "list" | "List" | "array" | "ArrayList" | "vector" | "Seq" => "Use `Vec[T]`",
        "dict" | "Dict" | "HashMap" | "Dictionary" | "BTreeMap" => "Use `Map[K, V]`",
        "HashSet" => "Use `Set[T]`",
        "void" | "Void" | "unit" | "Unit" | "None" => "Write `()`",
        "Maybe" | "Optional" | "Nullable" => "Use `Option[T]`",
        "Either" => "Use `Result[T, E]`, or `A | B`",
        "Self" => "Write the name of the type",
        "any" | "Any" | "object" | "Object" | "dyn" => "Use a type parameter, as in `x: T` with `for T: type`",
        "Function" | "Fn" | "Callable" => "Write `(A) -> B`",
        "Box" | "Rc" | "Arc" => "Types can contain themselves, and `.share` adds an owner, so none is needed",
        _ => return None,
    })
}

/// Methods with other names here. Only of use if the type has the one that is meant.
pub fn member(name: &str) -> &'static [&'static str] {
    match name {
        "length" | "size" | "count" | "Length" | "Count" => &["len", "count"],
        "append" | "add" | "push_back" | "addLast" => &["push", "add"],
        "delete" | "erase" | "removeAt" => &["remove"],
        "includes" | "has" | "containsKey" | "contains_key" | "include" => &["contains"],
        "to_s" | "str" | "string" | "format" | "show" => &["toString"],
        "reduce" | "foldl" | "inject" => &["fold"],
        "forEach" | "for_each" => &["each"],
        "clone" | "copy" | "dup" | "cloned" | "copied" => &["share", "shared"],
        "unwrap" | "expect" => &["orPanic", "or"],
        "unwrap_or" | "getOrElse" | "unwrapOr" => &["or"],
        "insert" | "put" => &["set", "add"],
        "upper" | "toUpperCase" | "uppercase" => &["toUpper"],
        "lower" | "toLowerCase" | "lowercase" => &["toLower"],
        "strip" => &["trim"],
        "xor" => &["bitXor"],
        "inv" | "invert" | "not" | "complement" => &["bitNot"],
        "shl" | "lshift" | "leftShift" => &["shiftLeft"],
        "shr" | "ushr" | "rshift" | "rightShift" => &["shiftRight"],
        "wrapping_add" | "overflowingAdd" | "addWrapping" => &["wrappingAdd"],
        "wrapping_sub" | "wrappingSub" | "overflowingSub" => &["wrappingSubtract"],
        "wrapping_mul" | "wrappingMul" | "overflowingMul" => &["wrappingMultiply"],
        "checked_add" | "addExact" | "tryAdd" => &["checkedAdd"],
        "checked_sub" | "checkedSub" | "subtractExact" => &["checkedSubtract"],
        "checked_mul" | "checkedMul" | "multiplyExact" => &["checkedMultiply"],
        "saturating_add" => &["saturatingAdd"],
        "saturating_sub" | "saturatingSub" => &["saturatingSubtract"],
        "saturating_mul" | "saturatingMul" => &["saturatingMultiply"],
        "and" => &["bitAnd"],
        "or" => &["bitOr"],
        "zfill" => &["toDigits"],
        "rjust" | "padLeft" | "PadLeft" => &["padStart"],
        "ljust" | "padRight" | "PadRight" => &["padEnd"],
        "indexOf" | "index" => &["find"],
        "substring" | "substr" => &["slice"],
        "parse" => &["toInt"],
        "iter" | "iterator" => &["items"],
        "some" | "exists" => &["any"],
        "every" => &["all"],
        "where" | "select" => &["filter"],
        "join" => &["wait"],
        _ => &[],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn near_names_are_found() {
        let names = ["count", "print", "toUpper", "Person", "a", "xs", "startsWith"];
        for (written, meant) in [
            ("cuont", Some("count")),
            ("Count", Some("count")),
            ("pritn", Some("print")),
            ("to_upper", Some("toUpper")),
            ("starts_with", Some("startsWith")),
            ("Persn", Some("Person")),
            ("person", Some("Person")),
            ("b", None),
            ("A", Some("a")),
            ("ys", None),
            ("point", Some("print")),
            ("persn", None),
            ("something", None),
            ("count", None),
        ] {
            assert_eq!(closest(written, names), meant, "{}", written);
        }
    }
}
