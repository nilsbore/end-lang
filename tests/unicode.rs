//! What the runtime knows about characters comes from Rust. `UPDATE_UNICODE=1 cargo test --test unicode` writes
//! the tables again, for a Rust with a newer version of Unicode.

use std::fmt::Write;
use std::path::Path;

const FILE: &str = "src/codegen/unicode.c";

fn version() -> String {
    let (major, minor, update) = char::UNICODE_VERSION;
    format!("// Unicode {}.{}.{}\n", major, minor, update)
}

fn chars() -> impl Iterator<Item = char> {
    '\0'..=char::MAX
}

/// Ranges in which every `step`th character has a property.
fn set(name: &str, has: impl Fn(char) -> bool) -> String {
    let mut ranges: Vec<(u32, u32, u32)> = Vec::new();
    for c in chars().filter(|c| has(*c)).map(u32::from) {
        match ranges.last_mut() {
            Some((_, last, step)) if c - *last == *step => *last = c,
            Some((first, last, step)) if first == last && c - *last <= 2 => (*last, *step) = (c, c - *last),
            _ => ranges.push((c, c, 1)),
        }
    }
    let rows = ranges.iter().map(|(first, last, step)| format!("{{{:#x}, {:#x}, {}}}", first, last, step));
    table(&format!("static const CharRange {}[]", name), rows)
}

/// The same for characters that another one is `change` away from.
fn mapping(name: &str, map: impl Fn(char) -> Vec<char>) -> String {
    let mut ranges: Vec<(u32, u32, u32, i64)> = Vec::new();
    let mut special = Vec::new();
    for c in chars() {
        let mapped = map(c);
        let [one] = mapped[..] else {
            let mut codes: Vec<u32> = mapped.iter().map(|c| u32::from(*c)).collect();
            codes.resize(3, 0);
            special.push(format!("{{{:#x}, {{{:#x}, {:#x}, {:#x}}}}}", u32::from(c), codes[0], codes[1], codes[2]));
            continue;
        };
        if one == c {
            continue;
        }
        let (c, change) = (u32::from(c), i64::from(u32::from(one)) - i64::from(u32::from(c)));
        match ranges.last_mut() {
            Some((_, last, step, other)) if *other == change && c - *last == *step => *last = c,
            Some((first, last, step, other)) if *other == change && first == last && c - *last <= 2 => {
                (*last, *step) = (c, c - *last)
            }
            _ => ranges.push((c, c, 1, change)),
        }
    }
    let rows = ranges.iter().map(|(first, last, step, change)| format!("{{{{{:#x}, {:#x}, {}}}, {}}}", first, last, step, change));
    table(&format!("static const CaseRange {}[]", name), rows)
        + &table(&format!("static const SpecialCase {}_special[]", name), special.into_iter())
}

fn table(head: &str, rows: impl Iterator<Item = String>) -> String {
    let mut text = format!("\n{} = {{", head);
    let mut width = 1000;
    for row in rows {
        if width + row.len() > 105 {
            text.push_str("\n   ");
            width = 0;
        }
        width += row.len() + 2;
        let _ = write!(text, " {},", row);
    }
    text + "\n};\n"
}

/// Whether a `Σ` after this is at the end of a word.
fn ends_word(before: &str) -> bool {
    format!("{}Σ", before).to_lowercase().ends_with('ς')
}

fn tables() -> String {
    let mut text = "// Made by `tests/unicode.rs` from the standard library of Rust. Do not change this by hand.\n".to_string();
    text += &version();
    text += "\n#include <stdint.h>\n
// Every `step`th character from `first` to `last`.
typedef struct {
    uint32_t first, last, step;
} CharRange;

// These are `change` away from the character in the other case.
typedef struct {
    CharRange range;
    int32_t change;
} CaseRange;

// The other case has several characters, up to a zero.
typedef struct {
    uint32_t from, to[3];
} SpecialCase;\n";
    text += &set("alphabetic", char::is_alphabetic);
    text += &set("numeric", char::is_numeric);
    text += &set("white_space", char::is_whitespace);
    text += &set("upper_case", char::is_uppercase);
    text += &set("lower_case", char::is_lowercase);
    text += "\n// A `Σ` is another letter at the end of a word. These are part of words, and those do not matter for it.";
    text += &set("cased", |c| ends_word(&c.to_string()));
    text += &set("case_ignorable", |c| ends_word(&format!("a{}", c)) && !ends_word(&c.to_string()));
    text += &mapping("to_upper", |c| c.to_uppercase().collect());
    text += &mapping("to_lower", |c| c.to_lowercase().collect());
    text
}

#[test]
fn tables_are_those_of_rust() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(FILE);
    let known = std::fs::read_to_string(&path).unwrap_or_default();
    if std::env::var_os("UPDATE_UNICODE").is_some() {
        std::fs::write(&path, tables()).unwrap();
        return;
    }
    // Another version of Rust can know other characters.
    if known.contains(&version()) {
        assert!(known == tables(), "run `UPDATE_UNICODE=1 cargo test --test unicode`");
    }
}

/// Runs a program with one argument, and gives what it prints.
fn run(code: &str, argument: &Path) -> String {
    let directory = tempfile::tempdir().unwrap();
    let source = directory.path().join("program.alg");
    std::fs::write(&source, code).unwrap();
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_alg-lang"));
    let output = command.arg("run").arg(&source).arg("--").arg(argument).output().unwrap();
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stdout).unwrap()
}

fn same(found: &str, expected: &str) {
    for (number, (found, expected)) in found.lines().zip(expected.lines()).enumerate() {
        assert_eq!(found, expected, "in line {}", number + 1);
    }
    assert_eq!(found.lines().count(), expected.lines().count());
}

#[test]
fn characters_are_those_of_rust() {
    let known = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(FILE)).unwrap();
    if !known.contains(&version()) {
        return;
    }
    let code = r#"
def bit(is_set: bool, value: i32) -> i32 = if is_set: value
else: 0
def main() -> () =
    for code in range(0, 1114112):
        match toChar(u32(code)):
        | None => ()
        | Some(c) =>
            let bits = bit(c.isAlphabetic(), 1) + bit(c.isNumeric(), 2) + bit(c.isWhitespace(), 4) + bit(c.isUppercase(), 8)
                + bit(c.isLowercase(), 16) + bit(c.isControl(), 32) + bit(c.isAlphanumeric(), 64)
            let text = c.toString()
            let (upper, lower) = (text.toUpper(), text.toLower())
            if bits > 0 || upper != text || lower != text || c.toUpper() != c || c.toLower() != c || code % 1000 == 0:
                print(join([code.toString(), bits.toString(), text.len().toString(), upper.bytes().toString(),
                    lower.bytes().toString(), u32(c.toUpper()).toString(), u32(c.toLower()).toString()], " "))
"#;
    let mut expected = String::new();
    for c in chars() {
        let bits = [
            c.is_alphabetic(),
            c.is_numeric(),
            c.is_whitespace(),
            c.is_uppercase(),
            c.is_lowercase(),
            c.is_control(),
            c.is_alphanumeric(),
        ];
        let bits: u32 = bits.iter().enumerate().map(|(index, is_set)| (*is_set as u32) << index).sum();
        let text = c.to_string();
        let (upper, lower) = (text.to_uppercase(), text.to_lowercase());
        let single = |mut mapped: Vec<char>| u32::from(if mapped.len() == 1 { mapped.remove(0) } else { c });
        let (big, small) = (single(c.to_uppercase().collect()), single(c.to_lowercase().collect()));
        let code = u32::from(c);
        if bits > 0 || upper != text || lower != text || code % 1000 == 0 {
            let row = (upper.as_bytes(), lower.as_bytes());
            let _ = writeln!(expected, "{} {} {} {:?} {:?} {} {}", code, bits, c.len_utf8(), row.0, row.1, big, small);
        }
    }
    same(&run(code, Path::new("")), &expected);
}

/// The same random numbers every time.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((self.0 >> 33) as usize) % limit
    }
}

#[test]
fn texts_behave_like_those_of_rust() {
    let mut random = Random(7);
    let mut samples: Vec<Vec<u8>> = Vec::new();
    // Valid texts, with characters that matter for something.
    let pieces = [
        "a", "B", " ", "\u{3000}", "\u{85}", "\t", "é", "e\u{301}", "ß", "Σ", "Σ", "ΑΣ", "ό", "İ", "ﬃ", "'", "\u{ad}", "ǆ", "中", "👩\u{200d}👧",
        "\u{10ffff}", "\u{7f}", "\u{80}", "\u{7ff}", "\u{800}", "\u{ffff}", "\u{10000}", ".", "ᾳ",
    ];
    for _ in 0..3000 {
        let text: String = (0..random.below(7)).map(|_| pieces[random.below(pieces.len())]).collect();
        samples.push(text.into_bytes());
    }
    // Bytes that are close to valid ones.
    let starts = [0x20u8, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc1, 0xc2, 0xdf, 0xe0, 0xe1, 0xec, 0xed, 0xee, 0xef, 0xf0, 0xf1, 0xf3, 0xf4, 0xf5, 0xff];
    for _ in 0..9000 {
        samples.push((0..random.below(8)).map(|_| starts[random.below(starts.len())]).collect());
    }
    let directory = tempfile::tempdir().unwrap();
    let file = directory.path().join("samples");
    // 0a does not come up in them.
    std::fs::write(&file, samples.join(&b'\n')).unwrap();

    let code = r#"
def show(text: String) -> String = text.bytes().toString()
def main() -> Result[(), FileError] =
    let bytes = readBytes(args()[0])?
    let sample: given Vec[u8] = []
    for byte in bytes:
        if byte == 10:
            check(sample)
            sample.mut.clear()
        else: sample.mut.push(byte)
    check(sample)
    Ok(())
def check(bytes: Vec[u8]) -> () =
    print("lossy " + show(fromUtf8Lossy(bytes)))
    match fromUtf8(bytes):
    | Err(e) => print("valid up to " + e.validUpTo.toString())
    | Ok(text) =>
        print("upper " + show(text.toUpper()))
        print("lower " + show(text.toLower()))
        print("trim " + show(text.trim()) + show(text.trimStart()) + show(text.trimEnd()))
        let places = collect(range(-1, text.len() + 2)).filter(fn(at) => text.isCharBoundary(at))
        print("places " + places.toString() + " " + text.chars().count().toString())
        print("chars " + collect(text.charIndices()).map(fn((at, c)) => at.toString() + ":" + u32(c).toString()).toString())
        let back: given Vec[u32] = []
        let chars = text.chars()
        let going = true
        while going:
            match chars.mut.nextBack():
            | Some(c) => back.mut.push(u32(c))
            | None => going = false
        print("back " + back.toString())
        for part in ["Σ", "é", "a", ""]: print("find " + text.find(part).toString() + " " + text.findLast(part).toString())
        print("parts " + text.get(0, 2).map(fn(part) => show(part)).toString() + " " + text.get(2, 5).map(fn(part) => show(part)).toString())
        print("once " + (match text.splitOnce("Σ"):
            | Some((a, b)) => show(a) + show(b)
            | None => "None"))
        print("strip " + text.stripPrefix("a").map(fn(part) => show(part)).toString() + " " + text.stripSuffix("Σ").map(fn(part) => show(part)).toString())
"#;
    let mut expected = String::new();
    for sample in &samples {
        let _ = writeln!(expected, "lossy {:?}", String::from_utf8_lossy(sample).as_bytes());
        let text = match std::str::from_utf8(sample) {
            Ok(text) => text,
            Err(error) => {
                let _ = writeln!(expected, "valid up to {}", error.valid_up_to());
                continue;
            }
        };
        let show = |text: &str| format!("{:?}", text.as_bytes());
        let _ = writeln!(expected, "upper {}\nlower {}", show(&text.to_uppercase()), show(&text.to_lowercase()));
        let _ = writeln!(expected, "trim {}{}{}", show(text.trim()), show(text.trim_start()), show(text.trim_end()));
        let places: Vec<_> = (0..=text.len()).filter(|at| text.is_char_boundary(*at)).collect();
        let _ = writeln!(expected, "places {:?} {}", places, text.chars().count());
        let chars: Vec<_> = text.char_indices().map(|(at, c)| format!("{}:{}", at, u32::from(c))).collect();
        let _ = writeln!(expected, "chars [{}]", chars.join(", "));
        let _ = writeln!(expected, "back {:?}", text.chars().rev().map(u32::from).collect::<Vec<_>>());
        for part in ["Σ", "é", "a", ""] {
            let _ = writeln!(expected, "find {:?} {:?}", text.find(part), text.rfind(part));
        }
        let option = |part: Option<&str>| part.map_or("None".to_string(), |part| format!("Some({})", show(part)));
        let _ = writeln!(expected, "parts {} {}", option(text.get(0..2)), option(text.get(2..5)));
        let once = text.split_once('Σ').map_or("None".to_string(), |(a, b)| show(a) + &show(b));
        let _ = writeln!(expected, "once {}", once);
        let _ = writeln!(expected, "strip {} {}", option(text.strip_prefix('a')), option(text.strip_suffix('Σ')));
    }
    same(&run(code, &file), &expected);
}
