//! What is known about characters while compiling. That comes from `unicode.c`, like in a compiled program. The Rust that has compiled the compiler
//! can know a newer version of Unicode, and then constants would not be what the program computes.

use std::collections::HashMap;
use std::sync::OnceLock;

const TABLES: &str = include_str!("unicode.c");

/// Rows of a table, whose first number is that of a character.
type Rows = Vec<Vec<i64>>;

/// Read when somebody first asks for a character that is not ASCII.
fn table(name: &str) -> &'static Rows {
    static READ: OnceLock<HashMap<&str, Rows>> = OnceLock::new();
    let read = READ.get_or_init(|| {
        let start = "static const ";
        TABLES.split(start).skip(1).filter_map(|part| {
            let (head, rest) = part.split_once("[] = {")?;
            let name = head.rsplit(' ').next()?;
            // Only these have nothing but numbers.
            let width = match head.split(' ').next()? {
                "CharRange" => 3,
                "CaseRange" | "SpecialCase" => 4,
                _ => return None,
            };
            let text = rest.split_once(';').map_or(rest, |(rows, _)| rows);
            let words = text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '-')).filter(|word| !word.is_empty());
            let numbers: Vec<i64> = words.map(number).collect();
            assert_eq!(numbers.len() % width, 0, "{} has other rows", name);
            Some((name, numbers.chunks(width).map(<[i64]>::to_vec).collect()))
        }).collect()
    });
    &read[name]
}

fn number(word: &str) -> i64 {
    let found = match word.strip_prefix("0x") {
        Some(digits) => i64::from_str_radix(digits, 16),
        None => word.parse(),
    };
    found.unwrap_or_else(|_| panic!("`{}` in unicode.c is no number", word))
}

/// The row for a character, in a table with ranges in which every `step`th character counts.
fn row(c: char, name: &str) -> Option<&'static Vec<i64>> {
    let (table, c) = (table(name), c as i64);
    let row = &table[table.partition_point(|row| row[0] <= c).checked_sub(1)?];
    (c <= row[1] && (c - row[0]) % row[2] == 0).then_some(row)
}

pub fn is_alphabetic(c: char) -> bool {
    if c.is_ascii() { c.is_ascii_alphabetic() } else { row(c, "alphabetic").is_some() }
}

pub fn is_numeric(c: char) -> bool {
    if c.is_ascii() { c.is_ascii_digit() } else { row(c, "numeric").is_some() }
}

pub fn is_whitespace(c: char) -> bool {
    if c.is_ascii() { matches!(c, ' ' | '\t'..='\r') } else { row(c, "white_space").is_some() }
}

pub fn is_uppercase(c: char) -> bool {
    if c.is_ascii() { c.is_ascii_uppercase() } else { row(c, "upper_case").is_some() }
}

pub fn is_lowercase(c: char) -> bool {
    if c.is_ascii() { c.is_ascii_lowercase() } else { row(c, "lower_case").is_some() }
}

/// One that would become several stays the same.
fn changed(c: char, name: &str) -> char {
    row(c, name).and_then(|row| char::from_u32((c as i64 + row[3]) as u32)).unwrap_or(c)
}

pub fn upper(c: char) -> char {
    if c.is_ascii() { c.to_ascii_uppercase() } else { changed(c, "to_upper") }
}

pub fn lower(c: char) -> char {
    if c.is_ascii() { c.to_ascii_lowercase() } else { changed(c, "to_lower") }
}

/// Add what a character becomes in a text, which can be several.
fn add(text: &mut String, c: char, table_name: &str, special: &str) {
    match table(special).iter().find(|row| row[0] == c as i64) {
        Some(row) => text.extend(row[1..].iter().filter(|code| **code != 0).filter_map(|code| char::from_u32(*code as u32))),
        None => text.push(changed(c, table_name)),
    }
}

pub fn upper_text(text: &str) -> String {
    let mut changed = String::with_capacity(text.len());
    for c in text.chars() {
        if c.is_ascii() { changed.push(c.to_ascii_uppercase()) } else { add(&mut changed, c, "to_upper", "to_upper_special") }
    }
    changed
}

pub fn lower_text(text: &str) -> String {
    let mut changed = String::with_capacity(text.len());
    for (at, c) in text.char_indices() {
        match c {
            _ if c.is_ascii() => changed.push(c.to_ascii_lowercase()),
            'Σ' => changed.push(if ends_word(&text[..at], &text[at + c.len_utf8()..]) { 'ς' } else { 'σ' }),
            _ => add(&mut changed, c, "to_lower", "to_lower_special"),
        }
    }
    changed
}

/// Whether a `Σ` between these is the last letter of a word.
fn ends_word(before: &str, after: &str) -> bool {
    let is_letter = |c: Option<char>| c.map_or(false, |c| row(c, "cased").is_some());
    let is_ignored = |c: &char| row(*c, "case_ignorable").is_some();
    is_letter(before.chars().rev().find(|c| !is_ignored(c))) && !is_letter(after.chars().find(|c| !is_ignored(c)))
}

// Characters as people see them, by the same rules as `end_graphemeEnd` in the runtime

/// The class of a character, by its name in `unicode.c`.
fn class_of(c: char) -> &'static str {
    static READ: OnceLock<Vec<(u32, u32, &str)>> = OnceLock::new();
    let c = c as u32;
    match c {
        0x20..=0x7e => return "OTHER_CLASS",
        // Syllables of a first letter and a vowel, and 27 for each with a last letter
        0xac00..=0xd7a3 => return if (c - 0xac00) % 28 > 0 { "HANGUL_LVT" } else { "HANGUL_LV" },
        _ => {}
    }
    let rows = READ.get_or_init(|| {
        let (_, rest) = TABLES.split_once("grapheme_classes[] = {").expect("the table is there");
        let words = rest.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).filter(|word| !word.is_empty());
        let words: Vec<&str> = words.collect();
        words.chunks(3).map(|row| (number(row[0]) as u32, number(row[1]) as u32, row[2])).collect()
    });
    let found = rows.partition_point(|row| row.0 <= c).checked_sub(1).map(|at| rows[at]);
    found.filter(|row| c <= row.1).map_or("OTHER_CLASS", |row| row.2)
}

fn is_extending(class: &str) -> bool {
    matches!(class, "EXTEND" | "LINKER" | "NON_JOINER" | "JOINER")
}

/// What came before in the same grapheme. See `Cluster` in the runtime.
#[derive(Default)]
struct Cluster {
    last: &'static str,
    half_flag: bool,
    pictograph: bool,
    joined: bool,
    consonant: bool,
    linked: bool,
}

impl Cluster {
    fn continues(&self, next: &str) -> bool {
        match (self.last, next) {
            ("CR", next) => next == "LF",
            ("LF" | "CONTROL", _) | (_, "CR" | "LF" | "CONTROL") => false,
            (_, next) if is_extending(next) || next == "SPACING" => true,
            ("PREPEND", _) => true,
            (last, "HANGUL_L" | "HANGUL_LV" | "HANGUL_LVT") => last == "HANGUL_L",
            (last, "HANGUL_V") => matches!(last, "HANGUL_L" | "HANGUL_LV" | "HANGUL_V"),
            (last, "HANGUL_T") => matches!(last, "HANGUL_LV" | "HANGUL_V" | "HANGUL_LVT" | "HANGUL_T"),
            (_, "CONSONANT") => self.linked,
            (_, "PICTOGRAPH") => self.joined,
            (_, "REGIONAL") => self.half_flag,
            _ => false,
        }
    }

    fn add(&mut self, next: &'static str) {
        self.half_flag = next == "REGIONAL" && !self.half_flag;
        self.joined = next == "JOINER" && self.pictograph;
        self.pictograph = next == "PICTOGRAPH" || self.pictograph && is_extending(next) && next != "JOINER";
        self.consonant = next == "CONSONANT" || self.consonant && is_extending(next) && next != "NON_JOINER";
        self.linked = self.consonant && next != "CONSONANT" && (self.linked || next == "LINKER");
        self.last = next;
    }
}

/// The length of the first grapheme of a text.
pub fn grapheme_end(text: &str) -> usize {
    let mut cluster = Cluster::default();
    for (at, c) in text.char_indices() {
        let class = class_of(c);
        if at > 0 && !cluster.continues(class) {
            return at;
        }
        cluster.add(class);
    }
    text.len()
}

/// Where the last grapheme of a text starts. The runtime does not start at the front, but finds the same.
pub fn last_grapheme(text: &str) -> usize {
    let mut start = 0;
    loop {
        let next = start + grapheme_end(&text[start..]);
        if next >= text.len() {
            return start;
        }
        start = next;
    }
}
