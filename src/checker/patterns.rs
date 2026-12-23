//! Which values a `match` does not cover.
//!
//! Each arm is a row of patterns. Taking the first column apart variant by variant leaves
//! smaller rows, until a row matches everything or no rows are left.

use super::typed::Pattern;
use super::types::*;

/// What is behind a `ref` is matched like anything else.
fn plain(pattern: &Pattern) -> &Pattern {
    match pattern {
        Pattern::Held(_, inner) => plain(inner),
        pattern => pattern,
    }
}

/// Descriptions of values that no pattern matches. Empty when all are covered.
pub fn missing(env: &Env, patterns: &[Pattern]) -> Vec<String> {
    let rows = patterns.iter().map(|pattern| vec![pattern]).collect();
    let mut found = uncovered(env, rows, 1);
    found.iter_mut().map(|row| row.remove(0)).collect()
}

/// Whether a pattern matches anything that the ones before it do not.
pub fn reachable(env: &Env, before: &[Pattern], pattern: &Pattern) -> bool {
    let rows = before.iter().map(|pattern| vec![pattern]).collect();
    useful(env, rows, vec![pattern])
}

const ANY: Pattern = Pattern::Any;

/// The rows that apply to one variant, with its values in place of the first pattern.
fn select<'p>(rows: &[Vec<&'p Pattern>], variant: usize, values: usize) -> Vec<Vec<&'p Pattern>> {
    let select = |row: &Vec<&'p Pattern>| {
        let mut selected: Vec<&'p Pattern> = match plain(row[0]) {
            Pattern::Variant { index, .. } if *index != variant => return None,
            Pattern::Variant { values, .. } | Pattern::Tuple(values) => values.iter().collect(),
            Pattern::Any | Pattern::Bind(_) | Pattern::Held(..) => vec![&ANY; values],
        };
        selected.extend(&row[1..]);
        Some(selected)
    };
    rows.iter().filter_map(select).collect()
}

/// What kind of values a column has.
#[derive(Copy, Clone)]
enum Head {
    Enum(TypeId),
    /// Like an enum with a single variant.
    Tuple(usize),
}

impl Head {
    fn of(pattern: &Pattern) -> Option<Head> {
        match plain(pattern) {
            Pattern::Variant { enum_, .. } => Some(Head::Enum(*enum_)),
            Pattern::Tuple(values) => Some(Head::Tuple(values.len())),
            Pattern::Any | Pattern::Bind(_) | Pattern::Held(..) => None,
        }
    }

    fn of_column(rows: &[Vec<&Pattern>]) -> Option<Head> {
        rows.iter().find_map(|row| Head::of(row[0]))
    }

    /// The name and number of values of each variant.
    fn variants(self, env: &Env) -> Vec<(&str, usize)> {
        match self {
            Head::Enum(id) => {
                let variants = env.variants(id).unwrap_or_default().iter();
                variants.map(|variant| (variant.name.as_str(), variant.values.len())).collect()
            }
            Head::Tuple(values) => vec![("", values)],
        }
    }
}

fn uncovered(env: &Env, rows: Vec<Vec<&Pattern>>, width: usize) -> Vec<Vec<String>> {
    if width == 0 {
        return if rows.is_empty() { vec![Vec::new()] } else { Vec::new() };
    }
    let Some(head) = Head::of_column(&rows) else {
        let rest = rows.iter().map(|row| row[1..].to_vec()).collect();
        let mut found = uncovered(env, rest, width - 1);
        found.iter_mut().for_each(|row| row.insert(0, "_".to_string()));
        return found;
    };
    let mut found = Vec::new();
    for (index, (name, values)) in head.variants(env).into_iter().enumerate() {
        for mut row in uncovered(env, select(&rows, index, values), values + width - 1) {
            let rest = row.split_off(values);
            let first = match (head, values) {
                (Head::Enum(_), 0) => name.to_string(),
                _ => format!("{}({})", name, row.join(", ")),
            };
            found.push([vec![first], rest].concat());
        }
    }
    found
}

fn useful(env: &Env, rows: Vec<Vec<&Pattern>>, pattern: Vec<&Pattern>) -> bool {
    let Some(first) = pattern.first() else { return rows.is_empty() };
    let of_variant = |index: usize, values: usize| {
        let selected = select(&[pattern.clone()], index, values).remove(0);
        useful(env, select(&rows, index, values), selected)
    };
    match (plain(first), Head::of(first).or_else(|| Head::of_column(&rows))) {
        (Pattern::Variant { index, values, .. }, _) => of_variant(*index, values.len()),
        (_, Some(head)) => {
            let variants = head.variants(env).into_iter().enumerate();
            variants.into_iter().any(|(index, (_, values))| of_variant(index, values))
        }
        (_, None) => {
            let rest = rows.iter().map(|row| row[1..].to_vec()).collect();
            useful(env, rest, pattern[1..].to_vec())
        }
    }
}
