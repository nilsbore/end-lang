//! Which values a `match` does not cover.
//!
//! Each arm is a row of patterns. Taking the first column apart variant by variant leaves
//! smaller rows, until a row matches everything or no rows are left.

use super::typed::Pattern;
use super::types::*;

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
        let mut selected: Vec<&'p Pattern> = match row[0] {
            Pattern::Variant { index, .. } if *index != variant => return None,
            Pattern::Variant { values, .. } => values.iter().collect(),
            Pattern::Any | Pattern::Bind(_) => vec![&ANY; values],
        };
        selected.extend(&row[1..]);
        Some(selected)
    };
    rows.iter().filter_map(select).collect()
}

fn enum_of(rows: &[Vec<&Pattern>]) -> Option<TypeId> {
    rows.iter().find_map(|row| match row[0] {
        Pattern::Variant { enum_, .. } => Some(*enum_),
        _ => None,
    })
}

fn uncovered(env: &Env, rows: Vec<Vec<&Pattern>>, width: usize) -> Vec<Vec<String>> {
    if width == 0 {
        return if rows.is_empty() { vec![Vec::new()] } else { Vec::new() };
    }
    let Some(enum_) = enum_of(&rows) else {
        let rest = rows.iter().map(|row| row[1..].to_vec()).collect();
        let mut found = uncovered(env, rest, width - 1);
        found.iter_mut().for_each(|row| row.insert(0, "_".to_string()));
        return found;
    };
    let mut found = Vec::new();
    for (index, variant) in env.variants(enum_).unwrap_or_default().iter().enumerate() {
        let values = variant.values.len();
        for mut row in uncovered(env, select(&rows, index, values), values + width - 1) {
            let rest = row.split_off(values);
            let first = match values {
                0 => variant.name.clone(),
                _ => format!("{}({})", variant.name, row.join(", ")),
            };
            found.push([vec![first], rest].concat());
        }
    }
    found
}

fn useful(env: &Env, rows: Vec<Vec<&Pattern>>, pattern: Vec<&Pattern>) -> bool {
    if pattern.is_empty() {
        return rows.is_empty();
    }
    let values_of = |enum_: TypeId, index: usize| {
        env.variants(enum_).and_then(|variants| variants.get(index)).map_or(0, |v| v.values.len())
    };
    let of_variant = |index: usize, values: usize| {
        let selected = select(&[pattern.clone()], index, values).remove(0);
        useful(env, select(&rows, index, values), selected)
    };
    match (pattern[0], enum_of(&rows)) {
        (Pattern::Variant { enum_, index, .. }, _) => of_variant(*index, values_of(*enum_, *index)),
        (_, Some(enum_)) => {
            let variants = env.variants(enum_).unwrap_or_default();
            (0..variants.len()).any(|index| of_variant(index, values_of(enum_, index)))
        }
        (_, None) => {
            let rest = rows.iter().map(|row| row[1..].to_vec()).collect();
            useful(env, rest, pattern[1..].to_vec())
        }
    }
}
