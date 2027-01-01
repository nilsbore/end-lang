//! Which values a `match` does not cover.
//!
//! Each arm is a row of patterns. Taking the first column apart variant by variant leaves
//! smaller rows, until a row matches everything or no rows are left.

use super::typed::{ExprKind, Pattern};
use super::types::*;
use crate::ast::Literal;

/// What is behind a `ref` is matched like anything else.
fn plain(pattern: &Pattern) -> &Pattern {
    match pattern {
        Pattern::Held(_, inner) => plain(inner),
        pattern => pattern,
    }
}

/// With a row for each of several alternatives in the first column.
fn split<'p>(rows: Vec<Vec<&'p Pattern>>) -> Vec<Vec<&'p Pattern>> {
    if !rows.iter().any(|row| matches!(plain(row[0]), Pattern::Or(_))) {
        return rows;
    }
    let one = |row: Vec<&'p Pattern>| match plain(row[0]) {
        Pattern::Or(patterns) => split(patterns.iter().map(|first| [&[first], &row[1..]].concat()).collect()),
        _ => vec![row],
    };
    rows.into_iter().flat_map(one).collect()
}

/// How often it has a `variant(*values)` that can be any variant.
pub fn of_any_variant(pattern: &Pattern) -> usize {
    match pattern {
        Pattern::Each { .. } => 1,
        Pattern::Any | Pattern::Bind(_) | Pattern::Is(_) => 0,
        Pattern::Held(_, inner) | Pattern::Part(_, inner) | Pattern::Several { inner, .. } => of_any_variant(inner),
        Pattern::Tuple(values) | Pattern::Variant { values, .. } | Pattern::Or(values) => values.iter().map(of_any_variant).sum(),
        Pattern::Fields { fields, .. } => fields.iter().map(|(_, value)| of_any_variant(value)).sum(),
    }
}

/// What the arms for each variant cover together.
pub fn of_all_variants(pattern: &Pattern) -> Pattern {
    let all = |values: &[Pattern]| values.iter().map(of_all_variants).collect();
    match pattern {
        Pattern::Each { .. } => Pattern::Any,
        Pattern::Held(hold, inner) => Pattern::Held(*hold, Box::new(of_all_variants(inner))),
        Pattern::Tuple(values) => Pattern::Tuple(all(values)),
        Pattern::Variant { of, index, values } => Pattern::Variant { of: of.clone(), index: *index, values: all(values) },
        Pattern::Fields { of, fields, span } => {
            let fields = fields.iter().map(|(name, value)| (name.clone(), of_all_variants(value))).collect();
            Pattern::Fields { of: of.clone(), fields, span: span.clone() }
        }
        pattern => pattern.clone(),
    }
}

/// Nobody knows what such a pattern covers. For an arm that is there for each variant, the caller does.
fn is_clear(pattern: &&Pattern) -> bool {
    of_any_variant(pattern) == 0
}

/// Descriptions of values that no pattern matches. Empty when all are covered.
pub fn missing(env: &Env, patterns: &[Pattern]) -> Vec<String> {
    let rows = patterns.iter().filter(is_clear).map(|pattern| vec![pattern]).collect();
    let mut found = uncovered(env, rows, 1);
    found.iter_mut().map(|row| row.remove(0)).collect()
}

/// Whether a pattern matches anything that the ones before it do not.
pub fn reachable(env: &Env, before: &[Pattern], pattern: &Pattern) -> bool {
    let rows = before.iter().filter(is_clear).map(|pattern| vec![pattern]).collect();
    useful(env, rows, vec![pattern])
}

const ANY: Pattern = Pattern::Any;

/// The rows that apply to one variant, with its values in place of the first pattern.
fn select<'p>(rows: &[Vec<&'p Pattern>], kind: &Kind, variant: usize, values: usize) -> Vec<Vec<&'p Pattern>> {
    let select = |row: &Vec<&'p Pattern>| {
        let mut selected: Vec<&'p Pattern> = match plain(row[0]) {
            Pattern::Variant { index, .. } if *index != variant => return None,
            Pattern::Variant { values, .. } | Pattern::Tuple(values) => values.iter().collect(),
            Pattern::Any | Pattern::Bind(_) | Pattern::Each { .. } | Pattern::Part(..) | Pattern::Held(..) => vec![&ANY; values],
            Pattern::Several { of, part, inner } => {
                let ty = of.get(variant).filter(|ty| part.members().contains(ty))?;
                match plain(inner) {
                    Pattern::Variant { of: Cases::Union(types), index, values } => match types[*index] == *ty {
                        true => values.iter().collect(),
                        false => return None,
                    },
                    Pattern::Fields { .. } => vec![&**inner],
                    _ => vec![&ANY; values],
                }
            }
            Pattern::Fields { fields, .. } => match kind {
                Kind::Fields(names) => {
                    let of = |name: &String| fields.iter().find(|(other, _)| other == name).map_or(&ANY, |(_, value)| value);
                    names.iter().map(of).collect()
                }
                // All types of an `A | B` have these fields.
                Kind::Cases(Cases::Union(_)) => vec![row[0]],
                _ if fits_all(row[0]) => vec![&ANY; values],
                _ => return None,
            },
            Pattern::Is(_) => unreachable!("a literal is not one of several variants"),
            Pattern::Or(_) => unreachable!("each has a row"),
        };
        selected.extend(&row[1..]);
        Some(selected)
    };
    rows.iter().filter_map(select).collect()
}

/// The rows that apply to one literal, or to all values that are not mentioned.
fn select_value<'p>(rows: &[Vec<&'p Pattern>], value: Option<&str>) -> Vec<Vec<&'p Pattern>> {
    let fits = |row: &&Vec<&Pattern>| literal(row[0]).map_or(fits_all(row[0]), |other| Some(other.as_str()) == value);
    rows.iter().filter(fits).map(|row| row[1..].to_vec()).collect()
}

/// Whether it matches every value, without looking at the type. For fields, which can be next to other patterns.
fn fits_all(pattern: &Pattern) -> bool {
    match plain(pattern) {
        Pattern::Fields { fields, .. } => fields.iter().all(|(_, value)| fits_all(value)),
        Pattern::Tuple(values) => values.iter().all(fits_all),
        Pattern::Or(patterns) => patterns.iter().any(fits_all),
        Pattern::Any | Pattern::Bind(_) | Pattern::Each { .. } | Pattern::Part(..) => true,
        _ => false,
    }
}

/// As it is written in the program.
fn literal(pattern: &Pattern) -> Option<String> {
    let Pattern::Is(value) = plain(pattern) else { return None };
    let (sign, value) = match &value.kind {
        ExprKind::Unary(_, inner) => ("-", inner),
        _ => ("", value),
    };
    let ExprKind::Literal(literal) = &value.kind else { unreachable!("{:?}", value) };
    Some(match literal {
        Literal::Bool(value) => value.to_string(),
        Literal::Nat(0) => "0".to_string(),
        Literal::Nat(value) => format!("{}{}", sign, value),
        Literal::Real(value) => format!("{}{}", sign, value),
        Literal::Char(value) => format!("{:?}", value),
        Literal::Str(value) => format!("{:?}", value),
    })
}

/// The literals in a column, and whether there are other values. There are only two of a `bool`.
fn literals(rows: &[Vec<&Pattern>], first: Option<&Pattern>) -> (Vec<String>, bool) {
    let patterns = rows.iter().map(|row| row[0]).chain(first);
    let mut found: Vec<String> = Vec::new();
    for value in patterns.filter_map(literal) {
        if !found.contains(&value) {
            found.push(value);
        }
    }
    let is_bool = found.iter().any(|value| value == "true" || value == "false");
    if is_bool { (vec!["true".to_string(), "false".to_string()], false) } else { (found, true) }
}

/// What kind of values a column has.
#[derive(Clone)]
enum Kind {
    Cases(Cases),
    /// Like an enum with a single variant.
    Tuple(usize),
    /// All fields that some pattern has, also like a single variant.
    Fields(Vec<String>),
    /// Compared with literals.
    Literals,
}

impl Kind {
    fn of(pattern: &Pattern) -> Option<Kind> {
        match plain(pattern) {
            Pattern::Variant { of, .. } => Some(Kind::Cases(of.clone())),
            Pattern::Several { of, .. } => Some(Kind::Cases(Cases::Union(of.clone()))),
            Pattern::Tuple(values) => Some(Kind::Tuple(values.len())),
            Pattern::Fields { fields, .. } => Some(Kind::Fields(fields.iter().map(|(name, _)| name.clone()).collect())),
            Pattern::Is(_) => Some(Kind::Literals),
            Pattern::Any | Pattern::Bind(_) | Pattern::Each { .. } | Pattern::Part(..) | Pattern::Held(..) | Pattern::Or(_) => None,
        }
    }

    /// Fields can be next to the types of an `A | B`, which come first then.
    fn of_column<'p>(patterns: impl Iterator<Item = &'p Pattern>) -> Option<Kind> {
        let mut all: Vec<String> = Vec::new();
        for kind in patterns.filter_map(Kind::of) {
            let Kind::Fields(names) = kind else { return Some(kind) };
            all.extend(names);
        }
        all.sort();
        all.dedup();
        (!all.is_empty()).then_some(Kind::Fields(all))
    }

    /// The name and number of values of each variant.
    fn variants(&self, env: &Env) -> Vec<(String, usize)> {
        match self {
            Kind::Cases(cases) => env.cases(cases),
            Kind::Tuple(values) => vec![(String::new(), *values)],
            Kind::Fields(names) => vec![(String::new(), names.len())],
            Kind::Literals => unreachable!("literals are not variants"),
        }
    }
}

fn uncovered(env: &Env, rows: Vec<Vec<&Pattern>>, width: usize) -> Vec<Vec<String>> {
    if width == 0 {
        return if rows.is_empty() { vec![Vec::new()] } else { Vec::new() };
    }
    let rows = split(rows);
    let Some(kind) = Kind::of_column(rows.iter().map(|row| row[0])) else {
        let rest = rows.iter().map(|row| row[1..].to_vec()).collect();
        let mut found = uncovered(env, rest, width - 1);
        found.iter_mut().for_each(|row| row.insert(0, "_".to_string()));
        return found;
    };
    let mut found = Vec::new();
    if let Kind::Literals = kind {
        let (values, has_others) = literals(&rows, None);
        let mut rest = |value: Option<&str>| {
            for mut row in uncovered(env, select_value(&rows, value), width - 1) {
                row.insert(0, value.unwrap_or("_").to_string());
                found.push(row);
            }
        };
        values.iter().for_each(|value| rest(Some(value)));
        if has_others {
            rest(None);
        }
        return found;
    }
    for (index, (name, values)) in kind.variants(env).into_iter().enumerate() {
        for mut row in uncovered(env, select(&rows, &kind, index, values), values + width - 1) {
            let rest = row.split_off(values);
            let first = match (&kind, values) {
                (Kind::Cases(_), 0) => name.to_string(),
                (Kind::Fields(names), _) => {
                    let fields = names.iter().zip(&row).filter(|(_, value)| *value != "_");
                    let fields: Vec<_> = fields.map(|(name, value)| format!("{} = {}", name, value)).collect();
                    if fields.is_empty() { "_".to_string() } else { format!("{{{}}}", fields.join(", ")) }
                }
                _ => format!("{}({})", name, row.join(", ")),
            };
            found.push([vec![first], rest].concat());
        }
    }
    found
}

fn useful(env: &Env, rows: Vec<Vec<&Pattern>>, pattern: Vec<&Pattern>) -> bool {
    let Some(first) = pattern.first() else { return rows.is_empty() };
    let rows = split(rows);
    if let Pattern::Or(patterns) = plain(first) {
        return patterns.iter().any(|first| useful(env, rows.clone(), [&[first], &pattern[1..]].concat()));
    }
    let kind = Kind::of_column([*first].into_iter().chain(rows.iter().map(|row| row[0])));
    let of_variant = |kind: &Kind, index: usize, values: usize| {
        let selected = select(&[pattern.clone()], kind, index, values).pop();
        selected.map_or(true, |selected| useful(env, select(&rows, kind, index, values), selected))
    };
    if let Some(Kind::Literals) = kind {
        let still = |value: Option<&str>| useful(env, select_value(&rows, value), pattern[1..].to_vec());
        if let Some(value) = literal(first) {
            return still(Some(&value));
        }
        let (values, has_others) = literals(&rows, Some(first));
        return values.iter().any(|value| still(Some(value))) || has_others && still(None);
    }
    match (plain(first), kind) {
        (Pattern::Variant { index, values, .. }, Some(kind)) => of_variant(&kind, *index, values.len()),
        (Pattern::Several { .. }, Some(kind)) => {
            let fits = |index: &usize| !select(&[pattern.clone()], &kind, *index, 1).is_empty();
            (0..kind.variants(env).len()).filter(fits).any(|index| of_variant(&kind, index, 1))
        }
        (_, Some(kind)) => {
            let variants = kind.variants(env).into_iter().enumerate();
            variants.into_iter().any(|(index, (_, values))| of_variant(&kind, index, values))
        }
        (_, None) => {
            let rest = rows.iter().map(|row| row[1..].to_vec()).collect();
            useful(env, rest, pattern[1..].to_vec())
        }
    }
}
