//! What names refer to, for editors. The checker notes it on the way if it is asked to, also in a program with mistakes.

use super::names::Names;
use super::types::*;
use crate::ast::{self, is_default, Type};
use crate::diagnostics::{Diagnostic, Span};
use std::collections::HashMap;

/// To find out what fits somewhere, an editor puts this name there.
pub const MARKER: &str = "completed__here";

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Target {
    Symbol(Symbol),
    Variant(TypeId, usize),
    Field(TypeId, String),
    /// What a trait asks for.
    Member(TraitId, usize),
    /// A variable or parameter, by its module and where its name starts.
    Local(usize, usize),
}

#[derive(Clone, Debug)]
pub struct Use {
    pub span: Span,
    pub target: Target,
    /// The type, if it is a value with one.
    pub shown: String,
    pub is_definition: bool,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Function,
    Method,
    Test,
    Type,
    Trait,
    Constant,
    Variant,
    Field,
    Variable,
    Keyword,
}

/// Something that could be written at the marker.
#[derive(Clone, Debug, PartialEq)]
pub struct Suggestion {
    pub name: String,
    pub kind: Kind,
    /// Its type or parameters.
    pub detail: String,
}

/// What was found in one body or signature.
#[derive(Clone, Debug, Default)]
pub struct Index {
    pub uses: Vec<Use>,
    pub suggestions: Vec<Suggestion>,
}

impl Index {
    pub fn add(&mut self, other: Index) {
        self.uses.extend(other.uses);
        self.suggestions.extend(other.suggestions);
    }
}

/// Where something is defined.
#[derive(Clone, Debug)]
pub struct Definition {
    pub module: usize,
    pub name: String,
    pub kind: Kind,
    /// Of the name.
    pub span: Span,
    /// The end of what describes it: without the body of a function.
    pub end: usize,
    /// The type of a variant, field or method.
    pub inside: Option<String>,
}

/// Everything that an editor needs to know about a program.
#[derive(Default)]
pub struct Analysis {
    /// With an index into the sources.
    pub errors: Vec<(usize, Diagnostic)>,
    /// For each module, ordered by position. The library is the first one.
    pub uses: Vec<Vec<Use>>,
    pub definitions: HashMap<Target, Definition>,
    /// For methods that implement a trait, what the trait asks for.
    pub implemented: HashMap<Target, Target>,
    pub suggestions: Vec<Suggestion>,
}

/// The names in definitions and imports.
pub fn collect(names: &[Names], env: &Env, analysis: &mut Analysis) {
    for (module, names) in names.iter().enumerate() {
        let mut add = |target: Target, name: &str, kind: Kind, span: &Span, end: usize, inside: Option<String>| {
            let shown = String::new();
            analysis.uses[module].push(Use { span: span.clone(), target: target.clone(), shown, is_definition: true });
            let definition = Definition { module, name: name.to_string(), kind, span: span.clone(), end, inside };
            analysis.definitions.insert(target, definition);
        };
        for (index, def) in names.types.iter().enumerate() {
            let id = TypeId { module, index };
            let (name, span) = &def.name;
            add(Target::Symbol(Symbol::Type(id)), name, Kind::Type, span, def.ty.1.end, None);
            fields(&def.ty.0, &mut |field| {
                add(Target::Field(id, field.name.clone()), &field.name, Kind::Field, &field.name_span, field.ty.1.end, Some(name.clone()));
            });
            if let Type::Enum(variants) = &def.ty.0 {
                for (index, variant) in variants.iter().enumerate() {
                    let (text, span) = &variant.name;
                    // With the bracket after the last value.
                    let end = variant.values.last().map_or(span.end, |value| value.1.end + 1);
                    add(Target::Variant(id, index), text, Kind::Variant, span, end, Some(name.clone()));
                }
            }
        }
        for (index, def) in names.traits.iter().enumerate() {
            let id = TraitId { module, index };
            let (name, span) = &def.name;
            let end = def.members.last().map_or(span.end, |member| member.ty.1.end + 1);
            add(Target::Symbol(Symbol::Trait(id)), name, Kind::Trait, span, end, None);
            for (index, member) in def.members.iter().enumerate() {
                add(Target::Member(id, index), &member.name, Kind::Method, &member.name_span, member.ty.1.end, Some(name.clone()));
            }
        }
        for (index, def) in names.consts.iter().enumerate().filter(|(_, def)| !is_default(&def.name.0)) {
            let symbol = Symbol::Const(ConstId { module, index });
            add(Target::Symbol(symbol), &def.name.0, Kind::Constant, &def.name.1, def.ty.1.end, None);
        }
        for (index, def) in names.funcs.iter().enumerate().filter(|(_, def)| !is_default(&def.func.ident)) {
            let owner = def.func.ty.as_ref().or(def.open.map(|open| &names.opens[open].ty));
            let kind = match owner {
                Some(_) => Kind::Method,
                None if def.func.is_test => Kind::Test,
                None => Kind::Function,
            };
            let target = Target::Symbol(Symbol::Func(FuncId { module, index }));
            let bounds = def.func.generics.iter().flat_map(|generics| &generics.args);
            let end = bounds.map(|param| param.ty.1.end).last().unwrap_or(def.func.rtn.1.end);
            add(target, &def.func.ident, kind, &def.func.ident_span, end, owner.map(|owner| owner.0.to_string()));
        }
        for import in &names.imports {
            for (item, span) in import.items.iter().zip(&import.item_spans) {
                if let Some(symbol) = env.modules[module].scope.get(*item) {
                    let target = Target::Symbol(*symbol);
                    analysis.uses[module].push(Use { span: span.clone(), target, shown: String::new(), is_definition: false });
                }
                if *item == MARKER {
                    let found = names.imported(&import.module);
                    let found = env.modules.iter().find(|other| other.path == found);
                    for name in found.into_iter().flat_map(|other| &other.exported) {
                        if let Some(symbol) = found.and_then(|other| other.scope.get(name)) {
                            analysis.suggestions.push(suggestion(env, name, *symbol));
                        }
                    }
                }
            }
        }
    }
    for interface in &env.modules {
        for def in &interface.impls {
            let members = &env.trait_(def.trait_.id).members;
            for (name, id) in &def.methods {
                if let Some(index) = members.iter().position(|member| member.name == *name) {
                    let target = Target::Symbol(Symbol::Func(*id));
                    analysis.implemented.insert(target, Target::Member(def.trait_.id, index));
                }
            }
        }
    }
    for uses in &mut analysis.uses {
        // In `{name}`, the field comes first, as in `{name = name}`.
        let is_variable = |used: &Use| !matches!(used.target, Target::Field(..));
        uses.sort_by_key(|used| (used.span.start, used.span.end, is_variable(used), !used.is_definition));
        // The same place can be checked several times.
        uses.dedup_by(|a, b| a.span == b.span && a.target == b.target);
    }
}

fn fields<'a>(ty: &'a Type, add: &mut dyn FnMut(&'a ast::Item)) {
    match ty {
        Type::Struct(items) => items.iter().for_each(add),
        Type::Intersection(a, b) => {
            fields(&a.0, add);
            fields(&b.0, add);
        }
        _ => {}
    }
}

/// The type that a field of a value was defined in.
pub fn owner_of_field(names: &[Names], named: impl Iterator<Item = TypeId>, name: &str) -> Option<TypeId> {
    named.into_iter().find(|id| {
        let mut found = false;
        fields(&names[id.module].types[id.index].ty.0, &mut |field| found |= field.name == name);
        found
    })
}

pub fn suggestion(env: &Env, name: &str, symbol: Symbol) -> Suggestion {
    let (kind, detail) = match symbol {
        Symbol::Type(_) => (Kind::Type, String::new()),
        Symbol::Trait(_) => (Kind::Trait, String::new()),
        Symbol::Const(id) => (Kind::Constant, env.show(&env.const_(id).ty)),
        Symbol::Func(id) => (Kind::Function, signature(env, env.func(id), false)),
    };
    Suggestion { name: name.to_string(), kind, detail }
}

/// `(a: i32, b: String) -> bool`, for a method without the first one.
pub fn signature(env: &Env, func: &FuncDef, is_method: bool) -> String {
    let params = func.params.iter().skip(is_method as usize).map(|param| {
        let permission = param.permission.as_ref().map_or(String::new(), |permission| format!("{} ", permission));
        let name = param.name.as_deref().unwrap_or("_");
        let default = if func.defaults.contains_key(name) { " = ..." } else { "" };
        // The second `Show` in `(a: Show, b: Show)` is called `Show of b` in errors.
        let ty = env.show(&param.ty);
        let ty = ty.strip_suffix(&format!(" of {}", name)).unwrap_or(&ty);
        format!("{}: {}{}{}", name, permission, ty, default)
    });
    // `-> Show` is `Show of f` there.
    let result = env.show(&func.result);
    let result = if func.hides.is_some() { result.strip_suffix(&format!(" of {}", func.name)).unwrap_or(&result) } else { &result };
    format!("({}) -> {}", params.collect::<Vec<_>>().join(", "), result)
}

/// Everything that can be used by its name in a module, and `is_type` says for what.
pub fn in_scope(env: &Env, module: usize, is_type: bool) -> Vec<Suggestion> {
    let own = env.modules[module].scope.iter();
    let prelude = &env.modules[PRELUDE];
    let shared = prelude.scope.iter().filter(|(name, _)| prelude.exported.contains(*name) && !env.modules[module].scope.contains_key(*name));
    let mut found: Vec<Suggestion> = own
        .chain(shared)
        .filter(|(name, symbol)| !name.starts_with('"') && (!is_type || matches!(symbol, Symbol::Type(_) | Symbol::Trait(_))))
        .map(|(name, symbol)| suggestion(env, name, *symbol))
        .collect();
    let prims = ["bool", "char", "String", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64"];
    found.extend(prims.map(|name| Suggestion { name: name.to_string(), kind: Kind::Type, detail: String::new() }));
    if !is_type {
        let variants = [module, PRELUDE].into_iter().flat_map(|module| &env.modules[module].variants);
        for (name, all) in variants {
            for (id, _) in all {
                let detail = env.type_(*id).name.clone();
                found.push(Suggestion { name: name.clone(), kind: Kind::Variant, detail });
            }
        }
        let keywords = ["let", "if", "elif", "else", "match", "for", "while", "return", "break", "continue", "yield", "fn", "const", "true", "false", "and", "or", "not"];
        found.extend(keywords.map(|name| Suggestion { name: name.to_string(), kind: Kind::Keyword, detail: String::new() }));
    }
    found
}
