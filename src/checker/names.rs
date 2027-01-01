//! Step 1: list what each module defines, looking at nothing but that module.

use super::sizes::Sizes;
use super::types::*;
use crate::ast::*;
use crate::diagnostics::{Diagnostic, Span};
use crate::library;
use crate::packages::Imports;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

/// The definitions of one module, in the order that their ids follow.
pub struct Names<'a> {
    pub path: String,
    /// What the package of the module can import.
    pub visible: Arc<Imports>,
    pub types: Vec<&'a DefType>,
    /// For each of them, the constants and functions with the defaults of its fields.
    pub defaults: Vec<BTreeMap<String, Symbol>>,
    pub traits: Vec<&'a Trait>,
    pub consts: Vec<&'a Const>,
    pub funcs: Vec<FuncAst<'a>>,
    pub opens: Vec<&'a Open>,
    /// Those of them that are only `def Trait & Type`, without any methods.
    pub asking: BTreeSet<usize>,
    pub imports: Vec<Import<'a>>,
    pub defined: HashMap<&'a str, Definition>,
    pub errors: Vec<Diagnostic>,
    pub has_c: bool,
    /// Note what names refer to.
    pub is_indexing: bool,
    /// The names of constants that could be sizes here, among others.
    pub maybe_sizes: &'a BTreeSet<String>,
    /// The same for all modules.
    pub sizes: Arc<Sizes>,
}

pub struct FuncAst<'a> {
    pub func: &'a Func,
    /// The `open` block it is in, as an index into `opens`.
    pub open: Option<usize>,
    /// The constants and functions with the defaults of its parameters.
    pub defaults: BTreeMap<String, Symbol>,
}

pub struct Import<'a> {
    pub module: String,
    /// `Add & Number` is stored as `Number^Add`.
    pub items: Vec<&'a str>,
    pub item_spans: Vec<Span>,
    pub module_span: Span,
    /// Others can import these names from here as well.
    pub exported: bool,
}

#[derive(Clone)]
pub struct Definition {
    pub symbol: Symbol,
    pub span: Span,
    pub exported: bool,
}

impl<'a> Names<'a> {
    pub fn collect(module: usize, path: String, visible: Arc<Imports>, program: &'a Program, sizes: Arc<Sizes>) -> Self {
        let mut names = Names {
            path,
            visible,
            types: Vec::new(),
            defaults: Vec::new(),
            traits: Vec::new(),
            consts: Vec::new(),
            funcs: Vec::new(),
            opens: Vec::new(),
            asking: BTreeSet::new(),
            imports: Vec::new(),
            defined: HashMap::new(),
            errors: Vec::new(),
            has_c: false,
            is_indexing: false,
            maybe_sizes: &program.maybe_sizes,
            sizes,
        };
        // The `open` blocks around the current definition. One that is never closed
        // lasts until the end of the file.
        let mut open_blocks: Vec<usize> = Vec::new();
        for def in &program.defs {
            match def {
                Def::Type(def) => {
                    let symbol = Symbol::Type(TypeId { module, index: names.types.len() });
                    names.define(&def.name.0, &def.name.1, symbol, def.exported);
                    names.types.push(def);
                    let defaults = names.add_defaults(module, &def.defaults);
                    names.defaults.push(defaults);
                }
                Def::Trait(def) => {
                    let symbol = Symbol::Trait(TraitId { module, index: names.traits.len() });
                    names.define(&def.name.0, &def.name.1, symbol, def.exported);
                    names.traits.push(def);
                }
                Def::Const(def) => {
                    let symbol = Symbol::Const(ConstId { module, index: names.consts.len() });
                    names.define(&def.name.0, &def.name.1, symbol, def.exported);
                    names.consts.push(def);
                }
                Def::Func(func) => {
                    let open = open_blocks.last().copied();
                    if func.ty.is_none() && open.is_none() {
                        let symbol = Symbol::Func(FuncId { module, index: names.funcs.len() });
                        names.define(&func.ident, &func.ident_span, symbol, func.exported);
                    }
                    let place = names.funcs.len();
                    names.funcs.push(FuncAst { func, open, defaults: BTreeMap::new() });
                    names.funcs[place].defaults = names.add_defaults(module, &func.defaults);
                }
                Def::Open(open) => {
                    open_blocks.push(names.opens.len());
                    names.opens.push(open);
                }
                Def::Implement(def) => {
                    names.asking.insert(names.opens.len());
                    names.opens.push(&def.open);
                }
                Def::Close(close) => {
                    let closing = close.ty.0.to_string();
                    let message = match open_blocks.pop() {
                        None => format!("`close {}` has no matching `open`", closing),
                        Some(index) => {
                            let opened = names.opens[index].ty.0.to_string();
                            if opened == closing {
                                continue;
                            }
                            format!("expected `close {}`, found `close {}`", opened, closing)
                        }
                    };
                    names.errors.push(Diagnostic::new(message, close.ty.1.clone()));
                }
                Def::Import(ImportStatement::From(import)) => names.imports.push(Import {
                    module: import.module_path.join("."),
                    items: import.items.iter().map(String::as_str).collect(),
                    item_spans: import.item_spans.clone(),
                    module_span: import.module_span.clone(),
                    exported: import.exported,
                }),
                Def::Import(ImportStatement::Direct(import)) => names.imports.push(Import {
                    module: import.module_path.join("."),
                    items: vec![&import.item],
                    item_spans: vec![import.item_span.clone()],
                    module_span: import.module_span.clone(),
                    exported: import.exported,
                }),
            }
        }
        names
    }

    fn add_defaults(&mut self, module: usize, values: &'a [(String, Default)]) -> BTreeMap<String, Symbol> {
        let mut found = BTreeMap::new();
        for (name, value) in values {
            let symbol = match value {
                Default::Const(value) => {
                    self.consts.push(value);
                    Symbol::Const(ConstId { module, index: self.consts.len() - 1 })
                }
                Default::Func(func) => {
                    self.funcs.push(FuncAst { func, open: None, defaults: BTreeMap::new() });
                    Symbol::Func(FuncId { module, index: self.funcs.len() - 1 })
                }
            };
            found.insert(name.clone(), symbol);
        }
        found
    }

    fn define(&mut self, name: &'a str, span: &Span, symbol: Symbol, exported: bool) {
        if let Some(first) = self.defined.get(name) {
            let message = format!("`{}` is already defined", name);
            self.errors.push(Diagnostic::new(message, span.clone()).with_note("the first one is here", first.span.clone()));
        } else {
            self.defined.insert(name, Definition { symbol, span: span.clone(), exported });
        }
    }

    /// The full path of a module that is written like this in this one.
    pub fn imported(&self, module: &str) -> String {
        if let Some(name) = library::inside(module) {
            return name;
        }
        match self.visible.dependencies.get(module) {
            Some(prefix) => format!("{}mod", prefix),
            None => format!("{}{}", self.visible.prefix, module),
        }
    }

    /// The type parameters of a type or trait. The first one of a trait is the type that implements it.
    pub fn type_params(&self, symbol: Symbol) -> &'a [Item] {
        match symbol {
            Symbol::Type(id) => self.types[id.index].generics.as_ref().map_or(&[], |generics| &generics.args),
            Symbol::Trait(id) => &self.traits[id.index].generics.args,
            _ => &[],
        }
    }
}

pub fn is_size(param: &Item) -> bool {
    matches!(param.ty.0, Type::AnySize)
}
