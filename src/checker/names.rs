//! Step 1: list what each module defines, looking at nothing but that module.

use super::sizes::Sizes;
use super::types::*;
use crate::ast::*;
use crate::diagnostics::{Diagnostic, Span};
use crate::library;
use crate::packages::Imports;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

/// The definitions of one module, in the order that their ids follow.
pub struct Names<'a> {
    pub path: String,
    /// What the package of the module can import.
    pub visible: Arc<Imports>,
    pub types: Vec<&'a DefType>,
    pub traits: Vec<&'a Trait>,
    pub consts: Vec<&'a Const>,
    pub funcs: Vec<FuncAst<'a>>,
    pub opens: Vec<&'a Open>,
    pub imports: Vec<Import<'a>>,
    pub defined: HashMap<&'a str, Definition>,
    pub errors: Vec<Diagnostic>,
    pub has_c: bool,
    /// Note what names refer to.
    pub is_indexing: bool,
    /// The names of constants that could be sizes here, among others.
    pub maybe_sizes: &'a BTreeSet<String>,
    /// How many values the tuples in the text have.
    pub lengths: &'a BTreeSet<usize>,
    /// The same for all modules.
    pub sizes: Arc<Sizes>,
}

pub struct FuncAst<'a> {
    pub func: &'a Func,
    /// The `open` block it is in, as an index into `opens`.
    pub open: Option<usize>,
    /// This is for tuples with so many values, and made from the function at this position.
    pub made: Option<(usize, usize)>,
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
            traits: Vec::new(),
            consts: Vec::new(),
            funcs: Vec::new(),
            opens: Vec::new(),
            imports: Vec::new(),
            defined: HashMap::new(),
            errors: Vec::new(),
            has_c: false,
            is_indexing: false,
            maybe_sizes: &program.maybe_sizes,
            lengths: &program.lengths,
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
                    names.funcs.push(FuncAst { func, open, made: None });
                }
                Def::Open(open) => {
                    open_blocks.push(names.opens.len());
                    names.opens.push(open);
                }
                Def::Implement(def) => match &def.equals {
                    Some(func) if module == PRELUDE || !has_own_equal(program) => names.funcs.push(FuncAst { func, open: None, made: None }),
                    // Without methods, it is all there is.
                    _ => names.opens.push(&def.open),
                },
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

    /// Methods for all tuples are written once. Add one for each of these lengths, after all others, so that no position changes.
    pub fn add_lengths(&mut self, lengths: &BTreeSet<usize>) {
        let is_for_tuples = |item: &FuncAst| {
            let block = item.open.and_then(|open| self.opens[open].generics.as_ref());
            block.iter().copied().chain(&item.func.generics).flat_map(|generics| &generics.args).any(|param| matches!(param.ty.0, Type::AnyTuple(_)))
        };
        let written: Vec<_> = self.funcs.iter().enumerate().filter(|(_, item)| is_for_tuples(item)).map(|(index, item)| (index, item.func, item.open)).collect();
        for (index, func, open) in written {
            self.funcs.extend(lengths.iter().map(|length| FuncAst { func, open, made: Some((index, *length)) }));
        }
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

    /// For each type parameter, whether it is a size.
    pub fn trait_params(&self, id: TraitId) -> Vec<bool> {
        self.traits[id.index].generics.args.iter().map(is_size).collect()
    }

    pub fn type_params(&self, id: TypeId) -> Vec<bool> {
        self.types[id.index].generics.iter().flat_map(|generics| &generics.args).map(is_size).collect()
    }
}

/// Whether `Equal` is not the one of the library.
fn has_own_equal(program: &Program) -> bool {
    program.defs.iter().any(|def| match def {
        Def::Trait(def) => def.name.0 == "Equal",
        Def::Import(ImportStatement::From(import)) => import.items.iter().any(|item| item == "Equal"),
        Def::Import(ImportStatement::Direct(import)) => import.item == "Equal",
        _ => false,
    })
}

fn is_size(param: &Item) -> bool {
    matches!(param.ty.0, Type::AnySize)
}
