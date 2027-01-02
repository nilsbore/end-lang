//! Step 2: turn the definitions of a module into its interface, using only the names that
//! other modules define. Step 3: merge the interfaces.

use super::index::{Index, Kind, Suggestion, Target, Use, MARKER};
use super::foreign;
use super::infer::{matches, Infer};
use super::names::{self, Names};
use super::permissions::{is_mut, passing, Passing};
use super::offers;
use super::sizes::{self, Size};
use super::types::*;
use crate::ast::{self, Generics, PartsKind, Item, LiteralType, Permission, PermissionKind, Place, QualifiedType, Type};
use crate::hints;
use crate::library;
use crate::diagnostics::{Diagnostic, Note, Span, Spanned};
use crate::graph::cycles;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::Arc;

#[derive(Clone)]
pub struct TypeParam {
    pub name: Arc<str>,
    pub is_size: bool,
    /// As in `for F: (A) -> B`.
    pub is_function: bool,
    /// What a method of a trait gives, as in `Param`.
    pub is_hidden: bool,
}

/// `dyn (A) -> B`
fn is_any_function(ty: &Type) -> bool {
    matches!(ty, Type::Dyn(inner) if matches!(inner.0, Type::Func(..))) || matches!(ty, Type::Func(..))
}

/// Whether this asks for a function.
fn is_function(ty: &Type) -> bool {
    match ty {
        Type::Func(..) => true,
        Type::Intersection(a, b) => is_function(&a.0) || is_function(&b.0),
        _ => false,
    }
}

impl TypeParam {
    fn param(&self, index: usize) -> Param {
        Param { index, name: self.name.clone(), is_function: self.is_function, is_hidden: self.is_hidden }
    }

    pub fn of(param: &GenericParam) -> Self {
        TypeParam { name: param.name.clone(), is_size: param.is_size, is_function: param.is_function(), is_hidden: param.is_hidden }
    }
}

/// Sizes are used as an `i32`.
const LARGEST_SIZE: u64 = i32::MAX as u64;

/// Stands for the type that implements a trait, as long as nobody knows that. In `Add & Vec2`, the default of an argument can be `Vec2`.
const SELF: usize = usize::MAX;

fn for_self(trait_: TraitRef, ty: &Ty) -> TraitRef {
    TraitRef { args: trait_.args.iter().map(|arg| for_self_in(arg, ty)).collect(), ..trait_ }
}

fn for_self_in(arg: &Ty, ty: &Ty) -> Ty {
    arg.map(&mut |arg| matches!(arg, Ty::Param(Param { index: SELF, .. })).then(|| ty.clone()))
}

/// All names in a type.
fn mentioned<'t>(ty: &'t Type, names: &mut Vec<&'t str>) {
    let mut each = |ty: &'t Spanned<Type>| mentioned(&ty.0, names);
    match ty {
        Type::Ident(name) => {
            name.type_args.iter().for_each(each);
            names.extend(name.path.iter().map(|(name, _)| &name[..]));
        }
        Type::Parts(_, ty) | Type::Permission(_, ty) | Type::Dyn(ty) => each(ty),
        Type::Arithmetic(a, _, b) | Type::Intersection(a, b) => [a, b].into_iter().for_each(|ty| each(ty)),
        Type::Tuple(types) | Type::Union(types) => types.iter().for_each(each),
        Type::Struct(items) => items.iter().for_each(|item| each(&item.ty)),
        Type::Func(params, result) => params.iter().chain([&**result]).for_each(each),
        Type::Enum(variants) => variants.iter().flat_map(|variant| &variant.values).for_each(each),
        Type::Literal(_) | Type::UniverseType | Type::AnySize | Type::Size(_) | Type::Opaque => {}
    }
}

/// Why a trait cannot be used everywhere.
fn says_nothing(def: &TraitDef) -> String {
    let is_hidden = |ty: &Ty| ty.any(&mut |ty| matches!(ty, Ty::Param(Param { is_hidden: true, .. })));
    let member = def.members.iter().find(|member| is_hidden(&member.result)).expect("a trait has these types from its methods");
    let param = def.generics.iter().find(|param| param.is_hidden).expect("it has one");
    format!("Each implementation of `{}` has a type of its own for the `{}` that `{}` gives", def.name, param.name, member.name)
}

/// Whether there can be a trait or function type in what the methods of a trait give. Most traits have none, and need nothing from the modules around theirs.
fn may_hide(names: &[Names], module: usize, def: &ast::Trait) -> bool {
    fn is_any(ty: &Type, test: &dyn Fn(&str) -> bool) -> bool {
        match ty {
            Type::Func(..) => true,
            Type::Ident(name) => name.path.first().map_or(false, |(name, _)| test(name)) || name.type_args.iter().any(|(ty, _)| is_any(ty, test)),
            Type::Tuple(types) => types.iter().any(|(ty, _)| is_any(ty, test)),
            Type::Struct(items) => items.iter().any(|item| is_any(&item.ty.0, test)),
            Type::Intersection(a, b) => is_any(&a.0, test) || is_any(&b.0, test),
            Type::Permission(_, ty) => is_any(&ty.0, test),
            _ => false,
        }
    }
    let is_param = |name: &str| def.generics.args.iter().any(|param| param.name == name);
    let is_trait = |names: &Names, name: &str| matches!(names.defined.get(name).map(|def| def.symbol), Some(Symbol::Trait(_)));
    let is_imported = |name: &str| names[module].imports.iter().any(|import| import.items.iter().any(|item| **item == *name));
    let test = |name: &str| !is_param(name) && (is_trait(&names[module], name) || is_trait(&names[PRELUDE], name) || is_imported(name));
    def.members.iter().any(|item| matches!(&item.ty.0, Type::Func(_, result) if is_any(&result.0, &test)))
}

/// Resolves the types written in one module.
pub struct Resolver<'a> {
    /// All modules, as `names[module]`.
    names: &'a [Names<'a>],
    scope: &'a BTreeMap<String, Symbol>,
    prelude: &'a Names<'a>,
    module: usize,
    /// The names for an `A | B` that are being looked up, and those that were.
    expanding: Vec<TypeId>,
    expanded: HashMap<TypeId, Ty>,
    /// One of them led back to itself.
    is_cyclic: bool,
    /// The types and traits whose defaults are being looked up, and the defaults of those that were.
    filling: Vec<Symbol>,
    filled: HashMap<Symbol, Vec<Option<Ty>>>,
    /// The traits whose methods are being looked at, for what they do not say about their results, and those that were. `None` if there is nothing.
    revealing: Vec<TraitId>,
    revealed: HashMap<TraitId, Option<Arc<TraitDef>>>,
    /// Those that led back to themselves.
    endless: Vec<TraitId>,
    /// The type parameters that can be used at this point.
    pub params: Vec<TypeParam>,
    /// Other names for types, from a `const for field: F in ...`.
    pub aliases: Vec<(String, Ty)>,
    /// Inside the type of a result, the origins of each `ref`.
    origins: Option<Vec<Option<Spanned<Place>>>>,
    /// In the signature of a function, where a trait or `(A) -> B` stands for some type with that.
    unnamed: Option<Unnamed>,
    /// Why there can be none here.
    is_exact: Option<&'static str>,
    /// Directly in the definition of a type, the private fields so far.
    private: Option<BTreeSet<String>>,
    /// This is a bound, and what was after the `fields` or `tuple` in it.
    is_bound: bool,
    of_parts: Option<(PartsKind, Spanned<Type>)>,
    pub claims: Claims,
    pub errors: Vec<Diagnostic>,
    pub index: Index,
}

const IN_DYN: &str = "a `dyn` has to say exactly what it takes and gives";
const IN_GENERIC_MEMBER: &str = "whoever calls this method decides some of its types, and the result could be another one for each";
const IN_BOUND: &str = "only parameters and results of functions can have one in their type";

/// The types in a signature of which only a trait or function type is written.
struct Unnamed {
    /// In a parameter, each is a type parameter. In the result, it is a type that only this function knows.
    of: Option<(FuncId, Vec<Ty>)>,
    /// The parameter that they are in.
    item: String,
    /// In a trait, each is what an implementation gives.
    is_hidden: bool,
    found: Vec<(Arc<str>, Asked)>,
}

/// What such a type has to have.
#[derive(Clone)]
enum Asked {
    Written(Spanned<Type>),
    /// A method of a trait gives it, and that trait is in a bound here.
    Known(Bound, Span),
}

impl Asked {
    fn is_function(&self) -> bool {
        match self {
            Asked::Written((ty, _)) => is_function(ty),
            Asked::Known(bound, _) => matches!(bound.ty, Some(Ty::Func(..))),
        }
    }
}

/// The parts of an intersection as it was written.
#[derive(Default)]
struct Parts {
    /// A type that cannot be combined with named types or fields.
    base: Option<(Ty, Span)>,
    meet: Meet,
    traits: Vec<(TraitRef, Span)>,
    /// What is after `fields` or `tuple`, in a bound.
    of_parts: Option<(PartsKind, Spanned<Type>)>,
    universe: bool,
    failed: bool,
}

impl<'a> Resolver<'a> {
    pub fn new(names: &'a [Names<'a>], module: usize, scope: &'a BTreeMap<String, Symbol>) -> Self {
        Resolver {
            names,
            scope,
            prelude: &names[PRELUDE],
            module,
            expanding: Vec::new(),
            expanded: HashMap::new(),
            is_cyclic: false,
            filling: Vec::new(),
            filled: HashMap::new(),
            revealing: Vec::new(),
            revealed: HashMap::new(),
            endless: Vec::new(),
            params: Vec::new(),
            aliases: Vec::new(),
            is_bound: false,
            of_parts: None,
            origins: None,
            unnamed: None,
            is_exact: None,
            private: None,
            claims: Claims::default(),
            errors: Vec::new(),
            index: Index::default(),
        }
    }

    fn error(&mut self, message: impl Into<String>, span: &Span) {
        self.errors.push(Diagnostic::new(message, span.clone()));
    }

    fn lookup(&self, name: &str) -> Option<Symbol> {
        let prelude =
            || self.prelude.defined.get(name).filter(|def| def.exported).map(|def| def.symbol);
        self.scope.get(name).copied().or_else(prelude)
    }

    /// The type of a value. Its claims are recorded.
    pub fn value(&mut self, ty: &Spanned<Type>) -> Ty {
        let private = self.private.take();
        let (result, traits) = self.value_and_traits(ty);
        self.private = private;
        for (trait_, span) in traits {
            self.claims.trait_args.push((result.clone(), trait_.clone(), span.clone()));
            self.claims.traits.push((result.clone(), trait_, span));
        }
        result
    }

    fn value_and_traits(&mut self, ty: &Spanned<Type>) -> (Ty, Vec<(TraitRef, Span)>) {
        if let Type::Permission(permission, inner) = &ty.0 {
            return (self.held(permission, inner, &ty.1), Vec::new());
        }
        if let Type::Union(types) = &ty.0 {
            return (self.exactly("each type in an `A | B` has to be known", |resolver| resolver.union(types)), Vec::new());
        }
        // For what comes after it, this is a type like all others, and no bound.
        let is_bound = std::mem::take(&mut self.is_bound);
        let found = self.value_of_parts(ty);
        self.is_bound = is_bound;
        found
    }

    /// Nothing in there can be written with only a trait, for this reason.
    fn exactly<U>(&mut self, because: &'static str, resolve: impl FnOnce(&mut Self) -> U) -> U {
        let around = (self.unnamed.take(), self.is_exact.replace(because));
        let result = resolve(self);
        (self.unnamed, self.is_exact) = around;
        result
    }

    /// Some type with this trait, or that can be called like this. What that has to have is resolved later.
    fn unnamed(&mut self, ty: &Spanned<Type>) -> Option<Ty> {
        self.unnamed.as_ref()?;
        let (written, _) = self.any_type_with(ty)?;
        let written = written.clone();
        Some(self.add_unnamed(written.0.to_string(), Asked::Written(written)))
    }

    fn add_unnamed(&mut self, text: String, asked: Asked) -> Ty {
        let index = self.unnamed.as_ref().map_or(0, |unnamed| unnamed.found.len());
        let unnamed = self.unnamed.as_mut().expect("only signatures have them");
        let is_new = |name: &str, unnamed: &Unnamed| !unnamed.found.iter().any(|(other, _)| **other == *name);
        // The second `Show` in `(a: Show, b: Show)` is called `Show of b` in errors.
        let more = (2..).map(|count| format!("{} {} of {}", text, count, unnamed.item));
        let names = [text.clone(), format!("{} of {}", text, unnamed.item)].into_iter().chain(more);
        let name: Arc<str> = names.into_iter().find(|name| is_new(name, unnamed)).expect("there are endless ones").into();
        unnamed.found.push((name, asked));
        self.unnamed_type(index)
    }

    fn unnamed_type(&self, index: usize) -> Ty {
        let unnamed = self.unnamed.as_ref().expect("only signatures have them");
        let (name, asked) = &unnamed.found[index];
        match &unnamed.of {
            Some((func, args)) => Ty::Hidden(HiddenId { func: *func, part: index }, args.clone()),
            None => {
                let is_hidden = unnamed.is_hidden || matches!(asked, Asked::Known(..));
                Ty::Param(Param { index: self.params.len() + index, name: name.clone(), is_function: asked.is_function(), is_hidden })
            }
        }
    }

    /// The definition of a trait, if it has a method such as `numbers: (T) -> Iterate[i32]`. Then it has a parameter for each type that it does not
    /// say, after those that are written. They are the same wherever it is used.
    fn hiding(&mut self, id: TraitId) -> Option<Arc<TraitDef>> {
        if let Some(known) = self.revealed.get(&id) {
            return known.clone();
        }
        // It can mention itself, as in `dyn Node`.
        if self.revealing.contains(&id) {
            return None;
        }
        let names = self.names;
        let def = names[id.module].traits[id.index];
        let found = may_hide(names, id.module, def).then(|| {
            let scope = match id.module == self.module {
                true => self.scope.clone(),
                false => scope(id.module, names, &mut Vec::new()),
            };
            // Mistakes are reported where it is defined.
            let mut resolver = Resolver::new(names, id.module, &scope);
            resolver.filling = self.filling.clone();
            resolver.revealing = self.revealing.clone();
            let found = resolver.trait_def(def);
            self.endless.extend(resolver.endless.into_iter().filter(|other| *other != id));
            found
        });
        let found = found.filter(|def| def.is_hiding()).map(Arc::new);
        self.revealed.insert(id, found.clone());
        found
    }

    /// Adds the arguments for what a trait does not say. In a bound, each is one more type parameter.
    fn add_hidden(&mut self, id: TraitId, args: &mut Vec<Ty>, span: &Span) -> bool {
        if self.revealing.contains(&id) && self.is_bound && self.unnamed.is_some() {
            self.endless.push(id);
            return false;
        }
        let Some(def) = self.hiding(id) else { return true };
        let hidden = &def.generics[1 + args.len()..];
        if !self.is_bound {
            // The implementation decides them, and everywhere else this is an error.
            args.extend(hidden.iter().map(|_| Ty::Error));
            return true;
        }
        if self.unnamed.is_none() {
            self.error(format!("{}. So it can only be the bound of a type parameter of a function or implementation for now", says_nothing(&def)), span);
            return false;
        }
        let own = Ty::Param(Param { index: SELF, name: "Self".into(), is_function: false, is_hidden: false });
        let first = self.unnamed.as_ref().map_or(0, |unnamed| unnamed.found.len());
        for param in hidden {
            args.push(self.add_unnamed(param.name.to_string(), Asked::Known(param.bound.clone(), span.clone())));
        }
        // These can mention each other.
        let all: Vec<Ty> = std::iter::once(own).chain(args.iter().cloned()).collect();
        for (_, asked) in &mut self.unnamed.as_mut().expect("it was just looked at").found[first..] {
            if let Asked::Known(bound, _) = asked {
                *bound = bound.subst(&all);
            }
        }
        true
    }

    /// What these types have to have. The bound of one can have others in it, as in `(T) -> Iterate[U]`.
    fn unnamed_bounds(&mut self) -> Vec<(Arc<str>, Spanned<String>, Bound)> {
        let mut bounds = Vec::new();
        while let Some((name, asked)) = self.unnamed.as_ref().and_then(|unnamed| unnamed.found.get(bounds.len())).cloned() {
            let ty = self.unnamed_type(bounds.len());
            bounds.push(match asked {
                Asked::Written(written) => {
                    let bound = self.bound_of(ty, &written);
                    (name, (written.0.to_string(), written.1), bound)
                }
                Asked::Known(bound, span) => (name.clone(), (name.to_string(), span), bound),
            });
        }
        self.unnamed = None;
        bounds
    }

    fn value_of_parts(&mut self, ty: &Spanned<Type>) -> (Ty, Vec<(TraitRef, Span)>) {
        if let Some(ty) = self.unnamed(ty) {
            return (ty, Vec::new());
        }
        let mut parts = Parts::default();
        self.parts(ty, &mut parts);
        if parts.failed {
            return (Ty::Error, Vec::new());
        }
        if parts.universe {
            self.error("`type` can only be used as the bound of a type parameter", &ty.1);
            return (Ty::Error, Vec::new());
        }
        let traits = std::mem::take(&mut parts.traits);
        match self.combine(parts) {
            Some(result) => {
                if self.refuse_hiding(&traits) {
                    return (Ty::Error, Vec::new());
                }
                self.claims.types.push((result.clone(), ty.1.clone()));
                let traits = traits.into_iter().map(|(trait_, span)| (for_self(trait_, &result), span)).collect();
                (result, traits)
            }
            None => {
                let because = self.is_exact.unwrap_or(IN_BOUND);
                self.error(format!("`{0}` is a trait, and cannot be a type here, because {1}. Use a type parameter: `T` with `for T: {0}`, or `dyn {0}` for a value on the heap", ty.0, because), &ty.1);
                (Ty::Error, Vec::new())
            }
        }
    }

    /// `Person & Numbers` would need a place for what `Numbers` does not say.
    fn refuse_hiding(&mut self, traits: &[(TraitRef, Span)]) -> bool {
        let found = traits.iter().find_map(|(trait_, span)| Some((self.hiding(trait_.id)?, span.clone())));
        if let Some((def, span)) = &found {
            self.error(format!("{}. So it can only be a bound for now: write a type parameter, as in `x: T` with `for T: {}`", says_nothing(def), def.name), span);
        }
        found.is_some()
    }

    /// `A | B`
    fn union(&mut self, types: &[Spanned<Type>]) -> Ty {
        let mut found: Vec<Ty> = Vec::new();
        let mut failed = false;
        for written in types {
            let ty = self.value(written);
            // One of them can have a name for several.
            let parts = if let Ty::Union(parts) = ty { parts } else { vec![ty] };
            for ty in parts {
                let same = found.iter().find(|other| other.head() == ty.head());
                match (ty.head(), same) {
                    (None, _) => {
                        if ty != Ty::Error {
                            let message = "only types with a name can be in an `A | B`. Define one with `def type`";
                            self.error(message, &written.1);
                        }
                        failed = true;
                    }
                    (_, Some(same)) if *same != ty => {
                        let message = "an `A | B` cannot have the same type with different arguments, because a \
                                       pattern could not tell them apart";
                        self.error(message, &written.1);
                        failed = true;
                    }
                    (_, Some(_)) => {}
                    (_, None) => found.push(ty),
                }
            }
        }
        if failed { Ty::Error } else { Ty::union(found) }
    }

    /// If this is a name for an `A | B`, that is what it means everywhere.
    fn expand(&mut self, id: TypeId, args: &[Ty]) -> Option<Ty> {
        let names = self.names;
        let def = names[id.module].types[id.index];
        let Type::Union(types) = &def.ty.0 else { return None };
        if !self.expanded.contains_key(&id) {
            let ty = if self.expanding.contains(&id) {
                Ty::Error
            } else {
                let scope = match id.module == self.module {
                    true => self.scope.clone(),
                    false => scope(id.module, names, &mut Vec::new()),
                };
                // Mistakes are reported where it is defined.
                let mut resolver = Resolver::new(names, id.module, &scope);
                resolver.expanding = [&self.expanding[..], &[id]].concat();
                resolver.revealing = self.revealing.clone();
                resolver.generics(&def.generics);
                let ty = resolver.union(types);
                self.is_cyclic |= resolver.is_cyclic;
                ty
            };
            self.expanded.insert(id, ty);
        }
        Some(self.expanded[&id].subst(args))
    }

    /// Adds the defaults of type parameters that are left out.
    fn fill(&mut self, symbol: Symbol, args: &mut Vec<Ty>) {
        let defaults = self.default_types(symbol);
        let is_trait = matches!(symbol, Symbol::Trait(_));
        let mut all: Vec<Ty> = is_trait.then(|| Ty::Param(Param { index: SELF, name: "Self".into(), is_function: false, is_hidden: false })).into_iter().collect();
        all.append(args);
        for default in &defaults[all.len()..] {
            let next = default.as_ref().map_or(Ty::Error, |ty| ty.subst(&all));
            all.push(next);
        }
        *args = all.split_off(is_trait as usize);
    }

    /// What the type parameters of a type or trait are if nobody says it.
    fn default_types(&mut self, symbol: Symbol) -> Vec<Option<Ty>> {
        let (Symbol::Type(TypeId { module, .. }) | Symbol::Trait(TraitId { module, .. })) = symbol else { return Vec::new() };
        if let Some(known) = self.filled.get(&symbol) {
            return known.clone();
        }
        let names = self.names;
        let params = names[module].type_params(symbol);
        if self.filling.contains(&symbol) {
            self.is_cyclic = true;
            return params.iter().map(|_| Some(Ty::Error)).collect();
        }
        let name_of = |param: &Item| match &param.default_type.as_ref()?.0 {
            Type::Ident(name) if name.path.len() == 1 && name.type_args.is_empty() => params.iter().position(|param| param.name == name.path[0].0),
            _ => None,
        };
        // Most of them only name another parameter, and need nothing from that module.
        let is_plain = params.iter().all(|param| param.default_type.is_none() || name_of(param).is_some());
        let scope = match is_plain {
            true => BTreeMap::new(),
            false if module == self.module => self.scope.clone(),
            false => scope(module, names, &mut Vec::new()),
        };
        // Mistakes are reported where it is defined.
        let mut resolver = Resolver::new(names, module, &scope);
        resolver.filling = [&self.filling[..], &[symbol]].concat();
        resolver.revealing = self.revealing.clone();
        resolver.params = params.iter().map(|param| TypeParam { name: param.name.as_str().into(), is_size: names::is_size(param), is_function: is_function(&param.ty.0), is_hidden: false }).collect();
        let found: Vec<_> = params.iter().map(|param| param.default_type.as_ref().map(|ty| resolver.arg(ty, names::is_size(param)))).collect();
        self.is_cyclic |= resolver.is_cyclic;
        self.filled.insert(symbol, found.clone());
        found
    }

    /// The same for the definition itself, which has to be right.
    fn own_default(&mut self, arg: &Item, index: usize, first: usize) -> Option<Ty> {
        let ty = arg.default_type.as_ref()?;
        let before = self.errors.len();
        let around = std::mem::take(&mut self.is_cyclic);
        let found = self.arg(ty, names::is_size(arg));
        let is_cyclic = std::mem::replace(&mut self.is_cyclic, around);
        if self.errors.len() > before {
            return Some(Ty::Error);
        }
        let mut later = None;
        found.any(&mut |ty| {
            if let Ty::Param(param) = ty {
                later = later.take().or(Some(param.clone()).filter(|param| param.index >= first + index));
            }
            false
        });
        let message = match later {
            Some(param) if param.index == first + index => format!("the default of `{}` cannot be `{0}` itself", arg.name),
            Some(param) => format!("a default can only use the type parameters before it, and `{}` comes after `{}`", param.name, arg.name),
            None if is_cyclic => format!("the default of `{}` needs itself", arg.name),
            None => return Some(found),
        };
        self.error(message, &ty.1);
        Some(Ty::Error)
    }

    /// A parameter of a function type, which can be `mut`.
    pub fn function_param(&mut self, ty: &Spanned<Type>) -> Ty {
        match &ty.0 {
            Type::Permission(permission, inner)
                if permission.kind == PermissionKind::Mut && !is_any_function(&inner.0) =>
            {
                if let Some((_, span)) = permission.origins.first() {
                    self.error("only a result can say what it borrows from", span);
                }
                Ty::held(Hold::MutParam, self.value(inner))
            }
            _ => self.value(ty),
        }
    }

    /// A permission inside another type.
    fn held(&mut self, permission: &Permission, ty: &Spanned<Type>, span: &Span) -> Ty {
        let ty = self.value(ty);
        let hold = match permission.kind {
            PermissionKind::Ref => Hold::Ref,
            // Everything is owned unless it says otherwise.
            PermissionKind::Given => return ty,
            PermissionKind::Mut => {
                self.error("`mut` cannot be used inside another type yet", span);
                return Ty::Error;
            }
        };
        if hold == Hold::Ref {
            match &mut self.origins {
                Some(origins) if permission.origins.is_empty() => origins.push(None),
                Some(origins) => origins.extend(permission.origins.iter().cloned().map(Some)),
                None if permission.origins.is_empty() => {}
                None => self.error("only the result of a function can name what it borrows from", span),
            }
        }
        Ty::held(hold, ty)
    }

    /// `None` when there were only traits.
    fn combine(&mut self, parts: Parts) -> Option<Ty> {
        let Parts { base, meet, .. } = parts;
        let is_empty = meet.named.is_empty() && meet.fields.is_empty();
        match base {
            Some((base, _)) if is_empty => Some(base),
            Some((_, span)) => {
                self.error("this type cannot be combined with named types or fields", &span);
                Some(Ty::Error)
            }
            None if is_empty => None,
            None if meet.fields.is_empty() && meet.named.len() == 1 => {
                let (id, args) = meet.named.into_iter().next().unwrap();
                Some(Ty::Named(id, args))
            }
            None => Some(Ty::Meet(meet)),
        }
    }

    fn set_base(&mut self, parts: &mut Parts, ty: Ty, span: &Span) {
        match &parts.base {
            Some((other, _)) if *other != ty => {
                self.error("no value can have both of these types", span);
                parts.failed = true;
            }
            _ => parts.base = Some((ty, span.clone())),
        }
    }

    fn parts(&mut self, (ty, span): &Spanned<Type>, parts: &mut Parts) {
        match ty {
            Type::Intersection(a, b) => {
                self.parts(a, parts);
                self.parts(b, parts);
            }
            Type::Union(_) => {
                self.error("an `A | B` cannot be combined with other types or bounds", span);
                parts.failed = true;
            }
            Type::UniverseType => parts.universe = true,
            Type::Size(_) | Type::Arithmetic(..) | Type::AnySize => {
                self.error(format!("`{}` is a size, not a type", ty), span);
                parts.failed = true;
            }
            Type::Parts(kind, part) => {
                if let Some((other, _)) = parts.of_parts.replace((*kind, (**part).clone())) {
                    let message = match other == *kind {
                        true => format!("there is already a `{0}`. Put both into parentheses, as in `{0} (A & B)`", kind),
                        false => "no type has fields and is a tuple too".to_string(),
                    };
                    self.error(message, span);
                    parts.failed = true;
                } else if !self.is_bound {
                    self.error(format!("`{0}` is only possible in a bound, as in `for T: {0} ToString`", kind), span);
                    parts.failed = true;
                }
            }
            Type::Opaque => {
                self.error("`pass` is only allowed as the whole definition of a type", span);
                parts.failed = true;
            }
            Type::Enum(_) => {
                self.error("variants are only allowed as the whole definition of a type", span);
                parts.failed = true;
            }
            Type::Permission(..) => {
                self.value(&(ty.clone(), span.clone()));
                parts.failed = true;
            }
            Type::Dyn(inner) if matches!(inner.0, Type::Func(..)) => {
                let Type::Func(params, result) = &inner.0 else { unreachable!("it was just looked at") };
                let ty = self.exactly(IN_DYN, |resolver| {
                    let params = params.iter().map(|ty| resolver.function_param(ty)).collect();
                    Ty::Func(params, Box::new(resolver.value(result)))
                });
                self.set_base(parts, ty, span);
            }
            Type::Dyn(inner) => {
                let mut found = Parts::default();
                self.exactly(IN_DYN, |resolver| resolver.parts(inner, &mut found));
                let traits = std::mem::take(&mut found.traits);
                let is_failed = found.failed;
                match (&traits[..], self.combine(found)) {
                    _ if is_failed => parts.failed = true,
                    ([(trait_, _)], None) if self.hiding(trait_.id).is_some() => {
                        let def = self.hiding(trait_.id).expect("it was just looked at");
                        self.error(format!("there is no `dyn {}`. {}, and nobody would know how large that is. If the trait says `dyn` there, it is always the same", inner.0, says_nothing(&def)), span);
                        parts.failed = true;
                    }
                    ([(trait_, _)], None) => {
                        // Such as the other side of `Add`, if nobody says what it is.
                        let trait_ = for_self(trait_.clone(), &Ty::Error);
                        if trait_.args.iter().any(Ty::has_error) {
                            self.error(format!("there is no `dyn {0}`, because it needs two values of the same type, and nobody knows if they are. Write all arguments of the trait, as in `dyn Add[i32, i32]`", inner.0), span);
                            parts.failed = true;
                            return;
                        }
                        let ty = Ty::Dyn(Box::new(trait_));
                        self.claims.types.push((ty.clone(), span.clone()));
                        self.set_base(parts, ty, span);
                    }
                    ([], _) => {
                        self.error(format!("`{0}` is no trait, and a `dyn` is for any type with a trait. Write only `{0}`", inner.0), &inner.1);
                        parts.failed = true;
                    }
                    _ => {
                        self.error("a `dyn` is for a single trait. Define one that asks for the others, as in `def trait Both for T: A & B = {}`", &inner.1);
                        parts.failed = true;
                    }
                }
            }
            Type::Literal(literal) => {
                let prim = match literal {
                    LiteralType::Bool => Prim::Bool,
                    LiteralType::Char => Prim::Char,
                    LiteralType::Str => Prim::String,
                    LiteralType::Int | LiteralType::Nat | LiteralType::Real => {
                        let example = match literal {
                            LiteralType::Real => "f64",
                            LiteralType::Nat => "u32",
                            _ => "i32",
                        };
                        self.error(
                            format!("`{}` does not say how large it is, use a type like `{}`", ty, example),
                            span,
                        );
                        parts.failed = true;
                        return;
                    }
                };
                self.set_base(parts, Ty::Prim(prim), span);
            }
            Type::Tuple(items) => {
                let items = items.iter().map(|ty| self.value(ty)).collect();
                self.set_base(parts, Ty::Tuple(items), span);
            }
            Type::Func(params, result) => {
                let is_bound = self.is_bound;
                let params = self.exactly("this is what another function gets, and nothing says who chooses the type", |resolver| params.iter().map(|ty| resolver.function_param(ty)).collect());
                let result = Box::new(self.value(result));
                if !is_bound {
                    self.error(format!("each function has a type of its own, and `{}` is only what a parameter or result asks for. Write `dyn {0}` for any of them, which are on the heap", ty), span);
                    parts.failed = true;
                    return;
                }
                self.set_base(parts, Ty::Func(params, result), span);
            }
            Type::Struct(fields) => {
                if fields.is_empty() {
                    self.error("a type needs at least one field, use `()` for no value", span);
                    parts.failed = true;
                }
                for field in fields {
                    // The types inside of this one are not definitions.
                    let mut private = self.private.take();
                    if field.private && private.as_mut().map(|all| all.insert(field.name.clone())).is_none() {
                        let message = "only the fields in the definition of a type can be private";
                        self.error(message, &field.name_span);
                    }
                    let ty = self.value(&field.ty);
                    self.private = private;
                    if parts.meet.fields.insert(field.name.clone(), ty).is_some() {
                        self.error(format!("field `{}` is repeated", field.name), &field.name_span);
                        parts.failed = true;
                    }
                }
            }
            Type::Ident(name) => self.name(name, span, parts),
        }
    }

    /// A type argument, which is a size if the parameter is one.
    pub fn arg(&mut self, ty: &Spanned<Type>, is_size: bool) -> Ty {
        if let (Type::Arithmetic(left, operator, right), true) = (&ty.0, is_size) {
            let written = (left, right);
            let (left, right) = (self.arg(left, true), self.arg(right, true));
            if let ('-', Ty::Size(left), Ty::Size(right)) = (*operator, &left, &right) {
                return left.checked_sub(*right).map_or_else(|| {
                    self.error(format!("this size would be less than nothing: {} - {}", left, right), &ty.1);
                    Ty::Error
                }, Ty::Size);
            }
            if *operator == '-' && !left.has_error() && !right.has_error() {
                let message = format!(
                    "sizes cannot be subtracted, since there could be less than nothing. Call the smaller one `{0}`, and write `{0} + {1}` where the larger one is",
                    written.0.0, written.1.0
                );
                self.error(message, &ty.1);
                return Ty::Error;
            }
            if *operator == '-' {
                return Ty::Error;
            }
            let (Some(left), Some(right)) = (Polynomial::of(&left), Polynomial::of(&right)) else { return Ty::Error };
            let sum = if *operator == '+' { left.plus(&right, 1) } else { left.times(&right) };
            return match sum.size() {
                Some(Ty::Size(size)) if size > LARGEST_SIZE => {
                    self.error(format!("a size can be at most {}", LARGEST_SIZE), &ty.1);
                    Ty::Error
                }
                size => size.unwrap_or(Ty::Error),
            };
        }
        let size = match &ty.0 {
            Type::Size(size) => Some(Ty::Size(*size)),
            Type::Ident(name) if name.path.len() == 1 && name.type_args.is_empty() => {
                let is_param = |param: &TypeParam| param.is_size && *param.name == *name.path[0].0;
                let index = self.params.iter().position(is_param);
                let found = self.lookup(&name.path[0].0);
                if let (None, true, Some(Symbol::Const(id))) = (index, is_size, found) {
                    return self.constant_size(id, name, &ty.1);
                }
                index.map(|index| Ty::Param(self.params[index].param(index)))
            }
            _ => None,
        };
        match size {
            Some(Ty::Size(size)) if is_size && size > LARGEST_SIZE => {
                self.error(format!("a size can be at most {}", LARGEST_SIZE), &ty.1);
                Ty::Error
            }
            Some(size) if is_size => size,
            None if is_size => {
                let message = format!("expected a size, such as `3`, a constant, or a parameter `N: size`, found `{}`", ty.0);
                self.error(message, &ty.1);
                Ty::Error
            }
            _ => self.value(ty),
        }
    }

    /// The value of a constant that is used as a size.
    fn constant_size(&mut self, id: ConstId, name: &QualifiedType, span: &Span) -> Ty {
        if self.prelude.is_indexing {
            self.note(name, Some(Symbol::Const(id)));
        }
        let message = match sizes::size_of(self.names, id) {
            Size::Missing => return Ty::Error,
            Size::Number(value) => match u64::try_from(value) {
                Ok(size) if size <= LARGEST_SIZE => return Ty::Size(size),
                _ => format!("a size is from 0 to {}, but `{}` is {}", LARGEST_SIZE, name, value),
            },
            Size::Wrong(message) => message,
        };
        self.error(message, span);
        Ty::Error
    }

    fn name(&mut self, name: &QualifiedType, span: &Span, parts: &mut Parts) {
        let symbol = name.path.first().and_then(|(text, _)| self.lookup(text));
        // The type that implements a trait is written before or after the `&`.
        let params: &[Item] = match symbol {
            Some(symbol @ Symbol::Type(id)) => self.names[id.module].type_params(symbol),
            Some(symbol @ Symbol::Trait(id)) => &self.names[id.module].type_params(symbol)[1..],
            _ => &[],
        };
        let args = name.type_args.iter().enumerate();
        let mut args: Vec<Ty> = args.map(|(index, ty)| self.arg(ty, params.get(index).map_or(false, names::is_size))).collect();
        let needed = params.iter().take_while(|param| param.default_type.is_none()).count();
        let is_param = name.path.len() == 1 && self.params.iter().any(|param| *param.name == *name.path[0].0);
        if let (Some(symbol), true, false) = (symbol, (needed..params.len()).contains(&args.len()), is_param) {
            self.fill(symbol, &mut args);
        }
        if name.path.len() > 1 {
            self.error(format!("`{}` is not a type", name), span);
            parts.failed = true;
            return;
        }
        let text = &name.path[0].0;
        let alias = self.aliases.iter().rev().find(|(name, _)| name == text).map(|(_, ty)| ty.clone());
        let expected = if let Some(ty) = alias {
            self.set_base(parts, ty, span);
            0
        } else if let Some(index) = self.params.iter().position(|param| *param.name == **text) {
            if self.params[index].is_size {
                self.error(format!("`{}` is a size, not a type", text), span);
                parts.failed = true;
                return;
            }
            let param = self.params[index].param(index);
            self.set_base(parts, Ty::Param(param), span);
            0
        } else {
            let found = self.lookup(text);
            if self.prelude.is_indexing {
                self.note(name, found);
            }
            match found {
                Some(Symbol::Type(id)) => {
                    let expected = params.len();
                    if expected == args.len() {
                        if self.expanding.contains(&id) {
                            self.is_cyclic = true;
                            parts.failed = true;
                            return;
                        }
                        match self.expand(id, &args) {
                            Some(Ty::Error) => {
                                parts.failed = true;
                                return;
                            }
                            Some(ty) => return self.set_base(parts, ty, span),
                            None => {}
                        }
                        if parts.meet.named.get(&id).map_or(false, |other| *other != args) {
                            self.error("no value can have both of these types", span);
                            parts.failed = true;
                        }
                        parts.meet.named.insert(id, args);
                        return;
                    }
                    expected
                }
                Some(Symbol::Trait(id)) => {
                    let expected = params.len();
                    if expected == args.len() {
                        match self.add_hidden(id, &mut args, span) {
                            true => parts.traits.push((TraitRef { id, args }, span.clone())),
                            false => parts.failed = true,
                        }
                        return;
                    }
                    expected
                }
                Some(_) => {
                    self.error(format!("`{}` is not a type", text), span);
                    parts.failed = true;
                    return;
                }
                None => match Prim::from_name(text) {
                    Some(prim) => {
                        self.set_base(parts, Ty::Prim(prim), span);
                        0
                    }
                    None => {
                        // Otherwise the import has the mistake.
                        if !self.names[self.module].imports.iter().any(|import| import.items.contains(&&text[..])) {
                            self.error(format!("type `{}` is not defined{}", text, self.instead_of(&text)), span);
                        }
                        parts.failed = true;
                        return;
                    }
                },
            }
        };
        if args.len() != expected {
            let message = format!(
                "`{}` takes {}, but {} given",
                text,
                how_many(needed.min(expected), expected),
                was(args.len())
            );
            self.error(message, span);
            parts.failed = true;
        }
    }

    fn note(&mut self, name: &QualifiedType, found: Option<Symbol>) {
        let (text, span) = &name.path[0];
        if let Some(symbol) = found {
            let used = Use { span: span.clone(), target: Target::Symbol(symbol), shown: String::new(), is_definition: false };
            self.index.uses.push(used);
        }
        if text == MARKER {
            // Everything that can be used is only known later.
            let detail = String::new();
            self.index.suggestions.push(Suggestion { name: text.clone(), kind: Kind::Type, detail });
        }
    }

    /// Splits off a permission, which is allowed here.
    pub fn permitted(&mut self, ty: &Spanned<Type>) -> (Ty, Option<Permission>) {
        match &ty.0 {
            // Not a variable with a function, but a function that can change what it captured.
            Type::Permission(Permission { kind: PermissionKind::Mut, .. }, inner)
                if is_any_function(&inner.0) =>
            {
                (Ty::held(Hold::Mut, self.value(inner)), None)
            }
            Type::Permission(permission, inner) => match self.value(inner) {
                // The same for a type parameter that stands for one.
                ty @ Ty::Param(Param { is_function: true, .. }) if permission.kind == PermissionKind::Mut => (Ty::held(Hold::Mut, ty), None),
                ty => (ty, Some(permission.clone())),
            },
            _ => (self.value(ty), None),
        }
    }

    /// For the type of a parameter that only says what a type has to have, and contains a trait: that, and the permission in front of it. `Person & Show` is a
    /// `Person`, and so it is none.
    fn any_type_with<'t>(&self, ty: &'t Spanned<Type>) -> Option<(&'t Spanned<Type>, Option<Permission>)> {
        let (ty, permission) = match &ty.0 {
            Type::Permission(permission, inner) => (&**inner, Some(permission.clone())),
            _ => (ty, None),
        };
        // If there is a trait, and if all others are only fields.
        fn all<'t>(ty: &'t Type, found: &mut Vec<&'t Type>) {
            match ty {
                Type::Intersection(left, right) => {
                    all(&left.0, found);
                    all(&right.0, found);
                }
                _ => found.push(ty),
            }
        }
        let mut parts = Vec::new();
        all(&ty.0, &mut parts);
        let is_trait = |ty: &&Type| match ty {
            Type::Ident(name) if name.path.len() == 1 => {
                let name = &name.path[0].0;
                !self.params.iter().any(|param| *param.name == **name) && matches!(self.lookup(name), Some(Symbol::Trait(_)))
            }
            _ => false,
        };
        // A function is known by what it takes and gives, as if that was a trait.
        let is_fine = parts.iter().any(|ty| is_trait(ty) || is_function(ty)) && parts.iter().all(|ty| is_trait(ty) || matches!(ty, Type::Struct(_) | Type::Func(..)));
        is_fine.then_some((ty, permission))
    }

    fn permitted_result(&mut self, ty: &Spanned<Type>) -> (Ty, Option<Permission>) {
        match self.permitted(ty) {
            (ty_, _) if ty_.is_changing() => {
                self.error("a function that changes what it captured cannot be returned yet", &ty.1);
                (Ty::Error, None)
            }
            result => result,
        }
    }

    /// What was probably meant by the name of a type.
    fn instead_of(&self, name: &str) -> String {
        if name == foreign::WORD && !self.names[self.module].has_c {
            return foreign::NO_FILE.to_string();
        }
        if let Some(advice) = hints::type_(name) {
            return format!(". {}", advice);
        }
        let is_type = |symbol: &Symbol| matches!(symbol, Symbol::Type(_) | Symbol::Trait(_));
        let own = self.scope.iter().filter(|(_, symbol)| is_type(symbol)).map(|(name, _)| &name[..]);
        let shared = self.prelude.defined.iter().filter(|(_, def)| def.exported && is_type(&def.symbol)).map(|(name, _)| *name);
        let params = self.params.iter().map(|param| &param.name[..]);
        let prims = ["bool", "char", "String", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64"];
        hints::did_you_mean(name, own.chain(shared).chain(params).chain(prims))
    }

    /// The bound of the type parameter at this position.
    fn bound(&mut self, index: usize, ty: &Spanned<Type>) -> Bound {
        self.bound_of(Ty::Param(self.params[index].param(index)), ty)
    }

    fn bound_of(&mut self, param: Ty, ty: &Spanned<Type>) -> Bound {
        if let Type::AnySize = ty.0 {
            return Bound::default();
        }
        let mut parts = Parts::default();
        let known = self.unnamed.as_ref().map_or(0, |unnamed| unnamed.found.len());
        self.is_bound = true;
        self.parts(ty, &mut parts);
        self.is_bound = false;
        for (_, asked) in self.unnamed.iter_mut().flat_map(|unnamed| &mut unnamed.found[known..]) {
            if let Asked::Known(bound, _) = asked {
                bound.ty = bound.ty.as_ref().map(|ty| for_self_in(ty, &param));
                bound.traits = bound.traits.drain(..).map(|trait_| for_self(trait_, &param)).collect();
            }
        }
        if parts.failed {
            return Bound { ty: Some(Ty::Error), traits: Vec::new() };
        }
        self.of_parts = parts.of_parts.take();
        let mut traits = Vec::new();
        for (trait_, span) in std::mem::take(&mut parts.traits) {
            let trait_ = for_self(trait_, &param);
            self.claims.trait_args.push((param.clone(), trait_.clone(), span));
            traits.push(trait_);
        }
        let mut ty_bound = self.combine(parts);
        if let Some(Ty::Union(_)) = ty_bound {
            self.error("an `A | B` cannot be a bound. Use it as the type of a parameter", &ty.1);
            ty_bound = Some(Ty::Error);
        }
        if let Some(Ty::Param(_)) = ty_bound {
            self.error("a type parameter cannot be the bound of another", &ty.1);
            ty_bound = Some(Ty::Error);
        }
        if let Some(bound) = &ty_bound {
            self.claims.types.push((bound.clone(), ty.1.clone()));
        }
        Bound { ty: ty_bound, traits }
    }

    /// Adds type parameters to the scope. A bound may mention any of them.
    fn generics(&mut self, generics: &Option<Generics>) -> Vec<GenericParam> {
        let args: &[Item] = generics.as_ref().map_or(&[], |generics| &generics.args);
        let first = self.params.len();
        for arg in args {
            if self.params.iter().any(|param| *param.name == *arg.name) {
                self.error(format!("type parameter `{}` is repeated", arg.name), &arg.name_span);
            }
            self.params.push(TypeParam { name: arg.name.as_str().into(), is_size: matches!(arg.ty.0, Type::AnySize), is_function: is_function(&arg.ty.0), is_hidden: false });
        }
        args.iter()
            .enumerate()
            .map(|(index, arg)| {
                let bound = self.bound(first + index, &arg.ty);
                let parts = self.of_parts.take().map(|(kind, part)| (kind, self.exactly(IN_BOUND, |resolver| resolver.part_bound(&part))));
                GenericParam {
                    name: self.params[first + index].name.clone(),
                    is_size: self.params[first + index].is_size,
                    parts,
                    bound,
                    is_implicit: false,
                    is_hidden: false,
                    default: self.exactly(IN_BOUND, |resolver| resolver.own_default(arg, index, first)),
                    written: Written { module: self.module, span: arg.name_span.start..arg.ty.1.end },
                }
            })
            .collect()
    }

    /// What each field of a type provides. That is no claim about the type itself.
    fn part_bound(&mut self, ty: &Spanned<Type>) -> Bound {
        let claims = std::mem::take(&mut self.claims);
        self.params.push(TypeParam { name: "a part".into(), is_size: false, is_function: false, is_hidden: false });
        let bound = self.bound(self.params.len() - 1, ty);
        self.params.pop();
        self.claims = claims;
        bound
    }

    fn finish(&mut self) -> Claims {
        self.params.clear();
        std::mem::take(&mut self.claims)
    }

    /// Like `value_and_traits`, where fields can be private.
    fn definition(&mut self, ty: &Spanned<Type>, private: &mut BTreeSet<String>) -> (Ty, Vec<(TraitRef, Span)>) {
        self.private = Some(BTreeSet::new());
        let result = self.value_and_traits(ty);
        *private = self.private.take().unwrap_or_default();
        result
    }

    fn own_id(&self, def: &ast::DefType) -> Option<TypeId> {
        let index = self.names[self.module].types.iter().position(|other| std::ptr::eq(*other, def))?;
        Some(TypeId { module: self.module, index })
    }

    /// A name for a type that does not exist.
    fn is_unknown(&self, ty: &Spanned<Type>) -> bool {
        match &ty.0 {
            Type::Ident(name) => {
                let text = &name.path[0].0;
                let is_imported = self.names[self.module].imports.iter().any(|import| import.items.contains(&&text[..]));
                let is_param = self.params.iter().any(|param| *param.name == **text);
                name.path.len() == 1 && self.lookup(text).is_none() && Prim::from_name(text).is_none() && !is_imported && !is_param
            }
            _ => false,
        }
    }

    fn type_def(&mut self, def: &ast::DefType) -> TypeDef {
        let generics = self.generics(&def.generics);
        if let (Some(id), Some(args), Some(span)) = (self.own_id(def), with_defaults(&generics), def.generics.as_ref().and_then(default_span)) {
            self.claims.types.push((Ty::Named(id, args), span));
        }
        let mut required_traits = Vec::new();
        let mut private = BTreeSet::new();
        let is_foreign = self.names[self.module].has_c && foreign::is_type(&def.ty.0) && self.is_unknown(&def.ty);
        let body = match &def.ty.0 {
            Type::Opaque => TypeBody::Opaque,
            _ if is_foreign => {
                if !generics.is_empty() {
                    self.error("a type that is `= c` cannot have type parameters", &def.name.1);
                } else if def.without_copy.is_none() {
                    let message = format!("C has to release each `{0}`, so write `def type {0} without copy = c`", def.name.0);
                    self.error(message, &def.name.1);
                }
                TypeBody::Opaque
            }
            Type::Enum(variants) => {
                let mut seen = HashSet::new();
                for variant in variants {
                    if !seen.insert(&variant.name.0) {
                        let message = format!("variant `{}` is repeated", variant.name.0);
                        self.error(message, &variant.name.1);
                    }
                }
                let resolve = |variant: &ast::EnumVariant| Variant {
                    name: variant.name.0.clone(),
                    values: variant.values.iter().map(|ty| self.value(ty)).collect(),
                };
                TypeBody::Enum(variants.iter().map(resolve).collect())
            }
            // Whoever uses the name gets the types instead.
            Type::Union(types) => {
                if let Some(span) = &def.without_copy {
                    self.error(format!("`{}` is only a name for these types, which have to say this themselves", def.name.0), span);
                }
                if types.iter().all(|ty| self.is_unknown(ty)) {
                    let names: Vec<_> = types.iter().map(|(ty, _)| ty.to_string()).collect();
                    let message = format!(
                        "there are no types `{}`. For an enum, start with a `|`, as in `| {}`",
                        names.join("` and `"),
                        names.join(" | ")
                    );
                    self.error(message, &def.ty.1);
                } else {
                    self.expanding = self.own_id(def).into_iter().collect();
                    self.union(types);
                    self.expanding.clear();
                }
                if std::mem::take(&mut self.is_cyclic) {
                    let message = format!("`{}` is defined as itself. Use an enum", def.name.0);
                    self.error(message, &def.name.1);
                }
                TypeBody::Opaque
            }
            _ => match self.definition(&def.ty, &mut private) {
                (Ty::Error, _) => TypeBody::Opaque,
                (ty, traits) => {
                    required_traits = traits.into_iter().map(|(trait_, _)| trait_).collect();
                    TypeBody::Is(ty)
                }
            },
        };
        TypeDef {
            name: def.name.0.clone(),
            span: def.name.1.clone(),
            generics,
            without_copy: def.without_copy.is_some(),
            is_foreign,
            body,
            order: self.field_order(&def.ty),
            places: places(&def.ty),
            private,
            defaults: BTreeMap::new(),
            required_traits,
            claims: self.finish(),
        }
    }

    fn field_order(&self, (ty, _): &Spanned<Type>) -> Vec<FieldOrder> {
        match ty {
            Type::Struct(items) => items.iter().map(|item| FieldOrder::Field(item.name.clone())).collect(),
            Type::Intersection(a, b) => self.field_order(a).into_iter().chain(self.field_order(b)).collect(),
            Type::Ident(name) => match self.lookup(&name.path[0].0) {
                Some(Symbol::Type(id)) => vec![FieldOrder::Of(id)],
                _ => Vec::new(),
            },
            _ => Vec::new(),
        }
    }

    fn trait_def(&mut self, def: &ast::Trait) -> TraitDef {
        let own = self.names[self.module].traits.iter().position(|other| std::ptr::eq(*other, def));
        self.revealing.extend(own.map(|index| TraitId { module: self.module, index }));
        let mut generics = self.generics(&Some(def.generics.clone()));
        if generics.first().map_or(false, |param| param.is_size) {
            self.error("a trait is implemented for a type, not for a size", &def.generics.args[0].ty.1);
        }
        let defaults = with_defaults(&generics);
        let mut unnamed = Unnamed { of: None, item: String::new(), is_hidden: true, found: Vec::new() };
        let mut members: Vec<TraitMember> = Vec::new();
        let first = self.params.len();
        for ((item, names), own) in def.members.iter().zip(&def.params).zip(&def.member_generics) {
            if members.iter().any(|member| member.name == item.name) {
                self.error(format!("member `{}` is repeated", item.name), &item.name_span);
                continue;
            }
            let Type::Func(params, result) = &item.ty.0 else {
                self.error("a trait member must be a function, such as `(T) -> T`", &item.ty.1);
                continue;
            };
            for (index, (name, span)) in names.iter().enumerate() {
                if names[..index].iter().any(|(other, _)| other == name) {
                    self.error(format!("parameter `{}` is repeated", name), span);
                }
            }
            let claims = std::mem::take(&mut self.claims);
            // Whoever calls it decides what these are, and what a parameter such as `x: Show` is.
            self.unnamed = Some(Unnamed { of: None, item: item.name.clone(), is_hidden: false, found: Vec::new() });
            let mut own = self.generics(own);
            let params = params.iter().enumerate().map(|(index, ty)| {
                let span = ty.1.clone();
                let (ty, permission) = self.param_type(ty);
                ParamDef { name: names.get(index).map(|(name, _)| name.clone()), span, ty, permission }
            });
            let params: Vec<ParamDef> = params.collect();
            self.add_unnamed_generics(&mut own);
            let names: Vec<_> = names.iter().map(|(name, _)| &name[..]).collect();
            unnamed.item = item.name.clone();
            self.unnamed = Some(unnamed);
            // Each implementation gives some type with that.
            let whole = self.any_type_with(result).filter(|_| own.is_empty()).map(|(written, permission)| (written.clone(), permission));
            let (ty, result_permission, origins) = match whole {
                Some((written, None)) => (self.value(&written), None, None),
                Some((written, Some(_))) => {
                    self.error(format!("what is only known as `{0}` is always a value of its own, which can still borrow from the parameters. Write `-> {0}`", written.0), &result.1);
                    (Ty::Error, None, None)
                }
                None if own.is_empty() => self.result(result, &names),
                // It could depend on them, so it would be one for each call.
                None => self.exactly(IN_GENERIC_MEMBER, |resolver| resolver.result(result, &names)),
            };
            unnamed = self.unnamed.take().expect("it was just put there");
            self.params.truncate(first);
            let found = std::mem::replace(&mut self.claims, claims);
            let claims = if own.is_empty() {
                self.claims.append(found);
                Claims::default()
            } else {
                found
            };
            members.push(TraitMember {
                name: item.name.clone(),
                span: item.name_span.clone(),
                params,
                result: ty,
                result_permission,
                origins,
                generics: own,
                claims,
            });
        }
        let direct = unnamed.found.len();
        self.unnamed = Some(unnamed);
        let mut hidden = self.unnamed_bounds();
        self.revealing.truncate(self.revealing.len() - own.is_some() as usize);
        let own = own.map(|index| TraitId { module: self.module, index });
        if own.map_or(false, |id| self.endless.contains(&id)) {
            self.endless.retain(|id| Some(*id) != own);
            // Whoever looks at it has to find the same number of them.
            hidden.truncate(direct);
            hidden.iter_mut().for_each(|(.., bound)| *bound = Bound { ty: Some(Ty::Error), traits: Vec::new() });
            self.error(format!("what the methods of `{0}` give would lead back to `{0}`, without an end. Use a `dyn` of a trait, or a type with a name", def.name.0), &def.name.1);
        }
        for (name, (_, span), bound) in hidden {
            let written = Written { module: self.module, span };
            generics.push(GenericParam { name, bound, parts: None, is_size: false, is_implicit: true, is_hidden: true, written, default: None });
        }
        members.iter_mut().filter(|member| !member.generics.is_empty()).for_each(|member| member.make_room(first, generics.len() - first));
        if let (Some(id), Some(args), Some(span)) = (own, defaults, default_span(&def.generics)) {
            let hidden = generics.iter().enumerate().skip(args.len()).map(|(index, param)| Ty::Param(param.param(index)));
            let mut args: Vec<Ty> = args.into_iter().chain(hidden).collect();
            let ty = args.remove(0);
            self.claims.trait_args.push((ty, TraitRef { id, args }, span));
        }
        let mentions_self = |ty: &Ty| ty.any(&mut |ty| matches!(ty, Ty::Param(p) if p.index == 0));
        let inheritable = members.iter().all(|member| {
            let plain = |param: &ParamDef| match param.ty {
                // Changing a value in place, or keeping it, needs its exact type.
                Ty::Param(_) => passing(param) == Passing::Borrow,
                _ => !mentions_self(&param.ty),
            };
            member.params.iter().all(plain) && !mentions_self(&member.result)
        });
        TraitDef {
            name: def.name.0.clone(),
            span: def.name.1.clone(),
            generics,
            members,
            inheritable,
            without_copy: def.without_copy.is_some(),
            claims: self.finish(),
        }
    }

    /// The type of a result, and if it was a `T & MustUse`. Whatever is done with the result forgets that, so only calls
    /// have to know it.
    fn without_must_use(&mut self, ty: &Spanned<Type>) -> (Spanned<Type>, bool) {
        let marker = self.prelude.defined.get("MustUse").map(|def| def.symbol);
        let is_marker = |resolver: &mut Self, ty: &Spanned<Type>| match &ty.0 {
            Type::Ident(name) if name.path.len() == 1 && name.type_args.is_empty() => {
                let found = resolver.lookup(&name.path[0].0).filter(|found| Some(*found) == marker);
                if found.is_some() && resolver.prelude.is_indexing {
                    resolver.note(name, found);
                }
                found.is_some()
            }
            _ => false,
        };
        match &ty.0 {
            Type::Permission(permission, inner) => {
                let (inner, found) = self.without_must_use(inner);
                ((Type::Permission(permission.clone(), Box::new(inner)), ty.1.clone()), found)
            }
            Type::Intersection(a, _) if is_marker(self, a) => match &ty.0 {
                Type::Intersection(_, b) => ((**b).clone(), true),
                _ => unreachable!("it was just looked at"),
            },
            Type::Intersection(a, b) if is_marker(self, b) => ((**a).clone(), true),
            Type::Intersection(a, b) => {
                let ((a, in_a), (b, in_b)) = (self.without_must_use(a), self.without_must_use(b));
                ((Type::Intersection(Box::new(a), Box::new(b)), ty.1.clone()), in_a || in_b)
            }
            _ => (ty.clone(), false),
        }
    }

    /// `ref[x, y.z]` must start from parameters.
    fn origins(&mut self, permission: &Option<Permission>, params: &[Item]) {
        for (place, span) in permission.iter().flat_map(|permission| &permission.origins) {
            if !params.iter().any(|param| param.name == place.root) {
                self.error(format!("`{}` is not a parameter", place.root), span);
            }
        }
    }

    /// The type of a result, and the parameters that it can borrow from.
    fn result(&mut self, ty: &Spanned<Type>, params: &[&str]) -> (Ty, Option<Permission>, Option<Vec<Place>>) {
        self.origins = Some(Vec::new());
        let (result, permission) = self.permitted_result(ty);
        let mut origins = self.origins.take().unwrap_or_default();
        if let Some(Permission { kind: PermissionKind::Ref | PermissionKind::Mut, origins: outer }) = &permission {
            match outer.is_empty() {
                true => origins.push(None),
                false => origins.extend(outer.iter().cloned().map(Some)),
            }
        }
        for (place, span) in origins.iter().flatten() {
            if !params.contains(&&place.root[..]) {
                self.error(format!("`{}` is not a parameter", place.root), span);
            }
        }
        // One that does not say leaves all of them possible, and so does a type that has a `ref`
        // in its definition.
        if origins.is_empty() {
            origins.push(None);
        }
        let origins = origins.into_iter().map(|origin| origin.map(|(place, _)| place)).collect();
        (result, permission, origins)
    }

    /// One for each type that is only known by a trait. They come after all others.
    fn add_unnamed_generics(&mut self, generics: &mut Vec<GenericParam>) {
        let found = self.unnamed.iter().flat_map(|unnamed| &unnamed.found);
        let mut is_hidden: Vec<bool> = found.map(|(_, asked)| matches!(asked, Asked::Known(..))).collect();
        for (index, (name, (_, span), bound)) in self.unnamed_bounds().into_iter().enumerate() {
            // A bound can ask for more of them, such as `x: Both` if that is a trait with one.
            is_hidden.resize(is_hidden.len().max(index + 1), true);
            let written = Written { module: self.module, span };
            generics.push(GenericParam { name, bound, parts: None, is_size: false, is_implicit: true, is_hidden: is_hidden[index], written, default: None });
        }
    }

    /// The type of a parameter, where `Show` and `(A) -> B` stand for some type with that.
    fn param_type(&mut self, ty: &Spanned<Type>) -> (Ty, Option<Permission>) {
        let Some((written, permission)) = self.any_type_with(ty) else { return self.permitted(ty) };
        let written = written.clone();
        let ty = self.value(&written);
        match permission {
            // Not a variable with a function, but a function that can change what it captured.
            Some(Permission { kind: PermissionKind::Mut, .. }) if is_function(&written.0) => (Ty::held(Hold::Mut, ty), None),
            permission => (ty, permission),
        }
    }

    /// For `def (Visit & Box[T]).visit(self: Box[T], x: U) -> U for T: type, U: type`: the type parameters of the implementation, and those that only the method has.
    fn split_generics(&self, func: &ast::Func) -> Option<(Option<Generics>, Option<Generics>)> {
        let (ty, _) = func.ty.as_ref()?;
        let Type::Intersection(a, b) = ty else { return None };
        let is_trait = |ty: &Type| matches!(ty, Type::Ident(name) if matches!(self.lookup(&name.path[0].0), Some(Symbol::Trait(_))));
        if !is_trait(&a.0) && !is_trait(&b.0) {
            return None;
        }
        let Some(all) = &func.generics else { return Some((None, None)) };
        let mut names = Vec::new();
        mentioned(ty, &mut names);
        // A bound can say what others are.
        for _ in &all.args {
            for param in &all.args {
                if names.contains(&&param.name[..]) {
                    mentioned(&param.ty.0, &mut names);
                }
            }
        }
        let (shared, own): (Vec<_>, Vec<_>) = all.args.iter().cloned().partition(|param| names.contains(&&param.name[..]));
        Some((Some(Generics { args: shared }), Some(Generics { args: own })))
    }

    /// `generics` are those of the surrounding `open` block. Also gives how many belong to what the method is for, and not only to itself.
    fn func_def(&mut self, id: FuncId, func: &ast::Func, mut generics: Vec<GenericParam>) -> (FuncDef, usize) {
        self.params = generics.iter().map(TypeParam::of).collect();
        // For `x: Show`. The function can be for any type with that, as with `x: T` and `for T: Show`.
        let unnamed = || Some(Unnamed { of: None, item: func.ident.clone(), is_hidden: false, found: Vec::new() });
        self.unnamed = unnamed();
        let split = self.split_generics(func);
        let mut shared = None;
        let own = match &split {
            Some((of_implementation, own)) => {
                generics.extend(self.generics(of_implementation));
                self.add_unnamed_generics(&mut generics);
                shared = Some(generics.len());
                self.params = generics.iter().map(TypeParam::of).collect();
                self.unnamed = unnamed();
                own
            }
            None => &func.generics,
        };
        generics.extend(self.generics(own));
        let mut params: Vec<ParamDef> = Vec::new();
        for item in &func.args {
            if params.iter().any(|param| param.name.as_ref() == Some(&item.name)) {
                self.error(format!("parameter `{}` is repeated", item.name), &item.name_span);
            }
            self.unnamed.as_mut().expect("it was just made").item = item.name.clone();
            let (ty, permission) = self.param_type(&item.ty);
            self.origins(&permission, &func.args);
            params.push(ParamDef { name: Some(item.name.clone()), span: item.name_span.start..item.ty.1.end, ty, permission });
        }
        // They are never in the scope, where these names mean the traits.
        self.add_unnamed_generics(&mut generics);
        let (rtn, must_use) = self.without_must_use(&func.rtn);
        let names: Vec<_> = func.args.iter().map(|param| &param.name[..]).collect();
        // `-> Show` is some type with that, which nobody else knows.
        let args = generics.iter().enumerate().map(|(index, param)| Ty::Param(param.param(index))).collect();
        self.unnamed = Some(Unnamed { of: Some((id, args)), item: func.ident.clone(), is_hidden: false, found: Vec::new() });
        let whole = self.any_type_with(&rtn).map(|(written, permission)| (written.clone(), permission));
        let (mut result, result_permission, origins) = match &whole {
            Some((written, _)) => (self.value(written), None, None),
            None => self.result(&rtn, &names),
        };
        let hides = self.unnamed_bounds().into_iter().map(|(_, ty, bound)| HiddenPart { bound, written: ty.0, span: ty.1 });
        let mut hides: Vec<HiddenPart> = hides.collect();
        if must_use && result.is_unit() {
            self.error(format!("`{}` has no result that could be used", func.ident), &func.rtn.1);
        }
        if let Some(first) = hides.first() {
            let (written, permission) = match whole {
                Some((written, permission)) => (written.0.to_string(), permission.map(|permission| (permission.kind, is_function(&written.0)))),
                None => (first.written.clone(), None),
            };
            let problem = match permission {
                Some((PermissionKind::Mut, true)) => "a function that changes what it captured cannot be returned yet".to_string(),
                Some((_, true)) => format!("a function that is made here is always a value of its own, which can still borrow from the parameters. Write `-> {0}`, or `-> ref dyn {0}` for one that was there before", written),
                Some(_) => format!("what is only known as `{0}` is always a value of its own, which can still borrow from the parameters. Write `-> {0}`", written),
                None if func.rest.is_some() => format!("a function with any number of arguments cannot hide the type of its result yet. Write the type, or `dyn {}`", written),
                None if func.is_test => "a test gives nothing, or a `Result`".to_string(),
                None => String::new(),
            };
            if !problem.is_empty() {
                self.error(problem, &func.rtn.1);
                (result, hides) = (Ty::Error, Vec::new());
            }
        }
        // All of them, if nobody can tell.
        let shared = shared.unwrap_or(generics.len());
        let found = FuncDef {
            hides,
            name: func.ident.clone(),
            span: func.ident_span.clone(),
            exported: func.exported,
            is_test: func.is_test,
            must_use,
            owner: Owner::Module,
            generics,
            params,
            result,
            result_permission,
            origins,
            claims: Claims::default(),
            made: None,
            rest: func.rest,
            defaults: BTreeMap::new(),
        };
        (found, shared)
    }

    /// The `Trait & Type` or `Type` that methods are defined for.
    fn method_owner(&mut self, ty: &Spanned<Type>) -> Option<(Option<TraitRef>, Option<Ty>)> {
        let mut parts = Parts::default();
        self.parts(ty, &mut parts);
        if parts.failed {
            return None;
        }
        let traits = std::mem::take(&mut parts.traits);
        let target = self.combine(parts);
        match (&traits[..], target) {
            ([(trait_, _)], None) => Some((Some(trait_.clone()), None)),
            (_, None) => {
                self.error(format!("expected a type to implement `{0}` for: `{0} & Type`", ty.0), &ty.1);
                None
            }
            ([], Some(target)) => Some((None, Some(target))),
            ([(trait_, span)], Some(target)) => {
                let trait_ = for_self(trait_.clone(), &target);
                self.claims.trait_args.push((target.clone(), trait_.clone(), span.clone()));
                Some((Some(trait_), Some(target)))
            }
            (_, Some(_)) => {
                self.error("implement one trait at a time", &ty.1);
                None
            }
        }
    }
}

pub fn count(number: usize, what: &str) -> String {
    match number {
        1 => format!("1 {}", what),
        _ => format!("{} {}s", number, what),
    }
}

/// `1 to 3 type arguments`, if some have a default
pub fn how_many(needed: usize, all: usize) -> String {
    if needed == all { count(all, "type argument") } else { format!("{} to {}", needed, count(all, "type argument")) }
}

pub fn was(number: usize) -> String {
    match number {
        1 => "1 was".to_string(),
        _ => format!("{} were", number),
    }
}

/// The type parameters of a definition, where those with a default are that, to find out if it is possible.
fn with_defaults(generics: &[GenericParam]) -> Option<Vec<Ty>> {
    let mut all = Vec::new();
    for (index, param) in generics.iter().enumerate() {
        let next = param.default.as_ref().map(|ty| ty.subst(&all));
        all.push(next.unwrap_or_else(|| Ty::Param(param.param(index))));
    }
    (!all.iter().any(Ty::has_error)).then_some(all)
}

/// Where the defaults of type parameters are
fn default_span(generics: &Generics) -> Option<Span> {
    let mut all = generics.args.iter().filter_map(|param| param.default_type.as_ref().map(|ty| &ty.1));
    let first = all.next()?;
    Some(first.start..all.last().unwrap_or(first).end)
}

/// `Iterate & List` for `Iterate[T] & List[T]`.
fn without_args(ty: &str) -> String {
    let mut depth = 0;
    let is_outside = |c: &char| {
        depth += (*c == '[') as i32;
        let is_outside = depth == 0;
        depth -= (*c == ']') as i32;
        is_outside
    };
    ty.chars().filter(is_outside).collect()
}

/// The modules that each module imports.
pub fn imports(names: &[Names]) -> Vec<Vec<usize>> {
    let index = |found: &Names| names.iter().position(|other| std::ptr::eq(other, found)).expect("it is one of them");
    let of = |own: &Names| own.imports.iter().filter_map(|import| imported_module(names, own, import)).map(index).collect();
    names.iter().map(of).collect()
}

fn imported_module<'n, 'a>(names: &'n [Names<'a>], own: &Names, import: &names::Import) -> Option<&'n Names<'a>> {
    let path = own.imported(&import.module);
    // The prelude cannot be imported.
    names.iter().skip(PRELUDE + 1).find(|other| other.path == path)
}

/// What others get when they import `item` from a module. It can come from another one through `export from`.
fn exported(names: &[Names], source: &Names, item: &str, seen: &mut Vec<String>) -> Result<Symbol, String> {
    if let Some(definition) = source.defined.get(item) {
        return match definition.exported {
            true => Ok(definition.symbol),
            false if source.path.starts_with(library::PREFIX) => Err(format!("`{}` is private to module `{{module}}`", item)),
            false => Err(format!("`{0}` is private to module `{{module}}`. Write `export def` there, if others should use it", item)),
        };
    }
    let missing = || format!("module `{{module}}` does not define `{}`", item);
    let Some(import) = source.imports.iter().filter(|import| import.items.contains(&item)).max_by_key(|import| import.exported) else {
        return Err(missing());
    };
    if !import.exported {
        return Err(format!("{}. It only imports it, and would pass it on with `export from {}`", missing(), import.module));
    }
    // Modules can pass on names to each other in a circle.
    if seen.contains(&source.path) {
        return Err(missing());
    }
    seen.push(source.path.clone());
    let source = imported_module(names, source, import).ok_or_else(missing)?;
    exported(names, source, item, seen).map_err(|_| missing())
}

/// The names of fields and variants in the definition of a type.
fn places((ty, _): &Spanned<Type>) -> BTreeMap<String, Span> {
    match ty {
        Type::Struct(items) => items.iter().map(|item| (item.name.clone(), item.name_span.clone())).collect(),
        Type::Enum(variants) => variants.iter().map(|variant| variant.name.clone()).collect(),
        Type::Intersection(a, b) => places(a).into_iter().chain(places(b)).collect(),
        _ => BTreeMap::new(),
    }
}

/// The names that can be used in a module.
fn scope(module: usize, names: &[Names], errors: &mut Vec<Diagnostic>) -> BTreeMap<String, Symbol> {
    let own = &names[module];
    let mut scope: BTreeMap<String, Symbol> = BTreeMap::new();
    for (name, definition) in &own.defined {
        scope.insert(name.to_string(), definition.symbol);
    }
    for import in &own.imports {
        let mut error = |message, span: &Span, note: Option<Note>| {
            errors.push(Diagnostic { notes: note.into_iter().collect(), ..Diagnostic::new(message, span.clone()) })
        };
        let Some(source) = imported_module(names, own, import) else {
            let package = import.module.split('.').next().unwrap_or_default();
            error(match own.visible.dependencies.contains_key(package) {
                true => format!("import from `{0}`, since other packages only see what the mod.end of `{0}` exports", package),
                false => {
                    let prefix = &own.visible.prefix;
                    let paths = names.iter().skip(PRELUDE + 1).filter(|other| other.path != own.path);
                    let known = paths.filter_map(|other| other.path.strip_prefix(&prefix[..]).filter(|path| !path.is_empty()));
                    let packages = own.visible.dependencies.keys().map(|name| &name[..]);
                    let library: Vec<String> = library::modules().collect();
                    let library = library.iter().map(|name| &name[..]);
                    let near = match import.module.split('.').next() {
                        Some(library::NAME) => match hints::closest(&import.module, library.clone()) {
                            Some(name) => format!(". Did you mean `{}`?", name),
                            None => format!(". The library has `{}`", library.collect::<Vec<_>>().join("`, `")),
                        },
                        _ => hints::did_you_mean(&import.module, known.chain(packages)),
                    };
                    format!("there is no module `{}`{}", import.module, near)
                }
            }, &import.module_span, None);
            continue;
        };
        for (item, item_span) in import.items.iter().zip(&import.item_spans) {
            if let Some((ty, trait_)) = item.split_once('^') {
                // Implementations apply everywhere. The import only documents the dependency.
                let implements = source.opens.iter().any(|open| {
                    let head = without_args(&open.ty.0.to_string());
                    head == format!("{} & {}", trait_, ty) || head == format!("{} & {}", ty, trait_)
                }) || source.funcs.iter().any(|func| {
                    let owner = func.func.ty.as_ref().map(|ty| ty.0.to_string());
                    owner.map_or(false, |owner| without_args(&owner) == format!("{} & {}", trait_, ty))
                });
                if !implements {
                    error(format!(
                        "module `{}` does not implement `{} & {}`",
                        import.module, trait_, ty
                    ), item_span, None);
                }
                continue;
            }
            match exported(names, source, item, &mut Vec::new()) {
                Ok(symbol) => {
                    let previous = scope.insert(item.to_string(), symbol);
                    if previous.map_or(false, |previous| previous != symbol) {
                        error(format!("`{}` is already defined", item), item_span, None);
                    }
                }
                Err(message) => {
                    let known = source.defined.iter().filter(|(_, def)| def.exported).map(|(name, _)| *name);
                    let passed_on = source.imports.iter().filter(|import| import.exported).flat_map(|import| import.items.iter().copied());
                    let has_variant = |def: &&&ast::DefType| match &def.ty.0 {
                        Type::Enum(variants) => variants.iter().any(|variant| variant.name.0 == *item),
                        _ => false,
                    };
                    let owner = source.types.iter().find(has_variant);
                    let near = match (owner, message.contains(". ")) {
                        (Some(owner), _) => format!(". It comes with its type: import `{}`", owner.name.0),
                        (None, true) => String::new(),
                        (None, false) => hints::did_you_mean(item, known.chain(passed_on)),
                    };
                    // It is there, but private.
                    let module = names.iter().position(|other| other.path == source.path);
                    let place = source.defined.get(&item[..]).zip(module);
                    let note = place.map(|(def, module)| Note::within("it is defined here", def.span.clone(), module));
                    error(message.replace("{module}", &import.module) + &near, item_span, note);
                }
            }
        }
    }
    scope
}

/// The interface of one module.
pub fn interface(module: usize, names: &[Names]) -> (Interface, Vec<Diagnostic>) {
    let own = &names[module];
    let mut errors = own.errors.clone();
    let scope = scope(module, names, &mut errors);

    let mut variants: BTreeMap<String, Vec<(TypeId, usize)>> = BTreeMap::new();
    let mut in_scope: Vec<_> = scope.values().collect();
    in_scope.sort_by_key(|symbol| match symbol {
        Symbol::Type(id) => (id.module, id.index),
        _ => (0, 0),
    });
    for symbol in in_scope {
        if let Symbol::Type(id) = symbol {
            if let Type::Enum(items) = &names[id.module].types[id.index].ty.0 {
                for (index, variant) in items.iter().enumerate() {
                    variants.entry(variant.name.0.clone()).or_default().push((*id, index));
                }
            }
        }
    }

    let mut resolver = Resolver::new(names, module, &scope);
    let types: Vec<TypeDef> = own.types.iter().zip(&own.defaults).map(|(def, defaults)| TypeDef { defaults: defaults.clone(), ..resolver.type_def(def) }).collect();
    let traits: Vec<_> = own.traits.iter().map(|def| resolver.trait_def(def)).collect();
    let consts = own.consts.iter().map(|def| {
        if let Some(generic) = def.generics.as_ref().and_then(|generics| generics.args.first()) {
            resolver.error("a constant cannot have type parameters", &generic.name_span);
        }
        // The type of a default was resolved with the type that it belongs to.
        let known = ast::is_default(&def.name.0).then(|| (std::mem::take(&mut resolver.index), resolver.errors.len()));
        let mut found = ConstDef {
            name: def.name.0.clone(),
            nameless: None,
            is_asked: false,
            is_lazy: def.is_lazy,
            span: def.name.1.clone(),
            ty: match &def.ty.0 {
                // The default of a parameter that takes any function. A constant has a type that everybody knows.
                Type::Func(..) if known.is_some() => resolver.value(&(Type::Dyn(Box::new(def.ty.clone())), def.ty.1.clone())),
                _ => resolver.value(&def.ty),
            },
            claims: resolver.finish(),
        };
        if let Some((index, errors)) = known {
            resolver.index = index;
            resolver.errors.truncate(errors);
            found.claims = Claims::default();
        }
        found
    });
    let consts = consts.collect();

    let mut impls: Vec<ImplDef> = Vec::new();
    // What each `open` block is for, and its type parameters.
    let mut blocks = Vec::new();
    for (index, open) in own.opens.iter().enumerate() {
        resolver.unnamed = Some(Unnamed { of: None, item: "the block".to_string(), is_hidden: false, found: Vec::new() });
        let mut generics = resolver.generics(&open.generics);
        resolver.add_unnamed_generics(&mut generics);
        let owner = resolver.method_owner(&open.ty);
        let owner = add_owner(&mut resolver, &mut impls, module, owner, &mut generics, &open.ty.1);
        if let (Some(Owner::Impl(id)), true) = (&owner, own.asking.contains(&index)) {
            impls[id.index].asked.push(open.ty.1.clone());
        }
        blocks.push((owner, generics));
    }
    let mut funcs = Vec::new();
    for (index, item) in own.funcs.iter().enumerate() {
        let id = FuncId { module, index };
        let (block_owner, generics, exported) = match item.open {
            Some(open) => {
                let (owner, generics) = &blocks[open];
                (owner.clone(), generics.clone(), own.opens[open].exported)
            }
            None => (Some(Owner::Module), Vec::new(), false),
        };
        let known = ast::is_default(&item.func.ident).then(|| (std::mem::take(&mut resolver.index), resolver.errors.len()));
        let (mut func, shared) = resolver.func_def(id, item.func, generics);
        func.claims = std::mem::take(&mut resolver.claims);
        if let Some((index, errors)) = known {
            resolver.index = index;
            resolver.errors.truncate(errors);
            func.claims = Claims::default();
        }
        let types: Vec<_> = item.func.args.iter().map(|arg| arg.ty.0.to_string()).collect();
        func.exported |= exported;
        func.defaults = item.defaults.clone();
        func.owner = match &item.func.ty {
            None => block_owner.unwrap_or(Owner::Type(Ty::Error)),
            Some(ty) if item.open.is_some() => {
                resolver.error("a method in an `open` block cannot name another type", &ty.1);
                Owner::Type(Ty::Error)
            }
            Some(ty) => {
                let owner = resolver.method_owner(ty);
                let mut of_implementation = func.generics[..shared].to_vec();
                let owner = add_owner(&mut resolver, &mut impls, module, owner, &mut of_implementation, &ty.1).unwrap_or(Owner::Type(Ty::Error));
                func.generics.splice(..shared, of_implementation);
                owner
            }
        };
        resolver.finish();
        if let (Owner::Impl(_), Some(default)) = (&func.owner, item.func.args.iter().find_map(|arg| arg.default.as_ref())) {
            let message = "a method of a trait cannot have a default, since code that only knows the trait would not see it. Write another function that calls this one";
            resolver.error(message, default);
        }
        if let Owner::Impl(id) = &func.owner {
            let def = &impls[id.index];
            let member = def.offered_to.and_then(|_| traits[def.trait_.id.index].members.iter().find(|member| member.name == func.name));
            if member.map_or(false, |member| !member.generics.is_empty()) {
                resolver.error(format!("`{}` has type parameters of its own, and a trait cannot offer such a method yet", func.name), &func.span);
                func.owner = Owner::Type(Ty::Error);
            }
        }
        // Each implementation has its own, if the trait does not say more either.
        let is_asked = match &func.owner {
            Owner::Impl(id) => resolver.hiding(impls[id.index].trait_.id).map_or(false, |def| {
                let member = def.members.iter().find(|member| member.name == func.name);
                member.map_or(false, |member| member.result.any(&mut |ty| matches!(ty, Ty::Param(Param { is_hidden: true, .. }))))
            }),
            _ => true,
        };
        if let (false, false) = (is_asked, func.hides.is_empty()) {
            resolver.error("the result of this method has the type that its trait says, and nobody else would know this one. Write the type", &item.func.rtn.1);
            (func.result, func.hides) = (Ty::Error, Vec::new());
        }
        if let Owner::Impl(id_) = func.owner {
            let methods = &mut impls[id_.index].methods;
            if methods.insert(func.name.clone(), id).is_some() {
                resolver.error(format!("`{}` is already defined", func.name), &func.span);
            }
        }
        if func.is_test && item.open.is_some() {
            resolver.error("a test cannot be in an `open` block", &func.span);
        }
        if !matches!(func.owner, Owner::Impl(_)) {
            add_implicit_generics(module, &mut func, &types);
        }
        // Those without a name came last.
        if !func.hides.is_empty() {
            let all: Vec<Ty> = func.generics.iter().enumerate().map(|(index, param)| Ty::Param(param.param(index))).collect();
            let with_all = |ty: &Ty| ty.map(&mut |ty| match ty {
                Ty::Hidden(id, _) => Some(Ty::Hidden(*id, all.clone())),
                _ => None,
            });
            func.result = with_all(&func.result);
            for part in &mut func.hides {
                part.bound.ty = part.bound.ty.as_ref().map(with_all);
                part.bound.traits.iter_mut().flat_map(|trait_| &mut trait_.args).for_each(|arg| *arg = with_all(arg));
            }
        }
        funcs.push(func);
    }
    decide_hidden(&mut resolver, &funcs, &mut impls);
    check_parts(&mut resolver, &types, &traits, &funcs, &impls);
    errors.append(&mut resolver.errors);
    let index = std::mem::take(&mut resolver.index);

    let exported = own.defined.iter().filter(|(_, definition)| definition.exported);
    let exported = exported.map(|(name, _)| name.to_string()).collect();
    let path = own.path.clone();
    let interface =
        Interface { types, traits, funcs, consts, impls, variants, scope, exported, path, has_c: own.has_c, index };
    (interface, errors)
}

/// Each implementation says with its methods what its trait leaves open.
fn decide_hidden(resolver: &mut Resolver, funcs: &[FuncDef], impls: &mut [ImplDef]) {
    for def in impls.iter_mut() {
        let Some(trait_) = resolver.hiding(def.trait_.id) else { continue };
        let written = trait_.written_args();
        let mut args: Vec<Option<Ty>> = std::iter::once(&def.target).chain(&def.trait_.args[..written]).cloned().map(Some).collect();
        args.resize(trait_.generics.len(), None);
        // One with type parameters of its own leaves nothing else open.
        let members = || trait_.members.iter().filter(|member| member.generics.is_empty());
        for member in members() {
            if let Some(id) = def.methods.get(&member.name) {
                // If that does not fit, the method has the wrong type, which is found later.
                matches(&member.result, &funcs[id.index].result, &mut args);
            }
        }
        // In `-> Iterate[Iterate[i32]]`, the second one is only in what is known about the first.
        for index in (0..trait_.generics.len()).cycle().take(trait_.generics.len() * trait_.generics.len()) {
            let Some(Ty::Hidden(id, _)) = args[index].clone() else { continue };
            let Some(given) = funcs[id.func.index].hides.get(id.part).map(|part| &part.bound) else { continue };
            let needed = &trait_.generics[index].bound;
            if let (Some(needed), Some(given)) = (&needed.ty, &given.ty) {
                matches(needed, given, &mut args);
            }
            for needed in &needed.traits {
                for given in given.traits.iter().filter(|given| given.id == needed.id) {
                    needed.args.iter().zip(&given.args).for_each(|(needed, given)| {
                        matches(needed, given, &mut args);
                    });
                }
            }
        }
        for member in members() {
            let Some(func) = def.methods.get(&member.name).map(|id| &funcs[id.index]) else { continue };
            // It is written in the trait as a part of something that this method has given a name.
            let asks = |index: usize| {
                let bound = &trait_.generics[index].bound;
                let mut types = bound.ty.iter().chain(bound.traits.iter().flat_map(|trait_| &trait_.args));
                types.any(|ty| ty.any(&mut |ty| matches!(ty, Ty::Param(param) if param.is_hidden && args[param.index].is_none())))
            };
            let outer = member.result.any(&mut |ty| matches!(ty, Ty::Param(param) if param.is_hidden && args[param.index].is_some() && asks(param.index)));
            if outer && !func.result.has_error() {
                let message = format!("the trait leaves more than one type open here, and only one of them has a name. Write the result of `{}` as in `{}`", member.name, trait_.name);
                resolver.error(message, &func.span);
            }
        }
        let args: Vec<Ty> = args.into_iter().skip(1).map(|arg| arg.unwrap_or(Ty::Error)).collect();
        for (ty, claimed, _) in &mut def.claims.trait_args {
            if claimed.id == def.trait_.id && *ty == def.target {
                claimed.args = args.clone();
            }
        }
        def.trait_.args = args;
    }
}

/// A bound such as `fields ToString` is only for the type parameter that stands for who asks for something, and `tuple ToString` for the type that a
/// trait is implemented for.
fn check_parts(resolver: &mut Resolver, types: &[TypeDef], traits: &[TraitDef], funcs: &[FuncDef], impls: &[ImplDef]) {
    let mut wrong: Vec<(PartsKind, bool, Span)> = Vec::new();
    // For `*values: T`, which type parameter that is.
    let rest = |def: &FuncDef| match (&def.rest, def.params.last().map(|param| &param.ty)) {
        (Some(kind), Some(Ty::Param(param))) => Some((param.index, *kind)),
        _ => None,
    };
    let mut check = |generics: &[GenericParam], owner: Option<&ImplDef>, rest: Option<(usize, PartsKind)>| {
        let offered_to = owner.and_then(|def| def.offered_to);
        for (index, param) in generics.iter().enumerate() {
            let Some((kind, _)) = &param.parts else { continue };
            let is_target = owner.map_or(false, |def| matches!(&def.target, Ty::Param(param) if param.index == index));
            let is_fine = is_target && offered_to.is_some() == (*kind != PartsKind::Tuple) || rest.map_or(false, |(other, _)| other == index);
            if !is_fine && !wrong.iter().any(|(_, _, span)| *span == param.written.span) {
                wrong.push((*kind, is_target, param.written.span.clone()));
            }
        }
    };
    types.iter().for_each(|def| check(&def.generics, None, None));
    traits.iter().for_each(|def| check(&def.generics, None, None));
    traits.iter().flat_map(|def| &def.members).for_each(|member| check(&member.generics, None, None));
    impls.iter().for_each(|def| check(&def.generics, Some(def), None));
    for def in funcs {
        match &def.owner {
            Owner::Impl(id) => check(&def.generics, Some(&impls[id.index]), None),
            // Something else was wrong.
            Owner::Type(Ty::Error) => {}
            _ => check(&def.generics, None, rest(def)),
        }
    }
    for (kind, is_target, span) in wrong {
        let message = match kind {
            PartsKind::Fields => "`fields` is only possible for something that a trait offers, as in `def Show.show(self: T) -> String for T: fields Show`, which a type takes with `def Show & Person`. Or for any number of named arguments, as in `**values: T`",
            PartsKind::Variants => "`variants` is only possible for something that a trait offers, as in `def Show.show(self: T) -> String for T: variants Show`, which an enum takes with `def Show & Color`",
            PartsKind::Tuple if is_target => "a tuple has no name to ask with, so all of them have it. Write the type parameter after the trait, as in `def (Show & T).show(...) -> String for T: tuple Show`",
            PartsKind::Tuple => "`tuple` is only possible for the type that a trait is implemented for, as in `def (Show & T).show(self: T) -> String for T: tuple Show`. Or for any number of arguments, as in `*values: T`",
        };
        resolver.error(message, &span);
    }
    for def in funcs {
        let (Some(kind), Some(param)) = (def.rest, def.params.last()) else { continue };
        let is_fine = rest(def).map_or(false, |(index, kind)| def.generics[index].parts.as_ref().map_or(false, |(other, _)| *other == kind));
        let (name, stars) = (param.name.as_deref().unwrap_or_default(), if kind == PartsKind::Tuple { "*" } else { "**" });
        let message = match def.owner {
            _ if param.ty.has_error() => continue,
            Owner::Impl(_) => format!("a trait cannot ask for any number of arguments, so `{}{}` is only possible for other functions", stars, name),
            _ if is_mut(&param.permission) => format!("what `{}{}` takes is put together for the call, so nothing could see that it changes. Leave out the `mut`", stars, name),
            _ if is_fine => continue,
            _ if kind == PartsKind::Tuple => format!("the arguments for `*{0}` are a tuple of any length, so write `*{0}: T` with `for T: tuple ToString`, or `tuple type` for all of them. If they all have the same type, take a `Vec`", name),
            _ => format!("the arguments for `**{0}` are a record with any fields, so write `**{0}: T` with `for T: fields ToString`, or `fields type` for all of them", name),
        };
        resolver.error(message, &param.span);
    }
}

/// Turns `x: mut {name: String}` into `x: mut T` with `for T: {name: String}`.
fn add_implicit_generics(module: usize, func: &mut FuncDef, types: &[String]) {
    for (param, written) in func.params.iter_mut().zip(types) {
        if !is_mut(&param.permission) || !matches!(&param.ty, Ty::Meet(meet) if meet.named.is_empty()) {
            continue;
        }
        let name: Arc<str> = written.trim_start_matches("mut ").into();
        let ty = Ty::Param(Param { index: func.generics.len(), name: name.clone(), is_function: false, is_hidden: false });
        let fields = std::mem::replace(&mut param.ty, ty);
        let bound = Bound { ty: Some(fields), traits: Vec::new() };
        let written = Written { module, span: param.span.clone() };
        func.generics.push(GenericParam { name, bound, parts: None, is_size: false, is_implicit: true, is_hidden: false, written, default: None });
    }
}

/// Finds or adds the implementation that a block or method belongs to. Methods written as
/// `def (Trait & Type).name` can together make up one implementation.
fn add_owner(
    resolver: &mut Resolver,
    impls: &mut Vec<ImplDef>,
    module: usize,
    owner: Option<(Option<TraitRef>, Option<Ty>)>,
    generics: &mut Vec<GenericParam>,
    span: &Span,
) -> Option<Owner> {
    let claims = resolver.finish();
    let (trait_, target) = owner?;
    let error = |resolver: &mut Resolver, message: &str| {
        resolver.error(message, span);
        None
    };
    let Some(target) = target else {
        return add_offer(resolver, impls, module, trait_?, generics, span, claims);
    };
    if let Ty::Union(_) = target {
        return error(resolver, "an `A | B` cannot have methods of its own. Use a function that takes one");
    }
    let home = match &target {
        Ty::Named(id, _) => Some(id.module),
        Ty::Dyn(trait_) => Some(trait_.id.module),
        Ty::Error => return None,
        _ => None,
    };
    let Some(trait_) = trait_ else {
        if let Ty::Dyn(_) = target {
            return error(resolver, "a `dyn` has the methods of its trait. Others can be a function that takes one, or belong to another trait");
        }
        if module != PRELUDE && home != Some(module) {
            return error(resolver, "methods without a trait can only be added to a type defined in this module");
        }
        return Some(Owner::Type(target));
    };
    // `Multiply[Vec2, Vec2] & f64` is for `2.0 * v`, and belongs to `Vec2`.
    let is_own = |ty: &Ty| matches!(ty, Ty::Named(id, _) if id.module == module);
    if module != trait_.id.module && home != Some(module) && !trait_.args.iter().any(is_own) {
        return error(resolver, "either the trait or the type must be defined in this module");
    }
    if target.any(&mut |ty| matches!(ty, Ty::Sum(..))) {
        return error(resolver, "a trait is implemented for one size, or for all as `N`, since nothing else tells which one to use");
    }
    let existing = {
        let kind = |generics: &[GenericParam]| generics.iter().find_map(|param| param.parts.as_ref()).map(|(kind, _)| *kind);
        let is_same = |other: &ImplDef| other.offered_to.is_none() && kind(&other.generics) == kind(generics);
        impls.iter().position(|other| other.trait_ == trait_ && other.target == target && is_same(other))
    };
    let index = existing.unwrap_or_else(|| {
        impls.push(ImplDef {
            trait_,
            generics: generics.to_vec(),
            target,
            methods: BTreeMap::new(),
            span: span.clone(),
            claims,
            asked: Vec::new(),
            offered_to: None,
        });
        impls.len() - 1
    });
    Some(Owner::Impl(ImplId { module, index }))
}

/// `def Trait.method(...) for T: ...`, which nobody has without asking for it. Each of them is for itself.
fn add_offer(
    resolver: &mut Resolver,
    impls: &mut Vec<ImplDef>,
    module: usize,
    trait_: TraitRef,
    generics: &mut Vec<GenericParam>,
    span: &Span,
    claims: Claims,
) -> Option<Owner> {
    let name = resolver.names[trait_.id.module].traits[trait_.id.index].name.0.clone();
    if module != trait_.id.module {
        resolver.error(format!("only the module of `{0}` can offer something for it. Write `def ({0} & Type).name(...)` for a type of this one", name), span);
        return None;
    }
    // Others are the arguments of the trait.
    let is_arg = |index: usize| trait_.args.iter().any(|ty| ty.any(&mut |ty| matches!(ty, Ty::Param(param) if param.index == index)));
    let Some(index) = (0..generics.len()).find(|index| !generics[*index].is_size && !is_arg(*index)) else {
        resolver.error(format!("this says what `{0}` offers, but not to which types. Write `for T: type` or `for T: fields {0}` after it, or the type, as in `{0} & Person`", name), span);
        return None;
    };
    if let Some(def) = resolver.hiding(trait_.id) {
        resolver.error(format!("a trait with such a method cannot offer anything yet. {}", says_nothing(&def)), span);
        return None;
    }
    let target = Ty::Param(generics[index].param(index));
    let trait_ = for_self(trait_, &target);
    // Whoever takes it has the trait.
    if !generics[index].bound.traits.contains(&trait_) {
        generics[index].bound.traits.push(trait_.clone());
    }
    impls.push(ImplDef {
        trait_,
        generics: generics.clone(),
        target,
        methods: BTreeMap::new(),
        span: span.clone(),
        claims,
        asked: Vec::new(),
        offered_to: Some(index),
    });
    Some(Owner::Impl(ImplId { module, index: impls.len() - 1 }))
}

/// Combine the interfaces. The errors are paired with the module they are in.
pub fn merge(modules: Vec<Interface>, leaves_out_unknown: bool) -> (Env, Vec<(usize, Diagnostic)>) {
    let mut env = Env { modules, ..Env::default() };
    let mut errors = Vec::new();
    break_cycles(&mut env, &mut errors);

    let mut methods = BTreeMap::new();
    for (module, interface) in env.modules.iter().enumerate() {
        for (index, func) in interface.funcs.iter().enumerate() {
            let Owner::Type(owner) = &func.owner else { continue };
            let head = match owner {
                Ty::Named(id, _) => Head::Named(*id),
                Ty::Prim(prim) => Head::Prim(*prim),
                _ => continue,
            };
            {
                let id = FuncId { module, index };
                if methods.insert((head, func.name.clone()), id).is_some() {
                    let owner = match owner {
                        Ty::Named(id, _) => env.type_(*id).name.clone(),
                        owner => env.show(owner),
                    };
                    let message = format!("`{}` already has a method `{}`", owner, func.name);
                    errors.push((module, Diagnostic::new(message, func.span.clone())));
                }
            }
        }
    }
    env.methods = methods;
    env.vec = env.prelude_type("Vec");
    env.array = env.prelude_type("Array");
    env.cleanup = env.prelude_type("Cleanup");
    env.mutex = env.prelude_type("Mutex");
    env.handles = ["Task", "Sender", "Receiver", "Cleanup", "Timer"].iter().filter_map(|name| env.prelude_type(name)).collect();
    let foreign = env.modules.iter().enumerate().flat_map(|(module, interface)| {
        let types = interface.types.iter().enumerate().filter(|(_, def)| def.is_foreign);
        types.map(move |(index, _)| TypeId { module, index })
    });
    let foreign: Vec<_> = foreign.collect();
    env.handles.extend(foreign);
    // What the runtime has for other modules of the library, such as `Weak`.
    for module in PRELUDE + 1..env.modules.len() {
        if !env.is_library(module) {
            continue;
        }
        let types = env.modules[module].types.iter().enumerate();
        let opaque = types.filter(|(_, def)| !def.is_foreign && matches!(def.body, TypeBody::Opaque));
        let found: Vec<_> = opaque.map(|(index, _)| TypeId { module, index }).collect();
        env.handles.extend(found);
    }
    env.recursive = recursive_types(&env);
    find_borrowing_types(&mut env);
    find_borrowing_params(&mut env);

    for module in 0..env.modules.len() {
        for index in 0..env.modules[module].traits.len() {
            let id = TraitId { module, index };
            for member in &env.modules[module].traits[index].members {
                env.traits_with.entry(member.name.clone()).or_default().push(id);
            }
        }
        for index in 0..env.modules[module].impls.len() {
            let id = ImplId { module, index };
            let trait_ = env.impl_(id).trait_.id;
            if env.impl_(id).offered_to.is_some() {
                let methods: Vec<FuncId> = env.impl_(id).methods.values().copied().collect();
                env.offers.entry(trait_).or_default().extend(methods);
                continue;
            }
            let has_error = env.impl_(id).target.has_error() || env.impl_(id).trait_.args.iter().any(Ty::has_error);
            if leaves_out_unknown && has_error {
                continue;
            }
            let others = env.impls_of.get(&trait_).cloned().unwrap_or_default();
            if let Some(other) = others.iter().find(|other| overlap(&env, id, **other)) {
                let target = match env.impl_(*other).any_tuple() {
                    Some(_) => "all tuples".to_string(),
                    None => format!("`{}`", env.show(&env.impl_(*other).target)),
                };
                let message = format!("`{}` is already implemented for {}", env.show_trait(&env.impl_(*other).trait_), target);
                errors.push((module, Diagnostic::new(message, env.impl_(id).span.clone())));
                continue;
            }
            env.impls_of.entry(trait_).or_default().push(id);
        }
    }
    errors.extend(offers::add_functions(&mut env));
    (env, errors)
}

/// Types that contain themselves, looking at definitions only: `List[T]` contains `List`, and so
/// does a `Tree` with an `Option[Tree]` in it. `Option` itself does not.
fn recursive_types(env: &Env) -> BTreeSet<TypeId> {
    let mut edges: HashMap<TypeId, Vec<TypeId>> = HashMap::new();
    for (module, interface) in env.modules.iter().enumerate() {
        for (index, def) in interface.types.iter().enumerate() {
            let mut mentioned = Vec::new();
            match &def.body {
                TypeBody::Opaque => {}
                TypeBody::Is(ty) => mentions(env, ty, &mut mentioned),
                TypeBody::Enum(variants) => variants
                    .iter()
                    .flat_map(|variant| &variant.values)
                    .for_each(|ty| mentions(env, ty, &mut mentioned)),
            }
            edges.insert(TypeId { module, index }, mentioned);
        }
    }
    // What is behind a `dyn` has to be on the heap too.
    cycles(&edges).into_iter().chain(env.prelude_type(DYN_BOX)).collect()
}

/// Types with something borrowed in them, or with another such type.
fn find_borrowing_types(env: &mut Env) {
    env.borrowing = types_with(env, |env, ty| env.is_borrowing(ty), |env, found| env.borrowing = found);
    env.referring = types_with(env, |env, ty| env.is_referring(ty), |env, found| env.referring = found);
}

/// With `numbers: (ref T) -> I` in a trait, an `I` can have a reference to the `T`. So generic code with `for T: Numbers[I]` has to expect that, as with a
/// type that an implementation hides. The same goes for what comes out of an `I`, such as the items of an iterator.
fn find_borrowing_params(env: &mut Env) {
    let mut found = Vec::new();
    for (module, interface) in env.modules.iter().enumerate() {
        let funcs = interface.funcs.iter().enumerate().map(|(index, def)| (false, index, &def.generics));
        let impls = interface.impls.iter().enumerate().map(|(index, def)| (true, index, &def.generics));
        for (is_impl, index, generics) in funcs.chain(impls) {
            let can_borrow = borrowing_params(env, generics);
            if !can_borrow.is_empty() {
                found.push((module, is_impl, index, can_borrow));
            }
        }
    }
    for (module, is_impl, index, can_borrow) in found {
        let change = |ty: &Ty| ty.map(&mut |ty| match ty {
            Ty::Param(param) if can_borrow.contains(&param.index) => Some(Ty::Param(Param { is_hidden: true, ..param.clone() })),
            _ => None,
        });
        let change_bound = |bound: &mut Bound| {
            bound.ty = bound.ty.as_ref().map(change);
            bound.traits.iter_mut().flat_map(|trait_| &mut trait_.args).for_each(|arg| *arg = change(arg));
        };
        let interface = &mut env.modules[module];
        let generics = match is_impl {
            true => {
                let def = &mut interface.impls[index];
                def.target = change(&def.target);
                def.trait_.args.iter_mut().for_each(|arg| *arg = change(arg));
                &mut def.generics
            }
            false => {
                let def = &mut interface.funcs[index];
                def.params.iter_mut().for_each(|param| param.ty = change(&param.ty));
                def.result = change(&def.result);
                def.hides.iter_mut().for_each(|part| change_bound(&mut part.bound));
                &mut def.generics
            }
        };
        for (index, param) in generics.iter_mut().enumerate() {
            param.is_hidden |= can_borrow.contains(&index);
            change_bound(&mut param.bound);
            param.parts.iter_mut().for_each(|(_, bound)| change_bound(bound));
        }
    }
}

/// Those that are not known to borrow from how they were made.
fn borrowing_params(env: &Env, generics: &[GenericParam]) -> BTreeSet<usize> {
    let known: BTreeSet<usize> = generics.iter().enumerate().filter(|(_, param)| param.is_hidden).map(|(index, _)| index).collect();
    let mut found = known.clone();
    loop {
        let before = found.len();
        for (index, param) in generics.iter().enumerate() {
            let own = Ty::Param(param.param(index));
            let (mut open, mut seen) = (param.bound.traits.clone(), Vec::new());
            while let Some(trait_) = open.pop() {
                // Each could ask for the next one without an end.
                if seen.contains(&trait_) || seen.len() > 32 {
                    continue;
                }
                let def = env.trait_(trait_.id);
                let args = trait_.with(&own);
                let is_found = found.contains(&index);
                for member in def.members.iter().filter(|member| is_found || lends(def, member)) {
                    member.result.subst(&args).any(&mut |ty| {
                        if let Ty::Param(param) = ty {
                            if param.index != index && param.index < generics.len() {
                                found.insert(param.index);
                            }
                        }
                        false
                    });
                }
                open.extend(def.generics.iter().take(1).flat_map(|param| param.bound.subst(&args).traits));
                seen.push(trait_);
            }
        }
        if found.len() == before {
            return &found - &known;
        }
    }
}

/// Whether what a method gives can have a reference to one of its arguments itself, without a `ref` in front of it.
fn lends(def: &TraitDef, member: &TraitMember) -> bool {
    let is_ref = |param: &ParamDef| param.permission.as_ref().map_or(false, |found| found.kind == PermissionKind::Ref);
    let generics: Vec<GenericParam> = def.generics.iter().chain(&member.generics).cloned().collect();
    member.params.iter().any(is_ref) || super::borrows::lends_to_result(&member.params, &generics, &member.result)
}

fn types_with(env: &mut Env, test: fn(&Env, &Ty) -> bool, set: fn(&mut Env, BTreeSet<TypeId>)) -> BTreeSet<TypeId> {
    let mut before = BTreeSet::new();
    loop {
        let mut found = BTreeSet::new();
        for (module, interface) in env.modules.iter().enumerate() {
            for (index, def) in interface.types.iter().enumerate() {
                let has = match &def.body {
                    TypeBody::Opaque => false,
                    TypeBody::Is(ty) => test(env, ty),
                    TypeBody::Enum(variants) => variants.iter().flat_map(|variant| &variant.values).any(|ty| test(env, ty)),
                };
                if has {
                    found.insert(TypeId { module, index });
                }
            }
        }
        if found == before {
            return found;
        }
        before = found.clone();
        set(env, found);
    }
}

fn mentions(env: &Env, ty: &Ty, found: &mut Vec<TypeId>) {
    match ty {
        // A function does not contain values of its types, and these keep them elsewhere. A hidden type is never written.
        Ty::Func(..) | Ty::Own(_) | Ty::Dyn(_) | Ty::Hidden(..) => {}
        Ty::Named(id, _) if env.vec == Some(*id) || env.handles.contains(id) => {}
        Ty::Held(_, ty) => mentions(env, ty, found),
        Ty::Tuple(items) | Ty::Union(items) => items.iter().for_each(|ty| mentions(env, ty, found)),
        Ty::Named(id, args) => {
            found.push(*id);
            args.iter().for_each(|ty| mentions(env, ty, found));
        }
        Ty::Meet(meet) => {
            found.extend(meet.named.keys());
            meet.named.values().flatten().chain(meet.fields.values()).for_each(|ty| mentions(env, ty, found));
        }
        Ty::Prim(_) | Ty::Size(_) | Ty::Sum(..) | Ty::Param(_) | Ty::Meta(_) | Ty::Never | Ty::Error => {}
    }
}

/// Whether some type matches both implementations.
fn overlap(env: &Env, a: ImplId, b: ImplId) -> bool {
    let mut infer = Infer::new(env, &[]);
    // One for all tuples is for no other types.
    let is_other = |a: ImplId, b: ImplId| env.impl_(a).any_tuple().is_some() && !matches!(env.impl_(b).target, Ty::Tuple(_) | Ty::Param(_));
    if is_other(a, b) || is_other(b, a) {
        return false;
    }
    let mut types = |id: ImplId| {
        let def = env.impl_(id);
        let args: Vec<_> = def.generics.iter().map(|_| infer.fresh_any()).collect();
        // Compiled programs cannot tell `ref T` from `T`.
        // What an implementation gives does not tell which one is meant.
        let trait_ = TraitRef { id: def.trait_.id, args: env.written_args(&def.trait_).to_vec() };
        trait_.subst(&args).erased().with(&def.target.subst(&args).erased())
    };
    let (a, b) = (types(a), types(b));
    infer.unify_all(&a, &b)
}

/// `def type A = B` with `def type B = A` has no meaning. Types may still contain themselves.
fn break_cycles(env: &mut Env, errors: &mut Vec<(usize, Diagnostic)>) {
    let mut done: HashSet<TypeId> = HashSet::new();
    for module in 0..env.modules.len() {
        for index in 0..env.modules[module].types.len() {
            let start = TypeId { module, index };
            let mut stack = vec![start];
            let mut seen = HashSet::new();
            let mut cyclic = false;
            while let Some(id) = stack.pop() {
                if done.contains(&id) || !seen.insert(id) {
                    continue;
                }
                let parents: Vec<TypeId> = match &env.type_(id).body {
                    TypeBody::Is(Ty::Named(parent, _)) => vec![*parent],
                    TypeBody::Is(Ty::Meet(meet)) => meet.named.keys().copied().collect(),
                    _ => Vec::new(),
                };
                cyclic |= parents.contains(&start);
                stack.extend(parents);
            }
            if cyclic {
                let def = &mut env.modules[module].types[index];
                let message = format!("`{}` is defined as itself", def.name);
                errors.push((module, Diagnostic::new(message, def.span.clone())));
                def.body = TypeBody::Opaque;
            }
            done.insert(start);
        }
    }
}
