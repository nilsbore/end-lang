//! Types and definitions after names have been resolved.

use crate::ast::{is_default, BinaryOp, PartsKind, Permission, PermissionKind, Place};
use super::index::Index;
use crate::diagnostics::Span;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// Ids are a module and a position in it, so modules can hand them out independently.
macro_rules! ids {
    ($($name:ident),*) => {$(
        #[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name {
            pub module: usize,
            pub index: usize,
        }
    )*};
}
ids!(TypeId, TraitId, FuncId, ConstId, ImplId);

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Prim {
    Bool,
    Char,
    String,
    /// Bits and signedness.
    Int(u8, bool),
    Float(u8),
}

impl Prim {
    pub fn from_name(name: &str) -> Option<Prim> {
        Some(match name {
            "bool" => Prim::Bool,
            "char" => Prim::Char,
            "String" => Prim::String,
            "i8" => Prim::Int(8, true),
            "i16" => Prim::Int(16, true),
            "i32" => Prim::Int(32, true),
            "i64" => Prim::Int(64, true),
            "u8" => Prim::Int(8, false),
            "u16" => Prim::Int(16, false),
            "u32" => Prim::Int(32, false),
            "u64" => Prim::Int(64, false),
            "f32" => Prim::Float(32),
            "f64" => Prim::Float(64),
            _ => return None,
        })
    }

    pub fn is_number(self) -> bool {
        matches!(self, Prim::Int(..) | Prim::Float(_))
    }

    fn name(self) -> String {
        match self {
            Prim::Bool => "bool".to_string(),
            Prim::Char => "char".to_string(),
            Prim::String => "String".to_string(),
            Prim::Int(bits, signed) => format!("{}{}", if signed { "i" } else { "u" }, bits),
            Prim::Float(bits) => format!("f{}", bits),
        }
    }
}

/// A type parameter, as its position in the parameters of the definition it belongs to.
#[derive(Clone, Debug)]
pub struct Param {
    pub index: usize,
    pub name: Arc<str>,
    /// Its bound is a function such as `(A) -> B`, so it can be copied like one.
    pub is_function: bool,
    /// What a method of a trait gives with this type can have a reference to what it got, as with `numbers: (ref T) -> I`. Generic code has to expect that.
    pub can_borrow: bool,
}

impl PartialOrd for Param {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Param {
    fn cmp(&self, other: &Self) -> Ordering {
        self.index.cmp(&other.index)
    }
}

impl PartialEq for Param {
    fn eq(&self, other: &Self) -> bool {
        self.index == other.index
    }
}

impl Eq for Param {}

impl Hash for Param {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.index.hash(state);
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Ty {
    Prim(Prim),
    Tuple(Vec<Ty>),
    /// `dyn (A) -> B`: any function with these types. If it has captured something, that is on the heap.
    Func(Vec<Ty>, Box<Ty>),
    /// The type of one function without a name, which nobody can write. Its values are what it has captured.
    Own(Box<OwnFunc>),
    Param(Param),
    Named(TypeId, Vec<Ty>),
    /// Not a type, but what a type parameter like `N: size` stands for.
    Size(u64),
    /// Such as `N + 2 * M + 1`: how often each product of parameters is there, and the number that is added. Only made by `Polynomial::size`, so
    /// that sizes which are always the same look the same.
    Sum(Vec<(Vec<Ty>, u64)>, u64),
    /// What `&` and `{...}` build: any number of named types, and fields.
    Meet(Meet),
    /// `A | B`, one of these types. Only made by `Ty::union`, so that the order in which they were
    /// written does not matter.
    Union(Vec<Ty>),
    /// `ref T` inside another type, which can be copied freely. Or `mut (A) -> B`.
    Held(Hold, Box<Ty>),
    /// `dyn Show`: any type that has the trait, on the heap. Nobody knows which one it is.
    Dyn(Box<TraitRef>),
    /// What a function with a result such as `-> Show` gives, with these type arguments. Nobody else knows more than `FuncDef::hides` says. Only code
    /// generation looks up which type it is (`Program::known`).
    Hidden(HiddenId, Vec<Ty>),
    /// Not known yet. Only exists while a body is being checked.
    Meta(usize),
    /// The type of `return`, which never produces a value.
    Never,
    /// Stands in after an error was reported, and is compatible with everything.
    Error,
}

/// One of the types that only the function itself knows, as in `-> Show` or `-> Result[Iterate[i32], String]`. They are counted in the order in which the signature has them.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct HiddenId {
    pub of: Giver,
    pub part: usize,
}

/// What gives such a type.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Giver {
    Func(FuncId),
    /// The method of a trait at this position, for the type and arguments of the trait, and those of the method. Generic code knows no more, and which
    /// function that is only matters when the program is made.
    Member(TraitId, usize),
}

/// What others know about such a type, and how that is written.
#[derive(Clone, Debug)]
pub struct HiddenPart {
    pub bound: Bound,
    pub written: String,
    pub span: Span,
}

/// A function without a name, and where it is: the function or constant around it, with the type arguments of that.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct OwnFunc {
    pub home: Home,
    /// Counts all of them in there.
    pub number: usize,
    pub args: Vec<Ty>,
    pub params: Vec<Ty>,
    pub result: Ty,
}

impl OwnFunc {
    /// What others know about it.
    pub fn shape(&self) -> Ty {
        Ty::Func(self.params.clone(), Box::new(self.result.clone()))
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Home {
    Func(FuncId),
    Const(ConstId),
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Hold {
    /// Borrowed from a variable, which cannot be changed as long as this is used.
    Ref,
    /// Only for functions, which can change what they captured. There is never a second one that
    /// changes the same, so it cannot be copied, or be inside of another type.
    Mut,
    /// Only for the parameters of a function type, as in `(mut Vec[i32]) -> ()`. The function gets a
    /// pointer to a variable of the caller, which makes a difference also when a program runs.
    MutParam,
}

/// The type of the library for what a `dyn` has the address of: its methods, and a value.
pub const DYN_BOX: &str = "DynBox";

/// How to call a module in messages: `toml/mod` is what others import as `toml`.
pub fn shown_module(path: &str) -> String {
    path.strip_suffix("/mod").unwrap_or(path).replace('/', ".")
}

/// The parts are kept as written. `Infer::facts` adds what the named types imply.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct Meet {
    pub named: BTreeMap<TypeId, Vec<Ty>>,
    pub fields: BTreeMap<String, Ty>,
}

/// Arithmetic with sizes: how often each product of parameters is there, where the product of none is 1.
#[derive(Clone, Debug, PartialEq)]
pub struct Polynomial(BTreeMap<Vec<Ty>, i128>);

impl Polynomial {
    pub fn number(number: i128) -> Polynomial {
        Polynomial::from([(Vec::new(), number)])
    }

    fn from(terms: impl IntoIterator<Item = (Vec<Ty>, i128)>) -> Polynomial {
        Polynomial(terms.into_iter().filter(|(_, count)| *count != 0).collect())
    }

    /// `None` if this is not a size.
    pub fn of(ty: &Ty) -> Option<Polynomial> {
        Some(match ty {
            Ty::Size(size) => Polynomial::number(*size as i128),
            Ty::Param(_) | Ty::Meta(_) => Polynomial::from([(vec![ty.clone()], 1)]),
            Ty::Sum(products, rest) => {
                let products = products.iter().map(|(factors, count)| (factors.clone(), *count as i128));
                Polynomial::from(products.chain([(Vec::new(), *rest as i128)]))
            }
            _ => return None,
        })
    }

    pub fn plus(&self, other: &Polynomial, times: i128) -> Polynomial {
        let mut terms = self.0.clone();
        for (factors, count) in &other.0 {
            let sum = terms.entry(factors.clone()).or_default();
            *sum = sum.saturating_add(count.saturating_mul(times));
        }
        Polynomial::from(terms)
    }

    pub fn times(&self, other: &Polynomial) -> Polynomial {
        let mut all = Polynomial(BTreeMap::new());
        for (factors, count) in &self.0 {
            let product = other.0.iter().map(|(others, other)| {
                let mut factors: Vec<Ty> = factors.iter().chain(others).cloned().collect();
                factors.sort();
                (factors, count.saturating_mul(*other))
            });
            all = all.plus(&Polynomial::from(product), 1);
        }
        all
    }

    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// Whether this can be zero, if every parameter can be any size: not if everything adds up to more or to less.
    pub fn can_be_zero(&self) -> bool {
        let sign = self.0.values().next().map_or(0, |count| count.signum());
        let number = self.0.get(&Vec::new()).copied().unwrap_or(0);
        number == 0 || self.0.values().any(|count| count.signum() != sign)
    }

    /// Those that are not known yet.
    pub fn unknown(&self) -> BTreeSet<Ty> {
        self.0.keys().flatten().filter(|ty| matches!(ty, Ty::Meta(_))).cloned().collect()
    }

    /// What `ty` has to be so that this is zero. `None` if there is no such size, or more than one could be.
    pub fn solved_for(&self, ty: &Ty) -> Option<Ty> {
        let (with, without): (Vec<_>, Vec<_>) = self.0.iter().partition(|(factors, _)| factors.contains(ty));
        let mut factor = BTreeMap::new();
        for (factors, count) in with {
            let mut others = factors.clone();
            others.remove(others.iter().position(|other| other == ty)?);
            if others.contains(ty) {
                return None;
            }
            factor.insert(others, *count);
        }
        let factor = Polynomial(factor);
        let rest = Polynomial(without.into_iter().map(|(factors, count)| (factors.clone(), -count)).collect());
        let found = rest.divided_by(&factor)?;
        found.size()
    }

    /// Only if nothing is left over.
    fn divided_by(&self, other: &Polynomial) -> Option<Polynomial> {
        // Longer products come first, so that each step leaves less.
        let leading = |polynomial: &Polynomial| {
            let terms = polynomial.0.iter().map(|(factors, count)| (factors.clone(), *count));
            terms.max_by(|a, b| (a.0.len(), &a.0).cmp(&(b.0.len(), &b.0)))
        };
        let (divisor, times) = leading(other)?;
        let (mut left, mut found) = (self.clone(), Polynomial(BTreeMap::new()));
        // A size with more parts than this is a mistake.
        for _ in 0..1000 {
            let Some((mut factors, count)) = leading(&left) else { return Some(found) };
            for factor in &divisor {
                factors.remove(factors.iter().position(|ty| ty == factor)?);
            }
            if count % times != 0 {
                return None;
            }
            let part = Polynomial::from([(factors, count / times)]);
            left = left.plus(&part.times(other), -1);
            found = found.plus(&part, 1);
        }
        None
    }

    /// `None` if it could be less than nothing.
    pub fn size(&self) -> Option<Ty> {
        // More than any size, so that whoever needs one says that it is too large.
        const MOST: i128 = 1 << 40;
        if self.0.values().any(|count| *count < 0) {
            return None;
        }
        let count = |count: &i128| (*count).min(MOST) as u64;
        let rest = self.0.get(&Vec::new()).map_or(0, count);
        let products: Vec<_> = self.0.iter().filter(|(factors, _)| !factors.is_empty()).map(|(factors, number)| (factors.clone(), count(number))).collect();
        Some(match &products[..] {
            [] => Ty::Size(rest),
            [(factors, 1)] if factors.len() == 1 && rest == 0 => factors[0].clone(),
            _ => Ty::Sum(products, rest),
        })
    }
}

#[cfg(test)]
mod size_tests {
    use super::*;

    /// Whatever is put in for the unknown part has to be found again.
    #[test]
    fn equations_are_solved() {
        let param = |index: usize| Ty::Param(Param { index, name: ["N", "M", "K"][index].into(), is_function: false, can_borrow: false });
        let unknown = Ty::Meta(0);
        let of = |ty: &Ty| Polynomial::of(ty).unwrap();
        let number = |n: i128| Polynomial::number(n);
        let sizes = [
            number(0),
            number(1),
            number(7),
            of(&param(0)),
            of(&param(0)).plus(&number(1), 1),
            of(&param(0)).times(&of(&param(1))).plus(&of(&param(2)).times(&number(2)), 1).plus(&number(3), 1),
        ];
        for solution in &sizes {
            for factor in &sizes[1..] {
                for rest in &sizes {
                    // factor * _ + rest
                    let value = factor.times(solution).plus(rest, 1);
                    let equation = factor.times(&of(&unknown)).plus(rest, 1).plus(&value, -1);
                    assert_eq!(equation.solved_for(&unknown), solution.size(), "{:?}", equation);
                }
            }
        }
        // 2 * _ = 3, _ + 2 = 1, _ + 1 = N, and _ * _ = 4
        let double = of(&unknown).times(&number(2));
        assert_eq!(double.plus(&number(3), -1).solved_for(&unknown), None);
        assert_eq!(of(&unknown).plus(&number(1), 1).solved_for(&unknown), None);
        assert_eq!(of(&unknown).plus(&number(1), 1).plus(&of(&param(0)), -1).solved_for(&unknown), None);
        assert_eq!(of(&unknown).times(&of(&unknown)).plus(&number(4), -1).solved_for(&unknown), None);
        // N + 1 + 2 * M cannot be nothing, but N + 1 can be 2 * M.
        let sum = of(&param(0)).plus(&number(1), 1);
        assert!(!sum.plus(&of(&param(1)), 2).can_be_zero() && sum.plus(&of(&param(1)), -2).can_be_zero());
        // It does not matter in which order something is written.
        let (a, b) = (of(&param(0)).plus(&number(1), 1), of(&param(1)).plus(&number(2), 1));
        assert_eq!(a.times(&b).size(), b.times(&a).size());
    }
}

impl Ty {
    pub fn unit() -> Ty {
        Ty::Tuple(Vec::new())
    }

    /// What `**fields` is in a call that gives it nothing.
    pub fn is_empty_record(&self) -> bool {
        matches!(self, Ty::Meet(meet) if meet.named.is_empty() && meet.fields.is_empty())
    }

    pub fn is_unit(&self) -> bool {
        matches!(self, Ty::Tuple(items) if items.is_empty())
    }

    pub fn held(hold: Hold, ty: Ty) -> Ty {
        if hold == Hold::MutParam {
            return Ty::Held(hold, Box::new(ty));
        }
        match ty {
            // These can always be copied, and nothing is borrowed twice.
            Ty::Prim(_) | Ty::Held(..) | Ty::Never | Ty::Error => ty,
            Ty::Func(..) | Ty::Param(Param { is_function: true, .. }) if hold != Hold::Mut => ty,
            // It changes nothing, also where one that does would be fine.
            Ty::Own(_) => ty,
            Ty::Tuple(_) if hold != Hold::Mut && ty.is_copied(&|_| false) => ty,
            ty => Ty::Held(hold, Box::new(ty)),
        }
    }

    /// Can always be copied, whatever is known about types with a name. `is_known` decides about the others.
    pub fn is_copied(&self, is_known: &dyn Fn(&Ty) -> bool) -> bool {
        match self {
            Ty::Prim(_) | Ty::Never | Ty::Error | Ty::Func(..) | Ty::Own(_) | Ty::Param(Param { is_function: true, .. }) | Ty::Held(Hold::Ref, _) => true,
            Ty::Tuple(items) => items.iter().all(|item| item.is_copied(is_known)),
            ty => is_known(ty),
        }
    }

    /// The type itself, when it is behind a `ref`.
    pub fn unheld(&self) -> &Ty {
        match self {
            Ty::Held(_, ty) => ty.unheld(),
            ty => ty,
        }
    }

    /// For a parameter of a function type: its type, and whether the function changes it.
    pub fn as_param(&self) -> (&Ty, bool) {
        match self {
            Ty::Held(Hold::MutParam, ty) => (ty, true),
            ty => (ty, false),
        }
    }

    /// One of these types, or the only one that is left. They can be an `A | B` themselves.
    pub fn union(types: impl IntoIterator<Item = Ty>) -> Ty {
        let types = types.into_iter().flat_map(|ty| ty.members().to_vec());
        let types: BTreeSet<Ty> = types.collect();
        let mut types: Vec<Ty> = types.into_iter().collect();
        if types.len() == 1 { types.remove(0) } else { Ty::Union(types) }
    }

    /// The types that a value can have: those of an `A | B`, or only this one.
    pub fn members(&self) -> &[Ty] {
        match self {
            Ty::Union(types) => types,
            ty => std::slice::from_ref(ty),
        }
    }

    /// How patterns name the types of an `A | B`.
    pub fn head(&self) -> Option<Head> {
        match self {
            Ty::Named(id, _) => Some(Head::Named(*id)),
            Ty::Prim(prim) => Some(Head::Prim(*prim)),
            Ty::Param(param) => Some(Head::Param(param.index)),
            Ty::Held(_, ty) => ty.head(),
            _ => None,
        }
    }

    /// Without any `ref`, which makes no difference when a program runs.
    pub fn erased(&self) -> Ty {
        self.map(&mut |ty| match ty {
            Ty::Held(Hold::MutParam, inner) => Some(Ty::held(Hold::MutParam, inner.erased())),
            Ty::Held(_, inner) => Some(inner.erased()),
            _ => None,
        })
    }

    /// The result of a function, with what it really gives in place of what others do not know.
    pub fn with_hidden(&self, found: &[Ty]) -> Ty {
        self.map(&mut |ty| match ty {
            Ty::Hidden(id, _) => found.get(id.part).cloned(),
            _ => None,
        })
    }

    /// Without all types that a function or method does not say, and what those depend on.
    pub fn without_hidden(&self) -> Ty {
        self.map(&mut |ty| matches!(ty, Ty::Hidden(..)).then(Ty::unit))
    }

    /// With these types for what this one does not say.
    pub fn with_given(&self, giver: Giver, given: &[Ty]) -> Ty {
        self.map(&mut |ty| match ty {
            Ty::Hidden(id, _) if id.of == giver => given.get(id.part).cloned(),
            _ => None,
        })
    }

    /// Finds the types that stand where this one has some of `giver`.
    pub fn parts_in(&self, actual: &Ty, giver: Giver, found: &mut Vec<Option<Ty>>) {
        let mut all = |types: &[Ty], others: &[Ty]| types.iter().zip(others).for_each(|(ty, other)| ty.parts_in(other, giver, found));
        match (self, actual) {
            (Ty::Hidden(id, _), _) if id.of == giver => found[id.part] = found[id.part].take().or(Some(actual.clone())),
            (Ty::Tuple(a), Ty::Tuple(b)) => all(a, b),
            (Ty::Named(a, a_args), Ty::Named(b, b_args)) if a == b => all(a_args, b_args),
            (Ty::Func(a, a_result), Ty::Func(b, b_result)) => {
                all(a, b);
                a_result.parts_in(b_result, giver, found);
            }
            (Ty::Held(_, a), Ty::Held(_, b)) => a.parts_in(b, giver, found),
            (Ty::Held(_, a), _) => a.parts_in(actual, giver, found),
            (Ty::Meet(a), Ty::Meet(b)) => {
                for (name, ty) in &a.fields {
                    b.fields.get(name).into_iter().for_each(|other| ty.parts_in(other, giver, found));
                }
            }
            (Ty::Union(a), Ty::Union(b)) => a.iter().for_each(|ty| b.iter().filter(|other| other.head() == ty.head()).for_each(|other| ty.parts_in(other, giver, found))),
            _ => {}
        }
    }

    /// Replace every type parameter by the argument at its position.
    pub fn subst(&self, args: &[Ty]) -> Ty {
        self.map(&mut |ty| match ty {
            Ty::Param(param) => Some(args.get(param.index).cloned().unwrap_or(Ty::Error)),
            _ => None,
        })
    }

    /// Rebuild a type, replacing the parts for which `replace` returns something.
    pub fn map(&self, replace: &mut dyn FnMut(&Ty) -> Option<Ty>) -> Ty {
        if let Some(ty) = replace(self) {
            return ty;
        }
        match self {
            Ty::Tuple(items) => Ty::Tuple(items.iter().map(|ty| ty.map(replace)).collect()),
            Ty::Union(items) => Ty::union(items.iter().map(|ty| ty.map(replace))),
            Ty::Func(params, result) => Ty::Func(
                params.iter().map(|ty| ty.map(replace)).collect(),
                Box::new(result.map(replace)),
            ),
            Ty::Own(own) => Ty::Own(Box::new(OwnFunc {
                home: own.home,
                number: own.number,
                args: own.args.iter().map(|ty| ty.map(replace)).collect(),
                params: own.params.iter().map(|ty| ty.map(replace)).collect(),
                result: own.result.map(replace),
            })),
            Ty::Named(id, args) => Ty::Named(*id, args.iter().map(|ty| ty.map(replace)).collect()),
            Ty::Dyn(trait_) => Ty::Dyn(Box::new(TraitRef { id: trait_.id, args: trait_.args.iter().map(|ty| ty.map(replace)).collect() })),
            Ty::Hidden(id, args) => Ty::Hidden(*id, args.iter().map(|ty| ty.map(replace)).collect()),
            Ty::Meet(meet) => {
                let mut result = Meet::default();
                for (id, args) in &meet.named {
                    let args = args.iter().map(|ty| ty.map(replace)).collect();
                    result.named.insert(*id, args);
                }
                for (name, ty) in &meet.fields {
                    result.fields.insert(name.clone(), ty.map(replace));
                }
                Ty::Meet(result)
            }
            Ty::Held(hold, ty) => Ty::held(*hold, ty.map(replace)),
            Ty::Sum(products, rest) => {
                let mut sum = Polynomial::number(*rest as i128);
                for (factors, count) in products {
                    let mut product = Polynomial::number(*count as i128);
                    for factor in factors {
                        // After an error, it can be anything.
                        let Some(factor) = Polynomial::of(&factor.map(replace)) else { return Ty::Error };
                        product = product.times(&factor);
                    }
                    sum = sum.plus(&product, 1);
                }
                sum.size().unwrap_or(Ty::Error)
            }
            Ty::Prim(_) | Ty::Size(_) | Ty::Param(_) | Ty::Meta(_) | Ty::Never | Ty::Error => self.clone(),
        }
    }

    pub fn any(&self, test: &mut dyn FnMut(&Ty) -> bool) -> bool {
        if test(self) {
            return true;
        }
        match self {
            Ty::Tuple(items) | Ty::Union(items) | Ty::Named(_, items) | Ty::Hidden(_, items) => items.iter().any(|ty| ty.any(test)),
            Ty::Func(params, result) => params.iter().any(|ty| ty.any(test)) || result.any(test),
            Ty::Own(own) => own.args.iter().chain(&own.params).any(|ty| ty.any(test)) || own.result.any(test),
            Ty::Dyn(trait_) => trait_.args.iter().any(|ty| ty.any(test)),
            Ty::Meet(meet) => {
                meet.named.values().flatten().any(|ty| ty.any(test))
                    || meet.fields.values().any(|ty| ty.any(test))
            }
            Ty::Held(_, ty) => ty.any(test),
            Ty::Sum(products, _) => products.iter().flat_map(|(factors, _)| factors).any(|ty| ty.any(test)),
            Ty::Prim(_) | Ty::Size(_) | Ty::Param(_) | Ty::Meta(_) | Ty::Never | Ty::Error => false,
        }
    }

    /// A function that can change what it captured.
    pub fn is_changing(&self) -> bool {
        matches!(self, Ty::Held(Hold::Mut, _))
    }

    /// The parameters of a function type, also if the function can change what it captured.
    pub fn function_params(&self) -> &[Ty] {
        match self {
            Ty::Func(params, _) => params,
            Ty::Own(own) => &own.params,
            Ty::Held(_, ty) => ty.function_params(),
            _ => &[],
        }
    }

    pub fn has_hold(&self) -> bool {
        self.any(&mut |ty| matches!(ty, Ty::Held(..)))
    }

    pub fn has_error(&self) -> bool {
        self.any(&mut |ty| matches!(ty, Ty::Error))
    }
}

/// A trait with its arguments, as in `Iterate[i32]`. The type that implements it is not one of them.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TraitRef {
    pub id: TraitId,
    pub args: Vec<Ty>,
}

impl TraitRef {
    pub fn subst(&self, args: &[Ty]) -> TraitRef {
        TraitRef { id: self.id, args: self.args.iter().map(|ty| ty.subst(args)).collect() }
    }

    pub fn erased(&self) -> TraitRef {
        TraitRef { id: self.id, args: self.args.iter().map(Ty::erased).collect() }
    }

    /// The arguments for all type parameters of the trait, when this type implements it.
    pub fn with(&self, ty: &Ty) -> Vec<Ty> {
        std::iter::once(ty).chain(&self.args).cloned().collect()
    }
}

/// How many arguments have to be written, as the others are the defaults.
fn needed_args(generics: &[GenericParam], args: &[Ty]) -> usize {
    let is_default = |index: &usize| {
        let default = generics.get(*index).and_then(|param| param.default.as_ref());
        default.map_or(false, |default| default.subst(&args[..*index]) == args[*index])
    };
    args.len() - (0..args.len()).rev().take_while(is_default).count()
}

/// What a type parameter's argument must provide.
#[derive(Clone, Debug, PartialEq, Default)]
pub struct Bound {
    pub ty: Option<Ty>,
    pub traits: Vec<TraitRef>,
}

impl Bound {
    pub fn subst(&self, args: &[Ty]) -> Bound {
        Bound {
            ty: self.ty.as_ref().map(|ty| ty.subst(args)),
            traits: self.traits.iter().map(|trait_| trait_.subst(args)).collect(),
        }
    }

    pub fn erased(&self) -> Bound {
        Bound { ty: self.ty.as_ref().map(Ty::erased), traits: self.traits.iter().map(TraitRef::erased).collect() }
    }
}

/// Where something is written, only for errors. So two things that differ in nothing else are the same.
#[derive(Clone, Debug)]
pub struct Written {
    pub module: usize,
    pub span: Span,
}

impl PartialEq for Written {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct GenericParam {
    pub name: Arc<str>,
    pub bound: Bound,
    /// `N: size`
    pub is_size: bool,
    /// For `T: fields ToJson` or `T: tuple Order`, what each field or value provides.
    pub parts: Option<(PartsKind, Bound)>,
    /// Made for a parameter like `x: mut {name: String}`. It points at a value of the caller, so
    /// the function needs to know the exact type.
    pub is_implicit: bool,
    /// As in `Param`.
    pub can_borrow: bool,
    pub written: Written,
    /// What it is if nobody says it. This can mention the parameters before it.
    pub default: Option<Ty>,
}

impl GenericParam {
    /// Whether it stands for a function.
    pub fn is_function(&self) -> bool {
        matches!(self.bound.ty, Some(Ty::Func(..)))
    }

    /// As a type, if this is its position.
    pub fn param(&self, index: usize) -> Param {
        Param { index, name: self.name.clone(), is_function: self.is_function(), can_borrow: self.can_borrow }
    }

    /// What each field provides, for `T: fields ToJson`.
    pub fn fields(&self) -> Option<&Bound> {
        self.parts.as_ref().filter(|(kind, _)| *kind == PartsKind::Fields).map(|(_, bound)| bound)
    }

    /// What all values of each variant provide, for `T: variants ToJson`.
    pub fn variants(&self) -> Option<&Bound> {
        self.parts.as_ref().filter(|(kind, _)| *kind == PartsKind::Variants).map(|(_, bound)| bound)
    }

    /// What each value provides, for `T: tuple Order`.
    pub fn tuple(&self) -> Option<&Bound> {
        self.parts.as_ref().filter(|(kind, _)| *kind == PartsKind::Tuple).map(|(_, bound)| bound)
    }
}

/// Claims made by the types written in a signature. They need the implementations of all
/// modules, so they are collected here and checked after the merge.
#[derive(Clone, Debug, Default)]
pub struct Claims {
    /// Type arguments must satisfy their bounds, and intersections must not conflict.
    pub types: Vec<(Ty, Span)>,
    /// `Person & Printable` claims that `Person` implements `Printable`.
    pub traits: Vec<(Ty, TraitRef, Span)>,
    /// The arguments of a trait must satisfy its bounds, when it is implemented for this type.
    pub trait_args: Vec<(Ty, TraitRef, Span)>,
}

impl Claims {
    pub fn append(&mut self, other: Claims) {
        self.types.extend(other.types);
        self.traits.extend(other.traits);
        self.trait_args.extend(other.trait_args);
    }
}

#[derive(Debug)]
pub struct Variant {
    pub name: String,
    pub values: Vec<Ty>,
}

/// What a pattern distinguishes: the variants of an enum, or the types of an `A | B`.
#[derive(Clone, Debug, PartialEq)]
pub enum Cases {
    Enum(TypeId),
    Union(Vec<Ty>),
}

#[derive(Debug)]
pub enum TypeBody {
    /// Declared with `pass`, or invalid.
    Opaque,
    /// Everything that the definition says holds for the named type.
    Is(Ty),
    Enum(Vec<Variant>),
}

#[derive(Debug, PartialEq)]
pub enum FieldOrder {
    Field(String),
    /// All of another type.
    Of(TypeId),
}

#[derive(Debug)]
pub struct TypeDef {
    pub name: String,
    pub span: Span,
    pub generics: Vec<GenericParam>,
    pub without_copy: bool,
    /// Something that C makes and releases.
    pub is_foreign: bool,
    pub body: TypeBody,
    /// Its fields, and the types that it gets some from, in the order in which they are written.
    pub order: Vec<FieldOrder>,
    /// Where its fields and variants are, for errors.
    pub places: BTreeMap<String, Span>,
    /// Fields that only the module of the type can see.
    pub private: BTreeSet<String>,
    /// What fields are if nobody says it: a constant, or a function for the type parameters.
    pub defaults: BTreeMap<String, Symbol>,
    /// Traits in the definition, as in `def type A = B & Printable`. They must be implemented
    /// before a value of the type can be built.
    pub required_traits: Vec<TraitRef>,
    pub claims: Claims,
}

#[derive(Debug)]
pub struct TraitMember {
    pub name: String,
    pub span: Span,
    pub params: Vec<ParamDef>,
    pub result: Ty,
    pub result_permission: Option<Permission>,
    /// As in `FuncDef`.
    pub origins: Option<Vec<Place>>,
    /// As in `FuncDef`. Each implementation has its own.
    pub hides: Vec<HiddenPart>,
    /// Its own type parameters, which whoever calls it decides. They come after all of the trait.
    pub generics: Vec<GenericParam>,
    /// Of a member with type parameters. All others are those of the trait.
    pub claims: Claims,
}

/// Type parameter 0 is the type that implements the trait. The others are its arguments.
#[derive(Debug)]
pub struct TraitDef {
    pub name: String,
    pub span: Span,
    pub generics: Vec<GenericParam>,
    pub members: Vec<TraitMember>,
    /// Every member only takes the implementing type as a plain parameter, not `mut`. An implementation
    /// for a type then also works for its subtypes.
    pub inheritable: bool,
    /// Types with an implementation that changes them have to say this.
    pub without_copy: bool,
    pub claims: Claims,
}

#[derive(Clone, Debug)]
pub struct ParamDef {
    pub name: Option<String>,
    pub span: Span,
    pub ty: Ty,
    pub permission: Option<Permission>,
}

#[derive(Clone, Debug)]
pub enum Owner {
    Module,
    /// A method of this type.
    Type(Ty),
    Impl(ImplId),
}

/// What code generation has to know about the tuple or record that a function is written for.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PartsShape {
    /// How many values the tuple has.
    Values(usize),
    /// The names of all fields.
    Fields(Vec<String>),
}

impl PartsShape {
    /// The shape of a type, and the types in it.
    pub fn of(ty: &Ty) -> (PartsShape, Vec<Ty>) {
        match ty.unheld() {
            Ty::Tuple(items) => (PartsShape::Values(items.len()), items.clone()),
            Ty::Meet(meet) => (PartsShape::Fields(meet.fields.keys().cloned().collect()), meet.fields.values().cloned().collect()),
            ty => unreachable!("{:?} is no tuple or record", ty),
        }
    }

    pub fn len(&self) -> usize {
        match self {
            PartsShape::Values(count) => *count,
            PartsShape::Fields(names) => names.len(),
        }
    }

    /// A type of this shape.
    pub fn with(&self, types: Vec<Ty>) -> Ty {
        match self {
            PartsShape::Values(_) => Ty::Tuple(types),
            PartsShape::Fields(names) => Ty::Meet(Meet { named: BTreeMap::new(), fields: names.iter().cloned().zip(types).collect() }),
        }
    }
}

/// For a method that a type takes from a trait.
#[derive(Debug, Clone)]
pub struct Made {
    /// What the trait offers, which can be in another module.
    pub offer: FuncId,
    /// What the type parameters there stand for.
    pub args: Vec<Ty>,
}

#[derive(Clone, Debug)]
pub struct FuncDef {
    pub name: String,
    pub span: Span,
    pub exported: bool,
    pub is_test: bool,
    pub must_use: bool,
    pub owner: Owner,
    /// Includes the parameters of the surrounding `open`, which come first.
    pub generics: Vec<GenericParam>,
    pub params: Vec<ParamDef>,
    pub result: Ty,
    pub result_permission: Option<Permission>,
    /// For a result with a `Ty::Hidden` in it: what others know about each.
    pub hides: Vec<HiddenPart>,
    /// The parameters that a borrowed result, or a `ref` in it, comes from. `None` if it can be
    /// any of them.
    pub origins: Option<Vec<Place>>,
    pub claims: Claims,
    pub made: Option<Made>,
    /// The last parameter takes any number of arguments: a tuple for `*values`, and a record for `**values`.
    pub rest: Option<PartsKind>,
    /// What parameters are if nobody says it, as in `TypeDef`. A function takes the first type arguments of the call.
    pub defaults: BTreeMap<String, Symbol>,
}

impl FuncDef {
    /// The default of a field or parameter, whose type has type parameters. The program computes it once for each type, like a constant that is `lazy`.
    pub fn is_lazy(&self) -> bool {
        is_default(&self.name)
    }

    /// The type of the result, with the `ref` that is written in front of it.
    pub fn given(&self) -> Ty {
        given(&self.result_permission, self.result.clone())
    }
}

/// The type of what a call gives. Where a `ref` is written, there is one, also for a type that is always copied.
pub fn given(permission: &Option<Permission>, ty: Ty) -> Ty {
    match permission {
        Some(found) if found.kind == PermissionKind::Ref => Ty::held(Hold::Ref, ty),
        _ => ty,
    }
}

#[derive(Debug)]
pub struct ConstDef {
    pub name: String,
    /// For a `const` in a function, which comes after those that have a name. It says where the text of that is, which is another module for what a trait offers.
    pub nameless: Option<usize>,
    /// It is in something that a trait offers, and `span` is where a type asks for that.
    pub is_asked: bool,
    pub is_lazy: bool,
    pub span: Span,
    pub ty: Ty,
    pub claims: Claims,
}

#[derive(Debug)]
pub struct ImplDef {
    pub trait_: TraitRef,
    pub generics: Vec<GenericParam>,
    pub target: Ty,
    pub methods: BTreeMap<String, FuncId>,
    pub span: Span,
    pub claims: Claims,
    /// Where there is only `def Trait & Type`, which asks for what the trait offers.
    pub asked: Vec<Span>,
    /// For `def Trait.method(...)`, which is only for types that ask: the type parameter that stands for those. It is also the target.
    pub offered_to: Option<usize>,
    /// For each method whose trait does not say all about its result, by its position there: the types that this one gives. They have the type parameters of the method.
    pub given: BTreeMap<usize, Vec<Ty>>,
}

impl ImplDef {
    /// The type parameter that stands for any tuple, if it is for that.
    pub fn any_tuple(&self) -> Option<usize> {
        let Ty::Param(param) = &self.target else { return None };
        self.generics.get(param.index)?.tuple().map(|_| param.index)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Symbol {
    Type(TypeId),
    Trait(TraitId),
    Func(FuncId),
    Const(ConstId),
}

/// What a method belongs to, and what tells the types of an `A | B` apart.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Head {
    Named(TypeId),
    Prim(Prim),
    /// A type parameter, which can only be in an `A | B`.
    Param(usize),
}

/// Everything that other code may depend on in one module. Never depends on a function body.
#[derive(Debug, Default)]
pub struct Interface {
    pub types: Vec<TypeDef>,
    pub traits: Vec<TraitDef>,
    pub funcs: Vec<FuncDef>,
    pub consts: Vec<ConstDef>,
    pub impls: Vec<ImplDef>,
    /// The path and name of the module, for messages and symbols.
    pub path: String,
    /// Names that other modules can import. All of those of the prelude are in scope everywhere.
    pub exported: BTreeSet<String>,
    /// Names that can be used inside the module, including imports.
    pub scope: BTreeMap<String, Symbol>,
    /// Enum variants that can be used without naming their type.
    pub variants: BTreeMap<String, Vec<(TypeId, usize)>>,
    /// It has a C file, for what is `= c`.
    pub has_c: bool,
    /// What the names in signatures refer to, if somebody wants to know.
    pub index: Index,
}

/// The interfaces of all modules. Read-only while bodies are checked.
#[derive(Debug, Default)]
pub struct Env {
    /// Module 0 is the prelude.
    pub modules: Vec<Interface>,
    pub impls_of: BTreeMap<TraitId, Vec<ImplId>>,
    /// The methods that a trait offers to types that ask for it.
    pub offers: BTreeMap<TraitId, Vec<FuncId>>,
    /// Those that ask for something they cannot get, which is reported.
    pub refused: BTreeSet<ImplId>,
    /// Types whose definition leads back to them. Their values are on the heap.
    pub recursive: BTreeSet<TypeId>,
    /// Types with a `ref` or function somewhere in their definition.
    pub borrowing: BTreeSet<TypeId>,
    /// Those of them that have a `ref` in them.
    pub referring: BTreeSet<TypeId>,
    /// Methods that do not belong to a trait.
    pub methods: BTreeMap<(Head, String), FuncId>,
    /// `Vec` of the prelude, which the compiler knows about.
    pub vec: Option<TypeId>,
    /// `Array`, whose elements are part of the value.
    pub array: Option<TypeId>,
    /// `Task`, `Sender`, `Receiver`, `Cleanup` and `Timer`, and those that are `= c`. Copies of these all mean the same one.
    pub handles: Vec<TypeId>,
    /// `Cleanup`, which calls a function when it is released.
    pub cleanup: Option<TypeId>,
    pub mutex: Option<TypeId>,
    /// The traits that have a member with this name.
    pub traits_with: BTreeMap<String, Vec<TraitId>>,
}

pub const PRELUDE: usize = 0;

impl Env {
    pub fn type_(&self, id: TypeId) -> &TypeDef {
        &self.modules[id.module].types[id.index]
    }

    pub fn is_recursive(&self, id: TypeId) -> bool {
        self.recursive.contains(&id)
    }

    /// Whether values can contain something borrowed.
    pub fn is_borrowing(&self, ty: &Ty) -> bool {
        ty.any(&mut |ty| match ty {
            // A function can hold what it borrowed from the place where it was made.
            Ty::Held(Hold::Ref, _) | Ty::Func(..) | Ty::Own(_) | Ty::Param(Param { is_function: true, .. } | Param { can_borrow: true, .. }) | Ty::Dyn(_) | Ty::Hidden(..) => true,
            Ty::Named(id, _) => self.borrowing.contains(id),
            Ty::Meet(meet) => meet.named.keys().any(|id| self.borrowing.contains(id)),
            _ => false,
        })
    }

    /// Whether they say so with a `ref`, and not only have functions that can borrow something.
    pub fn is_referring(&self, ty: &Ty) -> bool {
        ty.any(&mut |ty| match ty {
            Ty::Held(Hold::Ref, _) => true,
            Ty::Named(id, _) => self.referring.contains(id),
            Ty::Meet(meet) => meet.named.keys().any(|id| self.referring.contains(id)),
            _ => false,
        })
    }

    /// Whether a program can notice when a value of this type is released, because there is a `Cleanup`
    /// in it. Variables of such types keep their values until the end of their block.
    pub fn is_cleaning(&self, ty: &Ty) -> bool {
        self.finds_cleanup(ty, false, &mut BTreeSet::new())
    }

    /// If all that is known about the result of a function is that it is an iterator. Nobody would call one for anything else.
    pub fn gives_iterator(&self, id: FuncId) -> bool {
        let iterate = self.prelude_trait("Iterate");
        let def = self.func(id);
        matches!(def.result, Ty::Hidden(..)) && def.hides[0].bound.traits.iter().any(|trait_| Some(trait_.id) == iterate)
    }

    /// Whether variables of this type keep their values until the end of their block. Besides those with a `Cleanup`, these are the ones
    /// with a `Mutex`, because a `Weak` tells when that is gone. Nothing is lost if such a value is released early, so there are no
    /// errors about it as for a `Cleanup`.
    pub fn is_kept(&self, ty: &Ty) -> bool {
        self.finds_cleanup(ty, true, &mut BTreeSet::new())
    }

    fn finds_cleanup(&self, ty: &Ty, or_mutex: bool, seen: &mut BTreeSet<TypeId>) -> bool {
        let mut named = |id: TypeId, args: &[Ty]| {
            if self.cleanup == Some(id) || self.type_(id).is_foreign || or_mutex && self.mutex == Some(id) {
                return true;
            }
            // What is on its way through a channel does not belong to who has an end of it.
            let is_other_handle = self.handles.contains(&id) && self.type_(id).name != "Task";
            if is_other_handle || !seen.insert(id) {
                return false;
            }
            let found = match &self.type_(id).body {
                // Such as a `Vec`.
                TypeBody::Opaque => args.iter().any(|ty| self.finds_cleanup(ty, or_mutex, seen)),
                TypeBody::Is(ty) => self.finds_cleanup(&ty.subst(args), or_mutex, seen),
                TypeBody::Enum(variants) => {
                    let mut values = variants.iter().flat_map(|variant| &variant.values);
                    values.any(|ty| self.finds_cleanup(&ty.subst(args), or_mutex, seen))
                }
            };
            // The same type can come up again with other arguments.
            seen.remove(&id);
            found
        };
        match ty {
            Ty::Named(id, args) => named(*id, args),
            Ty::Meet(meet) => {
                meet.named.iter().any(|(id, args)| named(*id, args))
                    || meet.fields.values().any(|ty| self.finds_cleanup(ty, or_mutex, seen))
            }
            Ty::Tuple(items) | Ty::Union(items) => items.iter().any(|ty| self.finds_cleanup(ty, or_mutex, seen)),
            Ty::Held(_, ty) => self.finds_cleanup(ty, or_mutex, seen),
            // Nobody knows what is in there, so it is kept until the end to be sure.
            Ty::Dyn(_) | Ty::Hidden(..) | Ty::Own(_) => or_mutex,
            _ => false,
        }
    }

    pub fn trait_(&self, id: TraitId) -> &TraitDef {
        &self.modules[id.module].traits[id.index]
    }

    /// What is known about each type that a function or method does not say.
    pub fn hides(&self, id: &HiddenId) -> &[HiddenPart] {
        match id.of {
            Giver::Func(id) => &self.func(id).hides,
            Giver::Member(id, index) => &self.trait_(id).members[index].hides,
        }
    }

    pub fn giver_name(&self, id: &HiddenId) -> &str {
        match id.of {
            Giver::Func(id) => &self.func(id).name,
            Giver::Member(id, index) => &self.trait_(id).members[index].name,
        }
    }

    pub fn func(&self, id: FuncId) -> &FuncDef {
        &self.modules[id.module].funcs[id.index]
    }

    /// The name of a function without its module, which no other function there has. Contains the types that it is for.
    pub fn full_name(&self, id: FuncId) -> String {
        let def = self.func(id);
        let owner = match &def.owner {
            Owner::Module => String::new(),
            Owner::Type(ty) => format!("{}.", self.symbol(ty)),
            Owner::Impl(id) => {
                let def = self.impl_(*id);
                let mut trait_ = self.trait_(def.trait_.id).name.clone();
                if !def.trait_.args.is_empty() {
                    let args: Vec<_> = def.trait_.args.iter().map(|ty| self.symbol(ty)).collect();
                    trait_ += &format!("[{}]", args.join(","));
                }
                format!("{}.{}^{}.", self.modules[def.trait_.id.module].path, trait_, self.symbol(&def.target))
            }
        };
        owner + &def.name
    }

    /// The names of all fields of a type, in the order in which they are written.
    pub fn field_order(&self, id: TypeId) -> Vec<String> {
        fn add(env: &Env, id: TypeId, seen: &mut Vec<TypeId>, found: &mut Vec<String>) {
            if seen.contains(&id) {
                return;
            }
            seen.push(id);
            for part in &env.type_(id).order {
                match part {
                    FieldOrder::Of(id) => add(env, *id, seen, found),
                    FieldOrder::Field(name) if !found.contains(name) => found.push(name.clone()),
                    FieldOrder::Field(_) => {}
                }
            }
        }
        let mut found = Vec::new();
        add(self, id, &mut Vec::new(), &mut found);
        found
    }

    /// What somebody has written, for a function that a type takes from a trait.
    pub fn written(&self, id: FuncId) -> FuncId {
        match self.func(id).made {
            Some(Made { offer, .. }) => offer,
            _ => id,
        }
    }

    /// For something that is written once for all tuples or records: the type parameter that stands for the tuple or record. That is so for an implementation such as
    /// `Order & T` with `for T: tuple Order`, and for `*values: T`. Code generation makes a function for each `PartsShape` that a program needs.
    pub fn any_shape(&self, id: FuncId) -> Option<usize> {
        let def = self.func(id);
        if def.rest.is_some() {
            let Ty::Param(param) = &def.params.last()?.ty else { return None };
            return Some(param.index);
        }
        let Owner::Impl(owner) = def.owner else { return None };
        self.impl_(owner).any_tuple()
    }

    /// Whether this is only for types that ask for it. Then it is never called itself.
    pub fn is_offer(&self, id: FuncId) -> bool {
        matches!(self.func(id).owner, Owner::Impl(id) if self.impl_(id).offered_to.is_some())
    }

    pub fn const_(&self, id: ConstId) -> &ConstDef {
        &self.modules[id.module].consts[id.index]
    }

    pub fn impl_(&self, id: ImplId) -> &ImplDef {
        &self.modules[id.module].impls[id.index]
    }

    /// Whether it comes with the compiler. Then the compiler can supply bodies.
    pub fn is_library(&self, module: usize) -> bool {
        module == PRELUDE || self.modules[module].path.starts_with(crate::library::PREFIX)
    }

    pub fn lookup(&self, module: usize, name: &str) -> Option<Symbol> {
        let prelude = &self.modules[PRELUDE];
        let shared = || prelude.scope.get(name).filter(|_| prelude.exported.contains(name));
        self.modules[module].scope.get(name).or_else(shared).copied()
    }

    /// The operator that a trait of the prelude is for, such as `Add` or `AddInPlace`. Not for `Order`, which gives a number.
    pub fn operator(&self, id: TraitId) -> Option<BinaryOp> {
        if id.module != PRELUDE {
            return None;
        }
        Some(match self.trait_(id).name.trim_end_matches("InPlace") {
            "Add" => BinaryOp::Add,
            "Subtract" => BinaryOp::Sub,
            "Multiply" => BinaryOp::Mul,
            "Divide" => BinaryOp::Div,
            "Remainder" => BinaryOp::Rem,
            "Equal" => BinaryOp::Eq,
            _ => return None,
        })
    }

    /// Whether this is `AddInPlace`, or another trait of the prelude for `+=` and the like.
    pub fn is_in_place(&self, id: TraitId) -> bool {
        id.module == PRELUDE && self.trait_(id).name.ends_with("InPlace")
    }

    pub fn prelude_trait(&self, name: &str) -> Option<TraitId> {
        match self.lookup(PRELUDE, name) {
            Some(Symbol::Trait(id)) => Some(id),
            _ => None,
        }
    }

    /// A type that the prelude defines.
    pub fn prelude_type(&self, name: &str) -> Option<TypeId> {
        match self.lookup(PRELUDE, name) {
            Some(Symbol::Type(id)) => Some(id),
            _ => None,
        }
    }

    /// The methods of a `dyn`, in the order of its table: those of the trait, and of the ones that it asks for.
    pub fn dyn_methods(&self, trait_: &TraitRef) -> Vec<(TraitRef, usize)> {
        let own = Ty::Dyn(Box::new(trait_.clone()));
        let (mut found, mut seen, mut open): (Vec<_>, Vec<TraitRef>, Vec<_>) = (Vec::new(), Vec::new(), vec![trait_.clone()]);
        while let Some(trait_) = open.pop() {
            if seen.contains(&trait_) || seen.len() > 32 {
                continue;
            }
            let def = self.trait_(trait_.id);
            found.extend((0..def.members.len()).map(|member| (trait_.clone(), member)));
            open.extend(def.generics[0].bound.subst(&trait_.with(&own)).traits);
            seen.push(trait_);
        }
        found
    }

    /// Why there cannot be a `dyn` of this trait. Its methods have to be possible without knowing the type.
    pub fn no_dyn(&self, trait_: &TraitRef) -> Option<String> {
        let is_self = &mut |ty: &Ty| matches!(ty, Ty::Param(param) if param.index == 0);
        for (owner, member) in self.dyn_methods(trait_) {
            let def = self.trait_(owner.id);
            let member = &def.members[member];
            let first = member.params.first().map_or(false, |param| is_self(param.ty.unheld()));
            let problem = if !member.hides.is_empty() {
                "gives another type for each implementation, and nobody would know how large that is. If the trait says `dyn` there, it is always the same"
            } else if !member.generics.is_empty() {
                "is for any type that the call says, and nobody could make one for each type before the value is known. If the trait says `dyn` in its parameters, it has none"
            } else if !first {
                "has no value of the type as its first parameter, so nobody could say which one is meant"
            } else if member.params[1..].iter().any(|param| param.ty.any(is_self)) {
                "needs two values of the same type, and nobody knows if they are"
            } else if member.result.any(is_self) {
                "gives a value of the type, and nobody knows which one that is"
            } else if matches!(&member.result_permission, Some(found) if found.kind == PermissionKind::Mut) {
                "gives something that can be changed in the value, which is only possible where the type is known"
            } else {
                continue;
            };
            return Some(format!("there is no `dyn {}`, because `{}` {}", self.trait_(trait_.id).name, member.name, problem));
        }
        None
    }

    pub fn is_slice(&self, ty: &Ty) -> bool {
        matches!(ty.unheld(), Ty::Named(id, _) if Some(*id) == self.prelude_type("Slice"))
    }

    pub fn is_prelude_func(&self, id: FuncId, name: &str) -> bool {
        id.module == PRELUDE && self.func(id).name == name
    }

    /// Variants that can be used in a module without naming their enum.
    pub fn variants_named(&self, module: usize, name: &str) -> &[(TypeId, usize)] {
        let own = self.modules[module].variants.get(name);
        own.or_else(|| self.modules[PRELUDE].variants.get(name)).map_or(&[], |found| found)
    }

    /// The name and number of values of each case.
    pub fn cases(&self, cases: &Cases) -> Vec<(String, usize)> {
        match cases {
            Cases::Enum(id) => {
                let variants = self.variants(*id).unwrap_or_default().iter();
                variants.map(|variant| (variant.name.clone(), variant.values.len())).collect()
            }
            Cases::Union(types) => types.iter().map(|ty| (self.head_name(ty), 1)).collect(),
        }
    }

    /// The name of a type without its arguments, as it is in a pattern.
    pub fn head_name(&self, ty: &Ty) -> String {
        match ty {
            Ty::Named(id, _) => self.type_(*id).name.clone(),
            Ty::Held(_, ty) => self.head_name(ty),
            ty => self.show(ty),
        }
    }

    /// The full name of a type, which is the same in all modules.
    pub fn symbol(&self, ty: &Ty) -> String {
        let list = |items: &[Ty]| items.iter().map(|ty| self.symbol(ty)).collect::<Vec<_>>().join(",");
        let named = |id: &TypeId, args: &[Ty]| {
            let name = format!("{}.{}", self.modules[id.module].path, self.type_(*id).name);
            if args.is_empty() { name } else { format!("{}[{}]", name, list(args)) }
        };
        match ty {
            Ty::Tuple(items) => format!("({})", list(items)),
            Ty::Union(items) => format!("<{}>", list(items)),
            Ty::Func(params, result) => format!("({})->{}", list(params), self.symbol(result)),
            Ty::Own(own) => {
                let (module, name) = match own.home {
                    Home::Func(id) => (id.module, self.full_name(id)),
                    Home::Const(id) => (id.module, self.const_(id).name.clone()),
                };
                let args = if own.args.is_empty() { String::new() } else { format!("[{}]", list(&own.args)) };
                format!("fn#{}@{}.{}{}", own.number, self.modules[module].path, name, args)
            }
            Ty::Named(id, args) => named(id, args),
            Ty::Held(Hold::MutParam, ty) => format!("mut {}", self.symbol(ty)),
            // Only what a function with a `yield` gives has no other name.
            Ty::Hidden(id, args) => {
                let name = match id.of {
                    Giver::Func(func) => format!("{}.{}^state", self.modules[func.module].path, self.full_name(func)),
                    Giver::Member(..) => self.giver_name(id).to_string(),
                };
                if args.is_empty() { name } else { format!("{}[{}]", name, list(args)) }
            }
            Ty::Dyn(trait_) => {
                let name = format!("dyn {}.{}", self.modules[trait_.id.module].path, self.trait_(trait_.id).name);
                if trait_.args.is_empty() { name } else { format!("{}[{}]", name, list(&trait_.args)) }
            }
            Ty::Meet(meet) => {
                let names = meet.named.iter().map(|(id, args)| named(id, args));
                let fields = meet.fields.iter().map(|(name, ty)| format!("{}:{}", name, self.symbol(ty)));
                let names = names.collect::<Vec<_>>().join("^");
                format!("{}{{{}}}", names, fields.collect::<Vec<_>>().join(","))
            }
            _ => self.show(ty),
        }
    }

    pub fn variants(&self, id: TypeId) -> Option<&[Variant]> {
        match &self.type_(id).body {
            TypeBody::Enum(variants) => Some(variants),
            _ => None,
        }
    }

    /// A trait of this type with its arguments, where arguments that are the default are left out.
    pub fn show_trait_of(&self, ty: &Ty, trait_: &TraitRef) -> String {
        let generics = &self.trait_(trait_.id).generics;
        let needed = needed_args(generics, &trait_.with(ty)).max(1) - 1;
        self.show_trait(&TraitRef { id: trait_.id, args: trait_.args[..needed].to_vec() })
    }

    /// Leaves out the arguments when none is known.
    pub fn show_trait(&self, trait_: &TraitRef) -> String {
        let name = &self.trait_(trait_.id).name;
        let args = &trait_.args;
        if args.iter().all(|ty| matches!(ty, Ty::Meta(_))) {
            return name.clone();
        }
        let args: Vec<_> = args.iter().map(|ty| self.show(ty)).collect();
        format!("{}[{}]", name, args.join(", "))
    }

    /// The parameters and the result of a function that has a name.
    pub fn show_signature(&self, ty: &Ty) -> String {
        let text = self.show(ty);
        text.strip_prefix("dyn ").filter(|_| matches!(ty, Ty::Func(..))).map(str::to_string).unwrap_or(text)
    }

    /// A type as the programmer would write it.
    pub fn show(&self, ty: &Ty) -> String {
        let list = |items: &[Ty]| {
            items.iter().map(|ty| self.show(ty)).collect::<Vec<_>>().join(", ")
        };
        let named = |id: TypeId, args: &[Ty]| match &args[..needed_args(&self.type_(id).generics, args)] {
            [] => self.type_(id).name.clone(),
            args => format!("{}[{}]", self.type_(id).name, list(args)),
        };
        match ty {
            Ty::Prim(prim) => prim.name(),
            Ty::Tuple(items) => match &items[..] {
                [item] => format!("({},)", self.show(item)),
                items => format!("({})", list(items)),
            },
            Ty::Union(items) => items.iter().map(|ty| self.show(ty)).collect::<Vec<_>>().join(" | "),
            Ty::Func(params, result) => format!("dyn ({}) -> {}", list(params), self.show(result)),
            // Nobody can write it, but this is what it is good for.
            Ty::Own(own) => format!("({}) -> {}", list(&own.params), self.show(&own.result)),
            Ty::Param(param) => param.name.to_string(),
            Ty::Size(size) => size.to_string(),
            Ty::Sum(products, rest) => {
                let product = |(factors, count): &(Vec<Ty>, u64)| {
                    let count = Some(count.to_string()).filter(|_| *count != 1);
                    count.into_iter().chain(factors.iter().map(|ty| self.show(ty))).collect::<Vec<_>>().join(" * ")
                };
                let rest = Some(rest.to_string()).filter(|_| *rest != 0);
                products.iter().map(product).chain(rest).collect::<Vec<_>>().join(" + ")
            }
            Ty::Named(id, args) => named(*id, args),
            Ty::Dyn(trait_) => format!("dyn {}", self.show_trait_of(ty, trait_)),
            Ty::Hidden(id, args) => {
                let name = self.giver_name(id);
                let Some(bound) = self.hides(id).get(id.part).map(|part| part.bound.subst(args)) else { return name.to_string() };
                let of_type = |ty: &Ty| match ty {
                    Ty::Func(params, result) => format!("({}) -> {}", list(params), self.show(result)),
                    ty => self.show(ty),
                };
                let parts = bound.ty.iter().map(of_type).chain(bound.traits.iter().map(|trait_| self.show_trait_of(ty, trait_)));
                // As for the second `a: Show` of two parameters
                format!("{} of {}", parts.collect::<Vec<_>>().join(" & "), name)
            }
            Ty::Meet(meet) => {
                let mut parts: Vec<_> =
                    meet.named.iter().map(|(id, args)| named(*id, args)).collect();
                if !meet.fields.is_empty() || parts.is_empty() {
                    let fields: Vec<_> = meet
                        .fields
                        .iter()
                        .map(|(name, ty)| format!("{}: {}", name, self.show(ty)))
                        .collect();
                    parts.push(format!("{{{}}}", fields.join(", ")));
                }
                parts.join(" & ")
            }
            Ty::Held(Hold::Ref, ty) => format!("ref {}", self.show(ty)),
            Ty::Held(Hold::Mut | Hold::MutParam, ty) => format!("mut {}", self.show(ty)),
            Ty::Meta(_) => "_".to_string(),
            Ty::Never => "no value".to_string(),
            Ty::Error => "unknown".to_string(),
        }
    }
}
