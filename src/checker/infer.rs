//! What is known about types, and how they relate.
//!
//! A type is a set of facts: the names it carries and the fields it has. `coerce` checks that
//! one type provides every fact of another. Inside a type argument, a tuple or a function type
//! there is no conversion, so types must be the same there, which is what `unify` checks.

use super::offers;
use super::types::*;
use crate::ast::PartsKind;
use crate::diagnostics::Span;
use std::borrow::Cow;
use std::collections::BTreeMap;

/// What an undetermined type may still become.
#[derive(Copy, Clone, Debug, PartialEq)]
pub enum Kind {
    Any,
    /// From an integer literal: any number type.
    Int,
    /// From a literal with a decimal point.
    Float,
}

#[derive(Clone, Debug)]
enum Slot {
    Open(Kind),
    Solved(Ty),
}

pub const IGNORED_RESULT: &str = "this can fail, but nothing is done then. Use `?` to return the error, \
                                 `match`, or `let _ = ...` if it does not matter";

pub struct Infer<'a> {
    pub env: &'a Env,
    /// The type parameters of the definition being checked.
    pub generics: Cow<'a, [GenericParam]>,
    slots: Vec<Slot>,
    /// The module that is being checked, for which types of other modules do not have their private
    /// fields. `None` sees everything.
    viewer: Option<usize>,
    /// How many `attempt`s are running, and what they have to undo.
    attempts: usize,
    changed: Vec<(usize, Slot)>,
    /// Compiled programs do not have `ref`, so implementations are found without.
    erased: bool,
    /// What is behind a `Ty::Hidden` in a compiled program.
    known: Option<&'a dyn Fn(&Ty) -> Ty>,
    /// While bounds are checked. Generic code finds fields where the type of its argument has them, so
    /// nothing can become an `A | B` there, or the other way around.
    in_place: bool,
    /// Sizes that have to be the same, as soon as enough of them is known. With the place that asks for it.
    waiting: Vec<(Ty, Ty, Span)>,
    /// Those that are not.
    pub different: Vec<(Ty, Ty, Span)>,
    /// What is being checked, for these.
    pub place: Span,
}

/// Everything that holds for the values of a type.
#[derive(Clone, Debug, Default)]
pub struct Facts {
    /// The names the type carries, nearest first, with their distance.
    pub named: Vec<(TypeId, Vec<Ty>, usize)>,
    pub fields: BTreeMap<String, Ty>,
    /// The number, tuple, function or type parameter it is based on.
    pub base: Option<Ty>,
    /// Two facts that no value can satisfy together.
    pub conflict: Option<String>,
}

/// How a type satisfies a trait.
#[derive(Clone, Debug, PartialEq)]
pub enum Implementation {
    /// All types of an `A | B` do, and its methods only have to find out which one it is.
    /// These are the arguments of the trait.
    Each(Vec<Ty>),
    /// Through the bound of a type parameter, which has these arguments for the trait.
    Bound(Vec<Ty>),
    Impl {
        id: ImplId,
        args: Vec<Ty>,
        /// The type it was implemented for, which can be a supertype.
        target: Ty,
    },
}

/// Say it before the advice.
pub fn needed_by(problem: &str, name: &str) -> String {
    let (problem, advice) = problem.split_once(". ").unwrap_or((problem, ""));
    let end = if advice.is_empty() { "" } else { ". " };
    format!("{} (needed by `{}`){}{}", problem, name, end, advice)
}

/// Implementations that depend on each other can only nest this deep.
const MAX_DEPTH: usize = 32;

impl<'a> Infer<'a> {
    pub fn new(env: &'a Env, generics: &'a [GenericParam]) -> Self {
        Infer { env, generics: Cow::Borrowed(generics), slots: Vec::new(), viewer: None, attempts: 0, changed: Vec::new(), erased: false, known: None, in_place: false, waiting: Vec::new(), different: Vec::new(), place: 0..0 }
    }

    /// For the code of a module, which does not see the private fields of others.
    pub fn seen_from(env: &'a Env, generics: &'a [GenericParam], module: usize) -> Self {
        Infer { viewer: Some(module), ..Infer::new(env, generics) }
    }

    /// For types from which `ref` was removed.
    pub fn erased(env: &'a Env) -> Self {
        Infer { erased: true, ..Infer::new(env, &[]) }
    }

    /// The same, where the arguments of traits are types that the program has.
    pub fn compiled(env: &'a Env, known: &'a dyn Fn(&Ty) -> Ty) -> Self {
        Infer { known: Some(known), ..Infer::erased(env) }
    }

    /// What an implementation is for.
    fn implemented(&self, id: ImplId) -> (TraitRef, Ty) {
        let def = self.env.impl_(id);
        match self.erased {
            true => match self.known {
                Some(known) if self.env.trait_(def.trait_.id).is_hiding() => (TraitRef { id: def.trait_.id, args: def.trait_.args.iter().map(known).collect() }, def.target.erased()),
                _ => (def.trait_.erased(), def.target.erased()),
            },
            false => (def.trait_.clone(), def.target.clone()),
        }
    }

    pub fn fresh(&mut self, kind: Kind) -> Ty {
        self.slots.push(Slot::Open(kind));
        Ty::Meta(self.slots.len() - 1)
    }

    pub fn fresh_any(&mut self) -> Ty {
        self.fresh(Kind::Any)
    }

    /// Follow solved unknowns at the top of a type.
    pub fn shallow(&self, ty: &Ty) -> Ty {
        let mut ty = ty;
        while let Ty::Meta(index) = ty {
            match &self.slots[*index] {
                Slot::Solved(solution) => ty = solution,
                Slot::Open(_) => break,
            }
        }
        // What was found out about its types can make some of them the same.
        if let Ty::Union(_) | Ty::Sum(..) = ty {
            return self.resolve(ty);
        }
        // A `ref T` is only a `String` once `T` is known to be one, and numbers of all types are copied.
        if let Ty::Held(hold @ Hold::Ref, inner) = ty {
            if matches!(**inner, Ty::Meta(_) | Ty::Tuple(_)) {
                let mut inner = self.shallow(inner);
                if let Ty::Tuple(_) = inner {
                    inner = self.resolve(&inner);
                }
                return if self.is_copied(&inner) { inner } else { Ty::held(*hold, inner) };
            }
        }
        // One that changes nothing is only itself.
        if let Ty::Held(Hold::Mut, inner) = ty {
            if let (Ty::Meta(_), own @ Ty::Own(_)) = (&**inner, self.shallow(inner)) {
                return own;
            }
        }
        ty.clone()
    }

    /// Replace all solved unknowns.
    pub fn resolve(&self, ty: &Ty) -> Ty {
        ty.map(&mut |ty| match ty {
            Ty::Meta(index) => Some(match &self.slots[*index] {
                Slot::Solved(solution) => self.resolve(solution),
                Slot::Open(_) => ty.clone(),
            }),
            _ => None,
        })
    }

    /// The kind of an unknown that has not been solved.
    pub fn open_kind(&self, ty: &Ty) -> Option<Kind> {
        match self.shallow(ty) {
            Ty::Meta(index) => match self.slots[index] {
                Slot::Open(kind) => Some(kind),
                Slot::Solved(_) => None,
            },
            _ => None,
        }
    }

    /// Give literals the type they have when nothing else decides it.
    pub fn default_literals(&mut self, ty: &Ty) {
        let mut open = Vec::new();
        self.resolve(ty).any(&mut |ty| {
            if let Ty::Meta(index) = ty {
                open.push(*index);
            }
            false
        });
        for index in open {
            let prim = match self.slots[index] {
                Slot::Open(Kind::Int) => Prim::Int(32, true),
                Slot::Open(Kind::Float) => Prim::Float(64),
                _ => continue,
            };
            self.set(index, Slot::Solved(Ty::Prim(prim)));
        }
    }

    pub fn default_all_literals(&mut self) {
        for index in 0..self.slots.len() {
            self.default_literals(&Ty::Meta(index));
        }
    }

    fn solve(&mut self, index: usize, ty: &Ty) -> bool {
        let Slot::Open(kind) = self.slots[index] else {
            unreachable!("only open unknowns are solved");
        };
        if let Some(other) = self.open_kind(ty) {
            let Ty::Meta(other_index) = self.shallow(ty) else { unreachable!() };
            if other_index != index {
                // Keep the one that is more specific.
                let keep_other = matches!(
                    (kind, other),
                    (Kind::Any, _) | (Kind::Int, Kind::Int | Kind::Float) | (Kind::Float, Kind::Float)
                );
                if keep_other {
                    self.set(index, Slot::Solved(Ty::Meta(other_index)));
                } else {
                    self.set(other_index, Slot::Solved(Ty::Meta(index)));
                }
            }
            return true;
        }
        let ty = self.resolve(ty);
        let fits = match kind {
            // These can only be used directly, and not by code that knows nothing about them.
            Kind::Any if ty.any(&mut |part| part.is_changing()) || ty.as_param().1 => false,
            Kind::Any => !ty.any(&mut |part| *part == Ty::Meta(index)),
            Kind::Int => matches!(ty, Ty::Prim(prim) if prim.is_number()),
            Kind::Float => matches!(ty, Ty::Prim(Prim::Float(_))),
        };
        if fits {
            self.set(index, Slot::Solved(ty));
            self.compare_waiting();
        }
        fits
    }

    /// `N + 1` is 4 if `N` is 3. With several unknown parts, this has to wait.
    fn unify_sizes(&mut self, a: &Ty, b: &Ty) -> bool {
        let (Some(left), Some(right)) = (Polynomial::of(a), Polynomial::of(b)) else { return false };
        let difference = left.plus(&right, -1);
        if difference.is_zero() {
            return true;
        }
        let unknown = difference.unknown();
        if unknown.is_empty() || !difference.can_be_zero() {
            return false;
        }
        let mut unknown = unknown.into_iter();
        let (first, others) = (unknown.next(), unknown.count());
        let solution = first.and_then(|ty| Some((difference.solved_for(&ty)?, ty)));
        match (solution, others) {
            (Some((size, Ty::Meta(index))), 0) => self.solve(index, &size),
            (None, 0) => false,
            _ => {
                self.waiting.push((a.clone(), b.clone(), self.place.clone()));
                true
            }
        }
    }

    /// Something was found out, which can decide others.
    fn compare_waiting(&mut self) {
        for (a, b, place) in std::mem::take(&mut self.waiting) {
            let now = std::mem::replace(&mut self.place, place.clone());
            if !self.unify(&a, &b) {
                self.different.push((a, b, place));
            }
            self.place = now;
        }
    }

    /// Make two types the same, or return false.
    pub fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (self.shallow(a), self.shallow(b));
        match (&a, &b) {
            // Whatever depends on something that is wrong is not reported as well.
            (Ty::Error, Ty::Meta(index)) | (Ty::Meta(index), Ty::Error) if matches!(self.slots[*index], Slot::Open(Kind::Any)) => {
                self.set(*index, Slot::Solved(Ty::Error));
                true
            }
            (Ty::Error | Ty::Never, _) | (_, Ty::Error | Ty::Never) => true,
            (Ty::Meta(index), _) => self.solve(*index, &b),
            (_, Ty::Meta(index)) => self.solve(*index, &a),
            (Ty::Prim(a), Ty::Prim(b)) => a == b,
            (Ty::Size(a), Ty::Size(b)) => a == b,
            (Ty::Sum(..), Ty::Size(_) | Ty::Param(_) | Ty::Sum(..)) | (Ty::Size(_) | Ty::Param(_), Ty::Sum(..)) => self.unify_sizes(&a, &b),
            (Ty::Param(a), Ty::Param(b)) => a == b,
            (Ty::Dyn(a), Ty::Dyn(b)) => a.id == b.id && self.unify_all(&a.args, &b.args),
            (Ty::Hidden(a, left), Ty::Hidden(b, right)) => a == b && self.unify_all(left, right),
            (Ty::Tuple(a), Ty::Tuple(b)) => self.unify_all(a, b),
            (Ty::Union(_), _) | (_, Ty::Union(_)) => self.unify_unions(&a, &b),
            (Ty::Held(a, a_type), Ty::Held(b, b_type)) => a == b && self.unify(a_type, b_type),
            // Only a type that can be copied is the same as one that is borrowed.
            (Ty::Held(Hold::Ref, inner), Ty::Prim(_)) if self.is_unknown(inner) => self.unify(inner, &b),
            (Ty::Prim(_), Ty::Held(Hold::Ref, inner)) if self.is_unknown(inner) => self.unify(&a, inner),
            (Ty::Held(Hold::Ref, inner), Ty::Tuple(_)) if self.is_unknown(inner) && self.is_copied(&b) => {
                self.unify(inner, &b)
            }
            (Ty::Tuple(_), Ty::Held(Hold::Ref, inner)) if self.is_unknown(inner) && self.is_copied(&a) => {
                self.unify(&a, inner)
            }
            (Ty::Func(a_params, a_result), Ty::Func(b_params, b_result)) => {
                self.unify_all(a_params, b_params) && self.unify(a_result, b_result)
            }
            (Ty::Own(a), Ty::Own(b)) => {
                (a.home, a.number) == (b.home, b.number) && self.unify_all(&a.args, &b.args) && self.unify_all(&a.params, &b.params) && self.unify(&a.result, &b.result)
            }
            (Ty::Named(a, a_args), Ty::Named(b, b_args)) if a == b => {
                self.unify_all(a_args, b_args)
            }
            (Ty::Named(..) | Ty::Meet(_), Ty::Named(..) | Ty::Meet(_)) => self.same_facts(&a, &b),
            _ => false,
        }
    }

    /// `?E | Timeout` and `A | B | Timeout` are the same if `E` is `A | B`.
    fn unify_unions(&mut self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (self.resolve(a), self.resolve(b));
        let without = |a: &Ty, b: &Ty| -> Vec<Ty> {
            a.members().iter().filter(|ty| !b.members().contains(ty)).cloned().collect()
        };
        let (mut left, mut right) = (without(&a, &b), without(&b, &a));
        // Types that are only the same once their arguments are known.
        for ty in std::mem::take(&mut left) {
            let same = right.iter().position(|other| ty.head().is_some() && ty.head() == other.head());
            match same {
                Some(index) => {
                    let other = right.remove(index);
                    if !self.unify(&ty, &other) {
                        return false;
                    }
                }
                None => left.push(ty),
            }
        }
        match (&left[..], &right[..]) {
            ([], []) => true,
            // The other one has nothing new, so it is all that this can be.
            ([unknown], []) if self.is_unknown(unknown) => self.unify(unknown, &b),
            ([], [unknown]) if self.is_unknown(unknown) => self.unify(unknown, &a),
            ([unknown], _) if self.is_unknown(unknown) => self.unify(unknown, &Ty::union(right)),
            (_, [unknown]) if self.is_unknown(unknown) => self.unify(unknown, &Ty::union(left)),
            _ => false,
        }
    }

    /// Also numbers whose type is not known yet.
    fn is_copied(&self, ty: &Ty) -> bool {
        self.resolve(ty).is_copied(&|ty| matches!(self.open_kind(ty), Some(Kind::Int | Kind::Float)))
    }

    fn is_unknown(&self, ty: &Ty) -> bool {
        self.open_kind(ty) == Some(Kind::Any)
    }

    pub fn unify_all(&mut self, a: &[Ty], b: &[Ty]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| self.unify(a, b))
    }

    /// `Person` and `Person & {name: String}` are the same type.
    fn same_facts(&mut self, a: &Ty, b: &Ty) -> bool {
        // Also ends the comparison of types that contain themselves.
        if self.resolve(a) == self.resolve(b) {
            return true;
        }
        let (a, b) = (self.facts(a), self.facts(b));
        a.named.len() == b.named.len()
            && a.fields.len() == b.fields.len()
            && a.named.iter().all(|(id, args, _)| match find(&b.named, *id) {
                Some(other) => self.unify_all(args, other),
                None => false,
            })
            && a.fields.iter().all(|(name, ty)| match b.fields.get(name) {
                Some(other) => self.unify(ty, other),
                None => false,
            })
    }

    /// What this field is if nobody says it. The nearest type decides, so a type can have another default than what it is made from.
    pub fn default(&self, ty: &Ty, field: &str) -> Option<(Symbol, Vec<Ty>)> {
        match &self.defaults(ty, field)[..] {
            [(_, symbol, args)] => Some((*symbol, args.clone())),
            _ => None,
        }
    }

    /// Two types with different defaults for a field, neither of which is nearer.
    pub fn two_defaults(&self, ty: &Ty, field: &str) -> Option<(TypeId, TypeId)> {
        match &self.defaults(ty, field)[..] {
            [(first, ..), (other, ..), ..] => Some((*first, *other)),
            _ => None,
        }
    }

    fn defaults(&self, ty: &Ty, field: &str) -> Vec<(TypeId, Symbol, Vec<Ty>)> {
        let facts = self.facts(ty);
        let mut found = Vec::new();
        let mut nearest = 0;
        for (id, args, distance) in facts.named {
            if !found.is_empty() && distance > nearest {
                break;
            }
            if let Some(symbol) = self.env.type_(id).defaults.get(field) {
                nearest = distance;
                found.push((id, *symbol, args));
            }
        }
        found
    }

    /// Whether a type has fields that the module being checked cannot see.
    fn hides(&self, id: TypeId) -> bool {
        self.viewer.map_or(false, |viewer| viewer != id.module) && !self.env.type_(id).private.is_empty()
    }

    /// The first name of a type that has hidden fields. Only its module can make values of it.
    pub fn hidden_part(&self, ty: &Ty) -> Option<TypeId> {
        self.facts(ty).named.iter().map(|(id, ..)| *id).find(|id| self.hides(*id))
    }

    /// Do something with everything in view.
    pub fn unhidden<T>(&mut self, look: impl FnOnce(&mut Self) -> T) -> T {
        let viewer = self.viewer.take();
        let result = look(self);
        self.viewer = viewer;
        result
    }

    pub fn facts(&self, ty: &Ty) -> Facts {
        let mut facts = Facts::default();
        // Breadth first, so that nearer names come first.
        let mut level = vec![self.shallow(ty)];
        let mut distance = 0;
        while !level.is_empty() {
            let mut next = Vec::new();
            for ty in level {
                match ty {
                    Ty::Named(id, args) => self.named_fact(&mut facts, &mut next, id, args, distance),
                    Ty::Meet(meet) => {
                        for (id, args) in meet.named {
                            self.named_fact(&mut facts, &mut next, id, args, distance);
                        }
                        for (name, ty) in meet.fields {
                            self.field_fact(&mut facts, name, ty);
                        }
                    }
                    // With `def type Same for T: type = T`, a bound can lead back here.
                    Ty::Param(param) if facts.base == Some(Ty::Param(param.clone())) => {}
                    Ty::Param(param) => {
                        if let Some(bound) = self.generics.get(param.index) {
                            next.extend(bound.bound.ty.as_ref().map(|ty| self.shallow(ty)));
                        }
                        // Keep the parameter itself, not what its bound is based on.
                        facts.base.get_or_insert(Ty::Param(param));
                    }
                    Ty::Hidden(id, args) => {
                        let bound = self.hidden_bound(id, &args);
                        next.extend(bound.ty.map(|ty| self.shallow(&ty)));
                        facts.base.get_or_insert(Ty::Hidden(id, args));
                    }
                    Ty::Held(_, ty) => next.push(self.shallow(&ty)),
                    Ty::Meta(_) | Ty::Error | Ty::Never => {}
                    base => match &facts.base {
                        Some(Ty::Param(_) | Ty::Hidden(..)) | None => {
                            facts.base.get_or_insert(base);
                        }
                        Some(other) if *other != base => {
                            facts.conflict = Some(format!(
                                "a value cannot be both `{}` and `{}`",
                                self.env.show(other),
                                self.env.show(&base)
                            ));
                        }
                        Some(_) => {}
                    },
                }
            }
            level = next;
            distance += 1;
        }
        if facts.conflict.is_none() && !facts.fields.is_empty() {
            let has_values = |id: &TypeId| self.env.variants(*id).is_some();
            let enum_ = facts.named.iter().find(|(id, ..)| has_values(id));
            let base = facts.base.as_ref().filter(|base| !matches!(base, Ty::Param(_) | Ty::Hidden(..)));
            let other = enum_.map(|(id, args, _)| Ty::Named(*id, args.clone()));
            if let Some(other) = other.as_ref().or(base) {
                facts.conflict = Some(format!("`{}` cannot have fields", self.env.show(other)));
            }
        }
        facts
    }

    fn named_fact(
        &self,
        facts: &mut Facts,
        next: &mut Vec<Ty>,
        id: TypeId,
        args: Vec<Ty>,
        distance: usize,
    ) {
        if let Some(other) = find(&facts.named, id) {
            let other: Vec<_> = other.iter().map(|ty| self.resolve(ty)).collect();
            let args: Vec<_> = args.iter().map(|ty| self.resolve(ty)).collect();
            if other != args {
                facts.conflict = Some(format!(
                    "a value cannot be both `{}` and `{}`",
                    self.env.show(&Ty::Named(id, other)),
                    self.env.show(&Ty::Named(id, args))
                ));
            }
            return;
        }
        match &self.env.type_(id).body {
            TypeBody::Is(ty) if self.hides(id) => {
                let mut ty = ty.subst(&args);
                if let Ty::Meet(meet) = &mut ty {
                    meet.fields.retain(|name, _| !self.env.type_(id).private.contains(name));
                }
                next.push(ty);
            }
            TypeBody::Is(ty) => next.push(self.shallow(&ty.subst(&args))),
            TypeBody::Enum(_) => {
                let is_enum = |id: &TypeId| self.env.variants(*id).is_some();
                if let Some((other, ..)) = facts.named.iter().find(|(id, ..)| is_enum(id)) {
                    facts.conflict = Some(format!(
                        "a value cannot be both `{}` and `{}`",
                        self.env.type_(*other).name,
                        self.env.type_(id).name
                    ));
                }
            }
            TypeBody::Opaque => {}
        }
        facts.named.push((id, args, distance));
    }

    fn field_fact(&self, facts: &mut Facts, name: String, ty: Ty) {
        let ty = match facts.fields.get(&name) {
            None => ty,
            Some(other) => match self.combine(&self.resolve(other), &self.resolve(&ty)) {
                Some(ty) => ty,
                None => {
                    facts.conflict = Some(format!(
                        "field `{}` cannot be both `{}` and `{}`",
                        name,
                        self.env.show(&self.resolve(other)),
                        self.env.show(&self.resolve(&ty))
                    ));
                    Ty::Error
                }
            },
        };
        facts.fields.insert(name, ty);
    }

    /// The type of a field that two types both require.
    fn combine(&self, a: &Ty, b: &Ty) -> Option<Ty> {
        if a == b {
            return Some(a.clone());
        }
        let as_meet = |ty: &Ty| match ty {
            Ty::Named(id, args) => {
                Some(Meet { named: [(*id, args.clone())].into(), fields: BTreeMap::new() })
            }
            Ty::Meet(meet) => Some(meet.clone()),
            _ => None,
        };
        let (mut meet, other) = (as_meet(a)?, as_meet(b)?);
        for (id, args) in other.named {
            if meet.named.get(&id).map_or(false, |existing| *existing != args) {
                return None;
            }
            meet.named.insert(id, args);
        }
        for (name, ty) in other.fields {
            let ty = match meet.fields.get(&name) {
                Some(existing) => self.combine(existing, &ty)?,
                None => ty,
            };
            meet.fields.insert(name, ty);
        }
        Some(Ty::Meet(meet))
    }

    /// The enum that a value of this type is, as the name that has the variants.
    pub fn as_enum(&self, ty: &Ty) -> Option<(TypeId, Vec<Ty>)> {
        let facts = self.facts(ty);
        let is_enum = |fact: &&(TypeId, Vec<Ty>, usize)| self.env.variants(fact.0).is_some();
        facts.named.iter().find(is_enum).map(|(id, args, _)| (*id, args.clone()))
    }

    /// What a value of this type is a `Vec` of.
    pub fn as_vec(&self, ty: &Ty) -> Option<Ty> {
        let facts = self.facts(ty);
        let mut args = facts.named.into_iter().find(|(id, ..)| self.env.vec == Some(*id))?.1;
        args.pop()
    }

    /// Whether it is a `Task`, or an end of a channel.
    pub fn is_handle(&self, ty: &Ty) -> bool {
        self.facts(ty).named.iter().any(|(id, ..)| self.env.handles.contains(id))
    }

    /// The element type and the size of an `Array`.
    pub fn as_array(&self, ty: &Ty) -> Option<(Ty, Ty)> {
        let args = self.facts(ty).named.into_iter().find(|(id, ..)| self.env.array == Some(*id))?.1;
        <[Ty; 2]>::try_from(args).ok().map(|[element, size]| (element, size))
    }

    /// What an index gives, for a `Vec` or an `Array`.
    pub fn element(&self, ty: &Ty) -> Option<Ty> {
        self.as_vec(ty).or_else(|| Some(self.as_array(ty)?.0))
    }

    /// The type of the elements, if this is a `Slice` and nothing else.
    pub fn as_slice(&self, ty: &Ty) -> Option<Ty> {
        match self.shallow(ty).unheld() {
            Ty::Named(id, args) if Some(*id) == self.env.prelude_type("Slice") => args.first().cloned(),
            _ => None,
        }
    }

    /// For `def type Names = Vec[String]`, the type that a value is made from. Types with fields
    /// are made from those instead.
    pub fn underlying(&self, ty: &Ty) -> Option<Ty> {
        let facts = self.facts(ty);
        if facts.base.is_some() || !facts.fields.is_empty() {
            return facts.base;
        }
        let Ty::Named(id, args) = self.shallow(ty) else { return None };
        match &self.env.type_(id).body {
            TypeBody::Is(parent @ Ty::Named(..)) => Some(parent.subst(&args)),
            _ => None,
        }
    }

    /// The type in an `A | B` that a value becomes: the nearest name that it has, or the built-in type that
    /// it is based on.
    pub fn which(&mut self, from: &Ty, types: &[Ty]) -> Option<usize> {
        let from = self.shallow(from).unheld().clone();
        if let Some(index) = self.number_in(&from, types) {
            return Some(index);
        }
        let from = self.resolve(&from);
        if let Some(index) = types.iter().position(|ty| *ty.unheld() == from) {
            return Some(index);
        }
        self.nearest_in(&from, types).or_else(|| {
            let index = types.iter().position(|ty| self.is_unknown(ty))?;
            Some(index).filter(|_| self.unify(&types[index], &from))
        })
    }

    fn nearest_in(&mut self, from: &Ty, types: &[Ty]) -> Option<usize> {
        if let Ty::Param(_) = from {
            return None;
        }
        let facts = self.facts(from);
        let position = |head: Head| types.iter().position(|ty| ty.head() == Some(head));
        let found = |(id, args, distance): &(TypeId, Vec<Ty>, usize)| {
            Some((position(Head::Named(*id))?, args.clone(), *distance))
        };
        let mut found = facts.named.iter().filter_map(found);
        if let Some((index, args, distance)) = found.next() {
            // Something that is both an `A` and a `B` does not say which one is meant.
            let is_clear = found.all(|(_, _, other)| other > distance);
            let Ty::Named(_, expected) = &types[index] else { unreachable!("{:?}", types) };
            return Some(index).filter(|_| is_clear && self.unify_all(&args, expected));
        }
        match facts.base {
            Some(Ty::Prim(prim)) => position(Head::Prim(prim)),
            _ => None,
        }
    }

    /// The type in an `A | B` for a literal whose type is still open: the usual one, or the only one.
    fn number_in(&self, ty: &Ty, types: &[Ty]) -> Option<usize> {
        let (usual, kinds): (Prim, &[fn(Prim) -> bool]) = match self.open_kind(ty)? {
            Kind::Int => (Prim::Int(32, true), &[|prim| matches!(prim, Prim::Int(..)), Prim::is_number]),
            Kind::Float => (Prim::Float(64), &[|prim| matches!(prim, Prim::Float(_))]),
            Kind::Any => return None,
        };
        if let Some(index) = types.iter().position(|ty| *ty == Ty::Prim(usual)) {
            return Some(index);
        }
        for is_kind in kinds {
            let fits = |(_, ty): &(usize, &Ty)| matches!(ty, Ty::Prim(prim) if is_kind(*prim));
            let found: Vec<usize> = types.iter().enumerate().filter(fits).map(|(index, _)| index).collect();
            if !found.is_empty() {
                return Some(found[0]).filter(|_| found.len() == 1);
            }
        }
        None
    }

    /// Like `coerce`, for what generic code can do with a type argument.
    fn satisfies(&mut self, ty: &Ty, bound: &Ty) -> bool {
        // Generic code finds a field of an `A | B` in each of them. One that is always copied is never moved out of it, which
        // would leave something that is only a part of an `A` or `B`.
        if let (Ty::Union(types), Ty::Meet(meet)) = (self.resolve(ty).unheld(), self.resolve(bound)) {
            let is_simple = |field: &Ty| self.open_kind(field).is_none() && super::permissions::copyable(self.env, field);
            if meet.named.is_empty() && !meet.fields.is_empty() && meet.fields.values().all(is_simple) {
                return types.iter().all(|ty| self.satisfies(ty, bound));
            }
        }
        // It can be any type with this, and not only a `dyn`.
        if let (Some(Kind::Any), Ty::Func(..)) = (self.open_kind(ty), self.shallow(bound)) {
            return true;
        }
        let before = std::mem::replace(&mut self.in_place, true);
        let result = self.coerce(ty, bound);
        self.in_place = before;
        result
    }

    /// Whether a value of type `from` can be used where `to` is expected.
    pub fn coerce(&mut self, from: &Ty, to: &Ty) -> bool {
        let (from, to) = (self.shallow(from), self.shallow(to));
        match (&from, &to) {
            // A function that changes nothing can be used in place of one that could.
            (Ty::Held(Hold::Mut, from), Ty::Held(Hold::Mut, to)) => self.coerce_functions(from, to),
            (Ty::Held(Hold::Mut, _), _) => matches!(to, Ty::Error | Ty::Never),
            (Ty::Func(..), Ty::Func(..)) => self.coerce_functions(&from, &to),
            // Generic code only calls it.
            (Ty::Own(own), Ty::Func(..)) if self.in_place => self.coerce_functions(&own.shape(), &to),
            (Ty::Meta(_), Ty::Held(Hold::Mut, to)) => self.unify(&from, to),
            (Ty::Meta(_), Ty::Union(types)) if matches!(self.open_kind(&from), Some(Kind::Int | Kind::Float)) => {
                match self.number_in(&from, types) {
                    Some(index) => self.unify(&from, &types[index]),
                    None => false,
                }
            }
            (Ty::Error | Ty::Never | Ty::Meta(_), _) | (_, Ty::Error | Ty::Never | Ty::Meta(_)) => {
                self.unify(&from, &to)
            }
            // Whether borrowing is enough is checked later, when it is known what for.
            (_, Ty::Held(_, to)) => self.coerce(from.unheld(), to),
            (Ty::Held(_, from), _) => self.coerce(from, &to),
            (Ty::Union(_), _) | (_, Ty::Union(_)) if self.in_place => self.unify(&from, &to),
            (Ty::Union(from), Ty::Union(types)) => {
                let Some(unknown) = types.iter().find(|ty| self.is_unknown(ty)) else {
                    return from.iter().all(|ty| self.coerce(ty, &to));
                };
                // It stands for everything that has no other place.
                let known: Vec<Ty> = types.iter().filter(|ty| *ty != unknown).cloned().collect();
                let new = from.iter().filter(|ty| self.which(ty, &known).is_none()).cloned();
                let new: Vec<Ty> = new.collect();
                new.is_empty() || self.unify(unknown, &Ty::union(new))
            }
            (Ty::Union(from), _) => from.iter().all(|ty| self.coerce(ty, &to)),
            (_, Ty::Union(types)) => self.which(&from, types).is_some(),
            (_, Ty::Named(..) | Ty::Meet(_)) => {
                let provided = self.facts(&from);
                let needed = match to {
                    Ty::Meet(meet) => meet,
                    Ty::Named(id, args) => {
                        Meet { named: [(id, args)].into(), fields: BTreeMap::new() }
                    }
                    _ => unreachable!(),
                };
                needed.named.iter().all(|(id, args)| match find(&provided.named, *id) {
                    Some(other) => self.unify_all(other, args),
                    None => false,
                }) && needed.fields.iter().all(|(name, ty)| match provided.fields.get(name) {
                    // What is in a field is not looked at again, so it must be just as borrowed.
                    Some(other) if other.has_hold() || ty.has_hold() => self.unify(other, ty),
                    Some(other) => self.coerce(other, ty),
                    None => false,
                })
            }
            (Ty::Named(..) | Ty::Meet(_), _) => match self.facts(&from).base {
                Some(base) => self.unify(&base, &to),
                None => false,
            },
            (Ty::Param(a), Ty::Param(b)) if a == b => true,
            // That only says what it can do. To be any function, it has to go on the heap first.
            (Ty::Param(_) | Ty::Hidden(..), Ty::Func(..)) if !self.in_place => false,
            (Ty::Param(param), _) => {
                match self.generics.get(param.index).and_then(|param| param.bound.ty.clone()) {
                    Some(bound) => self.coerce(&bound, &to),
                    None => false,
                }
            }
            (Ty::Hidden(a, left), Ty::Hidden(b, right)) if a == b => self.unify_all(left, right),
            (Ty::Hidden(id, args), _) => match self.hidden_bound(*id, args).ty {
                Some(bound) => self.coerce(&bound, &to),
                None => self.unify(&from, &to),
            },
            _ => self.unify(&from, &to),
        }
    }

    /// The parameters and the result of everything that can be called, as a `Ty::Func`.
    pub fn function_shape(&self, ty: &Ty) -> Option<Ty> {
        match self.shallow(ty) {
            ty @ Ty::Func(..) => Some(ty),
            Ty::Own(own) => Some(own.shape()),
            Ty::Held(_, ty) => self.function_shape(&ty),
            Ty::Param(param) => self.function_shape(self.generics.get(param.index)?.bound.ty.as_ref()?),
            Ty::Hidden(id, args) => self.function_shape(self.hidden_bound(id, &args).ty.as_ref()?),
            ty @ Ty::Named(..) => self.facts(&ty).base.filter(|base| matches!(base, Ty::Func(..))),
            _ => None,
        }
    }

    /// What is known about the result of a function that is only `-> Show`.
    pub fn hidden_bound(&self, id: HiddenId, args: &[Ty]) -> Bound {
        let bound = self.env.func(id.func).hides.get(id.part).map(|part| part.bound.subst(args)).unwrap_or_default();
        if self.erased { bound.erased() } else { bound }
    }

    /// Parameters are borrowed anyway. So an `(A) -> B` can be called with a `ref A`, which is the same when a program runs.
    pub fn coerce_functions(&mut self, from: &Ty, to: &Ty) -> bool {
        let (from, to) = (self.shallow(from), self.shallow(to));
        let (Ty::Func(params, result), Ty::Func(needed, given)) = (&from, &to) else {
            return self.unify(&from, &to);
        };
        params.len() == needed.len() && params.iter().zip(needed).all(|(param, needed)| {
            match (self.shallow(param), self.shallow(needed)) {
                (param, Ty::Held(Hold::Ref, inner)) if !matches!(param, Ty::Held(..) | Ty::Meta(_)) => self.unify(&param, &inner),
                (param, needed) => self.unify(&param, &needed),
            }
        }) && self.unify(result, given)
    }

    /// How a type satisfies a trait. Unknown arguments of the trait are decided, if only one
    /// implementation fits them. `Err` has the competing ones, and is empty when there is none.
    pub fn implementation(&mut self, ty: &Ty, trait_: &TraitRef) -> Result<Implementation, Vec<Implementation>> {
        self.implementation_at(ty, trait_, 0)
    }

    fn implementation_at(
        &mut self,
        ty: &Ty,
        trait_: &TraitRef,
        depth: usize,
    ) -> Result<Implementation, Vec<Implementation>> {
        let mut found = self.implementations(ty, trait_, depth);
        match found.len() {
            1 => {
                let found = found.remove(0);
                Ok(self.decide(found, trait_, depth))
            }
            _ => Err(found),
        }
    }

    /// Everything that could satisfy the trait and is equally near. Decides nothing yet.
    pub fn implementations(&mut self, ty: &Ty, trait_: &TraitRef, depth: usize) -> Vec<Implementation> {
        if depth > MAX_DEPTH {
            return Vec::new();
        }
        let ty = self.resolve(ty).unheld().clone();
        if let Ty::Param(param) = &ty {
            let bound = self.generics.get(param.index).map(|param| param.bound.traits.clone());
            let mut found = Vec::new();
            for args in self.included(&ty, bound.unwrap_or_default(), trait_.id) {
                let fits = self.attempt(|infer| infer.unify_all(&args, &trait_.args));
                if fits && !found.contains(&Implementation::Bound(args.clone())) {
                    found.push(Implementation::Bound(args));
                }
            }
            if found.is_empty() {
                found = self.for_tuples(&ty, param.index, trait_, depth);
            }
            if !found.is_empty() {
                return found;
            }
        }
        // It has its trait, and what that asks for.
        let own = match &ty {
            Ty::Dyn(own) => vec![(**own).clone()],
            Ty::Hidden(id, args) => self.hidden_bound(*id, args).traits,
            _ => Vec::new(),
        };
        if !own.is_empty() {
            let mut found = Vec::new();
            for args in self.included(&ty, own, trait_.id) {
                let fits = self.attempt(|infer| infer.unify_all(&args, &trait_.args));
                if fits && !found.contains(&Implementation::Bound(args.clone())) {
                    found.push(Implementation::Bound(args));
                }
            }
            if !found.is_empty() {
                return found;
            }
        }
        if let (Ty::Union(types), true) = (&ty, self.can_choose(trait_.id)) {
            if let Some(args) = self.for_each(&ty, types, trait_, depth) {
                return vec![Implementation::Each(args)];
            }
        }
        let candidates = self.env.impls_of.get(&trait_.id).cloned().unwrap_or_default();
        // The type itself, then what it is based on, nearest first.
        let facts = self.facts(&ty);
        let mut levels: Vec<(usize, Ty)> = vec![(0, ty.clone())];
        for (id, args, distance) in &facts.named {
            let named = Ty::Named(*id, args.clone());
            levels.push((distance + 1, if self.erased { named.erased() } else { named }));
        }
        let furthest = levels.iter().map(|(distance, _)| *distance).max().unwrap_or(0);
        if let Some(base) = facts.base.clone().filter(|base| *base != ty) {
            levels.push((furthest + 1, base));
        }
        for distance in 0..=furthest + 1 {
            let mut found: Vec<Implementation> = Vec::new();
            for (_, level_type) in levels.iter().filter(|(other, _)| *other == distance) {
                for id in &candidates {
                    let count = self.env.impl_(*id).generics.len();
                    if self.env.impl_(*id).any_tuple().is_some() && !matches!(level_type, Ty::Tuple(_)) {
                        continue;
                    }
                    if !matches(&self.implemented(*id).1, level_type, &mut vec![None; count]) {
                        continue;
                    }
                    let mut args = None;
                    self.attempt(|infer| {
                        let found = infer.matches(*id, level_type, &trait_.args, depth);
                        args = found.map(|args| args.iter().map(|ty| infer.resolve(ty)).collect());
                        args.is_some()
                    });
                    let Some(args) = args else { continue };
                    let implementation =
                        Implementation::Impl { id: *id, args, target: level_type.clone() };
                    if !found.contains(&implementation) {
                        found.push(implementation);
                    }
                }
            }
            if !found.is_empty() {
                return found;
            }
        }
        // Last, implementations for anything with certain fields.
        let mut found: Vec<Implementation> = Vec::new();
        for id in candidates {
            let def = self.env.impl_(id);
            if let (Ty::Meet(_), true) = (&def.target, def.generics.is_empty()) {
                let fits = |infer: &mut Self| {
                    let (own, target) = infer.implemented(id);
                    infer.unify_all(&own.args, &trait_.args) && infer.coerce(&ty, &target)
                };
                if self.attempt(fits) {
                    let target = def.target.clone();
                    found.push(Implementation::Impl { id, args: Vec::new(), target });
                }
            }
        }
        found
    }

    /// For a type parameter that stands for any tuple, implementations that are for all tuples with such values.
    fn for_tuples(&mut self, ty: &Ty, index: usize, trait_: &TraitRef, depth: usize) -> Vec<Implementation> {
        let Some(param) = self.generics.get(index).cloned() else { return Vec::new() };
        let Some(bound) = param.tuple().cloned() else { return Vec::new() };
        let candidates = self.env.impls_of.get(&trait_.id).cloned().unwrap_or_default();
        // Stands for a value of the tuple.
        let part = Ty::Param(Param { index: self.generics.len(), name: param.name.clone(), is_function: false, is_hidden: false });
        self.generics.to_mut().push(GenericParam { bound, parts: None, ..param });
        let mut found = Vec::new();
        for id in candidates {
            let Some(whole) = self.env.impl_(id).any_tuple() else { continue };
            let mut trait_args = None;
            self.attempt(|infer| {
                let def = infer.env.impl_(id);
                let args: Vec<Ty> = (0..def.generics.len()).map(|index| if index == whole { ty.clone() } else { infer.fresh_any() }).collect();
                let own = def.trait_.subst(&args).args;
                let needed = def.generics[whole].tuple().map(|bound| bound.subst(&args)).unwrap_or_default();
                let fits = infer.unify_all(&own, &trait_.args)
                    && needed.traits.iter().all(|trait_| infer.implementation_at(&part, trait_, depth + 1).is_ok())
                    && needed.ty.iter().all(|bound| infer.satisfies(&part, bound));
                let own: Vec<Ty> = own.iter().map(|ty| infer.resolve(ty)).collect();
                if fits && !own.iter().any(|ty| ty.any(&mut |ty| matches!(ty, Ty::Meta(_)))) {
                    trait_args = Some(own);
                }
                fits
            });
            found.extend(trait_args.map(Implementation::Bound));
        }
        self.generics.to_mut().pop();
        found
    }

    /// The arguments with which all types of an `A | B` have a trait. They need to have the same.
    fn for_each(&mut self, ty: &Ty, types: &[Ty], trait_: &TraitRef, depth: usize) -> Option<Vec<Ty>> {
        let known = self.slots.len();
        let mut found = None;
        self.attempt(|infer| {
            // One of them can say what the arguments are, for others that have the trait several times.
            for ty in types {
                let _ = infer.implementation_at(ty, trait_, depth + 1);
            }
            let has_all = types.iter().all(|ty| infer.implementation_at(ty, trait_, depth + 1).is_ok());
            let required = infer.env.trait_(trait_.id).generics[0].bound.subst(&trait_.with(ty)).traits;
            let is_fine = has_all && required.iter().all(|trait_| infer.implementation_at(ty, trait_, depth + 1).is_ok());
            let args: Vec<Ty> = trait_.args.iter().map(|ty| infer.resolve(ty)).collect();
            // Unknowns that only exist here mean nothing later.
            let is_lost = |ty: &Ty| ty.any(&mut |ty| matches!(ty, Ty::Meta(index) if *index >= known));
            if is_fine && !args.iter().any(is_lost) {
                found = Some(args);
            }
            is_fine
        });
        found
    }

    /// Whether all methods of a trait get exactly one value of the type, as their first parameter. Then the type
    /// of that value says which function to call.
    pub fn can_choose(&self, id: TraitId) -> bool {
        let mentions = |ty: &Ty| ty.any(&mut |ty| matches!(ty, Ty::Param(param) if param.index == 0));
        self.env.trait_(id).members.iter().all(|member| {
            let Some((first, others)) = member.params.split_first() else { return false };
            matches!(&first.ty, Ty::Param(param) if param.index == 0)
                && !others.iter().any(|param| mentions(&param.ty))
                && !mentions(&member.result)
        })
    }

    /// Use one of the `implementations`, which can decide unknown arguments of the trait.
    pub fn decide(&mut self, found: Implementation, trait_: &TraitRef, depth: usize) -> Implementation {
        if let Implementation::Impl { id, args, .. } = &found {
            // Unknowns that only existed while looking have to be made again.
            let known = self.slots.len();
            let is_lost = |ty: &Ty| ty.any(&mut |ty| matches!(ty, Ty::Meta(index) if *index >= known));
            if !args.iter().any(is_lost) {
                let own = self.implemented(*id).0.subst(args);
                self.unify_all(&own.args, &trait_.args);
                return found;
            }
        }
        match found {
            Implementation::Each(args) => {
                self.unify_all(&args, &trait_.args);
                Implementation::Each(args)
            }
            Implementation::Bound(args) => {
                self.unify_all(&args, &trait_.args);
                Implementation::Bound(args)
            }
            Implementation::Impl { id, target, .. } => {
                if let Some(args) = self.matches(id, &target, &trait_.args, depth) {
                    return Implementation::Impl { id, args, target };
                }
                // It is for anything with certain fields.
                self.unify_all(&self.implemented(id).0.args, &trait_.args);
                Implementation::Impl { id, args: Vec::new(), target }
            }
        }
    }

    /// See if something works, without deciding any types.
    pub fn attempt(&mut self, test: impl FnOnce(&mut Self) -> bool) -> bool {
        let (known, before) = (self.slots.len(), self.changed.len());
        let (waiting, different) = (self.waiting.clone(), self.different.len());
        self.attempts += 1;
        let result = test(self) && self.different.len() == different;
        self.attempts -= 1;
        self.waiting = waiting;
        self.different.truncate(different);
        for (index, slot) in self.changed.drain(before..).rev() {
            self.slots[index] = slot;
        }
        self.slots.truncate(known);
        result
    }

    fn set(&mut self, index: usize, slot: Slot) {
        let old = std::mem::replace(&mut self.slots[index], slot);
        if self.attempts > 0 {
            self.changed.push((index, old));
        }
    }

    /// Tells implementations of one trait apart.
    fn describe(&self, found: &Implementation, id: TraitId) -> String {
        match found {
            Implementation::Each(args) | Implementation::Bound(args) => {
                let trait_ = self.resolve_trait(&TraitRef { id, args: args.clone() });
                format!("`{}`", self.env.show_trait(&trait_))
            }
            Implementation::Impl { id, target, args } => {
                let trait_ = &self.env.impl_(*id).trait_;
                if trait_.args.is_empty() {
                    return format!("`{}`", self.env.show(target));
                }
                format!("`{} & {}`", self.env.show_trait_of(target, &trait_.subst(args)), self.env.show(target))
            }
        }
    }

    /// The error for a type with competing implementations.
    pub fn several_ways(&self, ty: &Ty, trait_: &TraitRef, ways: &[Implementation]) -> String {
        let name = self.env.show_trait_of(&self.resolve(ty), &self.resolve_trait(trait_));
        let ways: Vec<_> = ways.iter().map(|way| self.describe(way, trait_.id)).collect();
        let for_ = if trait_.args.is_empty() { "for " } else { "" };
        let ty = self.env.show(&self.resolve(ty));
        format!("`{}` implements `{}` in several ways: {}{}", ty, name, for_, ways.join(" and "))
    }

    /// The arguments for `wanted` in these traits of a type, or in the traits that they require.
    fn included(&self, ty: &Ty, traits: Vec<TraitRef>, wanted: TraitId) -> Vec<Vec<Ty>> {
        let mut stack = traits;
        let mut seen: Vec<TraitRef> = Vec::new();
        let mut found = Vec::new();
        while let Some(trait_) = stack.pop() {
            // Each could require the next with larger arguments, without an end.
            if seen.contains(&trait_) || seen.len() > MAX_DEPTH {
                continue;
            }
            if trait_.id == wanted {
                found.push(trait_.args.clone());
            }
            let own = self.env.trait_(trait_.id).generics.first();
            stack.extend(own.iter().flat_map(|param| param.bound.subst(&trait_.with(ty)).traits));
            seen.push(trait_);
        }
        found
    }

    /// What an implementation asks of one of its type parameters.
    fn required(&self, id: ImplId, index: usize) -> Bound {
        let bound = &self.env.impl_(id).generics[index].bound;
        if self.erased { bound.erased() } else { bound.clone() }
    }

    /// The type arguments with which an implementation is for exactly this type.
    fn matches(&mut self, id: ImplId, ty: &Ty, trait_args: &[Ty], depth: usize) -> Option<Vec<Ty>> {
        let def = self.env.impl_(id);
        let mut args = vec![None; def.generics.len()];
        let (own, target) = self.implemented(id);
        if !matches(&target, ty, &mut args) {
            return None;
        }
        // The arguments of the trait, or a bound, can decide the others.
        let args: Vec<Ty> = args.into_iter().map(|arg| arg.unwrap_or_else(|| self.fresh_any())).collect();
        let own = own.subst(&args).args;
        // A `ref T` is a `ref Tree` if `T` is a `Tree`, but also if it is a `ref Tree`. A bound can tell, such as what is in a collection.
        if own.iter().any(|ty| matches!(ty, Ty::Held(_, inner) if self.is_unknown(inner))) {
            for (index, arg) in args.iter().enumerate().filter(|(_, arg)| self.open_kind(arg).is_none()).collect::<Vec<_>>() {
                for trait_ in &self.required(id, index).subst(&args).traits {
                    let _ = self.implementation_at(arg, trait_, depth + 1);
                }
            }
        }
        if !self.unify_all(&own, trait_args) {
            return None;
        }
        let mut waiting: Vec<usize> = (0..args.len()).collect();
        while !waiting.is_empty() {
            let before = waiting.len();
            for index in std::mem::take(&mut waiting) {
                let arg = &args[index];
                // An open argument is checked once it is known.
                if self.open_kind(arg).is_some() {
                    waiting.push(index);
                    continue;
                }
                let bound = self.required(id, index).subst(&args);
                for trait_ in &bound.traits {
                    self.implementation_at(arg, trait_, depth + 1).ok()?;
                }
                if let Some(bound) = &bound.ty {
                    if !self.satisfies(arg, bound) {
                        return None;
                    }
                }
            }
            if waiting.len() == before {
                break;
            }
        }
        if let Some(bound) = def.any_tuple().and_then(|whole| def.generics[whole].tuple()) {
            let bound = if self.erased { bound.erased() } else { bound.clone() }.subst(&args);
            let Ty::Tuple(items) = ty else { return None };
            // Those that are not known yet are checked once they are.
            for item in items.iter().filter(|item| self.open_kind(item).is_none()).cloned().collect::<Vec<_>>() {
                for trait_ in &bound.traits {
                    self.implementation_at(&item, trait_, depth + 1).ok()?;
                }
                if !bound.ty.iter().all(|bound| self.satisfies(&item, bound)) {
                    return None;
                }
            }
        }
        Some(args.iter().map(|ty| self.resolve(ty)).collect())
    }

    /// The same for all parts of a tuple or record.
    pub fn unsatisfied_parts(&mut self, ty: &Ty, kind: PartsKind, each: &Bound) -> Option<String> {
        match (ty.unheld(), kind) {
            (Ty::Tuple(items), PartsKind::Tuple) => items.iter().find_map(|item| self.unsatisfied(item, each)),
            (Ty::Meet(meet), PartsKind::Fields) if meet.named.is_empty() => {
                meet.fields.iter().find_map(|(name, ty)| Some(format!("for `{}`, {}", name, self.unsatisfied(ty, each)?)))
            }
            (Ty::Param(param), _) if self.generics[param.index].parts.as_ref().map_or(false, |(other, _)| *other == kind) => {
                // Stands for one of them.
                let param = self.generics[param.index].clone();
                let part = Ty::Param(Param { index: self.generics.len(), name: offers::part_name("each value").into(), is_function: false, is_hidden: false });
                let bound = param.parts.clone().map(|(_, bound)| bound).unwrap_or_default();
                self.generics.to_mut().push(GenericParam { name: offers::part_name("each value").into(), bound, parts: None, ..param });
                let problem = self.unsatisfied(&part, each);
                self.generics.to_mut().pop();
                problem
            }
            (ty, PartsKind::Tuple) => Some(format!("`{}` is no tuple", self.env.show(ty))),
            (_, PartsKind::Variants) => unreachable!("no parameter takes these"),
            (ty, PartsKind::Fields) => Some(format!("`{}` is no record without a name", self.env.show(ty))),
        }
    }

    /// Why a type does not satisfy a bound, or `None` when it does.
    pub fn unsatisfied(&mut self, ty: &Ty, bound: &Bound) -> Option<String> {
        let shown = self.env.show(&self.resolve(ty));
        if let Some(needed) = &bound.ty {
            if !self.satisfies(ty, needed) {
                let mut message = self.explain(ty, needed);
                if self.attempt(|infer| infer.coerce(ty, needed)) {
                    let needed = self.env.show(&self.resolve(needed));
                    message += &format!(". Convert it first, as in `let x: {} = ...`", needed);
                }
                return Some(message);
            }
        }
        for trait_ in &bound.traits {
            let def = self.env.trait_(trait_.id);
            let found = self.implementation(ty, trait_);
            let name = self.env.show_trait_of(&self.resolve(ty), &self.resolve_trait(trait_));
            match found {
                Ok(Implementation::Each(_)) => {}
                Ok(Implementation::Bound(_)) if def.inheritable => {}
                Ok(Implementation::Bound(_)) => {
                    if let ty @ Ty::Held(..) = self.resolve(ty) {
                        return Some(format!(
                            "`{}` does not implement `{}`, whose methods return, contain or change the type",
                            self.env.show(&ty),
                            name
                        ));
                    }
                }
                Ok(Implementation::Impl { target, .. }) => {
                    let ty = self.resolve(ty);
                    if !def.inheritable && target != ty {
                        return Some(format!(
                            "`{}` does not implement `{}`. `{}` does, but its methods also return, \
                             contain or change that type",
                            shown,
                            name,
                            self.env.show(&target)
                        ));
                    }
                }
                Err(ways) if ways.is_empty() => {
                    if let Some(message) = self.borrowed_items(ty, trait_) {
                        return Some(message);
                    }
                    // Nor does what is behind a `ref`.
                    let mut message = format!("`{}` does not implement `{}`", self.env.show(self.resolve(ty).unheld()), name);
                    let args = trait_.args.iter().map(|_| self.fresh_any()).collect();
                    let any = TraitRef { id: trait_.id, args };
                    let others = self.implementations(ty, &any, 0);
                    if !others.is_empty() && !trait_.args.is_empty() {
                        let others: Vec<_> = others.iter().map(|other| self.describe(other, trait_.id)).collect();
                        message += &format!(", only {}", others.join(" and "));
                    }
                    if self.has_items(ty, trait_) {
                        message += ". Its `.items()` does";
                    }
                    let is_map = matches!(self.resolve(ty).unheld(), Ty::Named(id, _) if self.env.prelude_type("Map") == Some(*id));
                    if is_map && self.env.prelude_trait("CollectionMut") == Some(trait_.id) {
                        message += ". The keys of a `Map` cannot change, but its values can. Pass `map.mut.valuesMut()`";
                    }
                    if self.only_borrows(ty, trait_) {
                        message += ". The items are only borrowed. Write `values.items().shared()` for a share of each, or `values.give.taken()` to take them";
                    }
                    if self.is_iterator(ty) && ["ToString", "Equal"].iter().any(|name| self.env.prelude_trait(name) == Some(trait_.id)) {
                        message += ". This is an iterator. Use `collect(...)` for a `Vec` with its items";
                    }
                    message += &self.missing_in_tuple(ty, trait_);
                    if matches!(self.resolve(ty).unheld(), Ty::Union(_)) && def.is_hiding() {
                        message += ", since each of its types would give something else. Use a `match`, and call this in each arm";
                    }
                    if !message.contains(". ") {
                        message += &self.how_to_implement(ty, trait_);
                    }
                    return Some(message);
                }
                Err(ways) => return Some(self.several_ways(ty, trait_, &ways)),
            }
        }
        None
    }

    /// One of the library, which is only used through its traits.
    fn is_iterator(&mut self, ty: &Ty) -> bool {
        let Some(id) = self.env.prelude_trait("Iterate") else { return false };
        let is_shared = matches!(self.resolve(ty).unheld(), Ty::Named(id, _) if id.module == PRELUDE);
        let item = self.fresh_any();
        is_shared && self.implementation(ty, &TraitRef { id, args: vec![item] }).is_ok()
    }

    /// Whether a collection could have these items if they were not borrowed.
    fn only_borrows(&mut self, ty: &Ty, trait_: &TraitRef) -> bool {
        if Some(trait_.id) != self.env.prelude_trait("CollectionFrom") {
            return false;
        }
        let Ty::Held(Hold::Ref, item) = self.resolve(&trait_.args[0]) else { return false };
        self.implementation(ty, &TraitRef { id: trait_.id, args: vec![*item] }).is_ok()
    }

    /// Advice for an iterator whose items would fit if nothing in them was borrowed.
    fn borrowed_items(&mut self, ty: &Ty, trait_: &TraitRef) -> Option<String> {
        if Some(trait_.id) != self.env.prelude_trait("Iterate") {
            return None;
        }
        let item = self.fresh_any();
        self.implementation(ty, &TraitRef { id: trait_.id, args: vec![item.clone()] }).ok()?;
        let (item, needed) = (self.resolve(&item), self.resolve(&trait_.args[0]));
        if !self.is_only_borrowed(&item, &needed) {
            return None;
        }
        let advice = match &item {
            Ty::Held(..) => ". Write `.shared()` after it for a share of each".to_string(),
            _ => self.borrowed_part(&item),
        };
        Some(format!("this iterator gives `{}`, which is only borrowed, and not `{}`{}", self.env.show(&item), self.env.show(&needed), advice))
    }

    /// Whether `from` would be `to` if nothing in it was borrowed.
    fn is_only_borrowed(&mut self, from: &Ty, to: &Ty) -> bool {
        let is_borrowing = |ty: &Ty| ty.any(&mut |ty| matches!(ty, Ty::Held(Hold::Ref, _)));
        let is_different = is_borrowing(from) && !is_borrowing(to);
        is_different && self.attempt(|infer| infer.unify(&from.erased(), &to.erased()))
    }

    /// Advice for a value with something borrowed in it, where that has to be its own.
    fn borrowed_part(&self, ty: &Ty) -> String {
        let mut part = None;
        ty.any(&mut |ty| {
            if let Ty::Held(Hold::Ref, inner) = ty {
                part.get_or_insert_with(|| self.env.show(inner));
            }
            false
        });
        part.map_or(String::new(), |part| {
            format!(". Write `.share` where the `{}` is put in, as in `(x.share, 1)`", part)
        })
    }

    /// Whether this is a collection whose iterator is what is needed.
    fn has_items(&mut self, ty: &Ty, trait_: &TraitRef) -> bool {
        let Some(id) = self.env.prelude_trait("HasItems") else { return false };
        if Some(trait_.id) != self.env.prelude_trait("Iterate") {
            return false;
        }
        let items = self.fresh_any();
        let is_collection = self.implementation(ty, &TraitRef { id, args: vec![items.clone()] }).is_ok();
        is_collection && self.implementation(&items, trait_).is_ok()
    }

    /// How to say that a type parameter has a trait. For one that stands for the field of a type, that belongs to the type.
    pub fn with_bound(&self, param: &Param, trait_: &str) -> String {
        match self.generics.iter().find_map(|param| Some((&param.name, param.parts.as_ref()?))) {
            Some((name, (kind, bound))) if offers::is_part_name(&param.name) || offers::is_values_name(&param.name) => {
                let known = bound.traits.iter().map(|trait_| self.env.show_trait(trait_)).chain(bound.ty.iter().map(|ty| self.env.show(ty)));
                let all = known.chain([trait_.to_string()]).collect::<Vec<_>>().join(" & ");
                if all.contains('&') { format!("write `for {}: {} ({})`", name, kind, all) } else { format!("write `for {}: {} {}`", name, kind, all) }
            }
            _ => {
                let bound = self.generics.get(param.index).map(|param| &param.bound);
                let traits = bound.iter().flat_map(|bound| &bound.traits).map(|trait_| self.env.show_trait_of(&Ty::Param(param.clone()), trait_));
                let known = bound.iter().flat_map(|bound| &bound.ty).map(|ty| self.env.show(ty)).chain(traits);
                let all = known.chain([trait_.to_string()]).collect::<Vec<_>>().join(" & ");
                let is_implicit = |param: &Param| self.generics.get(param.index).map_or(false, |param| param.is_implicit);
                // Such as `a + b` for an `a: Add` and a `b: Add`
                let mentions = self.generics.iter().enumerate().any(|(index, other)| index != param.index && other.is_implicit && trait_.contains(&format!("[{}]", other.name)));
                match is_implicit(param) {
                    true if mentions => "each of these parameters can have another type. For the same one, write `a: T, b: T` with a bound such as `for T: Add`".to_string(),
                    true => format!("write `{}` as the type of the parameter", all),
                    false => format!("write `for {}: {}`", param.name, all),
                }
            }
        }
    }

    /// What to write so that a type has a trait.
    pub fn how_to_implement(&self, ty: &Ty, trait_: &TraitRef) -> String {
        let def = self.env.trait_(trait_.id);
        let ty = self.resolve(ty).unheld().clone();
        let wanted = self.resolve_trait(trait_);
        let shown = self.env.show_trait_of(&ty, &wanted);
        let name = match &ty {
            _ if self.env.written_args(&wanted).iter().any(|arg| arg.any(&mut |ty| matches!(ty, Ty::Meta(_) | Ty::Error))) => return String::new(),
            Ty::Param(param) => {
                let advice = self.with_bound(param, &shown);
                return format!(". {}{}", advice[..1].to_uppercase(), &advice[1..]);
            }
            Ty::Named(id, args) if id.module != PRELUDE && args.is_empty() => self.env.show(&ty),
            _ => return String::new(),
        };
        let member = match &def.members[..] {
            [] => return format!(". Write `def {} & {}`", def.name, name),
            _ if Some(trait_.id) == self.env.prelude_trait("Equal") => {
                return format!(". Write `def Equal & {}` to compare all parts", name);
            }
            // `AddInPlace` offers something too, but only to types with `Add`.
            [member, ..] if !def.name.ends_with("InPlace") && offers::could_take(self.env, &self.generics, trait_, &ty) => {
                let parts = if self.as_enum(&ty).is_some() { "variants" } else { "fields" };
                return format!(". Write `def {} & {}` to go through all {}, or `{}` yourself", def.name, name, parts, member.name);
            }
            [member] => member,
            _ => return String::new(),
        };
        let own = def.with_hidden(&ty, &wanted.args);
        let more = member.generics.iter().enumerate().map(|(index, param)| Ty::Param(param.param(own.len() + index)));
        let own = &own.iter().cloned().chain(more).collect::<Vec<_>>()[..];
        let param = |(index, param): (usize, &ParamDef)| {
            let letter = ["a", "b", "c", "d"].get(index).unwrap_or(&"x");
            let written = param.name.as_deref().unwrap_or(if member.params.len() == 1 { "self" } else { letter });
            let is_mut = matches!(param.permission, Some(crate::ast::Permission { kind: crate::ast::PermissionKind::Mut, .. }));
            format!("{}: {}{}", written, if is_mut { "mut " } else { "" }, self.env.show(&param.ty.subst(own)))
        };
        let params: Vec<_> = member.params.iter().enumerate().map(param).collect();
        let result = self.env.show(&member.result.subst(own));
        let bound = |param: &GenericParam| {
            let bound = param.bound.subst(own);
            let parts: Vec<_> = bound.ty.iter().map(|ty| self.env.show_signature(ty)).chain(bound.traits.iter().map(|trait_| self.env.show_trait(trait_))).collect();
            let shown = if param.is_size { "size".to_string() } else if parts.is_empty() { "type".to_string() } else { parts.join(" & ") };
            format!("{}: {}", param.name, shown)
        };
        let generics: Vec<_> = member.generics.iter().filter(|param| !param.is_implicit).map(bound).collect();
        let generics = if generics.is_empty() { String::new() } else { format!(" for {}", generics.join(", ")) };
        format!(". Write `def ({} & {}).{}({}) -> {}{} = ...`", shown, name, member.name, params.join(", "), result, generics)
    }

    /// Why a tuple does not implement a trait that others do: because of one of its values.
    pub fn missing_in_tuple(&mut self, ty: &Ty, trait_: &TraitRef) -> String {
        let Ty::Tuple(items) = self.resolve(ty).unheld().clone() else { return String::new() };
        let impls = self.env.impls_of.get(&trait_.id).cloned().unwrap_or_default();
        let is_for = |def: &ImplDef| def.any_tuple().is_some() || matches!(&def.target, Ty::Tuple(other) if other.len() == items.len());
        if !impls.iter().any(|id| is_for(self.env.impl_(*id))) {
            return String::new();
        }
        let index = items.iter().position(|item| self.implementation(item, trait_).is_err());
        index.map_or(String::new(), |index| {
            format!(", because value {} is `{}`", index + 1, self.env.show(&self.resolve(&items[index])))
        })
    }

    pub fn resolve_trait(&self, trait_: &TraitRef) -> TraitRef {
        TraitRef { id: trait_.id, args: trait_.args.iter().map(|ty| self.resolve(ty)).collect() }
    }

    /// Explains types that look the same, such as an own `Option` and the one of the prelude.
    pub fn namesakes(&self, a: &Ty, b: &Ty) -> Option<String> {
        let all = |a: &[Ty], b: &[Ty]| a.iter().zip(b).find_map(|(a, b)| self.namesakes(a, b));
        match (a, b) {
            (Ty::Named(a, _), Ty::Named(b, _)) if a != b && self.env.type_(*a).name == self.env.type_(*b).name => {
                let place = |id: &TypeId| match self.env.modules[id.module].path.as_str() {
                    _ if id.module == PRELUDE => "the built-in one".to_string(),
                    "" => "the one of the main module".to_string(),
                    path => format!("the one of `{}`", shown_module(path)),
                };
                let name = &self.env.type_(*a).name;
                Some(format!(". The first `{}` is {}, the second {}", name, place(a), place(b)))
            }
            (Ty::Named(_, a), Ty::Named(_, b)) | (Ty::Tuple(a), Ty::Tuple(b)) => all(a, b),
            (Ty::Func(a, a_result), Ty::Func(b, b_result)) => {
                all(a, b).or_else(|| self.namesakes(a_result, b_result))
            }
            (Ty::Held(_, a), Ty::Held(_, b)) => self.namesakes(a, b),
            _ => None,
        }
    }

    /// The error for a value of type `from` where `to` was expected.
    pub fn explain_with_advice(&mut self, from: &Ty, to: &Ty) -> String {
        let mut message = self.explain(from, to);
        if !message.contains(". ") {
            message += &self.advice(from, to);
        }
        message
    }

    /// How to make one type from the other, if there is a usual way.
    fn advice(&mut self, from: &Ty, to: &Ty) -> String {
        let (from, to) = (self.resolve(from).unheld().clone(), self.resolve(to).unheld().clone());
        if from.has_error() || to.has_error() || self.open_kind(&to) == Some(Kind::Any) {
            return String::new();
        }
        if let (Ty::Param(a), Ty::Param(b)) = (&from, &to) {
            let is_implicit = |param: &Param| self.generics.get(param.index).map_or(false, |param| param.is_implicit);
            if a != b && is_implicit(a) && is_implicit(b) {
                return ". Each of these parameters can have another type. For the same one, write `a: T, b: T` with a bound such as `for T: Show`".to_string();
            }
        }
        // A type can also be a name for any function.
        if let (Some(needed), false, Some(shape)) = (self.function_shape(&to), matches!(to, Ty::Own(_) | Ty::Hidden(..) | Ty::Param(_)), self.function_shape(&from)) {
            if !matches!(from, Ty::Func(..)) && self.attempt(|infer| infer.coerce_functions(&shape, &needed)) {
                return ". Write `.dyn` after the function, in parentheses if it has no name. That puts it on the heap".to_string();
            }
        }
        if let (true, Some(_)) = (matches!(from, Ty::Own(_)), self.function_shape(&to)) {
            return ". Each function has a type of its own. To have any of several, put each on the heap with `.dyn`".to_string();
        }
        if let Ty::Hidden(id, _) = &from {
            let name = &self.env.func(id.func).name;
            return match &to {
                Ty::Dyn(trait_) if self.implementation(&from, trait_).is_ok() => ". Write `.dyn` after the value, which puts it on the heap".to_string(),
                Ty::Hidden(..) => ". Each function gives a type of its own. If they are the same, write it as the result of both. Otherwise, put each on the heap with `.dyn`".to_string(),
                _ => format!(". Nothing else is known about what `{}` gives. If others have to know the type, write it there", name),
            };
        }
        if let Ty::Dyn(trait_) = &to {
            return match &from {
                Ty::Dyn(_) => String::new(),
                _ if self.implementation(&from, trait_).is_ok() => ". Write `.dyn` after the value, which puts it on the heap".to_string(),
                _ => String::new(),
            };
        }
        if self.as_slice(&from).is_some() && self.as_vec(&to).is_some() {
            return ". Write `.toVec()` after it to make a list of its own, or let the function take a `Slice`".to_string();
        }
        if let (Ty::Named(a, from), Ty::Named(b, to)) = (&from, &to) {
            // An `Array[T, N]` where `N + 1` is needed
            let empty = from.iter().zip(to).find_map(|pair| match pair {
                (Ty::Param(param), Ty::Sum(_, rest)) if a == b && *rest > 0 => Some((param, rest)),
                _ => None,
            });
            if let Some((param, rest)) = empty {
                return format!(". `{0}` could be 0, so if it never is, write `{0} + {1}` in the signature", param.name, rest);
            }
            // A `Vec[Person]` where a `Vec[{name: String}]` is needed
            let different: Vec<_> = from.iter().zip(to).filter(|(from, to)| from != to).collect();
            if let (true, [(from, to @ Ty::Meet(meet))]) = (a == b, &different[..]) {
                if meet.named.is_empty() && self.attempt(|infer| infer.coerce(from, to)) {
                    return format!(". What is in it cannot convert. A function for all types with these fields takes a `T`, with `for T: {}`", self.env.show(to));
                }
            }
        }
        if self.is_only_borrowed(&from, &to) {
            let is = |name: &str| matches!(&from, Ty::Named(id, args) if Some(*id) == self.env.prelude_type(name) && matches!(args[0], Ty::Held(Hold::Ref, _)));
            return if is("Option") || is("Result") {
                ". The value in it is only borrowed. Write `.shared()` after it for one of your own".to_string()
            } else if is("Vec") {
                ". Its elements are only borrowed. `collect(v.items().shared())` has a share of each".to_string()
            } else {
                self.borrowed_part(&from)
            };
        }
        let wrapper = |env: &Env, ty: &Ty| match ty {
            Ty::Named(id, args) if Some(*id) == env.prelude_type("Option") => Some(("Some", args[0].clone())),
            Ty::Named(id, args) if Some(*id) == env.prelude_type("Result") => Some(("Ok", args[0].clone())),
            _ => None,
        };
        let (inside, around) = (wrapper(self.env, &from), wrapper(self.env, &to));
        if let (Some((_, value)), None) = (&inside, &around) {
            if self.attempt(|infer| infer.coerce(value, &to)) {
                return ". Use `?` or `match` to get the value out of it, or `.or(...)` to have another one instead".to_string();
            }
        }
        if let (None, Some((name, value))) = (&inside, &around) {
            if !from.is_unit() && self.attempt(|infer| infer.coerce(&from, value)) {
                return format!(". Write `{}(...)` around it", name);
            }
        }
        if let Ty::Func(params, result) = &from {
            if params.is_empty() && self.attempt(|infer| infer.coerce(result, &to)) {
                return ". Call it with `()`".to_string();
            }
        }
        let text = Ty::Prim(Prim::String);
        let is = |ty: &Ty, name: &str| matches!(ty, Ty::Named(id, _) if Some(*id) == self.env.prelude_type(name));
        if is(&to, "Path") && from == text {
            return ". Write `path(...)` around it".to_string();
        }
        if is(&from, "Path") && to == text {
            return ". Use `.toString()`, or `.name()` for its last part".to_string();
        }
        if is(&to, "Duration") && self.is_number(&from) {
            return ". Say which unit it has, as in `seconds(...)` or `milliseconds(...)`".to_string();
        }
        if is(&from, "Duration") && self.is_number(&to) {
            return ". Use `.toSeconds()` or `.toMilliseconds()`".to_string();
        }
        match (self.is_number(&from), self.is_number(&to)) {
            (true, true) if matches!(to, Ty::Prim(_)) => format!(". Convert it with `{}(...)`", self.env.show(&to)),
            (true, true) => ". Convert it, as in `i32(...)`".to_string(),
            (true, false) if to == text => ". Use `.toString()`".to_string(),
            (false, true) if from == text => match self.open_kind(&to) == Some(Kind::Float) || matches!(to, Ty::Prim(Prim::Float(_))) {
                true => ". Use `.toFloat()`, which is `None` if it is not a number".to_string(),
                false => ". Use `.toInt()`, which is `None` if it is not a number".to_string(),
            },
            _ => String::new(),
        }
    }

    /// If only one side is an `Option` or `Result`.
    pub fn advice_for_wrapped(&mut self, left: &Ty, right: &Ty) -> String {
        let is_wrapped = |ty: &Ty| match self.resolve(ty).unheld() {
            Ty::Named(id, _) => [self.env.prelude_type("Option"), self.env.prelude_type("Result")].contains(&Some(*id)),
            _ => false,
        };
        match is_wrapped(left) != is_wrapped(right) {
            true => ". Use `?`, `match` or `.or(...)` to get the value first".to_string(),
            false => String::new(),
        }
    }

    pub fn is_number(&self, ty: &Ty) -> bool {
        match self.resolve(ty).unheld() {
            Ty::Prim(prim) => prim.is_number(),
            ty => matches!(self.open_kind(ty), Some(Kind::Int | Kind::Float)),
        }
    }

    pub fn advice_for_operator(&mut self, left: &Ty, right: &Ty, is_plus: bool) -> String {
        let (left, right) = (self.resolve(left).unheld().clone(), self.resolve(right).unheld().clone());
        let text = Ty::Prim(Prim::String);
        let is_prim = |infer: &Self, ty: &Ty| matches!(ty, Ty::Prim(_)) || infer.open_kind(ty).is_some();
        if is_plus && (left == text) != (right == text) && is_prim(self, &left) && is_prim(self, &right) {
            return format!(". Use `.toString()` on the {} side", if left == text { "right" } else { "left" });
        }
        match (&left, &right) {
            (Ty::Prim(a), Ty::Prim(b)) if a != b && a.is_number() && b.is_number() => {
                format!(". Convert one of them, as in `{}(...)`", self.env.show(&left))
            }
            _ => String::new(),
        }
    }

    pub fn explain(&self, from: &Ty, to: &Ty) -> String {
        let (from, to) = (self.resolve(from), self.resolve(to));
        let show = |ty: &Ty| match self.open_kind(ty) {
            Some(Kind::Int) => "an integer".to_string(),
            Some(Kind::Float) => "a number with a decimal point".to_string(),
            _ if ty.is_unit() => "no value".to_string(),
            _ => format!("`{}`", self.env.show(ty)),
        };
        let result = self.env.prelude_type("Result");
        if to.is_unit() && matches!(from.unheld(), Ty::Named(id, _) if Some(*id) == result) {
            return IGNORED_RESULT.to_string();
        }
        // Both would look the same.
        let is_own = |ty: &Ty| ty.any(&mut |ty| matches!(ty, Ty::Own(_)));
        if let (Ty::Own(_), Ty::Own(_)) = (to.unheld(), from.unheld()) {
            return "expected the same function, found another one".to_string();
        }
        if is_own(&to) && is_own(&from) && self.env.show(&to) == self.env.show(&from) {
            return format!("expected a {} with the same function in it, found one with another. Each function has a type of its own. Write `.dyn` after each of them, in parentheses if it has no name", show(&to));
        }
        let mut message = format!("expected {}, found {}", show(&to), show(&from));
        if let Some(difference) = self.namesakes(&to, &from) {
            return message + &difference;
        }
        if let Ty::Union(types) = to.unheld() {
            let missing: Vec<Ty> = match from.unheld() {
                Ty::Union(from) => {
                    let is_new = |ty: &&Ty| !types.iter().any(|other| other.head() == ty.head());
                    from.iter().filter(is_new).cloned().collect()
                }
                Ty::Meet(meet) if meet.named.is_empty() => {
                    let name = self.env.head_name(&types[0]);
                    return message + &format!(". Say which one it is, as in `{}(...)`", name);
                }
                _ => Vec::new(),
            };
            if !missing.is_empty() {
                let missing = missing.iter().map(|ty| format!("`{}`", self.env.show(ty)));
                message += &format!(", which can also be {}", missing.collect::<Vec<_>>().join(" or "));
            }
            return message;
        }
        if let Ty::Union(types) = from.unheld() {
            let mut infer = Infer { slots: self.slots.clone(), ..Infer::new(self.env, &self.generics) };
            infer.viewer = self.viewer;
            if let Some(ty) = types.iter().find(|ty| !infer.coerce(ty, &to)) {
                if matches!(to.unheld(), Ty::Named(..) | Ty::Prim(_)) {
                    return message + ". Find out which one it is with `match`";
                }
                let reason = self.explain(ty, &to);
                let reason = reason.find(", wh").map_or("", |start| &reason[start..]);
                return message + &format!(". It can be a `{}`{}", self.env.show(ty), reason);
            }
            return message;
        }
        let (provided, needed) = (self.facts(&from), self.facts(&to));
        let missing: Vec<_> = needed
            .fields
            .keys()
            .filter(|name| !provided.fields.contains_key(*name))
            .map(|name| format!("`{}`", name))
            .collect();
        let name = needed.named.iter().find(|(id, ..)| find(&provided.named, *id).is_none());
        let hides_all = provided.named.iter().any(|(id, ..)| self.hides(*id));
        if provided.fields.is_empty() && !hides_all || needed.fields.is_empty() {
            return message;
        }
        if !missing.is_empty() {
            // Fields that are there, but not for this module.
            let is_hidden = |name: &&String| {
                let mut hidden = provided.named.iter().filter(|(id, ..)| self.hides(*id));
                hidden.any(|(id, ..)| self.env.type_(*id).private.contains(*name))
            };
            let mut hidden = needed.fields.keys().filter(is_hidden);
            match hidden.next() {
                Some(name) => message += &format!(", whose field `{}` is private", name),
                None => message += &format!(", which has no field {}", missing.join(" or ")),
            }
        } else if let Some((id, ..)) = name {
            let name = &self.env.type_(*id).name;
            message += &format!(". It has the fields, but it was not declared as `{}`", name);
        } else if let Some((name, a, b)) = needed.fields.iter().find_map(|(name, needed)| {
            let provided = &provided.fields[name];
            (provided != needed).then(|| (name, needed, provided))
        }) {
            let (a, b) = (self.env.show(a), self.env.show(b));
            message += &format!(": field `{}` must be `{}`, not `{}`", name, a, b);
        }
        message
    }

    /// Check what the types in a signature claim.
    pub fn check_claims(&mut self, claims: &Claims) -> Vec<(String, crate::diagnostics::Span)> {
        let mut problems = Vec::new();
        for (ty, span) in &claims.types {
            if let Some(problem) = self.ill_formed(ty) {
                problems.push((problem, span.clone()));
            }
        }
        for (ty, trait_, span) in &claims.traits {
            let bound = Bound { ty: None, traits: vec![trait_.clone()] };
            if !ty.has_error() {
                problems.extend(self.unsatisfied(ty, &bound).map(|problem| (problem, span.clone())));
            }
        }
        for (ty, trait_, span) in &claims.trait_args {
            let def = self.env.trait_(trait_.id);
            let args = trait_.with(ty);
            for (param, arg) in def.generics.iter().zip(&args).skip(1).filter(|(_, arg)| !arg.has_error()) {
                if let Some(problem) = self.unsatisfied(arg, &param.bound.subst(&args)) {
                    problems.push((needed_by(&problem, &def.name), span.clone()));
                }
            }
        }
        problems
    }

    /// Only looks at the outermost type. The types inside it have claims of their own.
    pub fn ill_formed(&mut self, ty: &Ty) -> Option<String> {
        if let Ty::Dyn(trait_) = ty {
            return self.env.no_dyn(trait_);
        }
        let named: Vec<(TypeId, Vec<Ty>)> = match ty {
            Ty::Named(id, args) => vec![(*id, args.clone())],
            Ty::Meet(meet) => meet.named.iter().map(|(id, args)| (*id, args.clone())).collect(),
            _ => Vec::new(),
        };
        for (id, args) in named {
            let def = self.env.type_(id);
            for (param, arg) in def.generics.iter().zip(&args) {
                let bound = param.bound.subst(&args);
                if let Some(problem) = self.unsatisfied(arg, &bound) {
                    return Some(needed_by(&problem, &def.name));
                }
            }
        }
        self.unhidden(|infer| infer.facts(ty).conflict)
    }
}

fn find(named: &[(TypeId, Vec<Ty>, usize)], id: TypeId) -> Option<&Vec<Ty>> {
    named.iter().find(|(other, ..)| *other == id).map(|(_, args, _)| args)
}

/// Whether `ty` has the shape of `pattern`, whose type parameters are filled in.
pub fn matches(pattern: &Ty, ty: &Ty, args: &mut Vec<Option<Ty>>) -> bool {
    let all = |patterns: &[Ty], types: &[Ty], args: &mut Vec<Option<Ty>>| {
        patterns.len() == types.len()
            && patterns.iter().zip(types).all(|(pattern, ty)| matches(pattern, ty, args))
    };
    match (pattern, ty) {
        (_, Ty::Error) => true,
        (Ty::Param(param), _) => match &args[param.index] {
            Some(arg) => arg == ty,
            None => {
                args[param.index] = Some(ty.clone());
                true
            }
        },
        (Ty::Held(a, pattern), Ty::Held(b, ty)) => a == b && matches(pattern, ty, args),
        (Ty::Tuple(patterns), Ty::Tuple(types)) => all(patterns, types, args),
        (Ty::Union(patterns), _) => {
            let mut types = ty.members().to_vec();
            let is_param = |ty: &&Ty| matches!(ty, Ty::Param(_));
            for pattern in patterns.iter().filter(|ty| !is_param(ty)) {
                let Some(index) = types.iter().position(|ty| ty.head() == pattern.head()) else { return false };
                if !matches(pattern, &types.remove(index), args) {
                    return false;
                }
            }
            match (patterns.iter().filter(is_param).count(), patterns.iter().find(is_param)) {
                (0, _) => types.is_empty(),
                (1, Some(param)) if !types.is_empty() => matches(param, &Ty::union(types), args),
                _ => false,
            }
        }
        (Ty::Func(patterns, result), Ty::Func(types, ty)) => {
            all(patterns, types, args) && matches(result, ty, args)
        }
        (Ty::Own(a), Ty::Own(b)) => {
            (a.home, a.number) == (b.home, b.number) && all(&a.args, &b.args, args) && all(&a.params, &b.params, args) && matches(&a.result, &b.result, args)
        }
        (Ty::Named(a, patterns), Ty::Named(b, types)) => a == b && all(patterns, types, args),
        (Ty::Dyn(a), Ty::Dyn(b)) => a.id == b.id && all(&a.args, &b.args, args),
        (Ty::Hidden(a, patterns), Ty::Hidden(b, types)) => a == b && all(patterns, types, args),
        (Ty::Meet(a), Ty::Meet(b)) => {
            a.named.len() == b.named.len()
                && a.fields.len() == b.fields.len()
                && a.named.iter().zip(&b.named).all(|((a, patterns), (b, types))| {
                    a == b && all(patterns, types, args)
                })
                && a.fields.iter().zip(&b.fields).all(|((a, pattern), (b, ty))| {
                    a == b && matches(pattern, ty, args)
                })
        }
        _ => pattern == ty,
    }
}
