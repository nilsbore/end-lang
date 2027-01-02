//! Checks that nothing changes while something borrowed from it is still used.
//!
//! A body becomes a graph of events, in the order they happen: reads, changes, moves, and
//! variables that get a value with loans in it. Values between their computation and their use,
//! such as the first argument while the second is computed, are treated as variables as well.
//!
//! Two questions are answered for every event: which loans can each variable hold, going
//! forward, and which variables may be used later, going backward. An access is an error if it
//! conflicts with a loan that a variable holds and may use later.
//!
//! This runs after `permissions`, and uses what that found out.

use super::body::last;
use super::infer::Infer;
use super::permissions::{self, *};
use super::typed::*;
use super::types::*;
use crate::ast::{AccessOp, BinaryOp, Permission, PermissionKind};
use crate::diagnostics::{Diagnostic, Span};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::Rc;

type NodeId = usize;
type LoanId = usize;

#[derive(Copy, Clone, Debug, PartialEq)]
enum Access {
    Read,
    Change,
    Move,
    /// The variable is gone after this.
    End,
}

#[derive(Clone, Debug)]
struct Loan {
    path: Path,
    /// Through a `mut`, so nothing else may even read the path.
    is_mut: bool,
    /// From what a parameter was borrowed from. Nothing in this function can change that.
    is_outside: bool,
    /// Whoever holds the loan keeps the value alive, so only changes matter. A function without a
    /// name does that for what it captures.
    is_kept: bool,
    span: Span,
}

/// Where the loans in a value come from.
#[derive(Clone, Debug, PartialEq)]
enum Source {
    New(LoanId),
    /// Everything that a variable holds at that point.
    Held(LocalId),
    /// The same without what can be changed. The result of a function never borrows from what the
    /// function can change later.
    HeldToRead(LocalId),
    /// Everything that a variable holds, when it is not known what it is used for. A function in it can then be
    /// the result of another one.
    All(LocalId),
    /// What a function captured, but does not have in its result.
    ForCalls(LocalId),
    /// What can be in the result of the function in this variable.
    ResultOf(LocalId),
    /// What a copy still borrows, if there is no `ref` in it. Only the functions in it do that.
    Copied(LocalId),
}

#[derive(Debug)]
enum Event {
    /// Where ways through the code meet.
    Join,
    Use(LocalId, Span),
    Access(Path, Access, Span),
    Define(LocalId, Vec<Source>),
    /// Functions in this value can have captured whatever it holds, so copies hold it too.
    Capture(LocalId),
    /// The variable holds these too.
    Extend(LocalId, Vec<Source>, Span),
    /// The function in this variable can put these into whatever it changes.
    Keep(LocalId, Vec<Source>),
    /// An item of a loop, or another copy, or a part of it, has got another value. That is only good for something if it is used after that.
    Assigned(LocalId, Span),
    /// The same for a part of a `match`, which a call without a result changes. It can still have done something else.
    Changed(LocalId, Span),
    /// A generator stops here, and can be moved until it goes on. So it cannot remember where something is that it changes.
    Pause(Span),
    /// The variable's loans leave the function.
    Escape(LocalId, Leaving, Span),
}

#[derive(Debug, Clone, PartialEq)]
enum Leaving {
    /// As its result, which may only borrow from these parameters, or from all.
    Result(Option<Vec<Path>>, Option<Inside>),
    /// Into something that belongs to the caller.
    Store,
    /// Into a variable that says what it borrows from.
    Variable(Vec<Path>),
}

/// With `next: (mut T) -> Option[Item]` in a trait, an `Item` is not borrowed from the `T`, but it can be from what that refers to.
/// Generic code could not know otherwise. A trait allows it with `ref[c] Item` as the result, or with a parameter that is a `ref`.
#[derive(Debug, Clone, PartialEq)]
struct Inside {
    params: Vec<usize>,
    /// For errors.
    trait_: Option<String>,
    member: String,
    /// A type parameter in the result that could be a reference, whatever is done with it.
    open: Option<String>,
}

impl Inside {
    fn of_member(env: &Env, trait_: TraitId, member: &TraitMember) -> Option<Inside> {
        let trait_def = env.trait_(trait_);
        let generics: Vec<GenericParam> = trait_def.generics.iter().chain(&member.generics).cloned().collect();
        if borrows(&member.result_permission) || env.is_borrowing(&member.result) || lends_to_result(&member.params, &generics, &member.result) {
            return None;
        }
        let is_ref = |param: &ParamDef| param.permission.as_ref().map_or(false, |found| found.kind == PermissionKind::Ref);
        let params = member.params.iter().enumerate().filter(|(_, param)| !is_ref(param)).map(|(index, _)| index).collect();
        Some(Inside { params, trait_: Some(env.trait_(trait_).name.clone()), member: member.name.clone(), open: None })
    }

    fn of_func(env: &Env, func: &FuncDef) -> Option<Inside> {
        Inside::of_implementation(env, func).or_else(|| Inside::of_changed(env, func))
    }

    /// The same for what a function changes. With `pop: (mut Vec[T]) -> Option[T]`, what it gives was in the `Vec`, and is not borrowed from
    /// it. That only matters for types with functions in them, since those can borrow without saying so. A type that says `ref` can mean both.
    fn of_changed(env: &Env, func: &FuncDef) -> Option<Inside> {
        if borrows(&func.result_permission) || env.is_referring(&func.result) {
            return None;
        }
        // With `apply: (mut A, (A) -> T) -> T`, the `T` can be a `ref A`, which the body does not know.
        let is_open = func.result.any(&mut |ty| matches!(ty, Ty::Param(..)));
        if is_open && func.params.iter().any(|param| env.is_borrowing(&param.ty)) {
            return None;
        }
        let is_changed = |param: &ParamDef| {
            let is_mut = param.permission.as_ref().map_or(false, |found| found.kind == PermissionKind::Mut);
            is_mut && !matches!(param.ty.unheld(), Ty::Func(..))
        };
        let params: Vec<_> = func.params.iter().enumerate().filter(|(_, param)| is_changed(param)).map(|(index, _)| index).collect();
        let mut open = None;
        func.result.any(&mut |ty| {
            if let Ty::Param(param @ Param { can_borrow: true, is_function: false, .. }) = ty {
                open = Some(param.name.to_string());
            }
            false
        });
        (!params.is_empty()).then(|| Inside { params, trait_: None, member: func.name.clone(), open })
    }

    fn of_implementation(env: &Env, func: &FuncDef) -> Option<Inside> {
        let Owner::Impl(id) = func.owner else { return None };
        // It gives a `ref` where the trait has a value, which counts as one for generic code.
        if borrows(&func.result_permission) {
            return None;
        }
        let trait_ = env.impl_(id).trait_.id;
        let member = env.trait_(trait_).members.iter().find(|member| member.name == func.name)?;
        Inside::of_member(env, trait_, member)
    }
}

/// With `f: (ref Tree) -> U`, whoever calls the function decides what a `U` is. That can be the `ref Tree`, from any argument with a `Tree` in it. For a
/// `(ref T) -> U`, the type of an argument says if there is a `T` in it.
pub fn lends_to_result(params: &[ParamDef], generics: &[GenericParam], result: &Ty) -> bool {
    let indices = |ty: &Ty| {
        let mut found = BTreeSet::new();
        ty.any(&mut |ty| {
            if let Ty::Param(param) = ty {
                found.insert(param.index);
            }
            false
        });
        found
    };
    let given = indices(result);
    params.iter().any(|param| {
        let ty = match param.ty.unheld() {
            Ty::Param(Param { index, is_function: true, .. }) => generics.get(*index).and_then(|param| param.bound.ty.as_ref()),
            ty => Some(ty),
        };
        let Some(Ty::Func(lent, made)) = ty else { return false };
        let is_lent = |ty: &Ty| ty.any(&mut |ty| matches!(ty, Ty::Held(Hold::Ref, inner) if indices(inner).is_empty()));
        lent.iter().any(is_lent) && !indices(made).is_disjoint(&given)
    })
}

fn borrows(permission: &Option<Permission>) -> bool {
    permission.as_ref().map_or(false, |permission| matches!(permission.kind, PermissionKind::Ref | PermissionKind::Mut))
}

impl HeldLoan {
    fn captured(self) -> HeldLoan {
        HeldLoan { is_captured: true, ..self }
    }
}

/// What a function gives of a variable that it captured.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Given {
    /// Only what was in it, such as a copy of an element, which can borrow from the same places.
    Inside,
    /// Something borrowed from the variable.
    Itself,
}

#[derive(Default)]
struct Gives {
    result: BTreeMap<LocalId, Given>,
    /// Put into something that it changes.
    stored: BTreeMap<LocalId, Given>,
}

struct Node {
    event: Event,
    next: Vec<NodeId>,
}

/// Loans by the variable that holds them.
type Held = Rc<BTreeMap<LocalId, BTreeSet<HeldLoan>>>;

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct HeldLoan {
    loan: LoanId,
    /// In a function that can be called, but never in what that gives.
    is_for_calls: bool,
    /// Perhaps used by a function in the value. Otherwise, the value is or has a reference to it, and a copy is independent.
    is_captured: bool,
}

/// A function without a name, as if it had one.
pub fn signature(closure: &Closure, span: &Span) -> FuncDef {
    let borrowed = Permission { kind: PermissionKind::Ref, origins: Vec::new() };
    let param = |local: &Local| ParamDef {
        name: Some(local.name.clone()),
        span: span.clone(),
        ty: local.ty.clone(),
        permission: match is_mut(&local.permission) {
            true => local.permission.clone(),
            false => Some(borrowed.clone()),
        },
    };
    FuncDef {
        hides: Vec::new(),
        is_test: false,
        must_use: false,
        name: String::new(),
        span: span.clone(),
        exported: false,
        owner: Owner::Module,
        generics: Vec::new(),
        params: closure.body.locals[..closure.params].iter().map(param).collect(),
        result: closure.result.clone(),
        result_permission: None,
        origins: None,
        claims: Claims::default(),
        made: None,
        rest: None,
        defaults: Default::default(),
    }
}

pub fn check(env: &Env, func: Option<&FuncDef>, body: &Body, found: &Ownership) -> Vec<Diagnostic> {
    let Some(solver) = solver(env, func, body, found) else { return Vec::new() };
    solver.solve()
}

/// `None` if nothing is borrowed.
fn solver<'a>(
    env: &'a Env,
    func: Option<&'a FuncDef>,
    body: &'a Body,
    found: &'a Ownership,
) -> Option<Solver<'a>> {
    let mut builder = Builder {
        env,
        func,
        locals: &body.locals,
        found,
        modes: &found.modes,
        moves: &found.moves,
        nodes: Vec::new(),
        ends: Vec::new(),
        loans: Vec::new(),
        count: body.locals.len(),
        inside: Vec::new(),
        leaving: Vec::new(),
        loops: Vec::new(),
        rounds: Vec::new(),
    };
    builder.add(Event::Join);
    builder.params();
    let result = builder.value(&body.value);
    builder.leave(result, &last(&body.value).span);
    if builder.loans.is_empty() && !builder.nodes.iter().any(|node| matches!(node.event, Event::Assigned(..) | Event::Changed(..))) {
        return None;
    }
    let Builder { nodes, loans, .. } = builder;
    let can_hold = body.locals.iter().map(|local| env.is_borrowing(&local.ty)).collect();
    let is_closure = func.map_or(false, |func| func.name.is_empty());
    Some(Solver { env, func, locals: &body.locals, nodes, loans, can_hold, is_closure })
}

struct Builder<'a> {
    env: &'a Env,
    func: Option<&'a FuncDef>,
    locals: &'a [Local],
    found: &'a Ownership,
    modes: &'a [Mode],
    moves: &'a HashSet<*const Expr>,
    nodes: Vec<Node>,
    /// The nodes that the next one follows. Empty after a `return`.
    ends: Vec<NodeId>,
    loans: Vec<Loan>,
    /// Variables so far, with the ones for values in between.
    count: usize,
    /// The variables of the blocks, loops and patterns around this.
    inside: Vec<LocalId>,
    /// For each `Otherwise` around this, how many of these there were before it, and the ends that lead to its second part.
    leaving: Vec<(usize, Vec<NodeId>)>,
    loops: Vec<LoopEnds>,
    /// The same as `leaving`, for each `Round` around this and its end.
    rounds: Vec<(usize, Vec<NodeId>)>,
}

/// A loop with a `break`.
struct LoopEnds {
    /// How many variables there were before it.
    outside: usize,
    /// Stands for its value.
    result: LocalId,
    any: bool,
    ends: Vec<NodeId>,
}

impl<'a> Builder<'a> {
    fn add(&mut self, event: Event) -> NodeId {
        let id = self.nodes.len();
        self.nodes.push(Node { event, next: Vec::new() });
        for end in std::mem::replace(&mut self.ends, vec![id]) {
            self.nodes[end].next.push(id);
        }
        id
    }

    fn loan(&mut self, path: Path, is_mut: bool, is_outside: bool, span: &Span) -> Source {
        self.loans.push(Loan { path, is_mut, is_outside, is_kept: false, span: span.clone() });
        Source::New(self.loans.len() - 1)
    }

    fn params(&mut self) {
        for (id, local) in self.locals.iter().enumerate() {
            if local.is_param && self.env.is_borrowing(&local.ty) {
                let path = Path { root: id, fields: Vec::new() };
                let loan = self.loan(path, false, true, &(0..0));
                self.add(Event::Define(id, vec![loan]));
            }
        }
    }

    /// Keep loans in a variable of their own until they are used.
    fn hold(&mut self, sources: Vec<Source>) -> Option<LocalId> {
        if sources.is_empty() {
            return None;
        }
        self.count += 1;
        self.add(Event::Define(self.count - 1, sources));
        Some(self.count - 1)
    }

    fn release(&mut self, held: Option<LocalId>, span: &Span) -> Vec<Source> {
        let Some(id) = held else { return Vec::new() };
        self.add(Event::Use(id, span.clone()));
        vec![Source::Held(id)]
    }

    /// Only values of some types can contain loans.
    fn keep(&mut self, ty: &Ty, sources: Vec<Source>) -> Vec<Source> {
        if copyable(self.env, ty) { self.copied(ty, sources) } else { sources }
    }

    /// The same for a new owner.
    fn copied(&mut self, ty: &Ty, sources: Vec<Source>) -> Vec<Source> {
        if !self.env.is_borrowing(ty) {
            Vec::new()
        } else if self.env.is_referring(ty) {
            sources
        } else {
            self.hold(sources).map(Source::Copied).into_iter().collect()
        }
    }

    /// For a value with functions that can use any of these.
    fn captured(&mut self, sources: Vec<Source>) -> Vec<Source> {
        let Some(id) = self.hold(sources) else { return Vec::new() };
        self.add(Event::Capture(id));
        vec![Source::Held(id)]
    }

    /// The function gives a value to its caller.
    fn leave(&mut self, sources: Vec<Source>, span: &Span) {
        let Some(func) = self.func else { return };
        if !borrows(&func.result_permission) && !self.env.is_borrowing(&func.result) {
            return;
        }
        let allowed = func.origins.as_ref().map(|origins| {
            let path = |place: &crate::ast::Place| Path {
                root: func.params.iter().position(|p| p.name.as_ref() == Some(&place.root)).unwrap_or(0),
                fields: place.fields.clone(),
            };
            origins.iter().map(path).collect()
        });
        if let Some(id) = self.hold(sources) {
            let inside = Inside::of_func(self.env, func);
            self.add(Event::Escape(id, Leaving::Result(allowed, inside), span.clone()));
        }
    }

    // Reading variables

    /// The variable was made by borrowing, so its loans say what its parts are borrowed from.
    fn is_borrowed(&self, id: LocalId) -> bool {
        self.modes[id] == Mode::Borrowed && !self.locals[id].is_param
    }

    fn is_pointer(&self, id: LocalId) -> bool {
        self.modes[id] == Mode::Mut && !self.locals[id].is_param
    }

    /// What a value that is borrowed from a place holds.
    fn borrow(&mut self, path: &Path, place: &Expr, is_mut: bool, span: &Span) -> Vec<Source> {
        let root = path.root;
        let mut sources = Vec::new();
        let is_reference = matches!(place.ty, Ty::Held(Hold::Ref, _));
        let is_behind = hold_on_the_way(place).is_some() || is_reference;
        if is_behind || self.is_borrowed(root) || self.is_pointer(root) || self.env.is_borrowing(&place.ty) {
            sources.push(Source::Held(root));
        }
        // What is behind a `ref` does not change with the variable that has the `ref`.
        // Two variables with the same function must not be used at the same time.
        if !is_behind && (!self.is_borrowed(root) || place.ty.is_changing()) {
            sources.push(self.loan(path.clone(), is_mut, false, span));
        }
        sources
    }

    /// The events of the indices in a place.
    fn indices(&mut self, place: &Expr) {
        if let Some(whole) = place.whole() {
            self.indices(whole);
        }
        if let ExprKind::Index(_, index) = &place.kind {
            self.value(index);
        }
    }

    fn read(&mut self, path: &Path, expr: &Expr) -> Vec<Source> {
        let span = &expr.span;
        self.indices(expr);
        // Whoever has a function that changes something can call it.
        let is_changing = expr.ty.is_changing();
        let access = if is_changing { Access::Change } else { Access::Read };
        self.add(Event::Access(path.clone(), access, span.clone()));
        self.add(Event::Use(path.root, span.clone()));
        let borrows = self.env.is_borrowing(&expr.ty);
        if self.moves.contains(&(expr as *const Expr)) {
            self.add(Event::Access(path.clone(), Access::Move, span.clone()));
            return if borrows { vec![Source::Held(path.root)] } else { Vec::new() };
        }
        if is_changing {
            return self.borrow(path, expr, true, span);
        }
        let is_shared = self.modes[path.root] == Mode::Shared;
        if copyable(self.env, &expr.ty) {
            return self.copied(&expr.ty, vec![Source::Held(path.root)]);
        }
        if is_shared {
            return if borrows { vec![Source::Held(path.root)] } else { Vec::new() };
        }
        self.borrow(path, expr, false, span)
    }

    /// What `people.mut.at(id).name` borrows, which is everything that the call can lend.
    fn lent(&mut self, place: &Expr) -> Vec<Source> {
        let Some(whole) = place.whole() else { return self.value(place) };
        let sources = self.lent(whole);
        let ExprKind::Index(_, index) = &place.kind else { return sources };
        let held = self.hold(sources);
        self.value(index);
        self.release(held, &place.span)
    }

    fn change_place(&mut self, place: &Expr, span: &Span) -> Vec<Source> {
        let Some(path) = Path::of(place) else { return self.lent(place) };
        self.indices(place);
        self.add(Event::Access(path.clone(), Access::Change, span.clone()));
        self.add(Event::Use(path.root, span.clone()));
        self.borrow(&path, place, true, span)
    }

    // Expressions

    /// Adds the events of an expression, and tells what its value holds.
    fn value(&mut self, expr: &Expr) -> Vec<Source> {
        if let Some(path) = Path::of(expr) {
            return self.read(&path, expr);
        }
        let span = &expr.span;
        match &expr.kind {
            ExprKind::Local(_) => unreachable!("a path"),
            ExprKind::Literal(_)
            | ExprKind::Const(_)
            | ExprKind::Fixed(..)
            | ExprKind::Fields(_)
            | ExprKind::Variants(_)
            | ExprKind::TypeName(_)
            | ExprKind::Default(_)
            | ExprKind::Size(_)
            | ExprKind::Func(..)
            | ExprKind::Builtin
            | ExprKind::Error => Vec::new(),
            ExprKind::Field(object, _) => {
                let sources = self.value(object);
                self.keep(&expr.ty, sources)
            }
            ExprKind::Access(AccessOp::Mut, place) => self.change_place(place, span),
            ExprKind::Access(AccessOp::Ref, place) => self.reference(place),
            ExprKind::Access(AccessOp::Give, inner) => self.value(inner),
            ExprKind::Access(AccessOp::Share, inner) => {
                let mut sources = self.value(inner);
                // It is independent of the variable, but not of what that refers to.
                if let Some(path) = Path::of(inner) {
                    sources.retain(|source| !matches!(source, Source::New(_)));
                    if self.is_pointer(path.root) {
                        sources = vec![Source::HeldToRead(path.root)];
                    }
                }
                self.copied(&expr.ty, sources)
            }
            ExprKind::Coerce(inner) | ExprKind::Name(inner) => {
                if let (Ty::Held(Hold::Ref, _), false) = (&expr.ty, matches!(inner.ty, Ty::Held(..))) {
                    return self.reference(inner);
                }
                let sources = self.value(inner);
                self.keep(&expr.ty, sources)
            }
            ExprKind::Unary(_, inner) => {
                self.value(inner);
                Vec::new()
            }
            ExprKind::Binary(left, op, right) => {
                self.value(left);
                let before = self.ends.clone();
                self.value(right);
                if let BinaryOp::And | BinaryOp::Or = op {
                    // The right side may have had no events.
                    if self.ends != before {
                        self.ends.extend(before);
                    }
                }
                Vec::new()
            }
            ExprKind::Index(object, index) => {
                let sources = self.value(object);
                let held = self.hold(sources);
                self.value(index);
                let sources = self.release(held, span);
                self.keep(&expr.ty, sources)
            }
            ExprKind::Closure(closure) => {
                let mut held = Vec::new();
                let mut held_inside = Vec::new();
                for Capture { place, changes, .. } in &closure.captures {
                    // Without the loan of the variable itself
                    let mut inner = Vec::new();
                    let sources = if *changes && !place.ty.is_changing() {
                        self.change_place(place, &place.span)
                    } else {
                        let first = self.loans.len();
                        let sources = self.value(place);
                        inner = sources.iter().filter(|source| !matches!(source, Source::New(_))).cloned().collect();
                        let is_kept = !place.ty.is_changing();
                        self.loans[first..].iter_mut().for_each(|loan| loan.is_kept = is_kept);
                        sources
                    };
                    held.push(self.hold(sources));
                    held_inside.push(self.hold(inner));
                }
                let given = self.given(closure, span);
                let how = |id: LocalId, gives: fn(&Gives) -> &BTreeMap<LocalId, Given>| {
                    given.as_ref().map_or(Some(Given::Itself), |given| gives(given).get(&id).copied())
                };
                // It can put what it captured into something that it changes.
                for (index, Capture { place, changes, .. }) in closure.captures.iter().enumerate() {
                    if !*changes || place.ty.is_changing() || !self.env.is_borrowing(&place.ty) {
                        continue;
                    }
                    let others = closure.captures.iter().enumerate().filter(|(other, _)| *other != index);
                    let others = others.filter_map(|(other, capture)| match how(capture.id, |given| &given.stored)? {
                        Given::Itself => held[other],
                        Given::Inside => held_inside[other],
                    });
                    let others: Vec<_> = others.map(Source::HeldToRead).collect();
                    if let (Some(path), false) = (Path::of(place), others.is_empty()) {
                        self.extend(path.root, others, span);
                    }
                }
                let mut sources = Vec::new();
                for ((held, inside), Capture { id, .. }) in held.into_iter().zip(held_inside).zip(&closure.captures) {
                    if let [Source::Held(held)] = self.release(held, span)[..] {
                        match how(*id, |given| &given.result) {
                            Some(Given::Itself) => sources.push(Source::All(held)),
                            Some(Given::Inside) => sources.extend(inside.map(Source::All).into_iter().chain([Source::ForCalls(held)])),
                            None => sources.push(Source::ForCalls(held)),
                        }
                    }
                }
                self.captured(sources)
            }
            ExprKind::Convert(inner) => {
                self.value(inner);
                Vec::new()
            }
            ExprKind::Dyn(_)
            | ExprKind::OneOf(_)
            | ExprKind::Tuple(_)
            | ExprKind::List(_)
            | ExprKind::Variant(..) => {
                let items = expr.parts();
                self.parts(items.iter(), span)
            }
            ExprKind::Record(fields) => self.parts(fields.iter().map(|(_, value)| value), span),
            ExprKind::Call(callee, args) => {
                let sources = self.call(callee, args, expr);
                if expr.ty.is_unit() {
                    self.changed_parts(args);
                    // `text += "a"` is like an assignment.
                    let trait_ = match callee {
                        Callee::Func(id, _) => match &self.env.func(*id).owner {
                            Owner::Impl(id) => Some(self.env.impl_(*id).trait_.id),
                            _ => None,
                        },
                        Callee::TraitMember { trait_, .. } => Some(trait_.id),
                        Callee::Value(..) => None,
                    };
                    if let (Some((_, Expr { kind: ExprKind::Access(AccessOp::Mut, place), .. })), true) = (args.first(), trait_.map_or(false, |id| self.env.is_in_place(id))) {
                        self.assigned(place);
                    }
                }
                if expr.ty == Ty::Never {
                    self.ends.clear();
                }
                sources
            }
            ExprKind::Block(items) => self.block(items, expr),
            ExprKind::Let(id, value) => {
                let sources = self.value(value);
                let sources = match self.modes[*id] {
                    Mode::Mut => sources,
                    _ => self.keep(&self.locals[*id].ty, sources),
                };
                self.add(Event::Define(*id, sources));
                if let Some(permission) = &self.locals[*id].permission {
                    self.origins_of_variable(*id, permission, span);
                }
                Vec::new()
            }
            ExprKind::Destructure(pattern, value, otherwise) => {
                let sources = self.value(value);
                let held = self.hold(sources);
                if let Some(otherwise) = otherwise {
                    let before = self.ends.clone();
                    self.value(otherwise);
                    self.ends = before;
                }
                let mut variables = Vec::new();
                bound(pattern, &mut variables);
                for id in variables {
                    let sources = held.map(Source::Held).into_iter().collect();
                    let sources = match self.modes[id] {
                        Mode::Mut => sources,
                        _ => self.keep(&self.locals[id].ty, sources),
                    };
                    self.add(Event::Define(id, sources));
                }
                Vec::new()
            }
            ExprKind::Assign(target, value) => {
                self.assign(target, value, span);
                self.assigned(target);
                Vec::new()
            }
            ExprKind::Return(value) => {
                if let Some(value) = value {
                    let sources = self.value(value);
                    self.leave(sources, &last(&value).span);
                }
                self.ends.clear();
                Vec::new()
            }
            ExprKind::Yield(value) => {
                let sources = self.value(value);
                if self.env.is_borrowing(&value.ty) {
                    if let Some(id) = self.hold(sources) {
                        self.add(Event::Escape(id, Leaving::Result(None, None), last(value).span.clone()));
                    }
                }
                self.add_if_reached(Event::Pause(span.clone()));
                Vec::new()
            }
            ExprKind::If(condition, then, otherwise) => {
                self.value(condition);
                let before = self.ends.clone();
                let mut branches = Branches::new(self);
                branches.add(self, then);
                self.ends = before;
                if let Some(otherwise) = otherwise {
                    branches.add(self, otherwise);
                }
                branches.finish(self, expr)
            }
            ExprKind::Otherwise(first, second) => {
                let mut branches = Branches::new(self);
                self.leaving.push((self.inside.len(), Vec::new()));
                branches.add(self, first);
                self.ends = self.leaving.pop().expect("it was just added").1;
                branches.add(self, second);
                branches.finish(self, expr)
            }
            ExprKind::Loop(loop_, otherwise) => {
                let mut branches = Branches::new(self);
                self.loops.push(LoopEnds { outside: self.inside.len(), result: branches.result, any: false, ends: Vec::new() });
                self.value(loop_);
                let LoopEnds { any, mut ends, .. } = self.loops.pop().expect("it was just added");
                match otherwise {
                    Some(otherwise) => branches.add(self, otherwise),
                    None => branches.ends.append(&mut self.ends),
                }
                branches.any |= any;
                branches.ends.append(&mut ends);
                branches.finish(self, expr)
            }
            ExprKind::Break(value) => {
                let sources = value.as_ref().map(|value| self.value(value)).unwrap_or_default();
                let held = self.hold(sources);
                let LoopEnds { outside, result, .. } = *self.loops.last().expect("there is a loop around this");
                self.end_since(outside, span);
                let sources = self.release(held, span);
                let any = !sources.is_empty();
                self.add_if_reached(Event::Define(result, sources));
                let mut ends = std::mem::take(&mut self.ends);
                let loop_ = self.loops.last_mut().expect("there is a loop around this");
                loop_.any |= any;
                loop_.ends.append(&mut ends);
                Vec::new()
            }
            ExprKind::PerField { body, .. } => self.value(body),
            ExprKind::Build { field, value, .. } => {
                let done = self.ends.clone();
                // What one round gives is still there in the next one, so look at two of them.
                let held: Vec<_> = (0..2).map(|_| {
                    self.add(Event::Define(*field, Vec::new()));
                    self.inside.push(*field);
                    let sources = self.value(value);
                    let held = self.hold(sources);
                    self.inside.pop();
                    self.end(*field, span);
                    held
                }).collect();
                // Or there is nothing to go through.
                self.ends.extend(done);
                held.into_iter().flat_map(|held| self.release(held, span)).collect()
            }
            ExprKind::Round(body) => {
                self.rounds.push((self.inside.len(), Vec::new()));
                self.value(body);
                self.ends.extend(self.rounds.pop().expect("it was just added").1);
                Vec::new()
            }
            ExprKind::Continue => {
                let (outside, mut ends) = self.rounds.pop().expect("there is a loop around this");
                self.end_since(outside, span);
                ends.append(&mut self.ends);
                self.rounds.push((outside, ends));
                Vec::new()
            }
            ExprKind::Leave => {
                let (outside, mut ends) = self.leaving.pop().expect("there is an `Otherwise` around this");
                self.end_since(outside, span);
                ends.append(&mut self.ends);
                self.leaving.push((outside, ends));
                Vec::new()
            }
            ExprKind::While(condition, body) => {
                let start = self.add(Event::Join);
                self.value(condition);
                let done = self.ends.clone();
                self.value(body);
                self.repeat(start);
                self.ends = done;
                if expr.ty == Ty::Never {
                    self.ends.clear();
                }
                Vec::new()
            }
            ExprKind::For(id, values, body) => {
                let mut sources = self.value(values);
                // An `Array` can be copyable, but the loop still looks at the variable itself.
                let is_array = Infer::new(self.env, &[]).as_array(&values.ty).is_some();
                if let (Some(path), true) = (Path::of(values), is_array && sources.is_empty()) {
                    sources = self.borrow(&path, values, false, &values.span);
                }
                // What is looped over stays borrowed until the loop is done.
                let held = self.hold(sources);
                let start = self.add(Event::Join);
                let sources = self.release(held, &values.span);
                let done = self.ends.clone();
                let sources = match self.modes[*id] {
                    Mode::Mut => sources,
                    _ => self.keep(&self.locals[*id].ty, sources),
                };
                self.add(Event::Define(*id, sources));
                self.inside.push(*id);
                self.value(body);
                self.inside.pop();
                self.end(*id, span);
                self.repeat(start);
                self.ends = done;
                Vec::new()
            }
            ExprKind::Match(value, arms) => self.match_(value, arms, expr),
        }
    }

    /// Something in this function gets another value, and somebody has to look at that.
    fn assigned(&mut self, target: &Expr) {
        let Some(Path { root, fields }) = Path::of(target) else { return };
        // What the loop goes through changes with a `mut`, and a `Cleanup` does something when it is released.
        let local = &self.locals[root];
        let is_param = local.is_param && !local.is_captured;
        if (is_param || local.item.is_some() || local.copy_of.is_some() && !fields.is_empty()) && self.modes[root] != Mode::Mut && !self.env.is_cleaning(&local.ty) {
            self.add(Event::Assigned(root, target.span.clone()));
        }
    }

    /// Without `match x.mut`, a part that changes is taken out of `x`. If a call only does that, somebody has to look at the part.
    fn changed_parts(&mut self, args: &[(usize, Expr)]) {
        for (_, arg) in args {
            let ExprKind::Access(AccessOp::Mut, place) = &arg.kind else { continue };
            let Some(Path { root, .. }) = Path::of(place) else { continue };
            if self.locals[root].part_of.is_some() && self.modes[root] == Mode::Owned && !self.env.is_cleaning(&self.locals[root].ty) {
                self.add(Event::Changed(root, place.span.clone()));
            }
        }
    }

    fn repeat(&mut self, start: NodeId) {
        for end in std::mem::take(&mut self.ends) {
            self.nodes[end].next.push(start);
        }
    }

    /// `x.ref`, or an `x` where a `ref T` is expected.
    fn reference(&mut self, place: &Expr) -> Vec<Source> {
        let Some(path) = Path::of(place) else { return self.value(place) };
        self.indices(place);
        self.add(Event::Access(path.clone(), Access::Read, place.span.clone()));
        self.add(Event::Use(path.root, place.span.clone()));
        self.borrow(&path, place, false, &place.span)
    }

    fn parts<'e>(&mut self, parts: impl Iterator<Item = &'e Expr>, span: &Span) -> Vec<Source> {
        let mut held = Vec::new();
        for part in parts {
            let sources = self.value(part);
            held.push(self.hold(sources));
        }
        held.into_iter().flat_map(|held| self.release(held, span)).collect()
    }

    fn call(&mut self, callee: &Callee, args: &[(usize, Expr)], expr: &Expr) -> Vec<Source> {
        let env = self.env;
        let span = &expr.span;
        let mut is_unknown = false;
        let (params, permission, origins): (&[ParamDef], _, Option<Vec<usize>>) = match callee {
            Callee::Func(id, _) => {
                let func = env.func(*id);
                let position = |place: &crate::ast::Place| {
                    func.params.iter().position(|param| param.name.as_ref() == Some(&place.root))
                };
                let origins = func.origins.as_ref();
                let mut origins = origins.map(|origins| origins.iter().filter_map(position).collect());
                if origins.is_none() {
                    origins = self.possible_origins(func);
                    is_unknown = origins.is_some();
                }
                (&func.params, &func.result_permission, origins)
            }
            Callee::TraitMember { trait_, member, .. } => {
                let member = &env.trait_(trait_.id).members[*member];
                let position = |place: &crate::ast::Place| {
                    member.params.iter().position(|param| param.name.as_ref() == Some(&place.root))
                };
                let origins = member.origins.as_ref().map(|origins| origins.iter().filter_map(position).collect());
                (&member.params, &member.result_permission, origins)
            }
            Callee::Value(..) => (&[], &None, None),
        };
        // What a function captured can be in its result. One that changes something is only used once
        // the call starts, so its arguments can use it too.
        let changing = match callee {
            Callee::Value(function, _) if function.ty.is_changing() => Path::of(function),
            _ => None,
        };
        let function = match callee {
            Callee::Value(function, _) if changing.is_none() => {
                let sources = self.value(function);
                self.hold(sources)
            }
            _ => None,
        };
        let value_params = match callee {
            Callee::Value(_, shape) => shape.function_params(),
            _ => &[],
        };
        let is_mut = |index: usize| {
            if value_params.get(index).map_or(false, |ty| ty.as_param().1) {
                return true;
            }
            let permission = params.get(index).and_then(|param| param.permission.as_ref());
            permission.map_or(false, |permission| permission.kind == PermissionKind::Mut)
        };
        // Arguments that are changed are only looked up when the call starts.
        let (changed, read): (Vec<_>, Vec<_>) = args.iter().partition(|(index, _)| is_mut(*index));
        let mut held: Vec<(usize, Option<LocalId>)> = Vec::new();
        for (index, arg) in read.into_iter().chain(changed.iter().copied()) {
            // A `ref` in the result can lead to this, and then it is not enough that the function got a copy.
            let is_source = origins.as_ref().map_or(true, |origins| origins.contains(index));
            let sources = match env.is_referring(&expr.ty) && is_source && !is_mut(*index) && !self.moves.contains(&(arg as *const Expr)) {
                true => self.reference(arg),
                false => self.value(arg),
            };
            held.push((*index, self.hold(sources)));
        }
        for held in held.iter().map(|(_, held)| *held).chain([function]) {
            self.release(held, span);
        }
        if let (Some(path), Callee::Value(function, _)) = (&changing, callee) {
            self.add(Event::Access(path.clone(), Access::Change, function.span.clone()));
            self.add(Event::Use(path.root, function.span.clone()));
        }
        if let Callee::Value(callee, shape) = callee {
            // It can keep its arguments in what it changes, if they are a `ref`.
            let stored = args.iter().zip(&held).filter(|((_, arg), _)| env.is_borrowing(&arg.ty));
            let stored: Vec<_> = stored.filter_map(|(_, (_, held))| held.map(Source::HeldToRead)).collect();
            if let Some(target) = changing.as_ref().map(|path| path.root).or(function) {
                if callee.ty.is_changing() {
                    self.keep_in(target, callee, shape, stored, span);
                }
            }
        }
        // It can also call the functions that it gets with everything else that it gets.
        for (index, arg) in args {
            let others = held.iter().filter(|(other, _)| other != index);
            let others: Vec<_> = others.filter_map(|(_, held)| held.map(Source::HeldToRead)).collect();
            let own = held.iter().find(|(other, _)| other == index).and_then(|(_, held)| *held);
            if let (true, Some(own)) = (arg.ty.is_changing(), own) {
                self.keep_in(own, arg, &arg.ty, others, span);
            }
        }
        // The function can put anything that it gets into something that it changes.
        for (index, arg) in changed {
            if !env.is_borrowing(&arg.ty) {
                continue;
            }
            let others = held.iter().filter(|(other, _)| other != index);
            let mut others: Vec<_> = others
                .filter_map(|(other, held)| {
                    let (_, arg) = args.iter().find(|(index, _)| index == other)?;
                    if arg.ty.is_changing() {
                        // It cannot be stored, but what it gives can.
                        return held.map(Source::ResultOf);
                    }
                    // A function that uses such a value has a copy of it, also if it could change it here.
                    let is_copied = copyable(env, &arg.ty) && !env.is_borrowing(&arg.ty);
                    held.filter(|_| !is_copied).map(Source::All)
                })
                .collect();
            // Also what a function value captured.
            others.extend(function.map(Source::HeldToRead));
            if others.is_empty() {
                continue;
            }
            let path = if let ExprKind::Access(_, place) = &arg.kind { Path::of(place) } else { None };
            let own = held.iter().find(|(other, _)| other == index).and_then(|(_, held)| *held);
            match (path, own) {
                (Some(path), _) => self.extend(path.root, others, span),
                // What a call lends, as in `lists.mut.at(key, []).mut.push(x)`. The solver finds out where that is.
                (None, Some(own)) => drop(self.add(Event::Extend(own, others, span.clone()))),
                (None, None) => {}
            }
        }
        let gives_borrowed = permission.as_ref().map(|permission| permission.kind);
        let inside = match callee {
            Callee::Func(id, _) => Inside::of_func(env, env.func(*id)),
            Callee::TraitMember { trait_, member, .. } => {
                Inside::of_member(env, trait_.id, &env.trait_(trait_.id).members[*member])
            }
            Callee::Value(..) => None,
        };
        // What the variable holds, without a loan of the variable. Loans of what can be changed are such ones as well.
        let is_inside = |index: usize| {
            let (_, arg) = args.iter().find(|(other, _)| *other == index)?;
            // A value that moves has no loan of the variable, which can get another one in the meantime.
            let moves = self.moves.contains(&(arg as *const Expr));
            if !inside.as_ref()?.params.contains(&index) || matches!(arg.ty, Ty::Held(..)) || moves {
                return None;
            }
            let place = match &arg.kind {
                ExprKind::Access(AccessOp::Mut, place) => place,
                _ => arg,
            };
            Path::of(place).map(|path| Source::HeldToRead(path.root))
        };
        // These cannot be in the result.
        let is_value = matches!(callee, Callee::Value(..));
        let changing_args: Vec<usize> = args
            .iter()
            .filter(|(index, arg)| arg.ty.is_changing() || is_value && is_mut(*index))
            .map(|(index, _)| *index)
            .collect();
        let from: Vec<_> = held
            .iter()
            .filter(|(index, _)| origins.as_ref().map_or(true, |origins| origins.contains(index)))
            .filter_map(|(index, held)| {
                // The function does not know the type of its result, so it is not one of the functions that it got.
                let param = params.get(*index).map(|param| param.ty.unheld());
                Some(match param {
                    _ if is_inside(*index).is_some() => is_inside(*index)?,
                    Some(Ty::Func(..) | Ty::Own(_) | Ty::Param(Param { is_function: true, .. })) if is_unknown => Source::ResultOf((*held)?),
                    _ if changing_args.contains(index) => Source::HeldToRead((*held)?),
                    _ => Source::All((*held)?),
                })
            })
            .chain(function.or(changing.map(|path| path.root)).map(Source::ResultOf))
            .collect();
        // Functions in the result can use all arguments, unless it only has a `ref` to something that was there before. It was not, if the
        // function could put it there.
        let declared = match callee {
            Callee::Func(id, _) => Some(&env.func(*id).result),
            Callee::TraitMember { trait_, member, .. } => Some(&env.trait_(trait_.id).members[*member].result),
            Callee::Value(..) => None,
        };
        // Without functions as arguments, or a trait that has some, all that a generic function has of a type parameter was there before too.
        let is_passed_on = is_unknown && !params.iter().any(|param| env.is_borrowing(&param.ty));
        let is_reference = borrows(permission) || is_passed_on || declared.map_or(false, |ty| only_refers(env, ty));
        let is_new = !is_reference || is_value || args.iter().any(|(index, arg)| is_mut(*index) && env.is_borrowing(&arg.ty));
        let from = if is_new && env.is_borrowing(&expr.ty) { self.captured(from) } else { from };
        match gives_borrowed {
            Some(PermissionKind::Mut) => from,
            Some(PermissionKind::Ref) => self.keep(&expr.ty, from),
            _ if env.is_borrowing(&expr.ty) => from,
            _ => Vec::new(),
        }
    }

    /// The captured variables that a function can have borrowed from in its result. `None` if that is not
    /// known, so that it can be all of them.
    fn given(&self, closure: &Closure, span: &Span) -> Option<Gives> {
        let keeps = |capture: &Capture| capture.changes && self.env.is_borrowing(&capture.place.ty);
        let keeps = closure.captures.iter().any(keeps);
        let gives = self.env.is_borrowing(&closure.result);
        if !gives && !keeps {
            return Some(Gives::default());
        }
        let captured = self.found.captured.get(&(closure as *const _))?;
        let func = signature(closure, span);
        let found = permissions::check(self.env, Some(&func), &closure.body, captured);
        if !found.errors.is_empty() {
            return None;
        }
        let Some(solver) = solver(self.env, Some(&func), &closure.body, &found) else {
            return Some(Gives::default());
        };
        let mut found = solver.given();
        // One call can put something there, and a later one can give it.
        if gives && keeps {
            for (id, how) in &found.stored {
                let known = found.result.entry(*id).or_insert(*how);
                *known = (*known).max(*how);
            }
        }
        Some(found)
    }

    /// With `(self: Screen, compute: () -> T) -> T`, the function does not know what a `T` is. So everything
    /// that is borrowed in its result comes from `compute`.
    fn possible_origins(&self, func: &FuncDef) -> Option<Vec<usize>> {
        if func.result_permission.is_some() || self.env.is_borrowing(&func.result) || lends_to_result(&func.params, &func.generics, &func.result) {
            return None;
        }
        let mentioned = |ty: &Ty| {
            let mut found = BTreeSet::new();
            ty.any(&mut |ty| {
                if let Ty::Param(param) = ty {
                    found.insert(param.index);
                }
                false
            });
            found
        };
        // A `(A) -> T` can also make it from an `A`.
        let mut sources = mentioned(&func.result);
        // What a function takes and gives is in its bound.
        let with_bound = |ty: &Ty| {
            let mut found = mentioned(ty);
            if let Ty::Param(Param { index, is_function: true, .. }) = ty.unheld() {
                found.extend(func.generics[*index].bound.ty.iter().flat_map(|ty| mentioned(ty)));
            }
            found
        };
        let params: Vec<_> = func.params.iter().map(|param| with_bound(&param.ty)).collect();
        for _ in 0..func.generics.len() {
            for param in &params {
                if !param.is_disjoint(&sources) {
                    sources.extend(param);
                }
            }
        }
        // A trait can have functions that make one from anything, also that of another parameter, as with
        // `for I: Iterate[T], T: type`.
        let is_bound = |(index, param): (usize, &GenericParam)| {
            let bound = &param.bound;
            let mut types = bound.ty.iter().chain(bound.traits.iter().flat_map(|trait_| &trait_.args));
            let has_bound = bound.ty.is_some() || !bound.traits.is_empty();
            has_bound && (sources.contains(&index) || types.any(|ty| !mentioned(ty).is_disjoint(&sources)))
        };
        if func.generics.iter().enumerate().filter(|(_, param)| !param.is_function()).any(is_bound) {
            return None;
        }
        let gives = |index: &usize| !params[*index].is_disjoint(&sources);
        Some((0..params.len()).filter(gives).collect())
    }

    /// A function can put something with loans into what it changes. `held` holds its own loans.
    fn keep_in(&mut self, held: LocalId, function: &Expr, shape: &Ty, sources: Vec<Source>, span: &Span) {
        // For a type parameter, it could be anything.
        let is_any = matches!(shape.unheld(), Ty::Param(_));
        let params = shape.function_params();
        // Other parameters are only lent for the call, which was checked where it was made.
        if sources.is_empty() || !is_any && !params.iter().any(|ty| self.env.is_borrowing(ty)) {
            return;
        }
        self.add(Event::Keep(held, sources.clone()));
        if Path::of(unconverted(function)).map_or(false, |path| self.locals[path.root].is_param) {
            if let Some(id) = self.hold(sources) {
                self.add(Event::Escape(id, Leaving::Store, span.clone()));
            }
        }
    }

    /// Something with loans is stored in a variable, or in what it points at.
    fn extend(&mut self, root: LocalId, sources: Vec<Source>, span: &Span) {
        let belongs_to_caller = self.locals[root].is_param && self.modes[root] == Mode::Mut;
        self.add(Event::Extend(root, sources.clone(), span.clone()));
        if belongs_to_caller || self.is_pointer(root) {
            if let Some(id) = self.hold(sources) {
                if belongs_to_caller {
                    self.add(Event::Escape(id, Leaving::Store, span.clone()));
                }
            }
        }
    }

    fn assign(&mut self, target: &Expr, value: &Expr, span: &Span) {
        let sources = self.value(value);
        let sources = self.keep(&target.ty, sources);
        let Some(path) = Path::of(target) else {
            let value = self.hold(sources);
            let lent = self.lent(target);
            let place = self.hold(lent);
            let sources = self.release(value, span);
            self.release(place, &target.span);
            if let (Some(place), false) = (place, sources.is_empty()) {
                self.add(Event::Extend(place, sources, span.clone()));
            }
            return;
        };
        self.indices(target);
        self.add(Event::Access(path.clone(), Access::Change, target.span.clone()));
        if path.fields.is_empty() && self.modes[path.root] != Mode::Mut {
            self.add(Event::Define(path.root, sources));
            return;
        }
        self.add(Event::Use(path.root, target.span.clone()));
        if !sources.is_empty() {
            self.extend(path.root, sources, span);
        }
    }

    /// `let x: ref[a] T` promises where `x` is borrowed from.
    fn origins_of_variable(&mut self, id: LocalId, permission: &crate::ast::Permission, span: &Span) {
        if permission.origins.is_empty() {
            return;
        }
        // Later variables with the same name are not meant, so look at the ones before.
        let find = |name: &str| (0..id).rev().find(|other| self.locals[*other].name == name);
        let paths: Vec<Path> = permission
            .origins
            .iter()
            .filter_map(|(place, _)| Some(Path { root: find(&place.root)?, fields: place.fields.clone() }))
            .collect();
        self.add(Event::Escape(id, Leaving::Variable(paths), span.clone()));
    }

    fn block(&mut self, items: &[Expr], expr: &Expr) -> Vec<Source> {
        let mut sources = Vec::new();
        let outside = self.inside.len();
        for (index, item) in items.iter().enumerate() {
            let found = self.value(item);
            self.inside.extend(declared(item));
            if index + 1 == items.len() && !expr.ty.is_unit() && expr.ty != Ty::Never {
                sources = found;
            }
        }
        let held = self.hold(sources);
        self.end_since(outside, &expr.span);
        self.inside.truncate(outside);
        self.release(held, &expr.span)
    }

    /// All variables but the first ones go out of scope here.
    fn end_since(&mut self, outside: usize, span: &Span) {
        for id in self.inside[outside..].to_vec() {
            self.end(id, span);
        }
    }

    /// A variable goes out of scope. What a pointer points at does not end with it.
    fn end(&mut self, id: LocalId, span: &Span) {
        if self.is_pointer(id) {
            return;
        }
        self.add(Event::Access(Path { root: id, fields: Vec::new() }, Access::End, span.clone()));
    }

    fn match_(&mut self, value: &Expr, arms: &[(Pattern, Expr)], expr: &Expr) -> Vec<Source> {
        let place = unconverted(value);
        let path = Path::of(place);
        let sources = match &path {
            Some(path) => {
                self.indices(place);
                self.add(Event::Access(path.clone(), Access::Read, place.span.clone()));
                self.add(Event::Use(path.root, place.span.clone()));
                Vec::new()
            }
            None => self.value(value),
        };
        let is_mut = matches!(value.kind, ExprKind::Access(AccessOp::Mut, _));
        // The loans of a new value stay with the variables of the pattern.
        let held = self.hold(sources);
        let before = self.ends.clone();
        let mut branches = Branches::new(self);
        for (pattern, body) in arms {
            self.ends = before.clone();
            let mut variables = Vec::new();
            bound(pattern, &mut variables);
            let taken = path.is_some() && takes(pattern, body, self.moves);
            if let (Some(path), true) = (&path, taken) {
                self.add(Event::Access(path.clone(), Access::Move, place.span.clone()));
            }
            for id in &variables {
                let ty = &self.locals[*id].ty;
                let borrows = self.env.is_borrowing(ty);
                let sources = match (&path, held) {
                    (_, Some(held)) if is_mut || self.modes[*id] == Mode::Mut => vec![Source::Held(held)],
                    (None, Some(held)) => self.keep(ty, vec![Source::Held(held)]),
                    (None, None) => Vec::new(),
                    (Some(path), _) if !taken && self.modes[*id] == Mode::Borrowed => {
                        self.borrow(path, place, false, &place.span)
                    }
                    (Some(path), _) if borrows => vec![Source::Held(path.root)],
                    (Some(_), _) => Vec::new(),
                };
                self.add(Event::Define(*id, sources));
            }
            let outside = self.inside.len();
            self.inside.extend(&variables);
            branches.add_ending(self, body, &variables);
            self.inside.truncate(outside);
        }
        branches.finish(self, expr)
    }
}

/// Whether functions can only be behind a `ref` in it, as in `Option[ref T]`.
fn only_refers(env: &Env, ty: &Ty) -> bool {
    match ty {
        Ty::Held(Hold::Ref, _) => true,
        Ty::Named(id, args) => !env.borrowing.contains(id) && args.iter().all(|ty| only_refers(env, ty)),
        Ty::Tuple(parts) => parts.iter().all(|ty| only_refers(env, ty)),
        Ty::Prim(_) => true,
        _ => false,
    }
}

/// Collects what the branches of an `if` or `match` give.
struct Branches {
    result: LocalId,
    ends: Vec<NodeId>,
    any: bool,
}

impl Branches {
    fn new(builder: &mut Builder) -> Self {
        builder.count += 1;
        Branches { result: builder.count - 1, ends: Vec::new(), any: false }
    }

    fn add(&mut self, builder: &mut Builder, body: &Expr) {
        self.add_ending(builder, body, &[]);
    }

    /// `variables` go out of scope with the branch.
    fn add_ending(&mut self, builder: &mut Builder, body: &Expr, variables: &[LocalId]) {
        let sources = builder.value(body);
        self.any |= !sources.is_empty();
        builder.add_if_reached(Event::Define(self.result, sources));
        for id in variables {
            if !builder.ends.is_empty() {
                builder.end(*id, &body.span);
            }
        }
        self.ends.append(&mut builder.ends);
    }

    fn finish(mut self, builder: &mut Builder, expr: &Expr) -> Vec<Source> {
        // Without `else`, control can also come from before.
        builder.ends.append(&mut self.ends);
        let keeps = self.any && !expr.ty.is_unit();
        builder.release(Some(self.result).filter(|_| keeps && !builder.ends.is_empty()), &expr.span)
    }
}

impl<'a> Builder<'a> {
    fn add_if_reached(&mut self, event: Event) {
        if !self.ends.is_empty() {
            self.add(event);
        }
    }
}

pub fn bound(pattern: &Pattern, found: &mut Vec<LocalId>) {
    match pattern {
        Pattern::Any | Pattern::Is(_) | Pattern::Or(_) => {}
        Pattern::Bind(id) => found.push(*id),
        Pattern::Each { variant, is_first, values, .. } => {
            found.extend(Some(*variant).filter(|_| *is_first));
            found.extend(values);
        }
        Pattern::Held(_, inner) | Pattern::Part(_, inner) | Pattern::Several { inner, .. } => bound(inner, found),
        Pattern::Variant { values, .. } | Pattern::Tuple(values) => {
            values.iter().for_each(|value| bound(value, found))
        }
        Pattern::Fields { fields, .. } => fields.iter().for_each(|(_, value)| bound(value, found)),
    }
}

/// Whether an arm moves or changes a variable of its pattern, which takes it out of the whole.
pub fn takes(pattern: &Pattern, body: &Expr, moves: &HashSet<*const Expr>) -> bool {
    fn moved(pattern: &Pattern, expr: &Expr, moves: &HashSet<*const Expr>) -> bool {
        let is_part = || Path::of(expr).map_or(false, |path| binds(pattern, path.root));
        if moves.contains(&(expr as *const Expr)) && is_part() {
            return true;
        }
        let mut found = false;
        expr.children(&mut |child| found |= moved(pattern, child, moves));
        found
    }
    changed_part(pattern, body).is_some() || moved(pattern, body, moves)
}

struct Solver<'a> {
    env: &'a Env,
    func: Option<&'a FuncDef>,
    locals: &'a [Local],
    nodes: Vec<Node>,
    loans: Vec<Loan>,
    /// The variables whose values can have something borrowed in them.
    can_hold: Vec<bool>,
    /// The function has no name.
    is_closure: bool,
}

impl<'a> Solver<'a> {
    fn solve(self) -> Vec<Diagnostic> {
        let held = self.forward();
        let live = self.used();
        // The body of a `const for` can be there several times, and the next round can use what this one changes.
        let used: HashSet<(usize, usize)> = self.nodes.iter().enumerate().filter_map(|(id, node)| match &node.event {
            Event::Assigned(local, span) | Event::Changed(local, span) if live[id].contains(local) => Some((span.start, span.end)),
            _ => None,
        }).collect();
        let is_used = |span: &Span| used.contains(&(span.start, span.end));
        let mut errors: Vec<Diagnostic> = Vec::new();
        for (id, node) in self.nodes.iter().enumerate() {
            let Some(held) = &held[id] else { continue };
            let error = match &node.event {
                Event::Access(path, access, span) => {
                    self.conflict(held, &live[id], path, *access).map(|(loan, holder)| {
                        self.explain(id, path, *access, span, loan, holder)
                    })
                }
                Event::Escape(holder, leaving, span) => {
                    let loans = held.get(holder).into_iter().flatten().map(|held| &self.loans[held.loan]);
                    let outside = loans.clone().find(|loan| !self.may_leave(loan, leaving));
                    outside.map(|loan| self.explain_leaving(loan, leaving, span))
                }
                Event::Pause(span) => {
                    let loans = &self.loans;
                    let used = held.iter().filter(|(holder, _)| live[id].contains(holder));
                    let mut used = used.flat_map(|(holder, held)| held.iter().map(move |held| (*holder, &loans[held.loan])));
                    let found = used.find(|(_, loan)| loan.is_mut);
                    found.map(|(holder, loan)| self.explain_pause(id, holder, loan, span))
                }
                // Something is stored in what belongs to the caller, through another variable or a call. Without one, there is an `Escape`.
                Event::Extend(holder, sources, span) => {
                    let belongs_to_caller = |id: &LocalId| self.locals.get(*id).map_or(false, |local| local.is_param && local.holding == Holding::Pointer);
                    let is_stored = !belongs_to_caller(holder) && self.targets(held, *holder).iter().any(belongs_to_caller);
                    let loans = if is_stored { self.resolve(held, sources) } else { BTreeSet::new() };
                    let outside = loans.iter().map(|held| &self.loans[held.loan]).find(|loan| !self.may_leave(loan, &Leaving::Store));
                    outside.map(|loan| self.explain_leaving(loan, &Leaving::Store, span))
                }
                Event::Assigned(item, span) if !live[id].contains(item) && !is_used(span) => {
                    let local = &self.locals[*item];
                    let Local { name, item, copy_of, .. } = local;
                    let advice = match item.as_deref().or(copy_of.as_deref()) {
                        Some(advice) => advice.to_string(),
                        None => self.advice_for_param(local),
                    };
                    Some(Diagnostic::new(format!("this has no effect, because nothing uses `{}` after it{}", name, advice), span.clone()))
                }
                Event::Changed(part, span) if !live[id].contains(part) && !is_used(span) => {
                    let Local { name, item, .. } = &self.locals[*part];
                    let advice = item.as_deref().unwrap_or_default();
                    Some(Diagnostic::new(format!("this change is lost, because nothing uses `{}` after it{}", name, advice), span.clone()))
                }
                _ => None,
            };
            errors.extend(error.filter(|error| {
                !errors.iter().any(|other| other.message == error.message && other.span == error.span)
            }));
        }
        // What leaves the function is also used after its end. Once is enough.
        let others = errors.iter().filter(|error| error.label.is_none());
        let places = others.flat_map(|error| error.notes.iter().map(|note| &note.span).chain([&error.span]));
        let leaving: Vec<Span> = places.cloned().collect();
        errors.retain(|error| error.label.is_none() || !leaving.contains(&error.span));
        errors
    }

    /// How to change what the caller has.
    fn advice_for_param(&self, local: &Local) -> String {
        match self.func.map(|func| &func.owner) {
            // The trait, or whoever takes the function, decides about the others.
            Some(Owner::Module | Owner::Type(_)) if !self.is_closure => {
                format!(". To change the one of the caller, write `{}: mut {}`", local.name, self.env.show(local.ty.unheld()))
            }
            _ => ". It only belongs to this function, and not to the caller".to_string(),
        }
    }

    /// The captured variables that the result can have borrowed from.
    fn given(&self) -> Gives {
        let held = self.forward();
        let mut found = Gives::default();
        for (id, node) in self.nodes.iter().enumerate() {
            let Some(held) = &held[id] else { continue };
            let (loans, all) = match &node.event {
                Event::Escape(holder, Leaving::Result(..), _) => (held.get(holder).cloned().unwrap_or_default(), &mut found.result),
                // Whatever is put anywhere, since it is not always known what a pointer points at.
                Event::Extend(_, sources, _) | Event::Keep(_, sources) => (self.resolve(held, sources), &mut found.stored),
                _ => continue,
            };
            for loan in loans.iter().map(|held| &self.loans[held.loan]) {
                let how = if loan.is_outside { Given::Inside } else { Given::Itself };
                let known = all.entry(loan.path.root).or_insert(how);
                *known = how.max(*known);
            }
        }
        found
    }

    /// The loans that variables hold when each event starts. `None` if it never does.
    fn forward(&self) -> Vec<Option<Held>> {
        let needed = self.needed();
        let mut before: Vec<Option<Held>> = vec![None; self.nodes.len()];
        before[0] = Some(Rc::default());
        let mut work = vec![0];
        while let Some(id) = work.pop() {
            let state = before[id].clone().expect("only events that are reached are in the list");
            let mut after = self.apply(&self.nodes[id].event, state);
            for (temporary, _) in self.temporaries(&self.nodes[id].event) {
                if !needed[id].contains(&temporary) && after.contains_key(&temporary) {
                    Rc::make_mut(&mut after).remove(&temporary);
                }
            }
            for next in &self.nodes[id].next {
                let changed = match &mut before[*next] {
                    None => {
                        before[*next] = Some(after.clone());
                        true
                    }
                    Some(known) if Rc::ptr_eq(known, &after) => false,
                    Some(known) => {
                        let is_new = |(id, loans): (&LocalId, &BTreeSet<HeldLoan>)| {
                            known.get(id).map_or(!loans.is_empty(), |known| !loans.is_subset(known))
                        };
                        let grows = after.iter().any(is_new);
                        if grows {
                            let known = Rc::make_mut(known);
                            for (id, loans) in after.iter() {
                                known.entry(*id).or_default().extend(loans);
                            }
                        }
                        grows
                    }
                };
                if changed {
                    work.push(*next);
                }
            }
        }
        before
    }

    /// The loans that these stand for.
    fn resolve(&self, state: &Held, sources: &[Source]) -> BTreeSet<HeldLoan> {
        let mut loans = BTreeSet::new();
        for source in sources {
            let held = |id: &LocalId| state.get(id).into_iter().flatten().copied();
            let marked = |is_for_calls: bool| move |held: HeldLoan| HeldLoan { is_for_calls, ..held };
            let is_to_read = |held: &HeldLoan| !self.loans[held.loan].is_mut;
            match source {
                Source::New(loan) => {
                    // What a parameter refers to can be used by a function in it.
                    let is_captured = self.loans[*loan].is_outside;
                    loans.insert(HeldLoan { loan: *loan, is_for_calls: false, is_captured });
                }
                Source::Held(id) => loans.extend(held(id)),
                Source::All(id) => loans.extend(held(id).map(marked(false))),
                Source::ForCalls(id) => loans.extend(held(id).map(marked(true))),
                Source::HeldToRead(id) => loans.extend(held(id).filter(is_to_read).map(marked(false))),
                Source::ResultOf(id) => {
                    loans.extend(held(id).filter(is_to_read).filter(|held| !held.is_for_calls));
                }
                Source::Copied(id) => loans.extend(held(id).filter(|held| held.is_captured)),
            }
        }
        loans
    }

    /// A variable, and everything that it can change if it is a pointer
    fn targets(&self, state: &Held, id: LocalId) -> Vec<LocalId> {
        let mut targets = vec![id];
        let mut index = 0;
        while let Some(target) = targets.get(index).copied() {
            index += 1;
            for loan in state.get(&target).into_iter().flatten().map(|held| &self.loans[held.loan]) {
                if loan.is_mut && !targets.contains(&loan.path.root) {
                    targets.push(loan.path.root);
                }
            }
        }
        targets
    }

    fn apply(&self, event: &Event, mut state: Held) -> Held {
        match event {
            Event::Define(id, sources) => {
                let loans = self.resolve(&state, sources);
                if loans.is_empty() && !state.contains_key(id) {
                    return state;
                }
                Rc::make_mut(&mut state).insert(*id, loans);
            }
            Event::Capture(id) => {
                if state.get(id).map_or(false, |loans| loans.iter().any(|held| !held.is_captured)) {
                    let loans = state[id].iter().copied().map(HeldLoan::captured).collect();
                    Rc::make_mut(&mut state).insert(*id, loans);
                }
            }
            Event::Extend(id, sources, _) => {
                let loans: BTreeSet<_> = self.resolve(&state, sources).into_iter().map(HeldLoan::captured).collect();
                let targets = self.targets(&state, *id);
                let state = Rc::make_mut(&mut state);
                for target in targets {
                    state.entry(target).or_default().extend(&loans);
                }
            }
            Event::Keep(id, sources) => {
                let loans: BTreeSet<_> = self.resolve(&state, sources).into_iter().map(HeldLoan::captured).collect();
                let mut found = vec![*id];
                let mut index = 0;
                while let Some(target) = found.get(index).copied() {
                    index += 1;
                    for loan in state.get(&target).into_iter().flatten().map(|held| &self.loans[held.loan]) {
                        if loan.is_mut && !found.contains(&loan.path.root) {
                            found.push(loan.path.root);
                        }
                    }
                }
                let changes = |id: &LocalId| {
                    self.can_hold.get(*id).map_or(false, |can| *can) && !self.locals[*id].ty.is_changing()
                };
                if !loans.is_empty() && found.iter().any(changes) {
                    let state = Rc::make_mut(&mut state);
                    for target in found {
                        state.entry(target).or_default().extend(&loans);
                    }
                }
            }
            _ => {}
        }
        state
    }

    /// The values in between that an event mentions, and whether it gives them their loans.
    fn temporaries(&self, event: &Event) -> Vec<(LocalId, bool)> {
        let sources = |sources: &[Source]| -> Vec<(LocalId, bool)> {
            let held = |source: &Source| match source {
                Source::New(_) => None,
                Source::Held(id)
                | Source::HeldToRead(id)
                | Source::All(id)
                | Source::ForCalls(id)
                | Source::ResultOf(id)
                | Source::Copied(id) => Some((*id, false)),
            };
            sources.iter().filter_map(held).collect()
        };
        let mut found = match event {
            Event::Join | Event::Pause(_) | Event::Access(..) | Event::Assigned(..) | Event::Changed(..) => Vec::new(),
            Event::Use(id, _) | Event::Escape(id, ..) | Event::Capture(id) => vec![(*id, false)],
            Event::Define(id, from) => [vec![(*id, true)], sources(from)].concat(),
            Event::Extend(id, from, _) | Event::Keep(id, from) => [vec![(*id, false)], sources(from)].concat(),
        };
        found.retain(|(id, _)| *id >= self.locals.len());
        found
    }

    /// Those that a later event mentions, after each event. The others do not have to be remembered.
    fn needed(&self) -> Vec<Rc<BTreeSet<LocalId>>> {
        self.backward(&|event, live| {
            let mentioned = self.temporaries(event);
            // The new value comes first in the list, and is made last.
            for (id, is_new) in mentioned {
                if is_new && live.contains(&id) {
                    Rc::make_mut(live).remove(&id);
                } else if !is_new && !live.contains(&id) {
                    Rc::make_mut(live).insert(id);
                }
            }
        })
    }

    /// The variables that may be used after each event.
    fn used(&self) -> Vec<Rc<BTreeSet<LocalId>>> {
        self.backward(&|event, live| match event {
            Event::Use(local, _) | Event::Escape(local, ..) if !live.contains(local) => {
                Rc::make_mut(live).insert(*local);
            }
            Event::Define(local, _) if live.contains(local) => {
                Rc::make_mut(live).remove(local);
            }
            _ => {}
        })
    }

    /// Goes from the end to the start. `apply` turns what holds after an event into what holds before.
    fn backward(&self, apply: &dyn Fn(&Event, &mut Rc<BTreeSet<LocalId>>)) -> Vec<Rc<BTreeSet<LocalId>>> {
        let mut previous: Vec<Vec<NodeId>> = vec![Vec::new(); self.nodes.len()];
        for (id, node) in self.nodes.iter().enumerate() {
            for next in &node.next {
                previous[*next].push(id);
            }
        }
        let mut after: Vec<Rc<BTreeSet<LocalId>>> = vec![Rc::default(); self.nodes.len()];
        let mut work: Vec<NodeId> = (0..self.nodes.len()).collect();
        while let Some(id) = work.pop() {
            let mut live = after[id].clone();
            apply(&self.nodes[id].event, &mut live);
            for before in &previous[id] {
                if !live.is_subset(&after[*before]) {
                    if after[*before].is_empty() {
                        after[*before] = live.clone();
                    } else {
                        Rc::make_mut(&mut after[*before]).extend(live.iter());
                    }
                    work.push(*before);
                }
            }
        }
        after
    }

    fn conflict(
        &self,
        held: &Held,
        live: &BTreeSet<LocalId>,
        path: &Path,
        access: Access,
    ) -> Option<(&Loan, LocalId)> {
        for (holder, loans) in held.iter().filter(|(holder, _)| live.contains(holder)) {
            for loan in loans.iter().map(|held| &self.loans[held.loan]) {
                let matters = match access {
                    Access::Read => loan.is_mut,
                    Access::Change | Access::Move => true,
                    Access::End => !loan.is_kept,
                };
                if matters && !loan.is_outside && loan.path.overlaps(path) {
                    return Some((loan, *holder));
                }
            }
        }
        None
    }

    /// Whether what was borrowed is still there after the function.
    fn may_leave(&self, loan: &Loan, leaving: &Leaving) -> bool {
        let root = loan.path.root;
        // What a pointer points at is not a part of it. The loans that made it count instead.
        if self.locals.get(root).map_or(false, |local| !local.is_param && local.holding == Holding::Pointer) {
            return true;
        }
        // The next call of a function without a name can change this, and so can its caller.
        let is_changed = |local: &Local| {
            (local.is_captured || self.is_closure && local.is_param) && local.holding == Holding::Pointer
        };
        if !loan.is_outside && self.locals.get(root).map_or(false, is_changed) {
            return false;
        }
        // Its parameters are only lent to it, unless they are a `ref`.
        let is_lent = |local: &Local| local.is_param && !local.is_captured;
        if self.is_closure
            && *leaving == Leaving::Store
            && !loan.is_outside
            && self.locals.get(root).map_or(false, is_lent)
        {
            return false;
        }
        let is_own = self.locals.get(root).map_or(false, |local| local.holding == Holding::Own);
        if loan.is_kept && !loan.is_outside && is_own && !matches!(leaving, Leaving::Variable(_)) {
            return true;
        }
        let belongs_to_caller = self.locals.get(root).map_or(false, |local| local.is_param)
            && (loan.is_outside || self.locals[root].holding != Holding::Own);
        match leaving {
            Leaving::Result(_, Some(inside)) if !loan.is_outside && inside.params.contains(&root) => false,
            Leaving::Store | Leaving::Result(None, _) => belongs_to_caller,
            Leaving::Result(Some(allowed), _) => {
                belongs_to_caller && allowed.iter().any(|origin| origin.contains(&loan.path))
            }
            Leaving::Variable(allowed) => allowed.iter().any(|origin| origin.contains(&loan.path)),
        }
    }

    fn show(&self, path: &Path) -> String {
        path.show(self.locals.get(path.root).map_or("this", |local| &local.name))
    }

    fn explain(
        &self,
        node: NodeId,
        path: &Path,
        access: Access,
        span: &Span,
        loan: &Loan,
        holder: LocalId,
    ) -> Diagnostic {
        let path = self.show(path);
        let message = match (access, loan.is_mut) {
            (Access::End, _) => format!("`{}` ends with its block, but what was borrowed from it is still used", path),
            (Access::Read, _) => format!("`{}` cannot be used while something else can change it", path),
            (Access::Change, true) if self.locals.get(loan.path.root).map_or(false, |local| local.ty.is_changing()) => {
                format!("`{}` can change something, so it cannot be used twice at the same time", path)
            }
            (Access::Change, _) => format!("`{}` cannot be changed while it is borrowed", path),
            (Access::Move, _) => format!("`{}` cannot be moved while it is borrowed", path),
        };
        let mut error = match access {
            // That is the end of the whole block, so where it was borrowed says more.
            Access::End => Diagnostic::new(message, loan.span.clone()).with_label("borrowed here"),
            _ => Diagnostic::new(message, span.clone()).with_note("borrowed here", loan.span.clone()),
        };
        if let Some(later) = self.next_use(node, holder).filter(|later| *later != loan.span) {
            error = error.with_note("and used later here", later);
        }
        error
    }

    fn explain_pause(&self, node: NodeId, holder: LocalId, loan: &Loan, span: &Span) -> Diagnostic {
        let path = self.show(&loan.path);
        let message = format!("the function goes on later from this `yield`, and until then, it cannot keep a way to change `{}`. Get it again after the `yield`, such as with `v[i]`", path);
        let error = Diagnostic::new(message, span.clone()).with_note("the `mut` is from here", loan.span.clone());
        match self.next_use(node, holder).filter(|later| *later != loan.span) {
            Some(later) => error.with_note("and used later here", later),
            None => error,
        }
    }

    fn next_use(&self, node: NodeId, holder: LocalId) -> Option<Span> {
        let mut seen = HashSet::new();
        let mut queue: std::collections::VecDeque<NodeId> = self.nodes[node].next.iter().copied().collect();
        while let Some(id) = queue.pop_front() {
            if !seen.insert(id) {
                continue;
            }
            match &self.nodes[id].event {
                Event::Use(local, span) if *local == holder => return Some(span.clone()),
                Event::Define(local, _) if *local == holder => {}
                _ => queue.extend(&self.nodes[id].next),
            }
        }
        None
    }

    fn other_origin(&self, path: &str, allowed: &[Path]) -> String {
        let allowed: Vec<_> = allowed.iter().map(|path| self.show(path)).collect();
        format!("this borrows from `{}`, but its type only names `{}`", path, allowed.join("` and `"))
    }

    fn explain_leaving(&self, loan: &Loan, leaving: &Leaving, span: &Span) -> Diagnostic {
        let path = self.show(&loan.path);
        let belongs_to_caller = self.may_leave(loan, &Leaving::Store);
        let message = match leaving {
            Leaving::Variable(allowed) => self.other_origin(&path, allowed),
            Leaving::Result(_, Some(inside)) if belongs_to_caller && !loan.is_outside && inside.params.contains(&loan.path.root) => match &inside.trait_ {
                Some(trait_) => format!(
                    "`{}` cannot give something that is borrowed from `{}`, since the trait `{}` does not say so. Use `.share` for another owner",
                    inside.member, path, trait_
                ),
                None if inside.open.is_some() => format!(
                    "`{}` cannot give something that borrows from `{}`, which it can change. `{}` can be a reference, such as one to an item. Write the type that it has, or leave out the `mut`",
                    inside.member, path, inside.open.as_deref().unwrap_or_default()
                ),
                None => format!(
                    "`{}` cannot give something that borrows from `{}`, which it can change, as the type of the result does not say so. Use a `.share` of it",
                    inside.member, path
                ),
            },
            Leaving::Result(Some(allowed), _) if belongs_to_caller => self.other_origin(&path, allowed),
            Leaving::Result(..)
                if self.is_closure && self.locals.get(loan.path.root).map_or(false, |local| !local.is_captured) =>
            {
                format!("`{}` is only lent to this function while it runs, so the result cannot borrow from it", path)
            }
            _ if self.locals.get(loan.path.root).map_or(false, |local| local.is_captured) => {
                format!("this borrows from `{}`, which this function can change when it is called again", path)
            }
            Leaving::Store if self.is_closure && self.locals.get(loan.path.root).map_or(false, |local| local.is_param) => {
                format!("`{}` is only lent to this function while it runs, so it cannot be kept", path)
            }
            Leaving::Result(..) => format!("this borrows from `{}`, which ends with the function", path),
            Leaving::Store => format!("this borrows from `{}`, which ends before what it is stored in", path),
        };
        let error = Diagnostic::new(message, span.clone());
        if loan.span == *span { error } else { error.with_note("borrowed here", loan.span.clone()) }
    }
}
