//! Checks that a function cannot use memory wrongly: nothing is used after it was released, everything is released once, and nothing is changed
//! that somebody else can see.
//!
//! It goes through each statement once, and keeps a `State`: which variables have a value, what the borrowed ones came from, and what is known
//! about places. Every block says what holds at its start, so blocks are checked on their own: what holds at the end of a block has to be
//! enough for those that come next. `annotate` finds these states, and `check` relies on nothing but them.
//!
//! The rules are those of `proof/Mir/Check.lean`, where they are proven to be enough, as `MIR.md` describes. Both have to stay
//! the same.

use super::optimize::in_place;
use super::*;
use std::collections::BTreeMap;
use std::fmt::Write;

/// What is known at some point of a function.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct State {
    /// The variables that have a value which can be used.
    pub live: Bits,
    /// Functions that still have to be released, but cannot be called any more, because something else has used what they change.
    pub stale: Bits,
    /// Where the values of `Borrowed` and `Pointer` variables come from, and what functions can change.
    pub loans: BTreeMap<LocalId, Vec<Loan>>,
    /// Each `Vec` or box that has no other owners.
    pub unique: Vec<Place>,
    /// The cases that a value can have.
    pub cases: BTreeMap<Place, Vec<usize>>,
}

/// A set of variables.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Bits(Vec<u64>);

impl Bits {
    pub fn has(&self, id: usize) -> bool {
        self.0.get(id / 64).map_or(false, |word| word >> (id % 64) & 1 == 1)
    }

    pub fn add(&mut self, id: usize) {
        if self.0.len() <= id / 64 {
            self.0.resize(id / 64 + 1, 0);
        }
        self.0[id / 64] |= 1 << (id % 64);
    }

    pub fn remove(&mut self, id: usize) {
        if let Some(word) = self.0.get_mut(id / 64) {
            *word &= !(1 << (id % 64));
        }
    }

    pub fn all(&self) -> impl Iterator<Item = usize> + '_ {
        let ones = |(index, word): (usize, &u64)| {
            let word = *word;
            (0..64).filter(move |bit| word >> bit & 1 == 1).map(move |bit| index * 64 + bit)
        };
        self.0.iter().enumerate().flat_map(ones)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Loan {
    pub kind: LoanKind,
    pub place: Place,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum LoanKind {
    /// The variable has the same bits as this place.
    Shared,
    /// It points at this place, or at a part of it.
    Mut,
    /// It is a function, or has one in it, that can change this place.
    Captured,
}

/// Stands for the variables of the caller, which no place of this function can be a part of.
pub const OUTSIDE: LocalId = usize::MAX;

#[derive(Clone, Copy, PartialEq)]
enum Use {
    Read,
    Write,
    /// The heap object of the place is replaced by a copy.
    Unique,
}

/// How two paths from the same variable are related.
#[derive(PartialEq)]
enum Relation {
    /// The second is the first, or a part of it.
    Contains,
    IsPart,
    Disjoint,
}

/// If this is not clear, both can be a part of the other, which `Contains` and `IsPart` stand for.
fn relation(a: &[Step], b: &[Step]) -> (Relation, bool) {
    // An `A | B | C` that is seen as an `A | B` is still in the same place.
    let mut a = a.iter().filter(|step| !matches!(step, Step::Part(_)));
    let mut b = b.iter().filter(|step| !matches!(step, Step::Part(_)));
    loop {
        match (a.next(), b.next()) {
            (None, _) => return (Relation::Contains, true),
            (Some(_), None) => return (Relation::IsPart, true),
            (Some(a), Some(b)) => match (a, b) {
                (Step::Field(a), Step::Field(b)) if a != b => return (Relation::Disjoint, true),
                (Step::Value(v, a), Step::Value(w, b)) if v == w && a != b => return (Relation::Disjoint, true),
                // Nobody knows if they are the same element.
                (Step::Element(..), Step::Element(..)) => {}
                (a, b) if a == b => {}
                _ => return (Relation::Contains, false),
            },
        }
    }
}

/// Whether two paths can have something in common.
fn overlaps(a: &[Step], b: &[Step]) -> bool {
    relation(a, b).0 != Relation::Disjoint
}

/// Whether `b` can be `a`, or a part of it.
fn contains(a: &[Step], b: &[Step]) -> bool {
    match relation(a, b) {
        (Relation::Disjoint, _) => false,
        (Relation::Contains, _) => true,
        (Relation::IsPart, is_clear) => !is_clear,
    }
}

/// Whether a variable is the position of an element on the way to a place.
fn is_indexed_by(place: &Place, id: LocalId) -> bool {
    place.path.iter().any(|step| matches!(step, Step::Element(Index::Local(at), _) if *at == id))
}

pub type Checked<T> = Result<T, String>;

pub struct Checker<'a> {
    pub types: &'a Types,
    pub function: &'a Function,
    pub state: State,
    /// While states are still searched for, nobody can say yet what cannot be reached.
    pub is_searching: bool,
}

/// What holds at the start of each block that can be reached.
fn search(types: &Types, function: &Function) -> Checked<Vec<Option<State>>> {
    let mut entries: Vec<Option<State>> = vec![None; function.blocks.len()];
    entries[0] = Some(start(types, function));
    // Blocks are roughly in the order in which they run.
    let mut open = std::collections::BTreeSet::from([0]);
    while let Some(index) = open.pop_first() {
        let state = entries[index].clone().expect("it was reached");
        let mut checker = Checker { types, function, state, is_searching: true };
        // It cannot be reached in this way.
        if checker.contradiction().is_some() {
            continue;
        }
        for (target, state) in checker.block(index)? {
            let is_new = match &mut entries[target] {
                Some(known) => join(types, function, known, &state).map_err(|error| format!("at the start of block {}: {}", target, error))?,
                None => {
                    entries[target] = Some(state);
                    true
                }
            };
            if is_new {
                open.insert(target);
            }
        }
    }
    Ok(entries)
}

/// The variables with a value that can be used, at the start of each block and after each of its statements. Unlike in `Block::entry`, those that nothing
/// uses any more are there too. This is for debuggers, so that they never look at memory that was released.
pub fn values(types: &Types, function: &Function) -> Checked<Vec<Vec<Bits>>> {
    let entries = search(types, function)?;
    let follow = |(block, entry): (&Block, Option<State>)| {
        let mut checker = Checker { types, function, state: entry.unwrap_or_default(), is_searching: true };
        let mut found = vec![checker.state.live.clone()];
        for statement in &block.statements {
            // That only happens where control never gets.
            if checker.statement(&statement.op).is_err() {
                checker.state = State::default();
            }
            found.push(checker.state.live.clone());
        }
        found
    };
    Ok(function.blocks.iter().zip(entries).map(follow).collect())
}

/// Find out what holds at the start of each block. Where it is not clear that control never gets there, the program will stop.
pub fn annotate(types: &Types, function: &mut Function) -> Checked<()> {
    let mut entries = search(types, function)?;
    // Such as the end of a `match`. What would be released there does not matter.
    let is_contradictory = |state: State| Checker { types, function, state, is_searching: false }.contradiction().is_some();
    let empty: Vec<_> = entries.iter().map(|entry| entry.clone().map_or(false, is_contradictory)).collect();
    for (block, _) in function.blocks.iter_mut().zip(empty).filter(|(_, is_empty)| *is_empty) {
        block.statements.clear();
        block.end = End::Unreachable;
    }
    forget_unused(types, function, &mut entries);
    // What comes after a loop that never ends cannot be reached.
    let mut next = 0;
    let numbers: Vec<_> = entries.iter().map(|entry| (next, next += entry.is_some() as usize).0).collect();
    let blocks = std::mem::take(&mut function.blocks).into_iter().zip(entries);
    function.blocks = blocks.filter_map(|(block, entry)| Some(Block { entry: entry?, ..block })).collect();
    for block in &mut function.blocks {
        for target in block.end.targets_mut() {
            *target = numbers[*target];
        }
    }
    for index in 0..function.blocks.len() {
        if let End::Unreachable = function.blocks[index].end {
            let state = function.blocks[index].entry.clone();
            let mut checker = Checker { types, function, state, is_searching: false };
            if checker.block(index).is_err() {
                function.blocks[index].end = End::Stop;
            }
        }
    }
    Ok(())
}

/// Leave out variables that nothing uses any more, so that only what matters is there to read, and to check.
fn forget_unused(types: &Types, function: &Function, entries: &mut [Option<State>]) {
    let mut used = super::optimize::used_later(function);
    for (entry, needed) in entries.iter().zip(&mut used) {
        let Some(state) = entry else { continue };
        // A contradiction says that control never gets here, whatever it is about.
        if let Some(place) = (Checker { types, function, state: state.clone(), is_searching: false }).contradiction() {
            in_place(place, &mut |id| needed.add(id));
        }
    }
    // Who calls a function needs what that changes, and who uses a pointer needs the way to its place, wherever that is still the case. That
    // includes a function that is only released.
    let mut captured = vec![Bits::default(); entries.len()];
    let mut open: Vec<BlockId> = (0..entries.len()).rev().collect();
    while let Some(index) = open.pop() {
        let Some(state) = &entries[index] else { continue };
        let mut missing: Vec<LocalId> = Vec::new();
        for (id, loans) in &state.loans {
            if used[index].has(*id) || missing.contains(id) || is_owner(types, function, *id) && !state.stale.has(*id) {
                for loan in loans.iter().filter(|loan| loan.place.local != OUTSIDE) {
                    in_place(&loan.place, &mut |id| missing.push(id));
                }
            }
        }
        for target in function.blocks[index].end.targets() {
            missing.extend(captured[target].all());
        }
        missing.retain(|id| state.live.has(*id) && !captured[index].has(*id));
        if !missing.is_empty() {
            missing.into_iter().for_each(|id| {
                captured[index].add(id);
                used[index].add(id);
            });
            open.push(index);
            open.extend((0..entries.len()).filter(|other| function.blocks[*other].end.targets().contains(&index)));
        }
    }
    for (entry, needed) in entries.iter_mut().zip(used) {
        let Some(state) = entry else { continue };
        for id in state.live.all().filter(|id| !needed.has(*id) && !is_owner(types, function, *id)).collect::<Vec<_>>() {
            state.leave_out(function, id);
        }
    }
}

impl State {
    /// Know nothing about a variable any more. What came from it comes from what that points at, or was borrowed from.
    fn leave_out(&mut self, function: &Function, id: LocalId) {
        self.live.remove(id);
        let own = self.loans.remove(&id).unwrap_or_default();
        if function.locals[id].kind != Kind::Owned {
            for loans in self.loans.values_mut() {
                let Some(position) = loans.iter().position(|loan| loan.place.local == id) else { continue };
                // It can be any part of that, and must not change, or be used in another way.
                let kind = if loans[position].kind == LoanKind::Captured { LoanKind::Captured } else { LoanKind::Mut };
                loans.retain(|loan| loan.place.local != id);
                loans.extend(own.iter().map(|loan| Loan { kind, place: loan.place.clone() }));
                // It still changes something, which nobody here can use any more.
                if kind == LoanKind::Captured && own.is_empty() {
                    loans.push(Loan { kind, place: Place::local(OUTSIDE) });
                }
                loans.sort();
                loans.dedup();
            }
        }
        let live = &self.live;
        let is_kept = |place: &Place| {
            let mut is_kept = true;
            in_place(place, &mut |id| is_kept &= live.has(id));
            is_kept
        };
        self.unique.retain(is_kept);
        self.cases.retain(|place, _| is_kept(place));
    }
}

/// Whether the function follows the rules, given the states at the starts of its blocks.
pub fn check(types: &Types, function: &Function) -> Checked<()> {
    if !fits(function) {
        return Err("the parameters or the result are other variables than the signature says".to_string());
    }
    enough(types, function, &start(types, function), &function.blocks[0].entry).map_err(|error| format!("at the start: {}", error))?;
    for (index, block) in function.blocks.iter().enumerate() {
        let mut checker = Checker { types, function, state: block.entry.clone(), is_searching: false };
        for (target, state) in checker.block(index)? {
            enough(types, function, &state, &function.blocks[target].entry)
                .map_err(|error| format!("from block {} to block {}: {}", index, target, error))?;
        }
    }
    Ok(())
}

/// Whoever calls it goes by the signature.
fn fits(function: &Function) -> bool {
    let Function { signature, locals, .. } = function;
    let same = |(param, local): (&Param, &Local)| param.ty == local.ty && param.kind == local.kind && param.is_lent == local.is_lent;
    let result = &locals[function.result];
    locals.len() >= signature.params.len()
        && signature.params.iter().zip(locals).all(same)
        && result.ty == signature.result
        && (result.kind == Kind::Pointer) == signature.gives_mut
}

fn start(types: &Types, function: &Function) -> State {
    let mut state = State::default();
    for (id, local) in function.locals.iter().enumerate() {
        // There is only one value without any size.
        if function.is_given(id) || types.get(local.ty).size == 0 && local.kind == Kind::Owned {
            state.live.add(id);
        }
        if function.is_given(id) && local.is_lent {
            state.loans.insert(id, vec![Loan { kind: LoanKind::Captured, place: Place::local(OUTSIDE) }]);
        }
    }
    state
}

/// Whether somebody has to release the value of this variable.
fn is_owner(types: &Types, function: &Function, id: LocalId) -> bool {
    function.locals[id].kind == Kind::Owned && types.get(function.locals[id].ty).counted
}

/// Whether everything in `needed` holds if `known` does.
fn enough(types: &Types, function: &Function, known: &State, needed: &State) -> Checked<()> {
    // Others are the places that something comes from themselves.
    let is_pointer = |id: &LocalId| function.locals[*id].kind != Kind::Owned;
    let left_out: Vec<_> = known.live.all().filter(|id| is_pointer(id) && !needed.live.has(*id)).collect();
    if !left_out.is_empty() {
        let mut known = known.clone();
        left_out.into_iter().for_each(|id| known.leave_out(function, id));
        return enough(types, function, &known, needed);
    }
    for id in needed.live.all() {
        if !known.live.has(id) {
            return Err(format!("variable {} has no value on this way", id));
        }
        for loan in needed.loans.get(&id).into_iter().flatten() {
            // Otherwise nobody would notice when that ends.
            let from = loan.place.local;
            if from != OUTSIDE && !needed.stale.has(id) && (!needed.live.has(from) || needed.stale.has(from)) {
                return Err(format!("variable {} comes from {}, about which nothing is known", id, show(&loan.place)));
            }
        }
        if known.stale.has(id) && !needed.stale.has(id) {
            return Err(format!("function {} cannot be used on this way", id));
        }
        let loans = known.loans.get(&id).map_or(&[][..], |loans| loans);
        let expected = needed.loans.get(&id).map_or(&[][..], |loans| loans);
        if let Some(loan) = loans.iter().find(|loan| !expected.contains(loan)) {
            return Err(format!("variable {} can also come from {}", id, show(&loan.place)));
        }
    }
    if let Some(id) = known.live.all().find(|id| !needed.live.has(*id) && is_owner(types, function, *id)) {
        return Err(format!("nobody releases variable {}", id));
    }
    if let Some(place) = needed.unique.iter().find(|place| !known.unique.contains(place)) {
        return Err(format!("{} can have other owners", show(place)));
    }
    for place in needed.unique.iter().chain(needed.cases.keys()) {
        let mut is_valid = true;
        in_place(place, &mut |id| is_valid &= needed.live.has(id) && !needed.stale.has(id));
        if !is_valid {
            return Err(format!("something is known about {}, which nobody can use", show(place)));
        }
    }
    for (place, cases) in &needed.cases {
        let is_known = known.cases.get(place).map_or(false, |known| known.iter().all(|case| cases.contains(case)));
        if !is_known && !is_excluded(known, place) {
            return Err(format!("{} can be something else", show(place)));
        }
    }
    Ok(())
}

/// Whether a place is in a case that its value cannot have, so that everything is true about it.
fn is_excluded(state: &State, place: &Place) -> bool {
    place.path.iter().enumerate().any(|(index, step)| {
        let Step::Value(case, _) = step else { return false };
        let whole = Place { local: place.local, path: place.path[..index].to_vec() };
        state.cases.get(&whole).map_or(false, |possible| !possible.contains(case))
    })
}

/// Forget what does not hold in both. Whether that was anything.
fn join(types: &Types, function: &Function, known: &mut State, other: &State) -> Checked<bool> {
    let mut is_new = false;
    let mut other = other.clone();
    let is_one_sided = |a: &State, b: &State| a.live.all().filter(|id| !b.live.has(*id) && !is_owner(types, function, *id)).collect::<Vec<_>>();
    for id in is_one_sided(known, &other) {
        known.leave_out(function, id);
        is_new = true;
    }
    is_one_sided(&other, known).into_iter().for_each(|id| other.leave_out(function, id));
    let both: Vec<_> = known.live.all().chain(other.live.all().filter(|id| !known.live.has(*id))).collect();
    for id in both {
        if known.live.has(id) != other.live.has(id) {
            if is_owner(types, function, id) {
                return Err(format!("variable {} has a value only on some ways", id));
            }
            continue;
        }
        for loan in other.loans.get(&id).into_iter().flatten() {
            let loans = known.loans.entry(id).or_default();
            if !loans.contains(loan) {
                loans.push(loan.clone());
                loans.sort();
                is_new = true;
            }
        }
        if other.stale.has(id) && !known.stale.has(id) {
            known.stale.add(id);
            is_new = true;
        }
    }
    let facts = known.unique.len();
    known.unique.retain(|place| other.unique.contains(place) && known.live.has(place.local));
    is_new |= facts != known.unique.len();
    let mut cases = BTreeMap::new();
    for place in known.cases.keys().chain(other.cases.keys()) {
        if !known.live.has(place.local) || cases.contains_key(place) {
            continue;
        }
        let possible = |state: &State| if is_excluded(state, place) { Some(Vec::new()) } else { state.cases.get(place).cloned() };
        let (Some(mut both), Some(others)) = (possible(known), possible(&other)) else { continue };
        both.extend(others);
        // Nothing is known about it, except that it is not there.
        if is_excluded(known, place) && is_excluded(&other, place) {
            continue;
        }
        both.sort();
        both.dedup();
        cases.insert(place.clone(), both);
    }
    is_new |= cases != known.cases;
    known.cases = cases;
    Ok(is_new)
}

impl<'a> Checker<'a> {
    /// What holds where control goes from this block.
    fn block(&mut self, index: BlockId) -> Checked<Vec<(BlockId, State)>> {
        let function = self.function;
        let block = &function.blocks[index];
        for (number, statement) in block.statements.iter().enumerate() {
            self.statement(&statement.op).map_err(|error| {
                format!("block {}, statement {} (`{}`): {}", index, number, text::op(&statement.op), error)
            })?;
        }
        self.ways(block).map_err(|error| format!("at the end of block {}: {}", index, error))
    }

    fn ways(&mut self, block: &Block) -> Checked<Vec<(BlockId, State)>> {
        let function = self.function;
        Ok(match &block.end {
            End::Goto(target) => vec![(*target, self.state.clone())],
            End::Branch(condition, yes, no) => {
                let ty = self.input(condition)?;
                if *self.types.shape(ty) != Shape::Plain("i1") {
                    return Err("the condition is not a `bool`".to_string());
                }
                vec![(*yes, self.state.clone()), (*no, self.state.clone())]
            }
            End::IsCase(place, cases, yes, no) => {
                let ty = self.read(place)?;
                let Shape::Enum(all) = self.types.shape(ty) else { return Err(format!("{} has no cases", show(place))) };
                let possible = self.possible(place, ty).unwrap_or_else(|| (0..all.len()).collect());
                // Whoever can change it could make another case of it.
                self.touch(place, Use::Read)?;
                let mut ways = Vec::new();
                for (target, is_yes) in [(*yes, true), (*no, false)] {
                    let left: Vec<_> = possible.iter().filter(|case| cases.contains(case) == is_yes).copied().collect();
                    let mut state = self.state.clone();
                    state.cases.insert(place.clone(), left);
                    ways.push((target, state));
                }
                ways
            }
            End::Return => {
                let result = function.result;
                if !self.state.live.has(result) {
                    return Err("there is no result".to_string());
                }
                if self.state.stale.has(result) {
                    return Err("the result is not valid any more".to_string());
                }
                if function.signature.gives_mut {
                    // Whoever calls it only knows about the arguments.
                    if function.captures.iter().any(|id| function.locals[*id].kind == Kind::Pointer) {
                        return Err("the result can point at something that was captured".to_string());
                    }
                    self.comes_from_caller(result)?;
                } else if self.carries(result) {
                    return Err("the result can change variables of this function".to_string());
                }
                if let Some(id) = self.state.live.all().find(|id| *id != result && is_owner(self.types, function, *id)) {
                    return Err(format!("nobody releases variable {}", id));
                }
                Vec::new()
            }
            End::Unreachable => {
                let stops = matches!(block.statements.last(), Some(Statement { op: Op::Assign(_, Value::Call(Callee::Panic, ..)), .. }));
                if !stops && !self.is_searching && self.contradiction().is_none() {
                    return Err("control can get here".to_string());
                }
                Vec::new()
            }
            End::Stop => Vec::new(),
        })
    }

    /// A value that cannot have any case.
    fn contradiction(&self) -> Option<&Place> {
        self.state.cases.iter().find(|(place, cases)| cases.is_empty() && self.read(place).is_ok()).map(|(place, _)| place)
    }

    /// Whether a pointer can only lead to what the caller has.
    fn comes_from_caller(&self, id: LocalId) -> Checked<()> {
        let mut open = vec![id];
        let mut seen = Vec::new();
        while let Some(id) = open.pop() {
            let Local { kind, is_lent, .. } = self.function.locals[id];
            let is_pointer = kind == Kind::Pointer && !is_lent;
            if seen.contains(&id) {
                continue;
            }
            seen.push(id);
            if !is_pointer {
                return Err(format!("the result can point at variable {}, which ends here", id));
            }
            open.extend(self.state.loans.get(&id).into_iter().flatten().map(|loan| loan.place.local));
        }
        Ok(())
    }

    // Places

    /// The type of a place that can be read.
    fn read(&self, place: &Place) -> Checked<TypeId> {
        if !self.state.live.has(place.local) {
            return Err(format!("variable {} has no value, or it is not valid any more", place.local));
        }
        if self.state.stale.has(place.local) {
            return Err(format!("something else has used what the function in variable {} changes", place.local));
        }
        if !place.path.is_empty() && self.carries(place.local) {
            return Err("a function has no parts".to_string());
        }
        let mut ty = self.function.locals[place.local].ty;
        for (index, step) in place.path.iter().enumerate() {
            ty = match (step, self.types.shape(ty)) {
                (Step::Inside, Shape::Box(contents)) => *contents,
                (Step::Field(field), Shape::Record(fields)) if *field < fields.len() => fields[*field].ty,
                (Step::Element(at, _), Shape::Vec(element) | Shape::Array(element, _)) => {
                    if let Index::Local(at) = at {
                        let is_number = matches!(self.types.shape(self.function.locals[*at].ty), Shape::Plain(ty) if ty.starts_with('i') && *ty != "i1");
                        if !self.state.live.has(*at) || self.state.stale.has(*at) || !is_number || self.function.locals[*at].kind == Kind::Pointer {
                            return Err(format!("variable {} is no index", at));
                        }
                    }
                    *element
                }
                (Step::Value(case, value), Shape::Enum(cases)) if *case < cases.len() && *value < cases[*case].values.len() => {
                    let whole = Place { local: place.local, path: place.path[..index].to_vec() };
                    if !self.possible(&whole, ty).map_or(cases.len() == 1, |possible| possible.iter().all(|other| other == case)) {
                        return Err(format!("{} can be something else than `{}`", show(&whole), cases[*case].name));
                    }
                    cases[*case].values[*value].ty
                }
                (Step::Part(part), Shape::Enum(cases)) => {
                    let whole = Place { local: place.local, path: place.path[..index].to_vec() };
                    let Shape::Enum(parts) = self.types.shape(*part) else { return Err("this is no part".to_string()) };
                    let possible = self.possible(&whole, ty).unwrap_or_else(|| (0..cases.len()).collect());
                    let fits = |case: &usize| {
                        parts.iter().any(|part| part.number == cases[*case].number && self.same_fields(&part.values, &cases[*case].values))
                    };
                    if !possible.iter().all(fits) {
                        return Err(format!("{} can be something else than a `{}`", show(&whole), self.types.get(*part).name));
                    }
                    *part
                }
                (step, _) => return Err(format!("a `{}` has no {}", self.types.get(ty).name, text::step(step))),
            };
        }
        Ok(ty)
    }

    fn same_fields(&self, a: &[Field], b: &[Field]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.offset == b.offset && self.types.same(a.ty, b.ty))
    }

    /// The cases that a place with this type can have, if something is known.
    fn possible(&self, place: &Place, ty: TypeId) -> Option<Vec<usize>> {
        if is_excluded(&self.state, place) {
            return Some(Vec::new());
        }
        if let Some(known) = self.state.cases.get(place) {
            return Some(known.clone());
        }
        let (Step::Part(_), path) = place.path.split_last()? else { return None };
        let whole = Place { local: place.local, path: path.to_vec() };
        let whole_type = self.read(&whole).ok()?;
        let known = self.possible(&whole, whole_type)?;
        let (Shape::Enum(parts), Shape::Enum(cases)) = (self.types.shape(ty), self.types.shape(whole_type)) else { return None };
        let is_possible = |part: &usize| known.iter().any(|case| cases[*case].number == parts[*part].number);
        Some((0..parts.len()).filter(is_possible).collect())
    }

    /// Whether the value of a variable belongs to somebody else, who does not want it to change. That includes functions that are lent, which are only called.
    fn only_reads(&self, id: LocalId) -> bool {
        self.function.locals[id].kind == Kind::Borrowed || self.function.locals[id].kind == Kind::Pointer && self.function.locals[id].is_lent
    }

    /// The type of a place that can be changed. Nobody else may see what is on the way there.
    fn write(&self, place: &Place) -> Checked<TypeId> {
        if self.only_reads(place.local) {
            return Err(format!("variable {} is only borrowed", place.local));
        }
        let ty = self.read(place)?;
        let mut whole = Place::local(place.local);
        let mut whole_type = self.function.locals[place.local].ty;
        for step in &place.path {
            if let Shape::Box(_) | Shape::Vec(_) = self.types.shape(whole_type) {
                if !self.state.unique.contains(&whole) {
                    return Err(format!("{} can have other owners, who would see the change", show(&whole)));
                }
            }
            whole.path.push(step.clone());
            whole_type = self.read(&whole)?;
        }
        Ok(ty)
    }

    // What happens to other variables

    /// A place is used directly. Whatever has borrowed it in a way that does not allow that cannot be used any more.
    fn touch(&mut self, place: &Place, how: Use) -> Checked<()> {
        self.end(place, how);
        let mut ended = None;
        in_place(place, &mut |id| if !self.state.live.has(id) || self.state.stale.has(id) { ended = Some(id) });
        ended.map_or(Ok(()), |id| Err(format!("variable {} comes from itself", id)))
    }

    fn end(&mut self, place: &Place, how: Use) {
        let conflicts = |loan: &Loan| {
            let path = &loan.place.path;
            // Positions of elements are read, whatever happens to those.
            let is_index = loan.kind != LoanKind::Shared && is_indexed_by(place, loan.place.local);
            is_index || loan.place.local == place.local && match (how, loan.kind) {
                (Use::Read, LoanKind::Shared) => false,
                (Use::Unique, LoanKind::Shared) => contains(path, &place.path),
                _ => overlaps(path, &place.path),
            }
        };
        let ended: Vec<_> = self.state.loans.iter().filter(|(_, loans)| loans.iter().any(conflicts)).map(|(id, _)| *id).collect();
        ended.into_iter().for_each(|id| self.invalidate(id));
    }

    fn invalidate(&mut self, id: LocalId) {
        if !self.state.live.has(id) || self.state.stale.has(id) {
            return;
        }
        // An owner still has to be released, which does not look at what it can change.
        if self.function.locals[id].kind == Kind::Owned {
            self.state.stale.add(id);
        } else {
            self.state.live.remove(id);
            self.state.loans.remove(&id);
        }
        self.forget(id);
        self.end_loans(id);
    }

    /// Whatever comes from a variable cannot be used any more.
    fn end_loans(&mut self, id: LocalId) {
        let derived = |loans: &Vec<Loan>| loans.iter().any(|loan| loan.place.local == id);
        let ended: Vec<_> = self.state.loans.iter().filter(|(_, loans)| derived(loans)).map(|(id, _)| *id).collect();
        ended.into_iter().for_each(|id| self.invalidate(id));
    }

    /// What was known about a variable, and about elements at its position.
    fn forget(&mut self, id: LocalId) {
        let mentions = |place: &Place| place.local == id || is_indexed_by(place, id);
        self.state.unique.retain(|place| !mentions(place));
        self.state.cases.retain(|place, _| !mentions(place));
    }

    /// There can be other owners of what is in this place from now on.
    fn shared(&mut self, place: &Place) {
        self.state.unique.retain(|known| known.local != place.local || !contains(&place.path, &known.path));
    }

    /// Something else can be in this place from now on.
    fn changed(&mut self, place: &Place) {
        self.shared(place);
        self.state.cases.retain(|known, _| known.local != place.local || !contains(&place.path, &known.path));
        self.unindexed(place);
    }

    /// Its variable can be the position of an element.
    fn unindexed(&mut self, place: &Place) {
        self.state.unique.retain(|known| !is_indexed_by(known, place.local));
        self.state.cases.retain(|known, _| !is_indexed_by(known, place.local));
    }

    /// Whether the value of a variable is a function that can change variables. Nobody may have a copy of it.
    fn carries(&self, id: LocalId) -> bool {
        self.state.loans.get(&id).into_iter().flatten().any(|loan| loan.kind == LoanKind::Captured)
    }

    // Statements

    pub fn statement(&mut self, op: &Op) -> Checked<()> {
        match op {
            Op::Assign(target, value) => {
                let mut loans = Vec::new();
                let local = &self.function.locals[*target];
                if local.is_lent && !matches!(value, Value::Closure(..)) {
                    return Err(format!("variable {} is only for a function that is made there", target));
                }
                self.value(*target, value, &mut loans)?;
                if is_owner(self.types, self.function, *target) && self.state.live.has(*target) {
                    return Err(format!("nobody releases the old value of variable {}", target));
                }
                if (self.function.is_given(*target) || local.is_lent) && local.kind != Kind::Owned {
                    return Err(format!("variable {} belongs to the caller", target));
                }
                self.end_loans(*target);
                self.forget(*target);
                self.state.live.add(*target);
                self.state.stale.remove(*target);
                self.state.loans.remove(target);
                // That can also be over another variable, which has just ended.
                let is_gone = |id: LocalId| id != OUTSIDE && (!self.state.live.has(id) || self.state.stale.has(id));
                if loans.iter().any(|loan| loan.place.local == *target || is_gone(loan.place.local)) {
                    return Err(format!("variable {} comes from itself", target));
                }
                if !loans.is_empty() {
                    loans.sort();
                    loans.dedup();
                    self.state.loans.insert(*target, loans);
                }
            }
            Op::Replace(place, value) => {
                let new = self.whole(value)?;
                let ty = self.write(place)?;
                self.expect(new, ty)?;
                if self.carries(place.local) {
                    return Err("a function that changes variables cannot be replaced".to_string());
                }
                self.touch(place, Use::Write)?;
                self.changed(place);
            }
            Op::Unique(place) => {
                let ty = self.write(place)?;
                if !matches!(self.types.shape(ty), Shape::Box(_) | Shape::Vec(_)) {
                    return Err(format!("{} is not on the heap", show(place)));
                }
                // If it has no other owners, nothing happens.
                if !self.state.unique.contains(place) {
                    self.touch(place, Use::Unique)?;
                    // The copy adds owners to everything in it.
                    self.shared(place);
                    self.unindexed(place);
                    self.state.unique.push(place.clone());
                }
            }
            Op::Release(id) => {
                if self.function.locals[*id].kind != Kind::Owned || !self.state.live.has(*id) {
                    return Err(format!("variable {} has nothing to release", id));
                }
                // Nobody passes a function in this way.
                if self.function.locals[*id].is_lent && self.function.is_given(*id) {
                    return Err(format!("the function in variable {} was not made there", id));
                }
                self.gone(*id);
            }
        }
        Ok(())
    }

    /// An owned variable has no value any more.
    fn gone(&mut self, id: LocalId) {
        self.end(&Place::local(id), Use::Write);
        self.forget(id);
        self.state.live.remove(id);
        self.state.stale.remove(id);
        self.state.loans.remove(&id);
    }

    fn expect(&self, found: TypeId, expected: TypeId) -> Checked<()> {
        match self.types.same(found, expected) {
            true => Ok(()),
            false => Err(format!("a `{}` is not a `{}`", self.types.get(found).name, self.types.get(expected).name)),
        }
    }

    fn operand(&mut self, operand: &Operand, loans: &mut Vec<Loan>) -> Checked<TypeId> {
        match operand {
            Operand::Constant(constant, ty) => self.constant(constant, *ty),
            Operand::Copy(place) => {
                let ty = self.read(place)?;
                self.touch(place, Use::Read)?;
                if self.types.get(ty).counted {
                    if self.carries(place.local) {
                        return Err("a function that changes variables cannot be copied".to_string());
                    }
                    self.shared(place);
                }
                Ok(ty)
            }
            Operand::Move(id) => {
                let ty = self.read(&Place::local(*id))?;
                if self.function.locals[*id].kind != Kind::Owned {
                    return Err(format!("variable {} does not own its value", id));
                }
                if self.function.locals[*id].is_lent {
                    return Err(format!("the function in variable {} cannot leave it", id));
                }
                self.touch(&Place::local(*id), Use::Write)?;
                loans.extend(self.state.loans.get(id).into_iter().flatten().cloned());
                self.gone(*id);
                Ok(ty)
            }
        }
    }

    /// Something that becomes a part of another value, or belongs to another function. That is no place for a function that changes variables.
    fn whole(&mut self, operand: &Operand) -> Checked<TypeId> {
        let mut loans = Vec::new();
        let ty = self.operand(operand, &mut loans)?;
        if loans.is_empty() { Ok(ty) } else { Err("a function that changes variables can only be lent".to_string()) }
    }

    fn constant(&self, constant: &Constant, ty: TypeId) -> Checked<TypeId> {
        let fits = match (constant, self.types.shape(ty)) {
            (Constant::Str(_), Shape::Text) => true,
            (Constant::Bool(_), Shape::Plain(ty)) => *ty == "i1",
            (Constant::Float(_), Shape::Plain(ty)) => matches!(*ty, "float" | "double"),
            (Constant::Int(_) | Constant::Char(_), Shape::Plain(ty)) => ty.starts_with('i') && *ty != "i1",
            _ => false,
        };
        if fits { Ok(ty) } else { Err(format!("this constant is not a `{}`", self.types.get(ty).name)) }
    }

    fn input(&mut self, input: &Input) -> Checked<TypeId> {
        match input {
            Input::Constant(constant, ty) => self.constant(constant, *ty),
            Input::Place(place) => {
                let ty = self.read(place)?;
                self.touch(place, Use::Read)?;
                Ok(ty)
            }
        }
    }

    /// Of a value without parts that are counted.
    fn plain(&mut self, input: &Input) -> Checked<&'static str> {
        let ty = self.input(input)?;
        match self.types.shape(ty) {
            Shape::Plain(ty) => Ok(ty),
            _ => Err(format!("a `{}` is no number", self.types.get(ty).name)),
        }
    }

    fn value(&mut self, target: LocalId, value: &Value, loans: &mut Vec<Loan>) -> Checked<()> {
        let Local { ty, kind, .. } = self.function.locals[target];
        let types = self.types;
        match (value, kind) {
            (Value::Borrow(place), Kind::Borrowed) => {
                let found = self.read(place)?;
                self.expect(found, ty)?;
                self.touch(place, if self.carries(place.local) { Use::Write } else { Use::Read })?;
                self.shared(place);
                // Whoever calls one of the two, it is the same function.
                if self.carries(place.local) {
                    loans.push(Loan { kind: LoanKind::Captured, place: place.clone() });
                // The bits are those of what a borrowed variable came from itself.
                } else if self.function.locals[place.local].kind == Kind::Borrowed {
                    for loan in self.state.loans.get(&place.local).into_iter().flatten() {
                        let mut loan = loan.clone();
                        if loan.kind == LoanKind::Shared {
                            loan.place.path.extend(place.path.iter().cloned());
                        }
                        loans.push(loan);
                    }
                } else {
                    loans.push(Loan { kind: LoanKind::Shared, place: place.clone() });
                }
                return Ok(());
            }
            (Value::Use(Operand::Constant(constant, found)), Kind::Borrowed) => {
                self.constant(constant, *found)?;
                return self.expect(*found, ty);
            }
            (Value::Address(place), Kind::Pointer) => {
                let found = self.write(place)?;
                self.expect(found, ty)?;
                if self.carries(place.local) {
                    return Err("a function that changes variables can only be lent".to_string());
                }
                self.touch(place, Use::Write)?;
                self.changed(place);
                loans.push(Loan { kind: LoanKind::Mut, place: place.clone() });
                return Ok(());
            }
            (Value::Call(callee, signature, args), _) => {
                let places = self.call(callee, signature, args)?;
                self.expect(signature.result, ty)?;
                if signature.gives_mut != (kind == Kind::Pointer) || kind == Kind::Borrowed {
                    return Err("this is the wrong kind of result".to_string());
                }
                if signature.gives_mut {
                    if places.is_empty() {
                        return Err("the pointer comes from nowhere".to_string());
                    }
                    loans.extend(places.into_iter().map(|place| Loan { kind: LoanKind::Mut, place }));
                }
                return Ok(());
            }
            // Bits that nobody counts are the same for a variable that only borrows.
            (_, Kind::Borrowed) if !types.get(ty).counted => {}
            (_, Kind::Owned) => {}
            _ => return Err(format!("variable {} cannot have such a value", target)),
        }
        let shape = types.shape(ty);
        // Something new can be made where it belongs, on the heap.
        let built = match shape {
            Shape::Box(contents) => types.shape(*contents),
            shape => shape,
        };
        let is = |llvm: &str| match shape {
            Shape::Plain(ty) if *ty == llvm => Ok(()),
            _ => Err(format!("the result is not a `{}`", types.get(ty).name)),
        };
        match value {
            Value::Use(operand) => {
                let found = self.operand(operand, loans)?;
                self.expect(found, ty)?;
            }
            Value::Boxed(operand) => {
                let found = self.whole(operand)?;
                let Shape::Box(contents) = shape else { return Err("this is no box".to_string()) };
                self.expect(found, *contents)?;
            }
            Value::Widen(operand) => {
                let found = self.whole(operand)?;
                let (Shape::Enum(from), Shape::Enum(to)) = (types.shape(found), shape) else {
                    return Err("only an `A | B` can be used as one of more types".to_string());
                };
                let has = |case: &Case| to.iter().any(|other| other.number == case.number && self.same_fields(&other.values, &case.values));
                if !from.iter().all(has) {
                    return Err("not all of the types are there".to_string());
                }
            }
            Value::Record(items) => {
                let Shape::Record(fields) = built else { return Err("this has no fields".to_string()) };
                self.parts(items, fields.iter().map(|field| field.ty))?;
            }
            Value::Case(case, items) => {
                let Shape::Enum(cases) = built else { return Err("this has no cases".to_string()) };
                let Some(case) = cases.get(*case) else { return Err("there is no such case".to_string()) };
                self.parts(items, case.values.iter().map(|field| field.ty))?;
            }
            Value::List(items) => match shape {
                Shape::Vec(element) => self.parts(items, items.iter().map(|_| *element))?,
                Shape::Array(element, count) if *count == items.len() as u64 => {
                    self.parts(items, items.iter().map(|_| *element))?
                }
                _ => return Err("this has other elements".to_string()),
            },
            Value::Negate(input) => is(self.plain(input)?)?,
            Value::Not(input) => {
                self.plain(input)?;
                is("i1")?;
            }
            Value::Convert(input) | Value::Count(input) => {
                self.plain(input)?;
                if !matches!(shape, Shape::Plain(_)) {
                    return Err("this is no number".to_string());
                }
            }
            Value::Binary(left, op, right) => {
                let (left, right) = (self.input(left)?, self.input(right)?);
                self.expect(left, right)?;
                let is_comparison =
                    matches!(op, BinaryOp::Eq | BinaryOp::NotEq | BinaryOp::Less | BinaryOp::LessEq | BinaryOp::Greater | BinaryOp::GreaterEq
                        | BinaryOp::AddOverflows | BinaryOp::SubOverflows | BinaryOp::MulOverflows);
                match types.shape(left) {
                    Shape::Plain(_) | Shape::Text if is_comparison => is("i1")?,
                    Shape::Plain(ty) => is(ty)?,
                    Shape::Text if *op == BinaryOp::Add => self.expect(left, ty)?,
                    _ => return Err("there is no such operator".to_string()),
                }
            }
            Value::Length(place) => {
                let found = self.read(place)?;
                self.touch(place, Use::Read)?;
                if !matches!(types.shape(found), Shape::Vec(_)) {
                    return Err("only a `Vec` has a length".to_string());
                }
                is("i32")?;
            }
            Value::Func(_) | Value::Closure(..) if !matches!(shape, Shape::Func(_)) => return Err("this is no function".to_string()),
            Value::Func(_) => {}
            Value::Closure(_, params, args) => {
                let (changed, read) = self.pass(args, params, true)?;
                self.apart(&changed, &read)?;
                let captured = args.iter().filter_map(|arg| if let Arg::Mut(place) | Arg::Lend(place) = arg { Some(place.clone()) } else { None });
                loans.extend(captured.map(|place| Loan { kind: LoanKind::Captured, place }));
                // It is in its variable, and not on the heap. So nobody may have a copy of it, as if it changed something that nobody here knows.
                if self.function.locals[target].is_lent {
                    loans.push(Loan { kind: LoanKind::Captured, place: Place::local(OUTSIDE) });
                }
            }
            Value::Borrow(_) | Value::Address(_) | Value::Call(..) => return Err(format!("variable {} cannot have such a value", target)),
        }
        Ok(())
    }

    fn parts(&mut self, items: &[Operand], expected: impl ExactSizeIterator<Item = TypeId>) -> Checked<()> {
        if items.len() != expected.len() {
            return Err("it has other parts".to_string());
        }
        for (item, ty) in items.iter().zip(expected) {
            let found = self.whole(item)?;
            self.expect(found, ty)?;
        }
        Ok(())
    }

    /// Gives the places that the function can change.
    fn call(&mut self, callee: &Callee, signature: &Signature, args: &[Arg]) -> Checked<Vec<Place>> {
        let mut params = signature.params.clone();
        if let Callee::Value = callee {
            let Some(Arg::Lend(place)) = args.first() else { return Err("there is no function to call".to_string()) };
            let ty = self.read(place)?;
            let Shape::Func(found) = self.types.shape(ty) else { return Err("this is no function".to_string()) };
            if !self.types.same_signature(found, signature) {
                return Err("the function has another type".to_string());
            }
            params.insert(0, Param { ty, kind: Kind::Pointer, is_lent: true });
        }
        let (changed, read) = self.pass(args, &params, false)?;
        self.apart(&changed, &read)?;
        Ok(args.iter().filter_map(|arg| if let Arg::Mut(place) = arg { Some(place.clone()) } else { None }).collect())
    }

    /// What somebody gets who is called, or a function without a name that is made. The places that it can change, and those that it only sees.
    fn pass<'p>(&mut self, args: &'p [Arg], params: &[Param], is_captured: bool) -> Checked<(Vec<&'p Place>, Vec<&'p Place>)> {
        if args.len() != params.len() {
            return Err("this needs another number of values".to_string());
        }
        let (mut changed, mut read) = (Vec::new(), Vec::new());
        for (arg, param) in args.iter().zip(params) {
            match (arg, param.kind) {
                (Arg::Own(operand), kind) if kind == if is_captured { Kind::Borrowed } else { Kind::Owned } => {
                    let found = self.whole(operand)?;
                    self.expect(found, param.ty)?;
                }
                (Arg::Borrow(Input::Constant(constant, ty)), Kind::Borrowed) if !is_captured => {
                    let found = self.constant(constant, *ty)?;
                    self.expect(found, param.ty)?;
                }
                (Arg::Borrow(Input::Place(place)), Kind::Borrowed) if !is_captured => {
                    let found = self.read(place)?;
                    self.expect(found, param.ty)?;
                    if self.carries(place.local) {
                        return Err("a function that changes variables can only be lent".to_string());
                    }
                    self.touch(place, Use::Read)?;
                    // It can make itself an owner.
                    self.shared(place);
                    read.push(place);
                }
                (Arg::Mut(place), Kind::Pointer) if !param.is_lent => {
                    let ty = self.write(place)?;
                    self.expect(ty, param.ty)?;
                    if self.carries(place.local) {
                        return Err("a function that changes variables can only be lent".to_string());
                    }
                    self.touch(place, Use::Write)?;
                    self.changed(place);
                    changed.push(place);
                }
                // A function that is lent is only called, and never replaced. So this also works if it is only borrowed here.
                (Arg::Lend(place), Kind::Pointer) if param.is_lent => {
                    let ty = self.read(place)?;
                    self.expect(ty, param.ty)?;
                    // Two others cannot have the same one, since the first could call it while it changes something itself.
                    if self.carries(place.local) {
                        self.touch(place, Use::Write)?;
                        self.changed(place);
                        changed.push(place);
                    } else {
                        self.touch(place, Use::Read)?;
                        self.shared(place);
                        read.push(place);
                    }
                }
                _ => return Err("this is passed in the wrong way".to_string()),
            }
        }
        Ok((changed, read))
    }

    /// While a function runs, nothing that it can change may be used by another argument.
    fn apart(&self, changed: &[&Place], read: &[&Place]) -> Checked<()> {
        for (index, place) in changed.iter().enumerate() {
            for other in changed[..index].iter().chain(read) {
                if place.local == other.local && overlaps(&place.path, &other.path) {
                    return Err(format!("{} is changed, but also used by another argument", show(place)));
                }
            }
        }
        // Those that came from what another argument changes are not valid any more.
        for place in changed.iter().chain(read) {
            if !self.state.live.has(place.local) || self.state.stale.has(place.local) {
                return Err(format!("variable {} comes from what another argument uses", place.local));
            }
        }
        // Another argument can also have got a copy of what is around it.
        for place in changed.iter().chain(read) {
            self.read(place)?;
        }
        let owned = changed.iter().filter(|place| !self.only_reads(place.local));
        owned.map(|place| self.write(place).map(|_| ())).collect()
    }
}

fn show(place: &Place) -> String {
    let mut shown = String::new();
    let _ = write!(shown, "`{}`", text::place(place));
    shown
}
