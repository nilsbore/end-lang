//! Makes two ordinary functions from one with a `yield`: what a call does, which is to make a state, and the `next` that goes on with it.
//!
//! The state is a tuple. First comes a number that says where to go on, and then a slot for each variable that is still needed after some
//! `yield`. `next` uses these where they are, in the state of whoever calls it. So the last form of a program knows nothing about generators,
//! and its checker makes sure that this file is right.
//!
//! A slot is an `Option`, as there are times when its variable has no value, and the caller can release the state at any time. Only numbers and
//! the like always have one. What is known about the case of an `Option` ends when that changes, and when the function gives a value. So `next`
//! looks at it again after that, which LLVM leaves out where it is clear.

use crate::checker::types::{Env, Prim, Ty};
use crate::diagnostics::Span;
use crate::ir::*;
use crate::lower::reachable;
use crate::release::{liveness, place_releases, release, settle, Live, Tracked};
use std::collections::{BTreeSet, HashMap};

/// What becomes of the body of a function with a `yield`.
#[derive(Debug)]
pub struct Generator {
    /// Gets a `mut` of the state, and gives an `Option`.
    pub next: Function,
    /// The types in the state, after the number.
    pub slots: Vec<Ty>,
}

/// The variable of `next` with the address of the state.
const STATE: LocalId = 0;
/// Stands for the result until all variables are known.
const RESULT: LocalId = usize::MAX;
const NONE: usize = 0;
const SOME: usize = 1;
/// Where nothing goes on any more.
const DONE: i128 = -1;

fn i32_() -> Ty {
    Ty::Prim(Prim::Int(32, true))
}

fn number(value: i128) -> Operand {
    Operand::Constant(Constant::Int(value), i32_())
}

/// The value of a slot that is no `Option`, while its variable has none.
fn zero(ty: &Ty) -> Option<Constant> {
    match ty {
        Ty::Prim(Prim::Int(..)) => Some(Constant::Int(0)),
        Ty::Prim(Prim::Float(_)) => Some(Constant::Float(0.0)),
        Ty::Prim(Prim::Bool) => Some(Constant::Bool(false)),
        Ty::Prim(Prim::Char) => Some(Constant::Char('\0')),
        _ => None,
    }
}

/// `body` is a `next` that still has its variables, whose first ones are the parameters of the function, and all of these own their values. Nothing
/// has decided yet when they are released. `params` says how the function gets them, and `state` is the type of its result.
pub fn split(env: &Env, mut body: Function, params: &[LocalKind], state: &Ty) -> Function {
    decide_flags(&mut body);
    settle(&mut body);
    body.params = 0;
    let (_, kept) = live_at_yields(&body);
    // What is borrowed from a variable would have to find that again. Another owner is as good, since nothing changes it in the meantime.
    for id in &kept {
        let local = &mut body.locals[*id];
        if local.kind == LocalKind::Borrowed {
            local.kind = LocalKind::Owned;
            local.needs.clear();
        }
    }
    for statement in body.blocks.iter_mut().flat_map(|block| &mut block.statements) {
        if let Statement::Assign { target, value: Value::Use(Operand::Place(_, mode @ Mode::Borrow)), .. } = statement {
            if target.path.is_empty() && kept.contains(&target.local) {
                *mode = Mode::Copy;
            }
        }
    }
    place_releases(&mut body);
    let from = take_params(env, &mut body, params.len());

    let (live, kept) = live_at_yields(&body);
    // If the state is released early, the last variable goes first, as at the end of a block.
    let kept: Vec<LocalId> = kept.into_iter().rev().collect();
    let option = env.prelude_type("Option").expect("the prelude has it");
    let types: Vec<Ty> = kept.iter().map(|id| {
        let LocalDef { ty, kind, name, .. } = &body.locals[*id];
        assert!(*kind == LocalKind::Owned, "`{}` cannot be kept until a generator goes on", name);
        if zero(ty).is_some() { ty.clone() } else { Ty::Named(option, vec![ty.clone()]) }
    }).collect();

    let made = make(&body, params, state, &kept, &types, &from);
    let stored = |(slot, id): (usize, &LocalId)| {
        let is_shown = |id: &LocalId| body.locals[*id].scope.is_some();
        // A loop that takes over a parameter has no name for it.
        let named = Some(id).filter(|id| is_shown(id)).or_else(|| from.get(id).filter(|id| is_shown(id)))?;
        let LocalDef { name, scope, .. } = &body.locals[*named];
        Some(Stored { name: name.clone(), scope: scope.clone()?, at: slot + 1, is_option: zero(&body.locals[*id].ty).is_none() })
    };
    let stored = kept.iter().enumerate().filter_map(stored).collect();
    let slots = kept.iter().enumerate().map(|(slot, id)| (*id, Slot { at: slot + 1, ty: types[slot].clone(), is_option: zero(&body.locals[*id].ty).is_none() })).collect();
    share_numbers(&mut body);
    let next = Function { stored, ..Splitter::split(body, slots, &live, state) };
    Function { generator: Some(Box::new(Generator { next, slots: types })), ..made }
}

/// A loop has a variable that says if it goes on, which would be in the state and looked at in every round. Mostly, it is clear at each place where the loop
/// ends or starts what is in it, so that they can go to the right block themselves.
fn decide_flags(body: &mut Function) {
    read_constants(body);
    // Those that only ever get `true` or `false`
    let mut is_flag: Vec<bool> = body.locals.iter().map(|local| local.ty == Ty::Prim(Prim::Bool) && local.kind == LocalKind::Owned).collect();
    (0..body.params).for_each(|id| is_flag[id] = false);
    let result = body.result();
    is_flag[result] = false;
    for statement in body.blocks.iter().flat_map(|block| &block.statements) {
        if let Statement::Assign { target, value, .. } = statement {
            is_flag[target.local] &= matches!(value, Value::Use(Operand::Constant(Constant::Bool(_), _)));
            value.parts().1.into_iter().for_each(|place| is_flag[place.local] = false);
        }
    }
    let flags: Vec<LocalId> = (0..is_flag.len()).filter(|id| is_flag[*id]).collect();
    for flag in flags {
        let given = |block: &Block| {
            block.statements.iter().rev().find_map(|statement| match statement {
                Statement::Assign { target, value: Value::Use(Operand::Constant(Constant::Bool(value), _)), .. } if target.local == flag => Some(*value),
                _ => None,
            })
        };
        // Where control goes from this block, if the flag is this.
        let after = |blocks: &[Block], mut target: BlockId, value: bool| {
            for _ in 0..blocks.len() {
                let block = &blocks[target];
                target = match &block.end {
                    _ if !block.statements.is_empty() => break,
                    End::Goto(next) => *next,
                    End::Branch(Operand::Place(place, _), yes, no) if place.local == flag => if value { *yes } else { *no },
                    _ => break,
                };
            }
            target
        };
        for index in 0..body.blocks.len() {
            if let (Some(value), End::Goto(target)) = (given(&body.blocks[index]), &body.blocks[index].end) {
                body.blocks[index].end = End::Goto(after(&body.blocks, *target, value));
            }
        }
        body.blocks = reachable(std::mem::take(&mut body.blocks));
        // What it can be at the start of each block: `false`, `true`
        let mut can_be = vec![[false; 2]; body.blocks.len()];
        let mut is_seen = vec![false; body.blocks.len()];
        let mut work = vec![0];
        while let Some(index) = work.pop() {
            let block = &body.blocks[index];
            let values = given(block).map_or(can_be[index], |value| [!value, value]);
            for target in block.end.targets() {
                let new = [can_be[target][0] | values[0], can_be[target][1] | values[1]];
                if new != can_be[target] || !std::mem::replace(&mut is_seen[target], true) {
                    can_be[target] = new;
                    work.push(target);
                }
            }
        }
        for (index, block) in body.blocks.iter_mut().enumerate() {
            let value = given(block).or(if let [no, true] = can_be[index] { (!no).then_some(true) } else { can_be[index][0].then_some(false) });
            if let (End::Branch(Operand::Place(place, _), yes, no), Some(value)) = (&block.end, value) {
                if place.local == flag {
                    block.end = End::Goto(if value { *yes } else { *no });
                }
            }
        }
        body.blocks = reachable(std::mem::take(&mut body.blocks));
        let is_read = body.blocks.iter().any(|block| {
            let in_statement = |statement: &Statement| matches!(statement, Statement::Assign { value, .. } if value.parts().0.into_iter().any(|operand| reads(operand, flag)));
            block.statements.iter().any(in_statement) || matches!(&block.end, End::Branch(condition, ..) if reads(condition, flag))
        });
        if !is_read {
            let sets = |statement: &Statement| matches!(statement, Statement::Assign { target, .. } if target.local == flag);
            body.blocks.iter_mut().for_each(|block| block.statements.retain(|statement| !sets(statement)));
        }
    }
}

/// Temporary variables that are only set once, to `true` or `false`, are not needed.
fn read_constants(body: &mut Function) {
    let mut found: Vec<Vec<Option<bool>>> = vec![Vec::new(); body.locals.len()];
    for statement in body.blocks.iter().flat_map(|block| &block.statements) {
        if let Statement::Assign { target, value, .. } = statement {
            found[target.local].push(match value {
                Value::Use(Operand::Constant(Constant::Bool(value), _)) => Some(*value),
                _ => None,
            });
            value.parts().1.into_iter().for_each(|place| found[place.local].push(None));
        }
    }
    let result = body.result();
    let known = |id: LocalId| match found[id][..] {
        [Some(value)] if id >= body.params && id != result && body.locals[id].name.is_empty() && body.locals[id].kind == LocalKind::Owned => Some(value),
        _ => None,
    };
    let known: Vec<Option<bool>> = (0..body.locals.len()).map(known).collect();
    let replace = |operand: &mut Operand| {
        if let Operand::Place(place, _) = operand {
            if let Some(value) = known[place.local] {
                *operand = Operand::Constant(Constant::Bool(value), Ty::Prim(Prim::Bool));
            }
        }
    };
    for block in &mut body.blocks {
        block.statements.retain(|statement| !matches!(statement, Statement::Assign { target, .. } if known[target.local].is_some()));
        for statement in &mut block.statements {
            if let Statement::Assign { value, .. } = statement {
                value.parts_mut().0.into_iter().for_each(replace);
            }
        }
        if let End::Branch(condition, ..) = &mut block.end {
            replace(condition);
        }
    }
}

fn reads(operand: &Operand, id: LocalId) -> bool {
    matches!(operand, Operand::Place(place, _) if place.local == id)
}

/// In `for x in it.give`, the loop has a variable of its own, which gets the parameter. They never have a value at the same time, so a single slot is enough, and
/// the value is there from the start. Gives the parameter for each such variable.
///
/// Not if a program can tell when it is released: a generator that never started releases its parameters, and the last one goes first.
fn take_params(env: &Env, body: &mut Function, params: usize) -> HashMap<LocalId, LocalId> {
    let mut assigned = vec![0; body.locals.len()];
    for statement in body.blocks.iter().flat_map(|block| &block.statements) {
        if let Statement::Assign { target, .. } = statement {
            assigned[target.local] += usize::from(target.path.is_empty());
        }
    }
    let mut from = HashMap::new();
    let result = body.result();
    for index in 0..body.blocks.len() {
        let mut at = 0;
        while at < body.blocks[index].statements.len() {
            let found = match &body.blocks[index].statements[at] {
                Statement::Assign { target, value: Value::Use(Operand::Place(source, Mode::Move)), .. } if target.path.is_empty() && source.path.is_empty() => Some((target.local, source.local)),
                _ => None,
            };
            let is_same = |(new, param): &(LocalId, LocalId)| {
                let (new, param) = (*new, *param);
                let kinds = (body.locals[new].kind, body.locals[param].kind);
                param < params && new >= params && new != result && assigned[new] == 1 && assigned[param] == 0
                    && kinds == (LocalKind::Owned, LocalKind::Owned) && body.locals[new].ty == body.locals[param].ty && !env.is_kept(&body.locals[param].ty)
            };
            let Some((new, param)) = found.filter(is_same) else {
                at += 1;
                continue;
            };
            body.blocks[index].statements.remove(at);
            rename(body, param, new);
            from.insert(new, param);
        }
    }
    from
}

/// A `yield` at the end of a loop often goes on where the start does, or another one. Then they can have the same number.
fn share_numbers(body: &mut Function) {
    let targets: Vec<BlockId> = (0..body.blocks.len()).map(|index| first_work(&body.blocks, index)).collect();
    for block in &mut body.blocks {
        if let End::Yield(target) = &mut block.end {
            *target = targets[*target];
        }
    }
}

/// Where something happens, from this block on.
fn first_work(blocks: &[Block], mut index: BlockId) -> BlockId {
    for _ in 0..blocks.len() {
        match &blocks[index] {
            Block { statements, end: End::Goto(next), .. } if statements.iter().all(|statement| matches!(statement, Statement::Keep(_) | Statement::Give(_))) => index = *next,
            _ => break,
        }
    }
    index
}

/// Every use of one variable becomes one of another.
fn rename(body: &mut Function, old: LocalId, new: LocalId) {
    let id = |id: &mut LocalId| if *id == old { *id = new };
    let place = |place: &mut Place| {
        id(&mut place.local);
        for step in &mut place.path {
            if let Step::Element(index, _) = step {
                if let Operand::Place(at, _) = &mut **index {
                    id(&mut at.local);
                }
            }
        }
    };
    let operand = |operand: &mut Operand| if let Operand::Place(at, _) = operand { place(at) };
    body.locals.iter_mut().flat_map(|local| &mut local.needs).for_each(id);
    for block in &mut body.blocks {
        for statement in &mut block.statements {
            match statement {
                Statement::Assign { target, value, .. } => {
                    place(target);
                    let (operands, places) = value.parts_mut();
                    operands.into_iter().for_each(operand);
                    places.into_iter().for_each(place);
                }
                Statement::Release(at) => place(at),
                Statement::Keep(at) | Statement::Give(at) => id(at),
            }
        }
        match &mut block.end {
            End::Branch(condition, ..) => operand(condition),
            End::IsVariant(at, ..) | End::IsType(at, ..) => place(at),
            End::Goto(_) | End::Return | End::Yield(_) | End::Unreachable => {}
        }
    }
}

/// What is live at the start of each block, and what is at the start or after some `yield`.
fn live_at_yields(body: &Function) -> (Vec<Live>, BTreeSet<LocalId>) {
    // There is only one value without any size, so nobody has to remember it.
    let has_size = |(id, local): (LocalId, &LocalDef)| id != body.result() && !local.ty.is_unit();
    let all = body.locals.iter().enumerate().map(has_size).collect();
    let live = liveness(body, &Tracked::new(body, all));
    let targets = body.blocks.iter().filter_map(|block| if let End::Yield(target) = block.end { Some(target) } else { None });
    let kept = targets.chain([0]).flat_map(|target| &live[target]).copied().collect();
    (live, kept)
}

/// The function itself, which only puts its arguments into a new state.
fn make(body: &Function, params: &[LocalKind], state: &Ty, kept: &[LocalId], types: &[Ty], from: &HashMap<LocalId, LocalId>) -> Function {
    let span = 0..0;
    let mut locals: Vec<LocalDef> = body.locals[..params.len()].iter().zip(params).map(|(local, kind)| LocalDef { kind: *kind, needs: Vec::new(), ..local.clone() }).collect();
    let mut statements = Vec::new();
    let mut items = vec![number(0)];
    for (id, ty) in kept.iter().zip(types) {
        let param = from.get(id).copied().or((*id < params.len()).then_some(*id)).map(|id| Operand::Place(Place::local(id), Mode::Copy));
        items.push(match (zero(ty), param) {
            (Some(_), Some(param)) => param,
            (Some(constant), None) => Operand::Constant(constant, ty.clone()),
            (None, param) => {
                let value = Value::Variant(param.is_some() as usize, param.into_iter().collect());
                locals.push(LocalDef::new(ty.clone(), LocalKind::Owned));
                let slot = Place::local(locals.len() - 1);
                statements.push(Statement::Assign { target: slot.clone(), value, span: span.clone() });
                Operand::Place(slot, Mode::Copy)
            }
        });
    }
    locals.push(LocalDef::new(state.clone(), LocalKind::Owned));
    statements.push(Statement::Assign { target: Place::local(locals.len() - 1), value: Value::Tuple(items), span });
    let mut made = Function { locals, params: params.len(), blocks: vec![Block { statements, end: End::Return, span: 0..0 }], ..Function::default() };
    release(&mut made);
    made
}

#[derive(Clone)]
struct Slot {
    /// Its position in the state.
    at: usize,
    ty: Ty,
    is_option: bool,
}

impl Slot {
    fn place(&self) -> Place {
        Place::local(STATE).then(Step::Item(self.at))
    }

    /// Of the variable in it, if that has a value.
    fn inside(&self) -> Place {
        if self.is_option { self.place().then(Step::Value(SOME, 0)) } else { self.place() }
    }
}

struct Splitter {
    slots: HashMap<LocalId, Slot>,
    /// The state, and then the variables of the body, of which those with a slot are not used any more. The result of the body is its last one.
    locals: Vec<LocalDef>,
    result: LocalId,
    /// The start, and then the blocks of the body.
    blocks: Vec<Block>,
    current: BlockId,
    /// The blocks where each `yield` goes on, from the first number.
    resumed: Vec<BlockId>,
}

impl Splitter {
    fn split(body: Function, slots: HashMap<LocalId, Slot>, live: &[Live], state: &Ty) -> Function {
        let result = body.result();
        let mut locals = vec![LocalDef { name: "state".to_string(), ..LocalDef::new(state.clone(), LocalKind::Pointer) }];
        // Those in the state are in `Function::stored`.
        let scope = |id: LocalId, scope: Option<Span>| scope.filter(|_| !slots.contains_key(&id));
        locals.extend(body.locals.into_iter().enumerate().map(|(id, local)| LocalDef { needs: Vec::new(), scope: scope(id, local.scope), ..local }));
        let result_def = locals.pop().expect("there is a result");
        let mut splitter = Splitter { slots, locals, result, blocks: Vec::new(), current: 0, resumed: vec![first_work(&body.blocks, 0)] };
        splitter.blocks.resize_with(body.blocks.len() + 1, Block::default);
        for (index, block) in body.blocks.into_iter().enumerate() {
            splitter.current = index + 1;
            splitter.block(block);
        }
        splitter.start(live);
        let Splitter { mut locals, mut blocks, .. } = splitter;
        locals.push(result_def);
        for statement in blocks.iter_mut().flat_map(|block| &mut block.statements) {
            if let Statement::Assign { target, .. } = statement {
                if target.local == RESULT {
                    target.local = locals.len() - 1;
                }
            }
        }
        Function { locals, params: 1, blocks, closures: body.closures, ..Function::default() }
    }

    /// Finds out where to go on.
    fn start(&mut self, live: &[Live]) {
        self.current = 0;
        for (number_, target) in self.resumed.clone().into_iter().enumerate() {
            let is_here = self.temporary(&Ty::Prim(Prim::Bool));
            let at = Operand::Place(Place::local(STATE).then(Step::Item(0)), Mode::Borrow);
            self.assign(is_here.clone(), Value::Binary(at, crate::ast::BinaryOp::Eq, number(number_ as i128)));
            let (here, other) = (self.new_block(), self.new_block());
            self.end_then(End::Branch(Operand::Place(is_here, Mode::Borrow), here, other), here);
            let needed: Vec<Slot> = live[target].iter().filter_map(|id| self.slots.get(id)).cloned().collect();
            needed.iter().for_each(|slot| self.has_value(slot));
            self.end_then(End::Goto(target + 1), other);
        }
        self.assign(Place::local(RESULT), Value::Variant(NONE, Vec::new()));
        self.blocks[self.current].end = End::Return;
    }

    fn new_block(&mut self) -> BlockId {
        self.blocks.push(Block::default());
        self.blocks.len() - 1
    }

    fn end_then(&mut self, end: End, next: BlockId) {
        self.blocks[self.current].end = end;
        self.current = next;
    }

    fn push(&mut self, statement: Statement) {
        self.blocks[self.current].statements.push(statement);
    }

    fn assign(&mut self, target: Place, value: Value) {
        self.push(Statement::Assign { target, value, span: 0..0 });
    }

    fn temporary(&mut self, ty: &Ty) -> Place {
        self.locals.push(LocalDef::new(ty.clone(), LocalKind::Owned));
        Place::local(self.locals.len() - 1)
    }

    /// Put something else into a part of the state.
    fn replace(&mut self, place: Place, value: Operand) {
        self.push(Statement::Release(place.clone()));
        self.assign(place, Value::Use(value));
    }

    /// The variable of this slot gets a value, or has none any more.
    fn fill(&mut self, slot: &Slot, value: Option<Operand>) {
        let value = match value {
            Some(value) if !slot.is_option => return self.replace(slot.place(), value),
            None if !slot.is_option => return,
            value => value,
        };
        let has_value = value.is_some();
        let new = self.temporary(&slot.ty);
        self.assign(new.clone(), Value::Variant(if has_value { SOME } else { NONE }, value.into_iter().collect()));
        self.replace(slot.place(), Operand::Place(new, Mode::Move));
        if has_value {
            self.has_value(slot);
        }
    }

    /// Lets the checker know that there is a value.
    fn has_value(&mut self, slot: &Slot) {
        if slot.is_option {
            let (yes, never) = (self.new_block(), self.new_block());
            self.end_then(End::IsVariant(slot.place(), SOME, yes, never), yes);
        }
    }

    fn block(&mut self, block: Block) {
        let mut statements = block.statements.into_iter().peekable();
        while let Some(statement) = statements.next() {
            match statement {
                // `release` has done what they say.
                Statement::Keep(_) | Statement::Give(_) => {}
                Statement::Release(place) => {
                    let is_part = !place.path.is_empty() || self.locals[place.local + 1].kind == LocalKind::Pointer;
                    if is_part {
                        // Both are about the same place, and stay next to each other.
                        let Some(Statement::Assign { mut value, span, .. }) = statements.next() else { unreachable!("{:?} stays empty", place) };
                        self.value(&mut value);
                        let place = self.place(place);
                        self.push(Statement::Release(place.clone()));
                        self.push(Statement::Assign { target: place, value, span });
                    } else if let Some(slot) = self.slots.get(&place.local).cloned() {
                        self.fill(&slot, None);
                    } else {
                        self.push(Statement::Release(Place::local(place.local + 1)));
                    }
                }
                Statement::Assign { target, mut value, span } => {
                    self.value(&mut value);
                    let Some(slot) = self.slots.get(&target.local).cloned() else {
                        let target = self.place(target);
                        self.push(Statement::Assign { target, value, span });
                        continue;
                    };
                    debug_assert!(target.path.is_empty(), "{:?}", target);
                    let value = match value {
                        Value::Use(value) => value,
                        value => {
                            let new = self.temporary(&self.locals[target.local + 1].ty.clone());
                            self.push(Statement::Assign { target: new.clone(), value, span });
                            Operand::Place(new, if slot.is_option { Mode::Move } else { Mode::Copy })
                        }
                    };
                    self.fill(&slot, Some(value));
                }
            }
        }
        self.blocks[self.current].span = block.span;
        let mut end = block.end;
        for target in end.targets_mut() {
            *target += 1;
        }
        match &mut end {
            End::Branch(condition, ..) => self.operand(condition),
            End::IsVariant(place, ..) | End::IsType(place, ..) => *place = self.place(place.clone()),
            End::Goto(_) | End::Unreachable => {}
            End::Yield(target) => {
                let target = *target - 1;
                let known = self.resumed.iter().position(|other| *other == target);
                let at = known.unwrap_or_else(|| {
                    self.resumed.push(target);
                    self.resumed.len() - 1
                });
                self.replace(Place::local(STATE).then(Step::Item(0)), number(at as i128));
                end = End::Return;
            }
            End::Return => self.replace(Place::local(STATE).then(Step::Item(0)), number(DONE)),
        }
        self.blocks[self.current].end = end;
    }

    fn value(&mut self, value: &mut Value) {
        let (operands, places) = value.parts_mut();
        operands.into_iter().for_each(|operand| self.operand(operand));
        places.into_iter().for_each(|place| *place = self.place(place.clone()));
    }

    fn operand(&mut self, operand: &mut Operand) {
        let Operand::Place(place, mode) = operand else { return };
        let taken = self.slots.get(&place.local).filter(|slot| *mode == Mode::Move && slot.is_option).cloned();
        let Some(slot) = taken else {
            *place = self.place(place.clone());
            return;
        };
        // There is no way to leave a hole, so it has two owners for a moment.
        let own = self.temporary(&self.locals[place.local + 1].ty.clone());
        self.assign(own.clone(), Value::Use(Operand::Place(slot.inside(), Mode::Copy)));
        self.fill(&slot, None);
        *place = own;
    }

    fn place(&mut self, place: Place) -> Place {
        let Place { local, path } = place;
        if local == self.result {
            return Place { local: RESULT, path };
        }
        let mut new = match self.slots.get(&local) {
            Some(slot) => slot.inside(),
            None => Place::local(local + 1),
        };
        for mut step in path {
            if let Step::Element(index, _) = &mut step {
                if let Operand::Place(at, _) = &mut **index {
                    debug_assert!(at.path.is_empty(), "{:?} is no index", at);
                    *at = match self.slots.get(&at.local).cloned() {
                        // The position has to be a variable.
                        Some(slot) => {
                            let own = self.temporary(&slot.ty);
                            self.assign(own.clone(), Value::Use(Operand::Place(slot.inside(), Mode::Copy)));
                            own
                        }
                        None => Place::local(at.local + 1),
                    };
                }
            }
            new.path.push(step);
        }
        new
    }
}
