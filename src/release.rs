//! Decides when variables release what they hold.
//!
//! A variable is live while something may still read it. At its last use it is moved if the use
//! needs a value of its own, and released otherwise. A variable that is only needed on one side of
//! a branch is released at the start of the other.
//!
//! This relies on every live variable having a value, which the type checker made sure of.

use crate::checker::types::{Prim, Ty};
use crate::ir::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub type Live = BTreeSet<LocalId>;

pub fn release(function: &mut Function) {
    if function.blocks.is_empty() {
        return;
    }
    settle(function);
    place_releases(function);
}

/// The same, once `settle` has decided about what is given away.
pub fn place_releases(function: &mut Function) {
    let result = function.result();
    let tracked: Vec<bool> = function
        .locals
        .iter()
        .enumerate()
        // The caller gets the result. Most other types could hold something, once their type
        // parameters are known.
        .map(|(id, local)| {
            let plain = matches!(local.ty, Ty::Prim(prim) if prim != Prim::String);
            local.kind == LocalKind::Owned && id != result && !plain && !local.ty.is_unit()
        })
        .collect();
    let tracked = &Tracked::new(function, tracked);
    let live_at_start = liveness(function, tracked);

    let count = function.blocks.len();
    for index in 0..count {
        // Where control goes, something may have to be released on the way.
        let block = &function.blocks[index];
        let mut at_end = end_uses(&block.end, tracked);
        let mut end = std::mem::take(&mut function.blocks[index].end);
        let targets: Vec<BlockId> = end.targets_mut().into_iter().map(|target| *target).collect();
        for target in &targets {
            at_end.extend(&live_at_start[*target]);
        }
        let mut detours: HashMap<BlockId, BlockId> = HashMap::new();
        for target in end.targets_mut() {
            let dead: Vec<LocalId> = at_end.difference(&live_at_start[*target]).copied().collect();
            if dead.is_empty() {
                continue;
            }
            let blocks = &mut function.blocks;
            let old = *target;
            *target = *detours.entry(old).or_insert_with(|| {
                let statements = dead.into_iter().map(|id| Statement::Release(Place::local(id)));
                blocks.push(Block { statements: statements.collect(), end: End::Goto(old), span: 0..0 });
                blocks.len() - 1
            });
        }
        function.blocks[index].end = end;

        let statements = std::mem::take(&mut function.blocks[index].statements);
        let mut live = at_end;
        let mut reversed = Vec::new();
        for mut statement in statements.into_iter().rev() {
            let uses = uses(&statement, tracked);
            let defined = defined(&statement).filter(|id| tracked.is(*id));
            debug_assert!(defined.map_or(true, |id| !uses.contains_key(&id)), "{:?}", statement);
            let mut dead: Vec<LocalId> = Vec::new();
            if let Some(id) = defined {
                if !live.remove(&id) {
                    dead.push(id);
                }
            }
            for (id, times) in &uses {
                if live.insert(*id) && !(*times == 1 && try_move(&mut statement, *id)) {
                    dead.push(*id);
                }
            }
            reversed.extend(dead.into_iter().map(|id| Statement::Release(Place::local(id))));
            reversed.push(statement);
        }
        if index == 0 {
            // Parameters that nothing reads.
            let unused = (0..function.params).filter(|id| tracked.is(*id) && !live.contains(id));
            reversed.extend(unused.map(|id| Statement::Release(Place::local(id))));
        }
        reversed.reverse();
        function.blocks[index].statements = reversed;
    }
}

/// Follows variables that are kept until the end of their block, but given away on some paths.
///
/// Once one is given away, its new owner decides, so nothing keeps it any more. Where such a path meets one that still
/// has the value, that is kept until there, and not longer.
pub fn settle(function: &mut Function) {
    let marks = function.blocks.iter().flat_map(|block| &block.statements);
    let given: Live = marks.filter_map(|statement| match statement {
        Statement::Give(id) => Some(*id),
        _ => None,
    }).collect();
    if given.is_empty() {
        return;
    }
    let after = |block: &Block, mut holding: Live| {
        for statement in &block.statements {
            match statement {
                Statement::Give(id) | Statement::Keep(id) => drop(holding.remove(id)),
                statement => holding.extend(defined(statement).filter(|id| given.contains(id))),
            }
        }
        holding
    };
    // What has a value of its own at the start of each block, on every path to it.
    let mut at_start: Vec<Option<Live>> = vec![None; function.blocks.len()];
    at_start[0] = Some(given.iter().copied().filter(|id| *id < function.params).collect());
    let mut work = vec![0];
    while let Some(index) = work.pop() {
        let block = &function.blocks[index];
        let holding = after(block, at_start[index].clone().unwrap_or_default());
        for target in block.end.targets() {
            let new = match &at_start[target] {
                Some(old) => old.intersection(&holding).copied().collect(),
                None => holding.clone(),
            };
            if at_start[target].as_ref() != Some(&new) {
                at_start[target] = Some(new);
                work.push(target);
            }
        }
    }
    for index in 0..at_start.len() {
        let mut holding = at_start[index].clone().unwrap_or_default();
        let at_end = after(&function.blocks[index], holding.clone());
        function.blocks[index].statements.retain(|statement| match statement {
            Statement::Give(id) => {
                holding.remove(id);
                false
            }
            Statement::Keep(id) => !given.contains(id) || holding.remove(id),
            statement => {
                holding.extend(defined(statement).filter(|id| given.contains(id)));
                true
            }
        });
        let mut end = std::mem::take(&mut function.blocks[index].end);
        for target in end.targets_mut() {
            let next = at_start[*target].clone().unwrap_or_default();
            // The last one goes first.
            let kept: Vec<Statement> = at_end.iter().rev().filter(|id| !next.contains(id)).map(|id| Statement::Keep(*id)).collect();
            if !kept.is_empty() {
                function.blocks.push(Block { statements: kept, end: End::Goto(*target), span: 0..0 });
                *target = function.blocks.len() - 1;
            }
        }
        function.blocks[index].end = end;
    }
}

/// The variables that release something.
pub struct Tracked {
    /// For each variable, the ones that it needs to still have their value. For most, that is
    /// the variable itself. For something borrowed, it is what that was borrowed from.
    owners: Vec<Vec<LocalId>>,
}

impl Tracked {
    pub fn new(function: &Function, tracked: Vec<bool>) -> Self {
        let owners = |id: LocalId| {
            let mut all = vec![id];
            let mut index = 0;
            while let Some(id) = all.get(index).copied() {
                index += 1;
                for needed in &function.locals[id].needs {
                    if !all.contains(needed) {
                        all.push(*needed);
                    }
                }
            }
            all.retain(|id| tracked[*id]);
            all
        };
        Tracked { owners: (0..function.locals.len()).map(owners).collect() }
    }

    fn is(&self, id: LocalId) -> bool {
        self.owners[id].contains(&id)
    }
}

/// The variables that are live at the start of each block.
pub fn liveness(function: &Function, tracked: &Tracked) -> Vec<Live> {
    let mut before: Vec<Vec<BlockId>> = vec![Vec::new(); function.blocks.len()];
    for (index, block) in function.blocks.iter().enumerate() {
        for target in block.end.targets() {
            before[target].push(index);
        }
    }
    let mut live: Vec<Live> = vec![Live::new(); function.blocks.len()];
    let mut work: Vec<BlockId> = (0..function.blocks.len()).collect();
    while let Some(index) = work.pop() {
        let block = &function.blocks[index];
        let mut now = end_uses(&block.end, tracked);
        for target in block.end.targets() {
            now.extend(&live[target]);
        }
        for statement in block.statements.iter().rev() {
            if let Some(id) = defined(statement) {
                now.remove(&id);
            }
            now.extend(uses(statement, tracked).keys());
        }
        if now != live[index] {
            live[index] = now;
            work.extend(&before[index]);
        }
    }
    live
}

/// The variable that gets a new value as a whole.
fn defined(statement: &Statement) -> Option<LocalId> {
    match statement {
        Statement::Assign { target, .. } if target.path.is_empty() => Some(target.local),
        _ => None,
    }
}

/// How often each variable is used.
fn uses(statement: &Statement, tracked: &Tracked) -> BTreeMap<LocalId, usize> {
    let mut found = BTreeMap::new();
    let mut add = |place: &Place| {
        for id in &tracked.owners[place.local] {
            *found.entry(*id).or_insert(0) += 1;
        }
    };
    match statement {
        Statement::Release(place) => add(place),
        Statement::Keep(id) => add(&Place::local(*id)),
        Statement::Give(_) => {}
        Statement::Assign { target, value, .. } => {
            // Assigning to a pointer needs what it points at.
            if !target.path.is_empty() || !tracked.is(target.local) {
                add(target);
            }
            let (operands, changed) = value.parts();
            for operand in operands {
                if let Operand::Place(place, _) = operand {
                    add(place);
                }
            }
            changed.into_iter().for_each(add);
        }
    }
    found
}

fn end_uses(end: &End, tracked: &Tracked) -> Live {
    let place = match end {
        End::Branch(Operand::Place(place, _), ..) | End::IsVariant(place, ..) | End::IsType(place, ..) => place,
        _ => return Live::new(),
    };
    tracked.owners[place.local].iter().copied().collect()
}

/// Turn a copy of a whole variable into a move.
fn try_move(statement: &mut Statement, id: LocalId) -> bool {
    let Statement::Assign { value, .. } = statement else { return false };
    for operand in value.operands_mut() {
        if let Operand::Place(place, mode @ Mode::Copy) = operand {
            if place.local == id && place.path.is_empty() {
                *mode = Mode::Move;
                return true;
            }
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    fn copy(id: LocalId) -> Operand {
        Operand::Place(Place::local(id), Mode::Copy)
    }

    fn assign(target: LocalId, value: Value) -> Statement {
        Statement::Assign { target: Place::local(target), value, span: 0..0 }
    }

    /// Locals are strings, `r` is the last, and the first `params` are owned parameters.
    fn run(locals: usize, params: usize, blocks: Vec<(Vec<Statement>, End)>) -> Vec<String> {
        let string = LocalDef::new(Ty::Prim(Prim::String), LocalKind::Owned);
        let blocks = blocks.into_iter().map(|(statements, end)| Block { statements, end, span: 0..0 }).collect();
        let mut function = Function { locals: vec![string; locals], params, blocks, ..Function::default() };
        release(&mut function);
        let show = |statement: &Statement| match statement {
            Statement::Release(place) => format!("release {}", place.local),
            Statement::Keep(id) => format!("keep {}", id),
            Statement::Give(id) => format!("give {}", id),
            Statement::Assign { target, value, .. } => {
                let operands: Vec<_> = value
                    .parts()
                    .0
                    .into_iter()
                    .map(|operand| match operand {
                        Operand::Place(place, mode) => format!("{:?} {}", mode, place.local),
                        Operand::Constant(..) => "constant".to_string(),
                    })
                    .collect();
                format!("{} = {}", target.local, operands.join(", "))
            }
        };
        let block = |block: &Block| {
            let statements: Vec<_> = block.statements.iter().map(show).collect();
            statements.join("; ")
        };
        function.blocks.iter().map(block).collect()
    }

    #[test]
    fn the_last_use_moves() {
        let statements = vec![assign(1, Value::Use(copy(0))), assign(2, Value::Tuple(vec![copy(0), copy(1)]))];
        assert_eq!(run(3, 1, vec![(statements, End::Return)]), ["1 = Copy 0; 2 = Move 0, Move 1"]);
        // The same variable twice needs two owners.
        let statements = vec![assign(1, Value::Tuple(vec![copy(0), copy(0)]))];
        assert_eq!(run(2, 1, vec![(statements, End::Return)]), ["1 = Copy 0, Copy 0; release 0"]);
    }

    #[test]
    fn unused_values_are_released() {
        let constant = Value::Use(Operand::Constant(Constant::Str(String::new()), Ty::Prim(Prim::String)));
        let blocks = vec![(vec![assign(1, constant)], End::Return)];
        assert_eq!(run(3, 1, blocks), ["release 0; 1 = constant; release 1"]);
    }

    #[test]
    fn a_branch_releases_what_the_other_one_uses() {
        let condition = Operand::Constant(Constant::Bool(true), Ty::Prim(Prim::Bool));
        let blocks = vec![
            (vec![], End::Branch(condition, 1, 2)),
            (vec![assign(1, Value::Use(copy(0)))], End::Goto(2)),
            (vec![], End::Return),
        ];
        assert_eq!(run(2, 1, blocks), ["", "1 = Move 0", "", "release 0"]);
    }

    #[test]
    fn what_is_given_away_on_one_path_is_kept_on_the_other() {
        let condition = || Operand::Constant(Constant::Bool(true), Ty::Prim(Prim::Bool));
        let give = || vec![Statement::Give(0), assign(1, Value::Use(copy(0)))];
        let use_ = || assign(1, Value::Use(copy(0)));
        // They meet: it is released there.
        let blocks = vec![
            (vec![], End::Branch(condition(), 1, 2)),
            (give(), End::Goto(3)),
            (vec![use_()], End::Goto(3)),
            (vec![Statement::Keep(0)], End::Return),
        ];
        assert_eq!(run(3, 1, blocks), ["", "1 = Move 0; release 1", "1 = Copy 0; release 1", "", "keep 0; release 0"]);
        // They do not: it stays until the end.
        let blocks = vec![
            (vec![], End::Branch(condition(), 1, 2)),
            (give(), End::Return),
            (vec![use_(), assign(2, Value::Use(copy(1))), Statement::Keep(0)], End::Return),
        ];
        assert_eq!(run(4, 1, blocks), ["", "1 = Move 0; release 1", "1 = Copy 0; 2 = Move 1; release 2; keep 0; release 0"]);
    }

    #[test]
    fn loops_keep_what_the_next_round_needs() {
        let condition = Operand::Constant(Constant::Bool(true), Ty::Prim(Prim::Bool));
        let blocks = vec![
            (vec![], End::Goto(1)),
            (vec![], End::Branch(condition, 2, 3)),
            (vec![assign(1, Value::Use(copy(0)))], End::Goto(1)),
            (vec![], End::Return),
        ];
        assert_eq!(run(3, 1, blocks), ["", "", "1 = Copy 0; release 1", "", "release 0"]);
    }
}
