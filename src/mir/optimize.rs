//! Changes to the last form of a program that make it faster. They do not have to be right: `check` looks at the result, and what it does not
//! accept is not used. So they only have to think of what is worth trying.

use super::check::{Bits, Checked, Checker};
use super::*;

/// Leave out what is known to do nothing: a `Vec` or box that has no other owners does not need to be copied.
pub fn simplify(types: &Types, function: &mut Function) -> Checked<()> {
    for index in 0..function.blocks.len() {
        let is_unique = |statement: &Statement| matches!(statement.op, Op::Unique(_));
        if !function.blocks[index].statements.iter().any(is_unique) {
            continue;
        }
        let state = function.blocks[index].entry.clone();
        let mut kept = Vec::new();
        let mut checker = Checker { types, function, state, is_searching: false };
        for (number, statement) in function.blocks[index].statements.iter().enumerate() {
            if matches!(&statement.op, Op::Unique(place) if checker.state.unique.contains(place)) {
                continue;
            }
            checker.statement(&statement.op)?;
            kept.push(number);
        }
        let statements = std::mem::take(&mut function.blocks[index].statements);
        let kept = statements.into_iter().enumerate().filter(|(number, _)| kept.contains(number));
        function.blocks[index].statements = kept.map(|(_, statement)| statement).collect();
    }
    Ok(())
}

/// The variables that a place mentions.
pub fn in_place(place: &Place, each: &mut dyn FnMut(LocalId)) {
    each(place.local);
    for step in &place.path {
        if let Step::Element(Index::Local(id), _) = step {
            each(*id);
        }
    }
}

fn in_operand(operand: &Operand, each: &mut dyn FnMut(LocalId)) {
    match operand {
        Operand::Copy(place) => in_place(place, each),
        Operand::Move(id) => each(*id),
        Operand::Constant(..) => {}
    }
}

fn in_input(input: &Input, each: &mut dyn FnMut(LocalId)) {
    if let Input::Place(place) = input {
        in_place(place, each);
    }
}

fn in_args(args: &[Arg], each: &mut dyn FnMut(LocalId)) {
    for arg in args {
        match arg {
            Arg::Own(operand) => in_operand(operand, each),
            Arg::Borrow(input) => in_input(input, each),
            Arg::Mut(place) | Arg::Lend(place) => in_place(place, each),
        }
    }
}

/// Everything that a statement uses, without what it assigns to or releases.
pub fn uses(op: &Op, each: &mut dyn FnMut(LocalId)) {
    match op {
        Op::Release(_) => {}
        Op::Unique(place) => in_place(place, each),
        Op::Replace(place, value) => {
            in_operand(value, each);
            in_place(place, each);
        }
        Op::Assign(_, value) => match value {
            Value::Use(operand) | Value::Widen(operand) | Value::Boxed(operand) => in_operand(operand, each),
            Value::Borrow(place) => in_place(place, each),
            Value::Address(place) => in_place(place, each),
            Value::Negate(input) | Value::Not(input) | Value::Convert(input) => in_input(input, each),
            Value::Binary(left, _, right) => {
                in_input(left, each);
                in_input(right, each);
            }
            Value::Length(place) => in_place(place, each),
            Value::Record(items) | Value::Case(_, items) | Value::List(items) => items.iter().for_each(|item| in_operand(item, each)),
            Value::Func(_) | Value::Const(_) => {}
            Value::Closure(_, _, args) => in_args(args, each),
            Value::Call(callee, _, args) => {
                if let Callee::Value(place) = callee {
                    in_place(place, each);
                }
                in_args(args, each);
            }
        },
    }
}

fn end_uses(end: &End, each: &mut dyn FnMut(LocalId)) {
    match end {
        End::Branch(condition, ..) => in_input(condition, each),
        End::IsCase(place, ..) => in_place(place, each),
        End::Goto(_) | End::Return | End::Unreachable | End::Stop => {}
    }
}

/// The variables that something can still use at the start of each block.
pub fn used_later(function: &Function) -> Vec<Bits> {
    let mut before: Vec<Vec<BlockId>> = vec![Vec::new(); function.blocks.len()];
    // What each block uses before it assigns to it, and what it assigns to.
    let (mut all_used, mut all_assigned) = (Vec::new(), Vec::new());
    for (index, block) in function.blocks.iter().enumerate() {
        let (mut used, mut assigned) = (Bits::default(), Bits::default());
        for statement in &block.statements {
            uses(&statement.op, &mut |id| if !assigned.has(id) { used.add(id) });
            if let Op::Assign(id, _) = &statement.op {
                assigned.add(*id);
            }
        }
        end_uses(&block.end, &mut |id| if !assigned.has(id) { used.add(id) });
        if matches!(block.end, End::Return) && !assigned.has(function.result) {
            used.add(function.result);
        }
        all_used.push(used);
        all_assigned.push(assigned);
        for target in block.end.targets() {
            before[target].push(index);
        }
    }
    let mut open: Vec<BlockId> = (0..function.blocks.len()).collect();
    while let Some(index) = open.pop() {
        for earlier in &before[index] {
            let is_new = |id: &usize| !all_assigned[*earlier].has(*id) && !all_used[*earlier].has(*id);
            let new: Vec<_> = all_used[index].all().filter(is_new).collect();
            if !new.is_empty() {
                new.into_iter().for_each(|id| all_used[*earlier].add(id));
                open.push(*earlier);
            }
        }
    }
    all_used
}
