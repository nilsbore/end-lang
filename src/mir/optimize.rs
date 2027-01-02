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

/// Find the variables with functions that are made there, and then only lent, as in `list.any(fn(x) => x == y)`. These functions need no place on the heap.
/// That goes by what others do with it, and they say in their signature if they can keep a function. This has to run before `annotate`.
pub fn lend(types: &Types, function: &mut Function) {
    let is_function = |function: &Function, id: LocalId| {
        let local = &function.locals[id];
        local.kind == Kind::Owned && !local.is_lent && matches!(types.shape(local.ty), Shape::Func(_)) && !function.is_given(id) && id != function.result
    };
    let is_closure = |statement: &Statement| matches!(&statement.op, Op::Assign(_, Value::Closure(_, _, args)) if !args.is_empty());
    if !function.blocks.iter().any(|block| block.statements.iter().any(is_closure)) {
        return;
    }
    make_in_place(function, &is_closure);

    // What is known about a variable, until something else is done with it.
    let mut fits: Vec<bool> = (0..function.locals.len()).map(|id| is_function(function, id)).collect();
    let (mut is_made, mut always_changes, mut sometimes_changes) = (vec![false; fits.len()], vec![true; fits.len()], vec![false; fits.len()]);
    let (mut is_captured, mut is_shared) = (vec![false; fits.len()], vec![false; fits.len()]);
    for block in &function.blocks {
        for statement in &block.statements {
            let (mut used, mut lent, mut read) = (Vec::new(), Vec::new(), Vec::new());
            uses(&statement.op, &mut |id| if fits[id] { used.push(id) });
            if let Op::Assign(id, value) = &statement.op {
                match value {
                    Value::Closure(_, _, args) if !args.is_empty() => {
                        is_made[*id] = true;
                        let changes = args.iter().any(|arg| matches!(arg, Arg::Mut(_) | Arg::Lend(_)));
                        always_changes[*id] &= changes;
                        sometimes_changes[*id] |= changes;
                    }
                    _ => fits[*id] = false,
                }
            }
            let nothing: (&[Arg], &[Param], bool) = (&[], &[], false);
            let (args, params, captures) = match &statement.op {
                Op::Assign(_, Value::Call(Callee::Value, signature, args)) => {
                    // The first argument is the function itself.
                    if let Some(Arg::Lend(place)) = args.first() {
                        lent.push(place.local);
                    }
                    (&args[1..], &signature.params[..], false)
                }
                Op::Assign(_, Value::Call(_, signature, args)) => (&args[..], &signature.params[..], false),
                Op::Assign(_, Value::Closure(_, params, args)) => (&args[..], &params[..], true),
                _ => nothing,
            };
            // Another name for it, which nobody can copy either.
            if let Op::Assign(name, Value::Borrow(place)) = &statement.op {
                if function.locals[*name].is_lent {
                    read.push(place.local);
                }
            }
            for (arg, param) in args.iter().zip(params) {
                match arg {
                    Arg::Lend(place) => lent.push(place.local),
                    Arg::Borrow(Input::Place(place)) if param.is_lent => read.push(place.local),
                    _ => {}
                }
            }
            for id in &used {
                let count = |all: &[LocalId]| all.iter().filter(|other| *other == id).count();
                // If it changes something, nobody gets it twice.
                fits[*id] &= count(&lent) + count(&read) == count(&used);
                is_shared[*id] |= count(&used) > 1 || !read.is_empty() && read.contains(id);
                is_captured[*id] |= captures && lent.contains(id);
            }
        }
        end_uses(&block.end, &mut |id| fits[id] = false);
    }
    for (id, local) in function.locals.iter_mut().enumerate() {
        // While another function has one that changes something, nobody else uses it. For others, that is not so.
        local.is_lent |= fits[id] && is_made[id] && (always_changes[id] || !is_captured[id]) && !(sometimes_changes[id] && is_shared[id]);
    }
}

/// A function that is made and then moved to a variable is made there.
fn make_in_place(function: &mut Function, is_closure: &dyn Fn(&Statement) -> bool) {
    let mut mentioned = vec![0; function.locals.len()];
    let count = |op: &Op, each: &mut dyn FnMut(LocalId)| {
        uses(op, each);
        if let Op::Assign(id, _) | Op::Release(id) = op {
            each(*id);
        }
    };
    for block in &function.blocks {
        block.statements.iter().for_each(|statement| count(&statement.op, &mut |id| mentioned[id] += 1));
        end_uses(&block.end, &mut |id| mentioned[id] += 1);
    }
    for block in &mut function.blocks {
        let mut at = 0;
        while at < block.statements.len() {
            let statement = &block.statements[at];
            let (made, is_new) = match &statement.op {
                // Only where it is made, and where it leaves.
                Op::Assign(id, _) if is_closure(statement) => (*id, mentioned[*id] == 2 && *id != function.result),
                _ => (0, false),
            };
            at += 1;
            if !is_new {
                continue;
            }
            let moved = block.statements[at..].iter().position(|later| matches!(&later.op, Op::Assign(_, Value::Use(Operand::Move(id))) if *id == made));
            let Some(moved) = moved.map(|moved| at + moved) else { continue };
            let Op::Assign(to, _) = block.statements[moved].op else { unreachable!("it was found above") };
            let mut is_between = false;
            block.statements[at - 1..moved].iter().for_each(|other| count(&other.op, &mut |id| is_between |= id == to));
            if !is_between {
                block.statements.remove(moved);
                if let Op::Assign(id, _) = &mut block.statements[at - 1].op {
                    *id = to;
                }
            }
        }
    }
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
            Value::Negate(input) | Value::Not(input) | Value::Convert(input) | Value::Count(input) => in_input(input, each),
            Value::Binary(left, _, right) => {
                in_input(left, each);
                in_input(right, each);
            }
            Value::Length(place) => in_place(place, each),
            Value::Record(items) | Value::Case(_, items) | Value::List(items) => items.iter().for_each(|item| in_operand(item, each)),
            Value::Func(_) => {}
            Value::Closure(_, _, args) | Value::Call(_, _, args) => in_args(args, each),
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
