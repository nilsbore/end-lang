//! Plants mistakes in the functions of whole programs, which the checker has to find.

use super::check::check;
use super::*;
use std::collections::BTreeMap;
use std::sync::Mutex;

/// How many of each kind there were.
static PLANTED: Mutex<BTreeMap<&str, usize>> = Mutex::new(BTreeMap::new());

/// Called for every function that a test compiles.
pub fn plant_mistakes(types: &Types, function: &Function) {
    let plant = |kind: &'static str, change: &mut dyn FnMut(&mut Function)| {
        let mut wrong = function.clone();
        change(&mut wrong);
        if check(types, &wrong).is_ok() {
            panic!("nobody notices `{}` in\n{}\nwhich was\n{}", kind, text::function(types, &wrong, &[]), text::function(types, function, &[]));
        }
        *PLANTED.lock().unwrap().entry(kind).or_default() += 1;
    };
    let is_counted = |id: LocalId| types.get(function.locals[id].ty).counted;
    for (index, block) in function.blocks.iter().enumerate() {
        let ends = !matches!(block.end, End::Unreachable | End::Stop);
        for (at, statement) in block.statements.iter().enumerate() {
            // Whether something after this statement in the same block uses a variable.
            let is_used_later = |id: LocalId| {
                let mut found = false;
                for later in &block.statements[at + 1..] {
                    optimize::uses(&later.op, &mut |used| found |= used == id);
                    if matches!(&later.op, Op::Assign(other, _) if *other == id) {
                        break;
                    }
                }
                found
            };
            let statements = |wrong: &mut Function, change: &dyn Fn(&mut Vec<Statement>)| change(&mut wrong.blocks[index].statements);
            match &statement.op {
                Op::Release(id) => {
                    // It does not matter if the program stops.
                    if ends {
                        plant("never released", &mut |wrong| statements(wrong, &|all| drop(all.remove(at))));
                    }
                    plant("released twice", &mut |wrong| statements(wrong, &|all| all.insert(at, statement.clone())));
                    // Before the last use, which can be the one that gives it a value.
                    let mut is_used = false;
                    if let Some(before) = at.checked_sub(1).map(|before| &block.statements[before]) {
                        optimize::uses(&before.op, &mut |used| is_used |= used == *id);
                        is_used |= matches!(&before.op, Op::Assign(other, _) if other == id);
                    }
                    if is_used {
                        plant("released too early", &mut |wrong| statements(wrong, &|all| all.swap(at - 1, at)));
                    }
                }
                Op::Unique(_) => plant("changed with other owners", &mut |wrong| statements(wrong, &|all| drop(all.remove(at)))),
                Op::Assign(target, Value::Use(Operand::Move(id))) if is_counted(*id) && ends => {
                    let copy = Op::Assign(*target, Value::Use(Operand::Copy(Place::local(*id))));
                    plant("copied, and not released", &mut |wrong| statements(wrong, &|all| all[at].op = copy.clone()));
                }
                Op::Assign(target, Value::Use(Operand::Copy(place)))
                    if is_counted(*target) && place.path.is_empty() && function.locals[place.local].kind == Kind::Owned =>
                {
                    let moved = Op::Assign(*target, Value::Use(Operand::Move(place.local)));
                    plant("moved, but still there", &mut |wrong| statements(wrong, &|all| all[at].op = moved.clone()));
                }
                Op::Assign(target, Value::Borrow(place)) if function.locals[place.local].kind == Kind::Owned && is_counted(place.local) && is_used_later(*target) => {
                    let release = Statement { op: Op::Release(place.local), span: 0..0 };
                    plant("released while borrowed", &mut |wrong| statements(wrong, &|all| all.insert(at + 1, release.clone())));
                }
                Op::Assign(target, Value::Address(place)) if is_used_later(*target) => {
                    let other = Place { local: place.local, path: place.path.clone() };
                    let reads = Statement { op: Op::Assign(*target, Value::Address(other)), span: 0..0 };
                    // A second pointer to the same place, which the first one does not survive.
                    plant("two pointers", &mut |wrong| {
                        let ty = wrong.locals[*target].clone();
                        wrong.locals.push(ty);
                        let second = wrong.locals.len() - 1;
                        let mut op = reads.clone();
                        if let Op::Assign(id, _) = &mut op.op {
                            *id = second;
                        }
                        wrong.blocks[index].statements.insert(at + 1, op);
                    });
                }
                _ => {}
            }
        }
        if let End::IsCase(place, cases, yes, no) = &block.end {
            let reads_case = |target: BlockId| {
                let mut found = false;
                let whole = |other: &Place| other.local == place.local && other.path.len() > place.path.len() && other.path.starts_with(&place.path);
                for statement in &function.blocks[target].statements {
                    if let Op::Assign(_, Value::Use(Operand::Copy(other)) | Value::Borrow(other) | Value::Address(other)) = &statement.op {
                        found |= whole(other) && matches!(other.path[place.path.len()], Step::Value(..));
                    }
                }
                found
            };
            if yes != no && reads_case(*yes) {
                plant("another case", &mut |wrong| wrong.blocks[index].end = End::IsCase(place.clone(), cases.clone(), *no, *yes));
            }
        }
    }
}

/// Compile these programs, with mistakes in each function. Those of the library that they use are among them.
#[test]
fn planted_mistakes_are_found() {
    let programs = ["borrows", "trees", "unions", "mut", "changing_closures", "cleanup", "lists_of_functions", "map_values", "threads", "generic_unions"];
    for name in programs {
        let path = format!("{}/tests/run/{}.end", env!("CARGO_MANIFEST_DIR"), name);
        crate::compile_for_tests(&std::fs::read_to_string(path).unwrap());
    }
    let planted = PLANTED.lock().unwrap();
    println!("{:#?}", planted);
    assert_eq!(planted.len(), 9);
    assert!(planted.values().all(|count| *count >= 3), "{:?}", planted);
}
