//! Plants mistakes in the functions of whole programs, which the checker has to find.

use super::check::check;
use super::*;
use std::collections::BTreeMap;
use std::sync::Mutex;

/// How many of each kind there were.
static PLANTED: Mutex<BTreeMap<&str, usize>> = Mutex::new(BTreeMap::new());

thread_local! {
    /// For tests about something else, which compile a lot.
    pub static IS_PLANTING: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Called for every function that a test compiles.
pub fn plant_mistakes(types: &Types, function: &Function) {
    if !IS_PLANTING.get() {
        return;
    }
    let plant = |kind: &'static str, change: &mut dyn FnMut(&mut Function)| {
        let mut wrong = function.clone();
        change(&mut wrong);
        if check(types, &wrong).is_ok() {
            panic!("nobody notices `{}` in\n{}\nwhich was\n{}", kind, text::function(types, &wrong, &[]), text::function(types, function, &[]));
        }
        *PLANTED.lock().unwrap().entry(kind).or_default() += 1;
    };
    let is_counted = |id: LocalId| types.get(function.locals[id].ty).counted;
    for id in 0..function.params() {
        plant("another parameter than in the signature", &mut |wrong| {
            let local = &mut wrong.locals[id];
            local.kind = if local.kind == Kind::Borrowed { Kind::Pointer } else { Kind::Borrowed };
            local.is_lent = false;
        });
    }
    // Each function that is only borrowed is copied, which nobody would notice in a program until much later.
    for id in (0..function.params()).chain(function.captures.iter().copied()).filter(|id| function.locals[*id].is_lent && function.locals[*id].kind == Kind::Borrowed) {
        if matches!(function.blocks[0].end, End::Unreachable | End::Stop) || !function.blocks[0].entry.live.has(id) {
            continue;
        }
        plant("borrowed, and copied", &mut |wrong| {
            wrong.locals.push(Local { kind: Kind::Owned, is_lent: false, ..wrong.locals[id].clone() });
            let other = wrong.locals.len() - 1;
            let new = [Op::Assign(other, Value::Use(Operand::Copy(Place::local(id)))), Op::Release(other)].map(|op| Statement { op, span: 0..0 });
            wrong.blocks[0].statements.splice(0..0, new);
        });
    }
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
                    // It is on the stack, so nobody may still have it after that.
                    if function.locals[*id].is_lent && ends {
                        let kept = |wrong: &mut Function, value: Operand, is_moved: bool| {
                            wrong.locals.push(Local { is_lent: false, ..wrong.locals[*id].clone() });
                            let other = wrong.locals.len() - 1;
                            let all = &mut wrong.blocks[index].statements;
                            let new = [Op::Assign(other, Value::Use(value)), Op::Release(other)].map(|op| Statement { op, span: 0..0 });
                            all.splice(at..at + is_moved as usize, new);
                        };
                        plant("lent, and copied", &mut |wrong| kept(wrong, Operand::Copy(Place::local(*id)), false));
                        plant("lent, and moved", &mut |wrong| kept(wrong, Operand::Move(*id), true));
                    }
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
    let programs = ["lent_functions", "borrowed_functions", "borrows", "trees", "unions", "mut", "changing_closures", "cleanup", "lists_of_functions", "map_values", "threads", "generic_unions", "union_methods", "dyn"];
    for name in programs {
        let path = format!("{}/tests/run/{}.end", env!("CARGO_MANIFEST_DIR"), name);
        crate::compile_for_tests(&std::fs::read_to_string(path).unwrap());
    }
    let planted = PLANTED.lock().unwrap();
    println!("{:#?}", planted);
    assert_eq!(planted.len(), 13);
    assert!(planted.values().all(|count| *count >= 3), "{:?}", planted);
}

fn plain(name: &str, size: u64, counted: bool, shape: Shape) -> Rc<Type> {
    Rc::new(Type { name: name.to_string(), ty: Ty::Error, size, align: 8, tag: "i32", is_contents: false, counted, shape })
}

fn field(offset: u64, ty: TypeId) -> Field {
    Field { name: "x".to_string(), offset, ty }
}

fn param(ty: TypeId, kind: Kind) -> Param {
    Param { ty, kind, is_lent: false }
}

/// Check a function whose parameters are all owned, and whose result is the last variable. Each block says which cases its first variable can have.
fn check_blocks(types: &Types, params: &[TypeId], result: TypeId, blocks: Vec<(Option<usize>, Vec<Op>, End)>) -> check::Checked<()> {
    let signature = Signature { params: params.iter().map(|ty| param(*ty, Kind::Owned)).collect(), result, gives_mut: false };
    let locals = params.iter().chain([&result]).map(|ty| Local { ty: *ty, kind: Kind::Owned, is_lent: false }).collect();
    let blocks = blocks.into_iter().map(|(case, ops, end)| {
        let mut entry = check::State::default();
        (0..params.len()).for_each(|id| entry.live.add(id));
        if let Some(case) = case {
            entry.cases.insert(Place::local(0), vec![case]);
        }
        Block { entry, statements: ops.into_iter().map(|op| Statement { op, span: 0..0 }).collect(), end }
    });
    let function = Function { symbol: "f".to_string(), signature, locals, captures: Vec::new(), result: params.len(), blocks: blocks.collect() };
    check(types, &function)
}

/// What nobody noticed before the rules were proven. `tests/mir/wrong` has the same for the checker in Lean.
#[test]
fn gaps_are_closed() {
    let element = |index: usize| Step::Element(Index::Local(index), At(0..0));
    let five = |ty: TypeId| Operand::Constant(Constant::Int(5), ty);
    let give = |target: LocalId, from: LocalId| Op::Assign(target, Value::Use(Operand::Move(from)));

    // A fact about `v[i]` is one about another element after `i` has changed.
    let types = Types(vec![
        plain("i32", 4, false, Shape::Plain("i32")),
        plain("Vec[i32]", 8, true, Shape::Vec(0)),
        plain("Vec[Vec[i32]]", 8, true, Shape::Vec(1)),
    ]);
    let change = |between: Vec<Op>| {
        let row = Place::local(0).then(element(1));
        let mut ops = vec![Op::Unique(Place::local(0)), Op::Unique(row.clone())];
        ops.extend(between);
        ops.extend([Op::Replace(row.then(element(1)), five(0)), give(2, 0)]);
        check_blocks(&types, &[2, 0], 2, vec![(None, ops, End::Return)])
    };
    assert_eq!(change(Vec::new()), Ok(()));
    assert!(change(vec![Op::Replace(Place::local(1), five(0))]).is_err());
    assert!(change(vec![Op::Assign(1, Value::Use(five(0)))]).is_err());

    // To change an `A | B | C` as a `B | C` changes the case of the whole value.
    let case = |number: i64| Case { name: "x".to_string(), number, values: vec![field(8, 0)] };
    let types = Types(vec![
        plain("i32", 4, false, Shape::Plain("i32")),
        plain("A | B | C", 16, false, Shape::Enum(vec![case(1), case(2), case(3)])),
        plain("B | C", 16, false, Shape::Enum(vec![case(2), case(3)])),
    ]);
    let read = |between: Vec<Op>| {
        let mut ops = between;
        ops.push(Op::Assign(2, Value::Use(Operand::Copy(Place::local(0).then(Step::Value(1, 0))))));
        let other = vec![Op::Assign(2, Value::Use(five(0)))];
        let blocks = vec![(None, vec![], End::IsCase(Place::local(0), vec![1], 1, 2)), (Some(1), ops, End::Return), (None, other, End::Return)];
        check_blocks(&types, &[1, 2], 0, blocks)
    };
    assert_eq!(read(Vec::new()), Ok(()));
    assert!(read(vec![Op::Replace(Place::local(0).then(Step::Part(2)), Operand::Copy(Place::local(1)))]).is_err());

    // Whoever gets a copy of `v` could see what another one does to `v[0]`.
    let types = Types(vec![plain("i32", 4, false, Shape::Plain("i32")), plain("Vec[i32]", 8, true, Shape::Vec(0))]);
    let call = |second: Kind, arg: Arg| {
        let signature = Signature { params: vec![param(0, Kind::Pointer), param(1, second)], result: 0, gives_mut: false };
        let first = Arg::Mut(Place::local(0).then(Step::Element(Index::Constant(0), At(0..0))));
        let value = Value::Call(Callee::Func("g".to_string(), false), Box::new(signature), vec![first, arg]);
        let ops = vec![Op::Unique(Place::local(0)), Op::Assign(2, value), Op::Release(0), Op::Release(1)];
        check_blocks(&types, &[1, 1], 0, vec![(None, ops, End::Return)])
    };
    assert_eq!(call(Kind::Owned, Arg::Own(Operand::Copy(Place::local(1)))), Ok(()));
    assert_eq!(call(Kind::Borrowed, Arg::Borrow(Input::Place(Place::local(1)))), Ok(()));
    assert!(call(Kind::Owned, Arg::Own(Operand::Copy(Place::local(0)))).is_err());
    assert!(call(Kind::Borrowed, Arg::Borrow(Input::Place(Place::local(0)))).is_err());

    // A function that is lent needs no other rules than one that is read, so it cannot be a way to change something that others have too.
    let change = |is_lent: bool, before: Vec<Op>| {
        let signature = Signature { params: vec![Param { is_lent, ..param(0, Kind::Pointer) }], result: 0, gives_mut: false };
        let first = Arg::Mut(Place::local(0).then(Step::Element(Index::Constant(0), At(0..0))));
        let mut ops = before;
        ops.extend([Op::Assign(1, Value::Call(Callee::Func("g".to_string(), false), Box::new(signature), vec![first])), Op::Release(0)]);
        check_blocks(&types, &[1], 0, vec![(None, ops, End::Return)])
    };
    assert_eq!(change(false, vec![Op::Unique(Place::local(0))]), Ok(()));
    assert!(change(false, Vec::new()).is_err());
    assert!(change(true, Vec::new()).is_err());

    // Two functions that both change `n`: the first could call the second while it changes `n` itself.
    let nothing = Signature { params: Vec::new(), result: 0, gives_mut: false };
    let types = Types(vec![plain("i32", 4, false, Shape::Plain("i32")), plain("() -> i32", 8, true, Shape::Func(Box::new(nothing)))]);
    let lent = Param { ty: 1, kind: Kind::Pointer, is_lent: true };
    let make = Op::Assign(1, Value::Closure("c".to_string(), vec![param(0, Kind::Pointer)], vec![Arg::Mut(Place::local(0))]));
    let call = |args: Vec<Arg>| {
        let signature = Signature { params: vec![lent; args.len()], result: 0, gives_mut: false };
        Op::Assign(2, Value::Call(Callee::Func("g".to_string(), false), Box::new(signature), args))
    };
    let function = |params: Vec<Param>, blocks: Vec<Block>| {
        let kinds = [param(0, Kind::Owned), param(1, Kind::Owned), param(0, Kind::Owned)];
        let locals = kinds.iter().enumerate().map(|(id, own)| *params.get(id).unwrap_or(own)).map(|param| Local { ty: param.ty, kind: param.kind, is_lent: param.is_lent });
        let signature = Signature { params: params.clone(), result: 0, gives_mut: false };
        let function = Function { symbol: "f".to_string(), signature, locals: locals.collect(), captures: Vec::new(), result: 2, blocks };
        check::check(&types, &function)
    };
    let block = |live: &[LocalId], ops: Vec<Op>, end: End| {
        let mut entry = check::State::default();
        live.iter().for_each(|id| entry.live.add(*id));
        Block { entry, statements: ops.into_iter().map(|op| Statement { op, span: 0..0 }).collect(), end }
    };
    let lend = || Arg::Lend(Place::local(1));
    let calls = |args: Vec<Arg>| function(vec![param(0, Kind::Pointer)], vec![block(&[0], vec![make.clone(), call(args), Op::Release(1)], End::Return)]);
    assert_eq!(calls(vec![lend()]), Ok(()));
    assert!(calls(vec![lend(), lend()]).is_err());

    // That a function changes something is never forgotten, also if nothing else is known about that. Otherwise it could be copied.
    let two = vec![block(&[0], vec![make.clone()], End::Goto(1)), block(&[1], vec![call(vec![lend(), lend()]), Op::Release(1)], End::Return)];
    assert!(function(vec![param(0, Kind::Pointer)], two).is_err());
}

/// A function that is made to be lent is on the stack, and nobody may have it after its variable. The files in `tests/mir/wrong` with such names are the same.
#[test]
fn lent_functions_stay_in_their_variables() {
    let nothing = Signature { params: Vec::new(), result: 0, gives_mut: false };
    let types = Types(vec![
        plain("i32", 4, false, Shape::Plain("i32")),
        plain("() -> i32", 8, true, Shape::Func(Box::new(nothing.clone()))),
        plain("String", 8, true, Shape::Text),
    ]);
    let is_right = |given: usize, all: &[(TypeId, bool)], ops: Vec<Op>| {
        let params: Vec<_> = all.iter().map(|(ty, is_lent)| Param { ty: *ty, kind: Kind::Owned, is_lent: *is_lent }).collect();
        let result = all.len() - 1;
        let mut entry = check::State::default();
        entry.live.add(0);
        if all[0].1 {
            entry.loans.insert(0, vec![check::Loan { kind: check::LoanKind::Captured, place: Place::local(check::OUTSIDE) }]);
        }
        let statements = ops.into_iter().map(|op| Statement { op, span: 0..0 }).collect();
        let function = Function {
            symbol: "f".to_string(),
            signature: Signature { params: params[..given].to_vec(), result: all[result].0, gives_mut: false },
            locals: params.iter().map(|param| Local { ty: param.ty, kind: param.kind, is_lent: param.is_lent }).collect(),
            captures: Vec::new(),
            result,
            blocks: vec![Block { entry, statements, end: End::Return }],
        };
        check(&types, &function).is_ok()
    };
    let make = |target: LocalId| Op::Assign(target, Value::Closure("c".to_string(), vec![param(2, Kind::Borrowed)], vec![Arg::Own(Operand::Move(0))]));
    let call = |target: LocalId, id: LocalId| {
        let signature = Signature { params: vec![Param { ty: 1, kind: Kind::Pointer, is_lent: true }], result: 0, gives_mut: false };
        Op::Assign(target, Value::Call(Callee::Func("g".to_string(), false), Box::new(signature), vec![Arg::Lend(Place::local(id))]))
    };
    let give = |target: LocalId, value: Operand| Op::Assign(target, Value::Use(value));
    for is_lent in [true, false] {
        assert!(is_right(1, &[(2, false), (1, is_lent), (0, false)], vec![make(1), call(2, 1), call(2, 1), Op::Release(1)]));
        let copied = vec![make(1), give(2, Operand::Copy(Place::local(1))), Op::Release(1), call(3, 2), Op::Release(2)];
        assert_eq!(is_right(1, &[(2, false), (1, is_lent), (1, false), (0, false)], copied), !is_lent);
        let returned = vec![make(1), give(2, Operand::Move(1))];
        assert_eq!(is_right(1, &[(2, false), (1, is_lent), (1, false)], returned), !is_lent);
        // One that is on the heap would never be released from such a variable.
        let other = vec![make(1), give(2, Operand::Move(1)), call(3, 2), Op::Release(2)];
        assert_eq!(is_right(1, &[(2, false), (1, false), (1, is_lent), (0, false)], other), !is_lent);
        assert_eq!(is_right(1, &[(1, is_lent), (0, false)], vec![call(1, 0), Op::Release(0)]), !is_lent);
    }
}

/// Pointers that lead to something that is not there any more. The files in `tests/mir/wrong` with the same names are easier to read.
#[test]
fn gaps_for_pointers_are_closed() {
    let some = Case { name: "Some".to_string(), number: 1, values: vec![field(8, 1)] };
    let none = Case { name: "None".to_string(), number: 0, values: Vec::new() };
    let types = Types(vec![
        plain("i32", 4, false, Shape::Plain("i32")),
        plain("String", 8, true, Shape::Text),
        plain("Option[String]", 16, true, Shape::Enum(vec![none, some])),
        plain("Vec[String]", 8, true, Shape::Vec(1)),
    ]);
    let function = |params: usize, locals: &[(TypeId, Kind)], blocks: Vec<(Vec<Op>, End)>| {
        let all: Vec<_> = locals.iter().map(|(ty, kind)| param(*ty, *kind)).collect();
        let result = locals.len() - 1;
        let blocks = blocks.into_iter().map(|(ops, end)| {
            let statements = ops.into_iter().map(|op| Statement { op, span: 0..0 }).collect();
            Block { entry: check::State::default(), statements, end }
        });
        let mut function = Function {
            symbol: "f".to_string(),
            signature: Signature { params: all[..params].to_vec(), result: locals[result].0, gives_mut: false },
            locals: all.iter().map(|param| Local { ty: param.ty, kind: param.kind, is_lent: false }).collect(),
            captures: Vec::new(),
            result,
            blocks: blocks.collect(),
        };
        check::annotate(&types, &mut function).and_then(|()| check::check(&types, &function))
    };
    let (owned, pointer) = (Kind::Owned, Kind::Pointer);
    let give = |from: LocalId| Operand::Move(from);
    let five = |target: LocalId| Op::Assign(target, Value::Use(Operand::Constant(Constant::Int(5), 0)));
    let address = |target: LocalId, place: Place| Op::Assign(target, Value::Address(place));

    // case_and_pointer: a pointer is still there when it is known which case the value has, and makes another one of it.
    let case_and_pointer = |last: Op| {
        let text = Place::local(0).then(Step::Value(1, 0));
        let ops = vec![Op::Assign(2, Value::Case(0, Vec::new())), last, Op::Assign(3, Value::Use(Operand::Copy(text))), Op::Release(3)];
        let blocks = vec![
            (vec![address(1, Place::local(0))], End::IsCase(Place::local(0), vec![1], 1, 2)),
            (ops, End::Goto(2)),
            (vec![Op::Release(0), five(4)], End::Return),
        ];
        function(1, &[(2, owned), (2, pointer), (2, owned), (1, owned), (0, owned)], blocks)
    };
    assert_eq!(case_and_pointer(Op::Release(2)), Ok(()));
    assert!(case_and_pointer(Op::Replace(Place::local(1), give(2))).is_err());

    // pointer_from_itself: over another variable, a pointer comes from what it was before.
    let pointer_from_itself = |between: Vec<Op>| {
        let mut ops = vec![address(2, Place::local(0)), address(3, Place::local(2))];
        ops.extend(between);
        ops.extend([Op::Release(0), Op::Assign(4, Value::Length(Place::local(2))), Op::Release(1)]);
        function(2, &[(3, owned), (3, owned), (3, pointer), (3, pointer), (0, owned)], vec![(ops, End::Return)])
    };
    assert_eq!(pointer_from_itself(vec![address(2, Place::local(1))]), Ok(()));
    assert!(pointer_from_itself(vec![address(2, Place::local(3))]).is_err());
}

/// `swap(p.a.mut, p.b.mut)` is fine, but nothing can be lent twice.
#[test]
fn different_members_are_lent_together() {
    let types = Types(vec![
        plain("i32", 4, false, Shape::Plain("i32")),
        plain("String", 8, true, Shape::Text),
        plain("Pair", 24, true, Shape::Record(vec![field(0, 1), field(8, 1)])),
    ]);
    let member = |index: usize| Place::local(0).then(Step::Field(index));
    let swap = |places: [Place; 2]| {
        let types_of = places.clone().map(|place| if place.path.is_empty() { 2 } else { 1 });
        let signature = Signature { params: types_of.map(|ty| param(ty, Kind::Pointer)).to_vec(), result: 0, gives_mut: false };
        let value = Value::Call(Callee::Func("swap".to_string(), false), Box::new(signature), places.map(Arg::Mut).to_vec());
        check_blocks(&types, &[2], 0, vec![(None, vec![Op::Assign(1, value), Op::Release(0)], End::Return)])
    };
    assert_eq!(swap([member(0), member(1)]), Ok(()));
    assert!(swap([member(0), member(0)]).is_err());
    assert!(swap([Place::local(0), member(1)]).is_err());
    assert!(swap([member(1), Place::local(0)]).is_err());
}

/// What `dyn Bag` is, with names that are easier to read: to whoever uses one, it is a handle, which nobody else can look into. Behind that is a box with the address of the methods and the
/// value. Functions for each type make it, and call the methods of the value. They see the box, and so they are checked like all others. Only that the
/// methods in a box are for the type of its value has to be believed. `tests/proof.rs` gives the same file to the checker that is proven.
#[test]
fn a_dyn_can_be_a_handle() {
    const NUMBER: TypeId = 0;
    const NOTHING: TypeId = 1;
    const LIST: TypeId = 2;
    const DYN: TypeId = 3;
    const BOXED: TypeId = 4;
    const ALL: TypeId = 7;
    let named = |name: &str, offset: u64, ty: TypeId| Field { name: name.to_string(), offset, ty };
    let types = Types(vec![
        plain("i32", 4, false, Shape::Plain("i32")),
        plain("()", 0, false, Shape::Record(Vec::new())),
        plain("Vec[i32]", 8, true, Shape::Vec(NUMBER)),
        plain("dyn-Bag", 8, true, Shape::Handle),
        plain("Bag-of-Vec[i32]", 8, true, Shape::Box(5)),
        plain("Bag-of-Vec[i32]'", 16, true, Shape::Record(vec![named("methods", 0, 6), named("value", 8, LIST)])),
        plain("i64", 8, false, Shape::Plain("i64")),
        plain("Vec[dyn-Bag]", 8, true, Shape::Vec(DYN)),
    ]);
    let (owned, borrowed, pointer) = (Kind::Owned, Kind::Borrowed, Kind::Pointer);
    let called = |symbol: &str, params: &[(TypeId, Kind)], result: TypeId, args: Vec<Arg>| {
        let signature = Signature { params: params.iter().map(|(ty, kind)| param(*ty, *kind)).collect(), result, gives_mut: false };
        Value::Call(Callee::Func(symbol.to_string(), false), Box::new(signature), args)
    };
    let function = |symbol: &str, params: usize, locals: &[(TypeId, Kind)], ops: Vec<Op>| {
        let all: Vec<_> = locals.iter().map(|(ty, kind)| param(*ty, *kind)).collect();
        let result = locals.len() - 1;
        let statements = ops.into_iter().map(|op| Statement { op, span: 0..0 }).collect();
        let mut function = Function {
            symbol: symbol.to_string(),
            signature: Signature { params: all[..params].to_vec(), result: locals[result].0, gives_mut: false },
            locals: all.iter().map(|param| Local { ty: param.ty, kind: param.kind, is_lent: false }).collect(),
            captures: Vec::new(),
            result,
            blocks: vec![Block { entry: check::State::default(), statements, end: End::Return }],
        };
        check::annotate(&types, &mut function).and_then(|()| check(&types, &function)).unwrap_or_else(|error| panic!("{}: {}", symbol, error));
        plant_mistakes(&types, &function);
        function
    };
    let read = |id: LocalId| Arg::Borrow(Input::Place(Place::local(id)));
    let constant = |value: i64, ty: TypeId| Operand::Constant(Constant::Int(value.into()), ty);
    let value = || Place::local(0).then(Step::Inside).then(Step::Field(1));
    let make = |from: LocalId| called("make", &[(LIST, owned)], DYN, vec![Arg::Own(Operand::Move(from))]);
    let size = |place: Place| called("dyn size", &[(DYN, borrowed)], NUMBER, vec![Arg::Borrow(Input::Place(place))]);
    let add = |place: Place| called("dyn add", &[(DYN, pointer), (NUMBER, borrowed)], NOTHING, vec![Arg::Mut(place), Arg::Borrow(Input::Constant(Constant::Int(5), NUMBER))]);
    let all = [
        // A `dyn` is made, shared, changed, and put into a list.
        function("use", 2, &[(LIST, owned), (ALL, owned), (DYN, owned), (DYN, owned), (NOTHING, owned), (DYN, borrowed), (NUMBER, owned)], vec![
            Op::Assign(2, make(0)),
            Op::Assign(3, Value::Use(Operand::Copy(Place::local(2)))),
            Op::Assign(4, add(Place::local(2))),
            Op::Release(2),
            Op::Assign(4, called("push", &[(ALL, pointer), (DYN, owned)], NOTHING, vec![Arg::Mut(Place::local(1)), Arg::Own(Operand::Move(3))])),
            Op::Unique(Place::local(1)),
            Op::Assign(4, add(Place::local(1).then(Step::Element(Index::Constant(0), At(0..0))))),
            Op::Assign(5, Value::Borrow(Place::local(1).then(Step::Element(Index::Constant(0), At(0..0))))),
            Op::Assign(6, size(Place::local(5))),
            Op::Release(1),
        ]),
        // And these see the box. Only the types of their parameters and results are others than those that callers believe.
        function("make for Vec[i32]", 1, &[(LIST, owned), (5, owned), (BOXED, owned)], vec![
            Op::Assign(1, Value::Record(vec![constant(0, 6), Operand::Move(0)])),
            Op::Assign(2, Value::Boxed(Operand::Move(1))),
        ]),
        function("size for Vec[i32]", 1, &[(BOXED, borrowed), (NUMBER, owned)], vec![
            Op::Assign(1, called("len", &[(LIST, borrowed)], NUMBER, vec![Arg::Borrow(Input::Place(value()))])),
        ]),
        function("add for Vec[i32]", 2, &[(BOXED, pointer), (NUMBER, borrowed), (NOTHING, owned)], vec![
            Op::Unique(Place::local(0)),
            Op::Assign(2, called("add", &[(LIST, pointer), (NUMBER, borrowed)], NOTHING, vec![Arg::Mut(value()), read(1)])),
        ]),
    ];
    let mut text = text::types(&types) + "\n";
    let mut declared = BTreeMap::new();
    for statement in all.iter().flat_map(|function| &function.blocks[0].statements) {
        if let Op::Assign(_, Value::Call(Callee::Func(symbol, _), signature, _)) = &statement.op {
            declared.insert(symbol.clone(), text::declaration(&types, symbol, signature));
        }
    }
    text.extend(declared.into_values());
    for function in &all {
        text += "\n";
        text += &text::function(&types, function, &[]);
    }
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/mir/dyn.mir");
    if std::env::var_os("UPDATE_MESSAGES").is_some() {
        std::fs::write(&path, &text).unwrap();
    }
    assert_eq!(std::fs::read_to_string(&path).unwrap_or_default().replace("\r\n", "\n"), text);
}
