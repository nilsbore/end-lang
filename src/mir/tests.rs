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
