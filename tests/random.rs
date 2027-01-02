//! Makes programs at random, and compares what they print with a simple model in which every value is a copy of its own.
//!
//! The programs borrow, move, share and change values, also in functions, loops, iterators and other threads. If the compiler believes
//! that something is independent although it is not, releases it too early or lets two threads use it, they print something else, or
//! one of the sanitizers of `clang` finds it.
//!
//! Statements are made without looking at the rules for borrowing. Those that the compiler rejects are left out, until it accepts
//! the rest. So this also finds programs that it should not have accepted.
//!
//! `cargo test` always makes the same few programs. For others, and more of them:
//! `RANDOM_SEED=1000 RANDOM_PROGRAMS=50 cargo test --release --test random -- --nocapture`

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::process::Command;
use std::rc::Rc;

/// Functions that the programs use.
const LIBRARY: &str = include_str!("random/library.end");
/// Functions in each program. More would find mistakes in one place only once.
const CASES: usize = 20;

/// Numbers that are the same everywhere, unlike those of a library that can change.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value = self.0;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^ (value >> 31)
    }

    fn below(&mut self, end: usize) -> usize {
        (self.next() % end as u64) as usize
    }

    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    fn pick<T: Clone>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())].clone()
    }
}

// The model

#[derive(Copy, Clone, Debug, PartialEq)]
enum Kind {
    Number,
    /// `Vec[i32]`
    V,
    /// `Vec[Vec[i32]]`
    W,
    /// `Tree`, whose parts are `v` and `kids`
    T,
    /// `Vec[Tree]`
    K,
    /// `Two`, whose parts are `a` and `b`
    B,
    /// `Option[Tree]`
    O,
}

use Kind::*;

const KINDS: [Kind; 6] = [V, W, T, K, B, O];

impl Kind {
    fn ty(self) -> &'static str {
        match self {
            Number => "i32",
            V => "Vec[i32]",
            W => "Vec[Vec[i32]]",
            T => "Tree",
            K => "Vec[Tree]",
            B => "Two",
            O => "Option[Tree]",
        }
    }

    /// What is in a list.
    fn item(self) -> Kind {
        match self {
            V => Number,
            W => V,
            _ => T,
        }
    }
}

#[derive(Clone, Debug)]
struct Value {
    kind: Kind,
    /// The value of a `Number`, or `n` of a `Tree`.
    n: i64,
    parts: Vec<Value>,
}

fn cap(n: i64) -> i64 {
    n % 10007
}

impl Value {
    fn new(kind: Kind, parts: Vec<Value>) -> Value {
        Value { kind, n: 0, parts }
    }

    fn number(n: i64) -> Value {
        Value { kind: Number, n, parts: Vec::new() }
    }

    fn leaf(n: i64) -> Value {
        Value { kind: T, n, parts: vec![Value::new(V, vec![Value::number(n)]), Value::new(K, Vec::new())] }
    }

    /// `sumV` and so on
    fn sum(&self) -> i64 {
        let fold = |start: i64, factor: i64| self.parts.iter().fold(start, |sum, part| cap(sum * factor + part.sum()));
        match self.kind {
            Number => self.n,
            V => fold(1, 3),
            W => fold(2, 5),
            K => fold(3, 13),
            T => cap(self.n + self.parts[0].sum() * 7 + self.parts[1].sum() * 11),
            B => cap(self.parts[0].sum() * 17 + self.parts[1].sum()),
            O => self.parts.first().map_or(0, |tree| cap(tree.sum() + 1)),
        }
    }

    /// `growV` and so on
    fn grow(&mut self) {
        let len = self.parts.len() as i64;
        match self.kind {
            Number => unreachable!("numbers do not grow"),
            V => self.parts.push(Value::number(len + 5)),
            W => {
                self.parts.push(Value::new(V, vec![Value::number(len)]));
                self.parts[0].parts.push(Value::number(6));
            }
            T => {
                self.n = cap(self.n + 9);
                self.parts[0].parts.push(Value::number(self.n));
                self.parts[1].parts.push(Value::leaf(self.n));
            }
            K => self.parts.push(Value::leaf(len)),
            B | O => self.parts.iter_mut().for_each(Value::grow),
        }
    }

    /// All trees in a tree, in the order of a loop over it.
    fn nodes(&self) -> Vec<Value> {
        std::iter::once(self.clone()).chain(self.parts[1].parts.iter().flat_map(Value::nodes)).collect()
    }

    fn change_nodes(&mut self, change: &dyn Fn(&mut Value)) {
        change(self);
        self.parts[1].parts.iter_mut().for_each(|kid| kid.change_nodes(change));
    }
}

/// A variable, or a part of it.
#[derive(Clone, Debug)]
struct Place {
    text: String,
    kind: Kind,
    root: String,
    path: Vec<usize>,
}

enum Slot {
    Own(Value),
    /// `let p = x.mut`
    Pointer(Place),
}

/// The variables while a program runs, and what it printed.
#[derive(Default)]
struct World {
    slots: HashMap<String, Slot>,
    printed: Vec<String>,
    /// Of all loops so far. A loop can add to the list that the one around it goes through the next time, and so on.
    rounds: usize,
}

/// More than any program that is not about to fill the memory
const MOST_ROUNDS: usize = 20000;

impl World {
    /// Where a place is, without variables that point somewhere else.
    fn resolve(&self, place: &Place) -> Place {
        match &self.slots[&place.root] {
            Slot::Own(_) => place.clone(),
            Slot::Pointer(target) => {
                let path = target.path.iter().chain(&place.path).copied().collect();
                Place { path, root: target.root.clone(), ..place.clone() }
            }
        }
    }

    fn get(&self, place: &Place) -> Value {
        let place = self.resolve(place);
        let Slot::Own(value) = &self.slots[&place.root] else { unreachable!("it was resolved") };
        place.path.iter().fold(value, |value, part| &value.parts[*part]).clone()
    }

    fn change(&mut self, place: &Place) -> &mut Value {
        let place = self.resolve(place);
        let Some(Slot::Own(value)) = self.slots.get_mut(&place.root) else { unreachable!("it was resolved") };
        place.path.iter().fold(value, |value, part| &mut value.parts[*part])
    }

    fn set(&mut self, name: &str, value: Value) {
        self.slots.insert(name.to_string(), Slot::Own(value));
    }

    fn named(&mut self, name: &str) -> &mut Value {
        match self.slots.get_mut(name) {
            Some(Slot::Own(value)) => value,
            _ => unreachable!("it has a value of its own"),
        }
    }

    fn print(&mut self, n: i64) {
        self.printed.push(n.to_string());
    }
}

// The programs

type Run = Box<dyn Fn(&mut World)>;
/// The code of a value, and what it is.
type Made = (String, Rc<dyn Fn(&World) -> Value>);

struct Statement {
    id: usize,
    what: What,
}

enum What {
    Plain(Vec<String>, Run),
    If(Place, Vec<Statement>, Vec<Statement>),
    /// Two rounds, of a `for` or, with the name of a counter, of a `while true:` that only a `break` ends
    Twice(Vec<Statement>, Option<String>),
    /// `if let Some(name) = option && ...`, with one of `.mut`, `.give` and so on, and something that has an even sum
    IfLet { option: Place, way: &'static str, name: String, even: Place, yes: Vec<Statement>, no: Vec<Statement> },
    /// `while count < 3 && let Some(name) = list.mut.pop() && ...`
    WhileLet { list: Place, name: String, count: String, inner: Vec<Statement> },
    /// `for name in list: ...`, whose items are also borrowed, changed or taken
    For { list: Place, way: &'static str, name: String, inner: Vec<Statement> },
    /// `if ...: break`, or `continue`, in one of the loops
    Stop { even: Place, is_break: bool },
    /// `let Some(name) = option else: return`
    LetElse { option: Place, way: &'static str, name: String },
}

/// The variables that can be used.
#[derive(Clone, Default)]
struct Names {
    values: Vec<(String, Kind)>,
    /// Lists of `ref`
    refs: Vec<(String, Kind)>,
    iterators: Vec<String>,
    functions: Vec<String>,
    /// Lists of functions
    lists: Vec<String>,
    tasks: Vec<String>,
}

struct Maker {
    random: Random,
    names: Names,
    count: usize,
    /// How many loops there are around the next statement.
    loops: usize,
    /// Trees that the function gets, with their code. Only for a generator.
    params: Vec<(String, String, Value)>,
}

impl Maker {
    fn id(&mut self) -> usize {
        self.count += 1;
        self.count
    }

    fn name(&mut self, start: &str) -> String {
        format!("{}{}", start, self.id())
    }

    fn literal(&mut self, kind: Kind, depth: usize) -> (String, Value) {
        let many = |maker: &mut Maker, kind: Kind, count: usize| {
            let items: Vec<_> = (0..count).map(|_| maker.literal(kind, depth + 1)).collect();
            let (texts, values): (Vec<_>, Vec<_>) = items.into_iter().unzip();
            (format!("[{}]", texts.join(", ")), values)
        };
        match kind {
            Number => {
                let n = self.random.below(9) as i64;
                (n.to_string(), Value::number(n))
            }
            V | W | K => {
                let count = match kind {
                    V => 1 + self.random.below(3),
                    W => 1 + self.random.below(2),
                    _ => 1,
                };
                let (text, values) = many(self, kind.item(), count);
                (text, Value::new(kind, values))
            }
            T => {
                let n = self.random.below(9) as i64;
                let (v, numbers) = self.literal(V, 0);
                let count = if depth < 2 { self.random.below(3 - depth) } else { 0 };
                let (kids, trees) = many(self, T, count);
                let parts = vec![numbers, Value::new(K, trees)];
                (format!("Tree(n = {}, v = {}, kids = {})", n, v, kids), Value { kind, n, parts })
            }
            B => {
                let ((a, numbers), (b, tree)) = (self.literal(V, 0), self.literal(T, 0));
                (format!("Two(a = {}, b = {})", a, b), Value::new(B, vec![numbers, tree]))
            }
            O => {
                let (text, tree) = self.literal(T, 0);
                (format!("Some({})", text), Value::new(O, vec![tree]))
            }
        }
    }

    /// Something that there is already, of one of these kinds.
    fn place(&mut self, kinds: &[Kind]) -> Option<Place> {
        for _ in 0..30 {
            if self.names.values.is_empty() {
                return None;
            }
            let (root, mut kind) = self.random.pick(&self.names.values);
            let (mut text, mut path) = (root.clone(), Vec::new());
            while self.random.chance(50) {
                let (step, part, next) = match (kind, self.random.below(2)) {
                    (W, _) => ("[0]", 0, V),
                    (T, 0) => (".v", 0, V),
                    (T, _) => (".kids", 1, K),
                    (B, 0) => (".a", 0, V),
                    (B, _) => (".b", 1, T),
                    _ => break,
                };
                text += step;
                path.push(part);
                kind = next;
            }
            if kinds.contains(&kind) {
                return Some(Place { text, kind, root, path });
            }
        }
        None
    }

    /// A value that belongs to whoever gets it.
    fn value(&mut self, kind: Kind) -> Made {
        let place = self.place(&[kind]);
        let place = match place {
            Some(place) if !self.random.chance(15) => place,
            _ => {
                let (text, value) = self.literal(kind, 0);
                return (text, Rc::new(move |_| value.clone()));
            }
        };
        let text = &place.text;
        let way = self.random.pick(&["give", "share"]);
        let mut is_grown = false;
        let code = match self.random.below(100) {
            0..=29 if matches!(kind, T | B) => {
                let maker = if kind == T { "makeT" } else { "makeB" };
                match self.random.below(3) {
                    0 => format!("{}(**{}.{})", kind.ty(), text, way),
                    1 => format!("{}(**{}.{})", maker, text, way),
                    _ => {
                        is_grown = true;
                        format!("{}(**keep{:?}({}.{}))", kind.ty(), kind, text, way)
                    }
                }
            }
            0..=49 => format!("{}.share", text),
            50..=74 => format!("{}.give", text),
            75..=86 => {
                is_grown = true;
                format!("keep{:?}({}.{})", kind, text, way)
            }
            87..=90 => format!("copied({})", text),
            91..=93 => format!("lent({}).share", text),
            94..=97 => format!("same({}.{})", text, way),
            _ => format!("{}.share.give", text),
        };
        let run = move |world: &World| {
            let mut value = world.get(&place);
            if is_grown {
                value.grow();
            }
            value
        };
        (code, Rc::new(run))
    }

    fn any(&mut self) -> Place {
        self.place(&KINDS).expect("there is a variable by now")
    }

    /// Statements that see what is there, but whose own variables are gone afterwards.
    fn inner(&mut self, depth: usize) -> Vec<Statement> {
        let names = self.names.clone();
        let count = 1 + self.random.below(3);
        let made = (0..count).map(|_| self.statement(depth + 1)).collect();
        self.names = names;
        made
    }

    /// The same for the body of a loop.
    fn round(&mut self, depth: usize) -> Vec<Statement> {
        self.loops += 1;
        let mut made = self.inner(depth);
        self.loops -= 1;
        if self.random.chance(40) {
            let (at, id) = (self.random.below(made.len() + 1), self.id());
            made.insert(at, Statement { id, what: What::Stop { even: self.any(), is_break: self.random.chance(60) } });
        }
        made
    }

    fn statement(&mut self, depth: usize) -> Statement {
        let id = self.id();
        for _ in 0..20 {
            if let Some(what) = self.what(depth) {
                return Statement { id, what };
            }
        }
        Statement { id, what: self.print() }
    }

    fn print(&mut self) -> What {
        let place = self.any();
        let line = format!("print(sum{:?}({}))", place.kind, place.text);
        plain(line, move |world| world.print(world.get(&place).sum()))
    }

    fn define(&mut self, kind: Kind) -> What {
        let (code, value) = self.value(kind);
        let name = self.name("x");
        self.names.values.push((name.clone(), kind));
        let ty = if self.random.chance(50) { format!(": {}", kind.ty()) } else { String::new() };
        plain(format!("let {}{} = {}", name, ty, code), move |world| {
            let value = value(world);
            world.set(&name, value)
        })
    }

    /// `None` if there is nothing that this kind of statement could use.
    fn what(&mut self, depth: usize) -> Option<What> {
        Some(match self.random.below(98) {
            0..=4 => {
                let kind = match self.random.chance(70) {
                    true => self.random.pick(&self.names.values).1,
                    false => self.random.pick(&KINDS),
                };
                self.define(kind)
            }
            // Borrowed
            5 => {
                let (place, name) = (self.any(), self.name("b"));
                self.names.values.push((name.clone(), place.kind));
                let code = match self.random.below(10) {
                    0..=5 => place.text.clone(),
                    6..=7 => format!("lent({})", place.text),
                    _ => format!("through(lent, {})", place.text),
                };
                plain(format!("let {} = {}", name, code), move |world| {
                    let value = world.get(&place);
                    world.set(&name, value)
                })
            }
            6 => {
                let (place, name) = (self.any(), self.name("m"));
                self.names.values.push((name.clone(), place.kind));
                plain(format!("let {} = {}.mut", name, place.text), move |world| {
                    let target = world.resolve(&place);
                    world.slots.insert(name.clone(), Slot::Pointer(target));
                })
            }
            7 => {
                let (tree, name) = (self.place(&[T])?, self.name("m"));
                self.names.values.push((name.clone(), V));
                plain(format!("let {} = numbers({}.mut)", name, tree.text), move |world| {
                    let mut target = world.resolve(&tree);
                    target.path.push(0);
                    world.slots.insert(name.clone(), Slot::Pointer(target));
                })
            }
            8 | 9 => {
                let place = self.any();
                plain(format!("grow{:?}({}.mut)", place.kind, place.text), move |world| world.change(&place).grow())
            }
            10 => {
                let place = self.any();
                let (code, value) = self.value(place.kind);
                plain(format!("{} = {}", place.text, code), move |world| {
                    let value = value(world);
                    *world.change(&place) = value
                })
            }
            11 | 12 => {
                let list = self.place(&[W, K])?;
                let (code, value) = self.value(list.kind.item());
                plain(format!("{}.mut.push({})", list.text, code), move |world| {
                    let value = value(world);
                    world.change(&list).parts.push(value)
                })
            }
            13 => {
                let place = self.any();
                let (code, value) = self.value(place.kind);
                let name = self.name("x");
                self.names.values.push((name.clone(), place.kind));
                plain(format!("let {} = replace({}.mut, {})", name, place.text, code), move |world| {
                    // The new value is made first, and could change the old one.
                    let value = value(world);
                    let old = std::mem::replace(world.change(&place), value);
                    world.set(&name, old)
                })
            }
            // Functions without a name
            14 => {
                let (place, name) = (self.any(), self.name("f"));
                self.names.functions.push(name.clone());
                plain(format!("let {} = fn() => sum{:?}({})", name, place.kind, place.text), move |world| {
                    let sum = world.get(&place).sum();
                    world.set(&name, Value::number(sum))
                })
            }
            // Functions that others keep or pass on
            15 if self.random.chance(60) => {
                let (place, tree) = (self.any(), self.place(&[T])?);
                let function = format!("fn() => sum{:?}({})", place.kind, place.text);
                let pairs = |a: i64, b: i64| cap(a * 3 + b);
                let used = move |f: i64| pairs(f, cap(f + 1));
                match self.random.below(5) {
                    0 => plain(format!("print(later({}, {})())", function, tree.text), move |world| {
                        let sum = cap(world.get(&place).sum() + world.get(&tree).sum());
                        world.print(sum)
                    }),
                    1 => plain(format!("print(called(later(later({}, {1}), {1}).dyn))", function, tree.text), move |world| {
                        let tree = world.get(&tree).sum();
                        let sum = cap(cap(world.get(&place).sum() + tree) + tree);
                        world.print(cap(sum + sum))
                    }),
                    2 => plain(format!("print(pairs({0}, {0}))", function), move |world| {
                        let sum = world.get(&place).sum();
                        world.print(pairs(sum, sum))
                    }),
                    3 => plain(format!("print(used({}))", function), move |world| {
                        let sum = world.get(&place).sum();
                        world.print(used(sum))
                    }),
                    _ => plain(format!("print(named({}, {}))", function, tree.text), move |world| {
                        let g = cap(world.get(&place).sum() + world.get(&tree).sum());
                        world.print(pairs(g, used(g)))
                    }),
                }
            }
            15 if !self.names.functions.is_empty() => {
                let name = self.random.pick(&self.names.functions);
                plain(format!("print(called({}))", name), move |world| {
                    let sum = world.named(&name).n;
                    world.print(cap(sum + sum))
                })
            }
            16 => {
                let place = self.any();
                plain(format!("twice(fn() => grow{:?}({}.mut))", place.kind, place.text), move |world| {
                    world.change(&place).grow();
                    world.change(&place).grow()
                })
            }
            // Other threads
            17 | 18 => {
                let (place, name) = (self.any(), self.name("t"));
                self.names.tasks.push(name.clone());
                plain(format!("let {} = spawn(fn() => sum{:?}({}))", name, place.kind, place.text), move |world| {
                    let sum = world.get(&place).sum();
                    world.set(&name, Value::number(sum))
                })
            }
            19 if !self.names.tasks.is_empty() => {
                let name = self.random.pick(&self.names.tasks);
                plain(format!("print({}.wait())", name), move |world| {
                    let sum = world.named(&name).n;
                    world.print(sum)
                })
            }
            // Loops
            20 => {
                let (lists, name) = (self.place(&[W])?, self.name("e"));
                plain(format!("for {} in {}.mut: growV({0}.mut)", name, lists.text), move |world| {
                    world.change(&lists).parts.iter_mut().for_each(Value::grow)
                })
            }
            21 => {
                let (list, target, name) = (self.place(&[W, K, T])?, self.place(&[V])?, self.name("e"));
                let item = list.kind.item();
                plain(format!("for {} in {}: {}.mut.push(sum{:?}({0}))", name, list.text, target.text, item), move |world| {
                    let list = world.get(&list);
                    let items = if list.kind == T { list.nodes() } else { list.parts };
                    items.iter().for_each(|item| world.change(&target).parts.push(Value::number(item.sum())))
                })
            }
            22 => {
                let list = self.place(&[V, W, K])?;
                let (target, name) = (self.place(&[list.kind])?, self.name("e"));
                let way = self.random.pick(&["give", "share.give"]);
                let mut lines = vec![format!("for {} in {}.{}:", name, list.text, way)];
                if list.kind != V {
                    lines.push(format!("    grow{:?}({}.mut)", list.kind.item(), name));
                }
                lines.push(format!("    {}.mut.push({}.give)", target.text, name));
                let run = move |world: &mut World| {
                    for mut item in world.get(&list).parts {
                        if item.kind != Number {
                            item.grow();
                        }
                        world.change(&target).parts.push(item);
                    }
                };
                What::Plain(lines, Box::new(run))
            }
            23 => {
                let (tree, name) = (self.place(&[T])?, self.name("e"));
                let is_number = self.random.chance(33);
                let lines = match (is_number, self.random.chance(50)) {
                    (true, _) => vec![format!("for {} in {}.mut:", name, tree.text), format!("    {}.n = cap({0}.n + 3)", name)],
                    (false, true) => vec![format!("for {} in {}.mut:", name, tree.text), format!("    growV({}.v.mut)", name)],
                    (false, false) => vec![format!("every({}.mut, fn(x) => growV(x.v.mut))", tree.text)],
                };
                let change = move |node: &mut Value| match is_number {
                    true => node.n = cap(node.n + 3),
                    false => node.parts[0].grow(),
                };
                What::Plain(lines, Box::new(move |world| world.change(&tree).change_nodes(&change)))
            }
            // The body is there once for each of them, with variables of its own.
            69 => {
                let one = self.place(&[V, W, K, T, B])?;
                let (two, target, name) = (self.place(&[one.kind])?, self.place(&[V])?, self.name("e"));
                let way = self.random.pick(&["", ".share", ".ref"]);
                let lines = vec![
                    format!("const for ({0}, i) in ({1}, {2}{3}).zip((1, 2)):", name, one.text, two.text, way),
                    format!("    {}.mut.push(cap(sum{:?}({}) + i))", target.text, one.kind, name),
                ];
                What::Plain(lines, Box::new(move |world| {
                    let values = [world.get(&one).sum(), world.get(&two).sum()];
                    for (value, i) in values.into_iter().zip(1..) {
                        world.change(&target).parts.push(Value::number(cap(value + i)))
                    }
                }))
            }
            70 => {
                let one = self.place(&[V, W, K, T])?;
                let (two, name) = (self.place(&[one.kind])?, self.name("e"));
                let grow = format!("grow{:?}({}.mut)", one.kind, name);
                let lines = match self.random.below(3) {
                    0 => vec![format!("const for {} in ({}.mut, {}.mut): {}", name, one.text, two.text, grow)],
                    way => {
                        let (all, way) = (self.name("t"), if way == 1 { "give" } else { "share" });
                        vec![
                            format!("let {} = ({}.{way}, {}.{way})", all, one.text, two.text),
                            format!("const for {} in {}.mut: {}", name, all, grow),
                            format!("const for {} in {}.give:", name, all),
                            format!("    print(sum{:?}({}))", one.kind, name),
                        ]
                    }
                };
                let is_new = lines.len() > 1;
                What::Plain(lines, Box::new(move |world| {
                    for place in [&one, &two] {
                        if !is_new {
                            world.change(place).grow();
                        }
                    }
                    if is_new {
                        let mut values = [world.get(&one), world.get(&two)];
                        values.iter_mut().for_each(|value| value.grow());
                        values.iter().for_each(|value| world.print(value.sum()));
                    }
                }))
            }
            71 => {
                let one = self.place(&[V, T])?;
                let (two, name) = (self.place(&[one.kind])?, self.name("e"));
                let target = self.place(&[if one.kind == V { W } else { K }])?;
                let ways = [self.random.pick(&["give", "share"]), self.random.pick(&["give", "share"])];
                let lines = vec![
                    format!("const for {} in ({}.{}, {}.{}):", name, one.text, ways[0], two.text, ways[1]),
                    format!("    {}.mut.push({}.give)", target.text, name),
                ];
                What::Plain(lines, Box::new(move |world| {
                    let values = [world.get(&one), world.get(&two)];
                    values.into_iter().for_each(|value| world.change(&target).parts.push(value))
                }))
            }
            // References and iterators
            24 => {
                let one = self.place(&[V, T])?;
                let (two, name) = (self.place(&[one.kind])?, self.name("r"));
                self.names.refs.push((name.clone(), one.kind));
                plain(format!("let {} = [{}.ref, {}.ref]", name, one.text, two.text), move |world| {
                    let list = if one.kind == V { W } else { K };
                    let values = vec![world.get(&one), world.get(&two)];
                    world.set(&name, Value::new(list, values))
                })
            }
            25 if !self.names.refs.is_empty() => {
                let (name, kind) = self.random.pick(&self.names.refs);
                let place = self.place(&[kind])?;
                let code = match self.random.chance(50) {
                    true => format!("{}.mut.push({}.ref)", name, place.text),
                    false => format!("store({}.mut, {})", name, place.text),
                };
                plain(code, move |world| {
                    let value = world.get(&place);
                    world.named(&name).parts.push(value)
                })
            }
            26 if !self.names.refs.is_empty() => {
                let (name, kind) = self.random.pick(&self.names.refs);
                plain(format!("print({}.fold(1, fn(a, b) => cap(a * 3 + sum{:?}(b))))", name, kind), move |world| {
                    let sum = world.named(&name).parts.iter().fold(1, |a, b| cap(a * 3 + b.sum()));
                    world.print(sum)
                })
            }
            27 => {
                let list = self.place(&[W, K])?;
                let item = list.kind.item();
                let way = self.random.below(4);
                let chain = match way {
                    0 => format!("map(fn(x) => sum{:?}(x))", item),
                    1 => format!("filter(fn(x) => sum{:?}(x) % 2 == 0).map(fn(x) => sum{0:?}(x))", item),
                    2 => format!("skip(1).map(fn(x) => sum{:?}(x))", item),
                    _ => format!("enumerate().map(fn((i, x)) => cap(sum{:?}(x) * (i + 1)))", item),
                };
                plain(format!("print({}.items().{}.fold(1, fn(a, b) => cap(a * 3 + b)))", list.text, chain), move |world| {
                    let sums = world.get(&list).parts.into_iter().map(|part| part.sum()).enumerate();
                    let kept = sums.filter(|(index, sum)| (way != 1 || sum % 2 == 0) && (way != 2 || *index > 0));
                    let changed = kept.map(|(index, sum)| if way == 3 { cap(sum * (index as i64 + 1)) } else { sum });
                    world.print(changed.fold(1, |a, b| cap(a * 3 + b)))
                })
            }
            28 => {
                let (lists, name) = (self.place(&[W])?, self.name("i"));
                self.names.iterators.push(name.clone());
                plain(format!("let {} = {}.items()", name, lists.text), move |world| {
                    let value = world.get(&lists);
                    world.set(&name, value)
                })
            }
            29 if !self.names.iterators.is_empty() => {
                let name = self.random.pick(&self.names.iterators);
                if self.random.chance(50) {
                    return Some(plain(format!("print({}.mut.next().map(fn(x) => sumV(x)).or(-1))", name), move |world| {
                        let items = &mut world.named(&name).parts;
                        let next = if items.is_empty() { -1 } else { items.remove(0).sum() };
                        world.print(next)
                    }));
                }
                plain(format!("print({}.share.map(fn(x) => sumV(x)).fold(1, fn(a, b) => cap(a + b)))", name), move |world| {
                    let sum = world.named(&name).parts.iter().fold(1, |a, b| cap(a + b.sum()));
                    world.print(sum)
                })
            }
            // Results that borrow
            30 => {
                let name = self.name("b");
                let (code, places) = match self.random.below(3) {
                    0 => {
                        let lists = self.place(&[W])?;
                        (format!("last({})", lists.text), vec![lists])
                    }
                    _ => {
                        let (one, two) = (self.place(&[V])?, self.place(&[V])?);
                        (format!("longer({}, {})", one.text, two.text), vec![one, two])
                    }
                };
                self.names.values.push((name.clone(), V));
                plain(format!("let {} = {}", name, code), move |world| {
                    let mut values: Vec<_> = places.iter().map(|place| world.get(place)).collect();
                    let value = match values.len() {
                        1 => values.remove(0).parts.pop().expect("they are never empty"),
                        _ if values[0].parts.len() > values[1].parts.len() => values.remove(0),
                        _ => values.remove(1),
                    };
                    world.set(&name, value)
                })
            }
            31 => {
                let (tree, rest, name) = (self.place(&[T])?, self.random.below(3) as i64, self.name("o"));
                self.names.values.push((name.clone(), O));
                plain(format!("let {} = found({}, {})", name, tree.text, rest), move |world| {
                    let node = world.get(&tree).nodes().into_iter().find(|node| node.n % 3 == rest);
                    world.set(&name, Value::new(O, node.into_iter().collect()))
                })
            }
            32 => {
                let (option, name) = (self.place(&[O])?, self.name("e"));
                let lines = vec![
                    format!("match {}.mut:", option.text),
                    format!("| Some({}) => growT({0}.mut)", name),
                    "| None => ()".to_string(),
                ];
                What::Plain(lines, Box::new(move |world| world.change(&option).grow()))
            }
            // One argument is read, and the next one changes something.
            33 => {
                let (read, changed) = (self.any(), self.any());
                let way = self.random.pick(&["", "", ".share"]);
                let line = format!("print(mix{:?}({}{}, changed{:?}({}.mut)))", read.kind, read.text, way, changed.kind, changed.text);
                plain(line, move |world| {
                    let first = world.get(&read).sum();
                    let changed = world.change(&changed);
                    changed.grow();
                    let second = changed.sum();
                    world.print(cap(first * 3 + second))
                })
            }
            // Conditions of arms
            74 => {
                let (option, name, rest) = (self.place(&[O])?, self.name("e"), self.random.below(3) as i64);
                let lines = vec![
                    format!("match {}.mut:", option.text),
                    format!("| Some({}) if sumT({0}) % 3 == {} => growT({0}.mut)", name, rest),
                    "| Some(_) | None => ()".to_string(),
                ];
                What::Plain(lines, Box::new(move |world| {
                    let fits = world.get(&option).parts.first().map_or(false, |tree| tree.sum() % 3 == rest);
                    if fits {
                        world.change(&option).grow()
                    }
                }))
            }
            75 | 76 => {
                let (option, name, rest) = (self.place(&[O])?, self.name("x"), self.random.below(3) as i64);
                self.names.values.push((name.clone(), T));
                plain(format!("let {} = picked({}.share, {})", name, option.text, rest), move |world| {
                    let found = match world.get(&option).parts.into_iter().next() {
                        None => Value::leaf(rest),
                        Some(tree) if tree.sum() % 3 == rest => tree,
                        Some(tree) => match tree.parts[1].parts.first() {
                            Some(kid) if kid.sum() % 2 == 0 => kid.clone(),
                            _ => {
                                let mut tree = tree;
                                tree.grow();
                                tree
                            }
                        },
                    };
                    world.set(&name, found)
                })
            }
            77 | 78 => {
                let (tree, name, rest) = (self.place(&[T])?, self.name("x"), self.random.below(3) as i64);
                self.names.values.push((name.clone(), T));
                plain(format!("let {} = turned({}.share, {})", name, tree.text, rest), move |world| {
                    let mut tree = world.get(&tree);
                    tree.grow();
                    if tree.sum() % 3 != rest {
                        tree.parts[0].parts.push(Value::number(7));
                    }
                    world.set(&name, tree)
                })
            }
            // What a call lends gets another value, or a part of it does
            79..=82 => {
                let (tree, way) = (self.place(&[T])?, self.random.below(5));
                let kind = [T, V, K, T, T][way];
                let (code, value) = self.value(kind);
                let line = match way {
                    0 => format!("whole({}.mut) = {}", tree.text, code),
                    1 => format!("numbers({}.mut) = {}", tree.text, code),
                    2 => format!("whole({}.mut).kids = {}", tree.text, code),
                    3 => format!("whole({}.mut).kids.mut.push({})", tree.text, code),
                    // The sum comes first, also if it is that of the same tree.
                    _ => format!("numbers({}.mut).mut.push(sumT({}))", tree.text, code),
                };
                plain(line, move |world| {
                    let value = value(world);
                    let tree = world.change(&tree);
                    match way {
                        0 => *tree = value,
                        1 => tree.parts[0] = value,
                        2 => tree.parts[1] = value,
                        3 => tree.parts[1].parts.push(value),
                        _ => tree.parts[0].parts.push(Value::number(value.sum())),
                    }
                })
            }
            // Changes the tree where it is
            83..=86 => {
                let place = self.place(&[T])?;
                let (code, value) = self.value(T);
                plain(format!("{} += {}", place.text, code), move |world| {
                    let value = value(world);
                    let tree = world.change(&place);
                    tree.n = cap(tree.n + value.n);
                    tree.parts[0].parts.push(Value::number(cap(value.sum())));
                })
            }
            // Parts of a list, while it changes, or after it was moved
            87..=90 => {
                let kind = self.random.pick(&[V, W, K]);
                let (place, at, way) = (self.place(&[kind])?, self.random.below(4), self.random.below(7));
                let (code, value) = self.value(kind);
                let line = match way {
                    4 => format!("{}[cutAt({}, {0})..].mut.reverse()", place.text, at),
                    5 => format!("flip({}[..cutAt({}, {0})].mut)", place.text, at),
                    6 => format!("if {}.len() > 0: {0}[cutAt({}, {0})..][0] = {}", place.text, at, if kind == V { "8" } else if kind == W { "[8]" } else { "leaf(8)" }),
                    0 => format!("turn({}.mut, {})", place.text, at),
                    1 => format!("{} = tail({}, {}).toVec()", place.text, code, at),
                    2 => format!("{} = {0}[cutAt({}, {0})..].toVec()", place.text, at),
                    _ => format!("{} = {0}[cutAt({}, {0})..].share.toVec()", place.text, at),
                };
                let eight = match kind {
                    V => Value::number(8),
                    W => Value::new(V, vec![Value::number(8)]),
                    _ => Value::leaf(8),
                };
                plain(line, move |world| {
                    let value = if way == 1 { Some(value(world)) } else { None };
                    let list = world.change(&place);
                    if let Some(value) = value {
                        *list = value;
                    }
                    let at = at.min(list.parts.len().max(1) - 1);
                    match way {
                        4 => return list.parts[at..].reverse(),
                        5 => return list.parts[..at].reverse(),
                        6 if list.parts.is_empty() => return,
                        6 => return list.parts[at] = eight.clone(),
                        _ => {}
                    }
                    let first: Vec<_> = list.parts.drain(..at).collect();
                    if way == 0 {
                        list.parts.extend(first);
                    }
                })
            }
            // A `dyn`, or something of which only a trait is known, that changes, while another one keeps what it was
            91..=97 => {
                let name = self.random.pick(&["behindDyn", "behindTrait", "behindEither"]).to_string();
                let (tree, kids) = (self.place(&[T])?, self.place(&[K])?);
                let (code, value) = self.value(T);
                plain(format!("{} = {}({}, {}.mut)", tree.text, name, code, kids.text), move |world| {
                    let mut value = value(world);
                    world.change(&kids).parts.push(value.clone());
                    value.grow();
                    *world.change(&tree) = value;
                })
            }
            // Each value in a text is finished before the next one changes something.
            72 | 73 => {
                let (read, changed) = (self.any(), self.any());
                let way = self.random.pick(&["", "", ".share"]);
                let sum = format!("{{sum{:?}({}{})}}", read.kind, read.text, way);
                let end = if self.random.chance(50) { "." } else { "" };
                let line = format!("print(f\"{} {{changed{:?}({}.mut)}} {}{}\")", sum, changed.kind, changed.text, sum, end);
                plain(line, move |world| {
                    let first = world.get(&read).sum();
                    let value = world.change(&changed);
                    value.grow();
                    let second = value.sum();
                    let third = world.get(&read).sum();
                    world.printed.push(format!("{} {} {}{}", first, second, third, end));
                })
            }
            34 if depth < 2 => {
                let place = self.any();
                What::If(place, self.inner(depth), self.inner(depth))
            }
            35 if depth < 2 => {
                let count = if self.random.chance(60) { Some(self.name("c")) } else { None };
                What::Twice(self.round(depth), count)
            }
            // Functions in lists. A copy of one is independent of the list
            36..=42 if self.names.lists.is_empty() => {
                let (place, name) = (self.any(), self.name("l"));
                self.names.lists.push(name.clone());
                plain(format!("let {} = [fn() => sum{:?}({})]", name, place.kind, place.text), move |world| {
                    let sum = world.get(&place).sum();
                    world.set(&name, Value::new(V, vec![Value::number(sum)]))
                })
            }
            36 | 37 => {
                let (place, name) = (self.any(), self.random.pick(&self.names.lists));
                plain(format!("{}.mut.push(fn() => sum{:?}({}))", name, place.kind, place.text), move |world| {
                    let sum = world.get(&place).sum();
                    world.named(&name).parts.push(Value::number(sum))
                })
            }
            38..=40 => {
                let (list, name) = (self.random.pick(&self.names.lists), self.name("f"));
                self.names.functions.push(name.clone());
                let is_taken = self.random.chance(50);
                let how = if is_taken { "mut.pop()" } else { "first()" };
                plain(format!("let {}: () -> i32 = {}.{}.or(fn() => 0)", name, list, how), move |world| {
                    let items = &mut world.named(&list).parts;
                    let found = if is_taken { items.pop() } else { items.first().cloned() };
                    world.set(&name, found.unwrap_or(Value::number(0)))
                })
            }
            41 | 42 => {
                let (list, other) = (self.random.pick(&self.names.lists), self.name("l"));
                let way = self.random.below(3);
                if way > 0 {
                    self.names.lists.push(other.clone());
                }
                let line = match way {
                    0 => format!("print({}.fold(1, fn(a, f) => cap(a * 3 + f())))", list),
                    1 => format!("let {} = {}.map(fn(f) -> () -> i32 => f)", other, list),
                    _ => format!("let {} = {}.share", other, list),
                };
                plain(line, move |world| {
                    let items = world.named(&list).clone();
                    match way {
                        0 => world.print(items.parts.iter().fold(1, |a, b| cap(a * 3 + b.n))),
                        _ => world.set(&other, items),
                    }
                })
            }
            // Patterns for fields
            // Nobody gets it, so it is released there.
            46..=47 => {
                let place = self.place(&KINDS)?;
                plain(format!("let _ = {}.give", place.text), |_| {})
            }
            43..=45 => {
                let whole = self.place(&[T, B])?;
                let (first, second) = (self.name("p"), self.name("p"));
                let (fields, kinds) = if whole.kind == T { (["v", "kids"], [V, K]) } else { (["a", "b"], [V, T]) };
                self.names.values.push((first.clone(), kinds[0]));
                self.names.values.push((second.clone(), kinds[1]));
                let way = self.random.pick(&["", ".mut", ".give", ".share"]);
                let line = format!("let {{{} = {}, {} = {}}} = {}{}", fields[0], first, fields[1], second, whole.text, way);
                plain(line, move |world| {
                    for (index, name) in [&first, &second].into_iter().enumerate() {
                        if way == ".mut" {
                            let mut target = world.resolve(&whole);
                            target.path.push(index);
                            world.slots.insert(name.clone(), Slot::Pointer(target));
                        } else {
                            let value = world.get(&whole).parts[index].clone();
                            world.set(name, value)
                        }
                    }
                })
            }
            // A share stays as it is, also if what it came from changes. Often that is the same variable, or another name for it.
            48..=51 => {
                let is_loop = self.random.chance(50);
                let value = if is_loop { self.place(&[V, W, K])? } else { self.any() };
                let changed = if self.random.chance(60) { value.clone() } else { self.any() };
                // Nothing uses the other name later, so the original can be changed again.
                let (mut lines, mut text) = (Vec::new(), value.text.clone());
                if self.random.chance(60) {
                    text = self.name("n");
                    let way = self.random.pick(&["", ".mut"]);
                    lines.push(format!("    let {} = {}{}", text, value.text, way));
                }
                let (name, item) = (self.name("s"), value.kind.item());
                if is_loop {
                    lines.push(format!("    for {} in {}.share:", name, text));
                    lines.push(format!("        grow{:?}({}.mut)", changed.kind, changed.text));
                    let sum = if item == Number { name } else { format!("sum{:?}({})", item, name) };
                    lines.push(format!("        print({})", sum));
                } else {
                    let new = format!("changed{:?}({}.mut)", changed.kind, changed.text);
                    lines.push(format!("    print(mix{:?}({}.share, {}))", value.kind, text, new));
                }
                lines.insert(0, "for _ in range(0, 1):".to_string());
                What::Plain(lines, Box::new(move |world| {
                    let before = world.get(&value);
                    if is_loop {
                        for item in before.parts {
                            world.rounds += 1;
                            if world.rounds > MOST_ROUNDS {
                                return;
                            }
                            world.change(&changed).grow();
                            world.print(item.sum());
                        }
                    } else {
                        world.change(&changed).grow();
                        let changed = world.get(&changed).sum();
                        world.print(cap(before.sum() * 3 + changed))
                    }
                }))
            }
            52 | 53 if depth < 2 => {
                let (option, even, name) = (self.place(&[O])?, self.any(), self.name("w"));
                let way = self.random.pick(&["", ".mut", ".give", ".share"]);
                let mut no = self.inner(depth);
                // It can be gone there, or be changed again.
                if self.random.chance(50) {
                    let option = option.clone();
                    let what = plain(format!("print(changedO({}.mut))", option.text), move |world| {
                        world.change(&option).grow();
                        world.print(world.get(&option).sum())
                    });
                    no.insert(0, Statement { id: self.id(), what });
                }
                self.names.values.push((name.clone(), T));
                let yes = self.inner(depth);
                self.names.values.pop();
                What::IfLet { option, way, name, even, yes, no }
            }
            54 | 55 if depth < 2 => {
                let (list, name, count) = (self.place(&[K])?, self.name("w"), self.name("c"));
                self.names.values.push((name.clone(), list.kind.item()));
                let inner = self.round(depth);
                self.names.values.pop();
                What::WhileLet { list, name, count, inner }
            }
            56 => {
                let (option, name) = (self.place(&[O])?, self.name("w"));
                let way = self.random.pick(&["", ".mut", ".give", ".share"]);
                self.names.values.push((name.clone(), T));
                What::LetElse { option, way, name }
            }
            58 | 59 if depth < 2 => {
                let (list, name) = (self.place(&[K, W])?, self.name("w"));
                let way = self.random.pick(&["", ".mut", ".give", ".share.give"]);
                self.names.values.push((name.clone(), list.kind.item()));
                let inner = self.round(depth);
                self.names.values.pop();
                What::For { list, way, name, inner }
            }
            60..=63 if self.loops > 0 => What::Stop { even: self.any(), is_break: self.random.chance(60) },
            // A loop with a value
            64..=67 => {
                let list = self.place(&[K, W])?;
                let kind = list.kind.item();
                let (other, name, item) = (self.place(&[kind])?, self.name("x"), self.name("w"));
                let way = self.random.pick(&["", ".give", ".share.give"]);
                let ways = ["", ".give", ".share"];
                let (taken, given) = (self.random.pick(&ways), self.random.pick(&ways));
                // A list of references is only good as long as what they refer to.
                if kind == T && self.random.chance(60) {
                    self.names.refs.push((name.clone(), kind));
                    let lines = vec![
                        format!("let {} = for {} in {}{}:", name, item, list.text, way),
                        format!("    if sumT({}) % 2 == 0: break [{0}.ref]", item),
                        format!("else: [{}.ref]", other.text),
                    ];
                    return Some(What::Plain(lines, Box::new(move |world| {
                        let found = world.get(&list).parts.into_iter().find(|item| item.sum() % 2 == 0);
                        let value = found.unwrap_or_else(|| world.get(&other));
                        world.set(&name, Value::new(K, vec![value]))
                    })));
                }
                self.names.values.push((name.clone(), kind));
                let lines = vec![
                    format!("let {} = for {} in {}{}:", name, item, list.text, way),
                    format!("    if sum{:?}({}) % 2 == 0: break {1}{}", kind, item, taken),
                    format!("else: {}{}", other.text, given),
                ];
                What::Plain(lines, Box::new(move |world| {
                    let found = world.get(&list).parts.into_iter().find(|item| item.sum() % 2 == 0);
                    let value = found.unwrap_or_else(|| world.get(&other));
                    world.set(&name, value)
                }))
            }
            _ => self.print(),
        })
    }

    /// The statements of a function. It uses two kinds of values more than others, so that they meet.
    fn case(&mut self) -> Vec<Statement> {
        self.names = Names { values: self.params.iter().map(|(name, _, _)| (name.clone(), T)).collect(), ..Names::default() };
        let first = self.random.pick(&KINDS);
        let kinds = [first, self.random.pick(&KINDS.iter().copied().filter(|kind| *kind != first).collect::<Vec<_>>())];
        let mut made = Vec::new();
        for kind in kinds.into_iter().chain(kinds) {
            let id = self.id();
            made.push(Statement { id, what: self.define(kind) });
        }
        let count = 8 + self.random.below(16);
        made.extend((0..count).map(|_| self.statement(0)));
        // Whatever is still there has to be right.
        for (name, kind) in self.names.values.clone() {
            let place = Place { text: name.clone(), kind, root: name.clone(), path: Vec::new() };
            let what = plain(format!("print(sum{:?}({}))", kind, name), move |world| world.print(world.get(&place).sum()));
            made.push(Statement { id: self.id(), what });
        }
        made
    }
}

fn plain(line: String, run: impl Fn(&mut World) + 'static) -> What {
    What::Plain(vec![line], Box::new(run))
}

/// Each line, and the statement that it belongs to.
fn write(statements: &[Statement], depth: usize, rejected: &HashSet<usize>, lines: &mut Vec<(String, usize)>) {
    let indent = "    ".repeat(depth);
    for Statement { id, what } in statements.iter().filter(|statement| !rejected.contains(&statement.id)) {
        let line = |text: &str| (format!("{}{}", indent, text), *id);
        match what {
            What::Plain(texts, _) => lines.extend(texts.iter().map(|text| line(text))),
            What::If(place, yes, no) => {
                lines.push(line(&format!("if sum{:?}({}) % 2 == 0:", place.kind, place.text)));
                write(yes, depth + 1, rejected, lines);
                lines.extend([line("    ()"), line("else:")]);
                write(no, depth + 1, rejected, lines);
                lines.push(line("    ()"));
            }
            What::Twice(inner, count) => {
                match count {
                    Some(count) => lines.extend([
                        line(&format!("let {} = 0", count)),
                        line("while true:"),
                        line(&format!("    {} = {0} + 1", count)),
                        line(&format!("    if {} > 2: break", count)),
                    ]),
                    None => lines.push(line("for _ in range(0, 2):")),
                }
                write(inner, depth + 1, rejected, lines);
                lines.push(line("    ()"));
            }
            What::IfLet { option, way, name, even, yes, no } => {
                lines.push(line(&format!("if let Some({}) = {}{} and sum{:?}({}) % 2 == 0:", name, option.text, way, even.kind, even.text)));
                write(yes, depth + 1, rejected, lines);
                lines.extend([line("    ()"), line("else:")]);
                write(no, depth + 1, rejected, lines);
                lines.push(line("    ()"));
            }
            What::WhileLet { list, name, count, inner } => {
                let sum = format!("sum{:?}({})", list.kind.item(), name);
                lines.push(line(&format!("let {} = 0", count)));
                lines.push(line(&format!("while {} < 3 and let Some({}) = {}.mut.pop() and {} % 3 != 0:", count, name, list.text, sum)));
                lines.push(line(&format!("    {} = {0} + 1", count)));
                write(inner, depth + 1, rejected, lines);
                lines.push(line("    ()"));
            }
            What::For { list, way, name, inner } => {
                lines.push(line(&format!("for {} in {}{}:", name, list.text, way)));
                write(inner, depth + 1, rejected, lines);
                lines.push(line("    ()"));
            }
            What::Stop { even, is_break } => {
                let word = if *is_break { "break" } else { "continue" };
                lines.push(line(&format!("if sum{:?}({}) % 2 == 0: {}", even.kind, even.text, word)));
            }
            What::LetElse { option, way, name } => {
                lines.push(line(&format!("let Some({}) = {}{} else: return", name, option.text, way)));
            }
        }
    }
}

/// Give a name to the tree in an option, if there is one.
fn find(world: &mut World, option: &Place, way: &str, name: &str) -> bool {
    let Some(tree) = world.get(option).parts.pop() else { return false };
    if way == ".mut" {
        let mut target = world.resolve(option);
        target.path.push(0);
        world.slots.insert(name.to_string(), Slot::Pointer(target));
    } else {
        world.set(name, tree);
    }
    true
}

/// What comes after a statement.
#[derive(Copy, Clone, PartialEq)]
enum Next {
    GoOn,
    Break,
    Continue,
    Return,
}

fn run(statements: &[Statement], rejected: &HashSet<usize>, world: &mut World) -> Next {
    for Statement { what, .. } in statements.iter().filter(|statement| !rejected.contains(&statement.id)) {
        let next = step(what, rejected, world);
        if next != Next::GoOn {
            return next;
        }
    }
    Next::GoOn
}

/// One round after the other, each of which first says if there is one.
fn rounds(inner: &[Statement], rejected: &HashSet<usize>, world: &mut World, mut start: impl FnMut(&mut World) -> bool) -> Next {
    while start(world) {
        world.rounds += 1;
        if world.rounds > MOST_ROUNDS {
            return Next::Return;
        }
        match run(inner, rejected, world) {
            Next::GoOn | Next::Continue => {}
            Next::Break => break,
            Next::Return => return Next::Return,
        }
    }
    Next::GoOn
}

fn step(what: &What, rejected: &HashSet<usize>, world: &mut World) -> Next {
    match what {
        What::Plain(_, act) => {
            act(world);
            Next::GoOn
        }
        What::If(place, yes, no) => run(if world.get(place).sum() % 2 == 0 { yes } else { no }, rejected, world),
        What::Twice(inner, _) => {
            let mut count = 0..2;
            rounds(inner, rejected, world, |_| count.next().is_some())
        }
        What::IfLet { option, way, name, even, yes, no } => {
            let fits = find(world, option, way, name) && world.get(even).sum() % 2 == 0;
            run(if fits { yes } else { no }, rejected, world)
        }
        What::WhileLet { list, name, inner, .. } => {
            let mut count = 0..3;
            rounds(inner, rejected, world, |world| {
                let item = count.next().and_then(|_| world.change(list).parts.pop());
                let Some(item) = item else { return false };
                let fits = item.sum() % 3 != 0;
                world.set(name, item);
                fits
            })
        }
        What::For { list, way, name, inner } => {
            let target = world.resolve(list);
            let mut items = world.get(list).parts.into_iter().enumerate();
            rounds(inner, rejected, world, |world| {
                let Some((index, item)) = items.next() else { return false };
                if *way == ".mut" {
                    let mut target = target.clone();
                    target.path.push(index);
                    world.slots.insert(name.clone(), Slot::Pointer(target));
                } else {
                    world.set(name, item);
                }
                true
            })
        }
        What::Stop { even, is_break } => match (world.get(even).sum() % 2, is_break) {
            (0, true) => Next::Break,
            (0, false) => Next::Continue,
            _ => Next::GoOn,
        },
        What::LetElse { option, way, name } => match find(world, option, way, name) {
            true => Next::GoOn,
            false => Next::Return,
        },
    }
}

// Running them

fn compiler() -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_dacapo"));
    command.env("END_CACHE", Path::new(env!("CARGO_TARGET_TMPDIR")).join("cache"));
    command
}

struct Program {
    source: String,
    expected: Vec<String>,
    /// How many lines were left.
    size: usize,
}

/// Every other function gives with `yield` what the others print.
fn is_generator(index: usize) -> bool {
    index % 2 == 1
}

fn is_method(index: usize) -> bool {
    index % 8 == 3
}

fn yielding(line: &str) -> String {
    let code = line.trim_start();
    match code.strip_prefix("print(").and_then(|rest| rest.strip_suffix(')')) {
        Some(value) => format!("{}yield ({}).toString()", &line[..line.len() - code.len()], value),
        None => line.to_string(),
    }
}

fn make(seed: u64, path: &Path) -> Result<Program, String> {
    let mut maker = Maker { random: Random(seed), names: Names::default(), count: 0, loops: 0, params: Vec::new() };
    let cases: Vec<(Vec<Statement>, _)> = (0..CASES).map(|index| {
        let names = if is_generator(index) { vec!["lent", "own"] } else { Vec::new() };
        maker.params = names.into_iter().map(|name| {
            let (text, value) = maker.literal(T, 0);
            (format!("{}{}", name, index), text, value)
        }).collect();
        (maker.case(), std::mem::take(&mut maker.params))
    }).collect();
    let mut rejected = HashSet::new();
    loop {
        let mut lines: Vec<_> = LIBRARY.lines().map(|line| (line.to_string(), 0)).collect();
        for (index, (case, params)) in cases.iter().enumerate() {
            let head = match &params[..] {
                [(lent, ..), (own, ..)] => format!("def case{}({}: Tree, {}: given Tree) -> Iterate[String] =", index, lent, own),
                _ => format!("def case{}() -> () =", index),
            };
            let first = lines.len();
            // Some of them are methods of a trait, and called by a function that does not know more.
            let head = match is_method(index) {
                true => {
                    lines.push((format!("def type Case{} = {{n: i32}}", index), 0));
                    head.replace(&format!("def case{}(", index), &format!("def (Told & Case{0}).told(self: Case{0}, ", index))
                }
                false => head,
            };
            lines.push((head, 0));
            lines.push((format!("    print(\"case {}\")", index), 0));
            write(case, 1, &rejected, &mut lines);
            if is_generator(index) {
                lines[first..].iter_mut().for_each(|(line, _)| *line = yielding(line));
            }
        }
        lines.push(("def main() -> () =".to_string(), 0));
        for (index, (_, params)) in cases.iter().enumerate() {
            let [(lent, lent_code, _), (own, own_code, _)] = &params[..] else {
                lines.push((format!("    case{}()", index), 0));
                continue;
            };
            lines.extend([(format!("    let {} = {}", lent, lent_code), 0), (format!("    let {} = {}", own, own_code), 0)]);
            let call = match is_method(index) {
                true => format!("tell(Case{}(n = 1), {}, {}.share)", index, lent, own),
                false => format!("case{}({}, {}.share)", index, lent, own),
            };
            lines.push((if index % 8 == 1 { format!("    for line in {}: print(line)", call) } else if index % 8 == 5 { format!("    printThrough({})", call) } else { format!("    printAhead({})", call) }, 0));
            lines.push((format!("    print(sumT({}) + sumT({}))", lent, own), 0));
        }
        let source: String = lines.iter().map(|(line, _)| format!("{}\n", line)).collect();
        fs::write(path, &source).unwrap();

        let output = compiler().args(["check", "--error-format=short"]).arg(path).output().unwrap();
        if output.status.success() {
            let mut world = World::default();
            for (index, (case, params)) in cases.iter().enumerate() {
                world.printed.push(format!("case {}", index));
                world.slots.clear();
                params.iter().for_each(|(name, _, value)| world.set(name, value.clone()));
                run(case, &rejected, &mut world);
                if !params.is_empty() {
                    world.print(params.iter().map(|(_, _, value)| value.sum()).sum());
                }
            }
            if world.rounds > MOST_ROUNDS {
                println!("seed {}: this would take too long, so there is another one", seed);
                return make(seed + (1 << 40), path);
            }
            let size = lines.iter().filter(|(_, id)| *id != 0).count();
            return Ok(Program { source, expected: world.printed, size });
        }
        let errors = String::from_utf8_lossy(&output.stderr).into_owned();
        let prefix = format!("{}:", path.display()).replace('\\', "/");
        let wrong = errors.lines().filter_map(|line| line.strip_prefix(&prefix)?.split(':').next()?.parse::<usize>().ok());
        let new: Vec<_> = wrong.map(|line| lines[line - 1].1).filter(|id| *id != 0).collect();
        if new.is_empty() {
            return Err(format!("the compiler rejects something else:\n{}", errors));
        }
        rejected.extend(new);
    }
}

/// Run a program in the compiler, with what computes constants.
fn interpret(program: &Program, path: &Path) -> Result<(), String> {
    let output = compiler().args(["run", "--interpret"]).arg(path).output().unwrap();
    compare(program, &output).map_err(|error| format!("without compiling it, {}", error))
}

/// Build a program, run it, and compare.
fn check(program: &Program, path: &Path, sanitizer: Option<&str>) -> Result<(), String> {
    let executable = path.with_extension(sanitizer.unwrap_or("plain"));
    let mut command = compiler();
    command.args(["build", "--opt=1", "-o"]).arg(&executable).arg(path);
    let output = command.args(sanitizer.map(|name| format!("--sanitize={}", name))).output().unwrap();
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    let output = Command::new(&executable).output().unwrap();
    fs::remove_file(&executable).unwrap();
    compare(program, &output)
}

fn compare(program: &Program, output: &std::process::Output) -> Result<(), String> {
    let printed = String::from_utf8_lossy(&output.stdout).into_owned();
    let printed: Vec<_> = printed.lines().collect();
    if let Some(at) = (0..printed.len().max(program.expected.len()))
        .find(|at| printed.get(*at).copied() != program.expected.get(*at).map(|line| &line[..]))
    {
        let case = program.expected.iter().take(at + 1).rev().find(|line| line.starts_with("case"));
        return Err(format!(
            "in {}, line {} should be {:?}, but is {:?}\n{}",
            case.map_or("no case", |case| case),
            at + 1,
            program.expected.get(at),
            printed.get(at),
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    match output.status.success() {
        true => Ok(()),
        false => Err(format!("{}\n{}", output.status, String::from_utf8_lossy(&output.stderr))),
    }
}

/// The sanitizers that work here. Not every installation of `clang` has them.
fn sanitizers() -> Vec<&'static str> {
    let directory = tempfile::tempdir().unwrap();
    let source = directory.path().join("empty.c");
    fs::write(&source, "int main(void) { return 0; }\n").unwrap();
    let works = |name: &&str| {
        let program = directory.path().join(name);
        let mut clang = Command::new("clang");
        let built = clang.arg(format!("-fsanitize={}", name)).arg(&source).arg("-o").arg(&program).output();
        built.map_or(false, |output| output.status.success())
            && Command::new(&program).output().map_or(false, |output| output.status.success())
    };
    let found: Vec<_> = ["address", "thread"].into_iter().filter(works).collect();
    if found.len() < 2 {
        assert!(std::env::var_os("REQUIRE_SANITIZERS").is_none(), "the sanitizers of clang do not work, only {:?}", found);
        println!("some checks are skipped, because clang only has these sanitizers: {:?}", found);
    }
    found
}

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |value| value.parse().unwrap_or_else(|_| panic!("{} should be a number", name)))
}

#[test]
fn random_programs_do_what_they_should() {
    let (first, count) = (setting("RANDOM_SEED", 1), setting("RANDOM_PROGRAMS", 3));
    let sanitizers = sanitizers();
    let next = std::sync::atomic::AtomicU64::new(first);
    let directory = tempfile::tempdir().unwrap();
    let work = || {
        let mut wrong = Vec::new();
        loop {
            let seed = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            if seed >= first + count {
                return wrong;
            }
            let path = directory.path().join(format!("random{}.end", seed));
            let result = make(seed, &path).and_then(|program| {
                println!("seed {}: {} lines, {} given to nobody", seed, program.size, program.source.matches("let _ = ").count());
                // Those of `clang` find what is wrong in the end, and the last one which function of the runtime was wrong.
                let kinds: Vec<_> = sanitizers.iter().copied().chain(["promises"]).map(Some).collect();
                let result = interpret(&program, &path).and_then(|()| kinds.into_iter().try_for_each(|kind| check(&program, &path, kind)));
                result.map_err(|error| {
                    let kept = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("random{}.end", seed));
                    fs::write(&kept, &program.source).unwrap();
                    format!("{}\nThe program is {}", error, kept.display())
                })
            });
            wrong.extend(result.err().map(|error| format!("RANDOM_SEED={} RANDOM_PROGRAMS=1: {}", seed, error)));
        }
    };
    // Each of them uses more than one thread itself.
    let workers = std::thread::available_parallelism().map_or(1, |count| count.get()).div_ceil(2);
    let wrong: Vec<String> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..workers).map(|_| scope.spawn(work)).collect();
        workers.into_iter().flat_map(|worker| worker.join().unwrap()).collect()
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// The programs of `tests/run` that use threads. `memory_is_released` checks the memory of all of them.
#[test]
fn threads_do_not_race() {
    if !sanitizers().contains(&"thread") {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let directory = tempfile::tempdir().unwrap();
    let mut wrong = Vec::new();
    let mut paths: Vec<_> = fs::read_dir(root.join("tests/run")).unwrap().map(|entry| entry.unwrap().path()).collect();
    paths.sort();
    let mut count = 0;
    for path in paths.iter().filter(|path| path.is_dir() || path.extension().map_or(false, |extension| extension == "end")) {
        let source = fs::read_to_string(if path.is_dir() { path.join("main.end") } else { path.clone() }).unwrap();
        let has_threads = ["spawn", "parallel", "both(", "after(", "every("].iter().any(|name| source.contains(name));
        // Those that are stopped by an error do not wait for the others.
        if !has_threads || source.contains("# exit: ") || source.contains("# stdin: ") {
            continue;
        }
        count += 1;
        let program = directory.path().join("program");
        let built = compiler().args(["build", "--sanitize=thread", "--opt=1", "-o"]).arg(&program).arg(path).output().unwrap();
        assert!(built.status.success(), "{}: {}", path.display(), String::from_utf8_lossy(&built.stderr));
        let output = Command::new(&program).current_dir(directory.path()).output().unwrap();
        let expected = fs::read(path.with_extension("out")).unwrap();
        if !output.status.success() || output.stdout != expected {
            wrong.push(format!("{}: {}\n{}", path.display(), output.status, String::from_utf8_lossy(&output.stderr)));
        }
    }
    assert!(count > 3, "only {} programs use threads", count);
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

/// A program in which everything is known, as text for the compiler and for the program: `@` stands for a `const` or nothing.
struct Known {
    random: Random,
    lines: Vec<String>,
    count: usize,
}

impl Known {
    fn value(&mut self, names: &[String], depth: usize) -> String {
        match self.random.below(100) {
            _ if depth > 2 => self.random.below(6).to_string(),
            0..=29 => self.random.below(6).to_string(),
            30..=69 if !names.is_empty() => self.random.pick(names),
            // This often stops the program, and must not stop the compiler if the program does not get there.
            70..=75 if !names.is_empty() => format!("(60 / ({} - {}))", self.random.pick(names), self.random.below(5)),
            _ => format!("(({} {} {}) % 97)", self.value(names, depth + 1), self.random.pick(&["+", "-", "*"]), self.value(names, depth + 1)),
        }
    }

    fn line(&mut self, depth: usize, text: String) {
        self.lines.push(format!("{}{}", "    ".repeat(depth), text));
    }

    fn leave(&mut self, depth: usize, is_in_loop: bool, percent: usize) {
        if is_in_loop && self.random.chance(percent) {
            let word = self.random.pick(&["continue", "continue", "break"]);
            self.line(depth, word.to_string());
        }
    }

    /// `changing` are the names that can get another value.
    fn block(&mut self, depth: usize, mut names: Vec<String>, mut changing: Vec<String>, is_in_loop: bool, more: usize) {
        for _ in 0..1 + self.random.below(4) {
            self.count += 1;
            match self.random.below(100) {
                0..=21 => {
                    let (name, value) = (format!("v{}", self.count), self.value(&names, 0));
                    self.line(depth, format!("@let {} = {}", name, value));
                    names.push(name.clone());
                    changing.push(name);
                }
                22..=41 if !changing.is_empty() => {
                    let (name, value) = (self.random.pick(&changing), self.value(&names, 0));
                    let operator = self.random.pick(&["=", "=", "+=", "-="]);
                    self.line(depth, format!("@{} {} {}", name, operator, value));
                }
                60..=79 if more > 0 => {
                    for word in ["@if", "elif", "else"] {
                        if word != "@if" && self.random.chance(65) {
                            continue;
                        }
                        let (a, b, operator) = (self.value(&names, 2), self.value(&names, 2), self.random.pick(&["==", "<", ">", "!="]));
                        let condition = if word == "else" { String::new() } else { format!(" {} {} {}", a, operator, b) };
                        self.line(depth, format!("{}{}:", word, condition));
                        self.block(depth + 1, names.clone(), changing.clone(), is_in_loop, more - 1);
                        self.leave(depth + 1, is_in_loop, 35);
                    }
                }
                80.. if more > 0 => {
                    let own: &[String] = if self.random.chance(30) { &names } else { &[] };
                    let items: Vec<String> = (0..2 + self.random.below(3)).map(|_| self.value(own, 2)).collect();
                    let name = format!("x{}", self.count);
                    // A tuple is written out, and a list is a table.
                    let kind = self.random.pick(&["tuple", "list"]);
                    self.line(depth, format!("@for {} in {}<{}>:", name, kind, items.join(", ")));
                    let names = names.iter().cloned().chain([name]).collect();
                    self.block(depth + 1, names, changing.clone(), true, more - 1);
                }
                _ => {
                    let (a, b) = (self.value(&names, 0), self.value(&names, 0));
                    match self.random.chance(30) {
                        true => self.line(depth, format!("print(f\"{{{}:>5}} a\", @f\"{{{}}}{{{}:03}}|{{{}:<4}}|\")", a, b, b, a)),
                        false => self.line(depth, format!("print({}, @({}))", a, b)),
                    }
                }
            }
        }
        let value = self.value(&names, 0);
        self.line(depth, format!("print(\"end\", {})", value));
    }
}

#[test]
fn what_the_compiler_decides_is_what_the_program_would() {
    let (first, count) = (setting("RANDOM_SEED", 1), setting("RANDOM_PROGRAMS", 3) * 20);
    let next = std::sync::atomic::AtomicU64::new(first);
    let right = std::sync::atomic::AtomicU64::new(0);
    let directory = tempfile::tempdir().unwrap();
    let run = |path: &Path, source: &str| {
        fs::write(path, source).unwrap();
        compiler().args(["run", "--interpret", "--threads=1", "--error-format=short"]).arg(path).output().unwrap()
    };
    let work = || {
        let mut wrong = Vec::new();
        loop {
            let seed = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            if seed >= first + count {
                return wrong;
            }
            let mut known = Known { random: Random(seed), lines: vec!["def main() -> () =".to_string()], count: 0 };
            known.block(1, Vec::new(), Vec::new(), false, 3);
            let source = known.lines.join("\n") + "\n";
            let plain = source.replace('@', "").replace("tuple<", "[").replace("list<", "[").replace(">:", "]:");
            // A `>` of a comparison is never in front of a `:`.
            let lines = source.replace('@', "const ").lines().map(|line| match (line.contains(" in tuple<"), line.contains(" in list<")) {
                (true, _) => line.replace("tuple<", "(").replace(">:", "):"),
                (_, true) => line.replace("list<", "[").replace(">:", "]:"),
                _ => line.to_string(),
            } + "\n").collect::<String>();
            let expected = run(&directory.path().join(format!("plain{}.end", seed)), &plain);
            // It stops, so the compiler could too.
            if !expected.status.success() {
                assert_eq!(expected.status.code(), Some(101), "{}\n{}", plain, String::from_utf8_lossy(&expected.stderr));
                continue;
            }
            let found = run(&directory.path().join(format!("const{}.end", seed)), &lines);
            if found.stdout != expected.stdout || !found.status.success() {
                wrong.push(format!("RANDOM_SEED={}: {}\n{}", seed, lines, String::from_utf8_lossy(&found.stderr)));
            }
            right.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
    };
    let workers = std::thread::available_parallelism().map_or(1, |count| count.get());
    let wrong: Vec<String> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..workers).map(|_| scope.spawn(work)).collect();
        workers.into_iter().flat_map(|worker| worker.join().unwrap()).collect()
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
    assert!(right.into_inner() * 2 > count, "most programs should not stop");
}
