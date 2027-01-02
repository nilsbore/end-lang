//! Runs functions while compiling, in the last form before LLVM (`mir`), to find out what constants are.
//!
//! It does the same as a compiled program, or says why it cannot. Values are trees. What is on the heap of a program is an object in a table here,
//! which counts its owners in the same way, so `Unique` copies what a program would copy, and only that.
//!
//! A function is translated when it is called first, so that names and types are looked up only once.

use super::emit::{Definition, DynPart, Instance, ModuleWriter};
use super::layout::NOT_KNOWN;
use super::natives::{self, Native};
use super::numbers::{self, Wrong};
use crate::ast::{shown_constant, BinaryOp};
use crate::checker::types::*;
use crate::diagnostics::Span;
use crate::mir::{self, Index, Kind, Shape, TypeId};
use std::cell::Cell;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

/// How much a constant may do, unless it is `lazy`. Each statement counts, and so does each part of a value that is
/// copied. So this also limits the memory. It is no time, or some programs would not compile on a slow computer.
const WORK: i64 = 10_000_000;
/// Calls inside each other.
const DEPTH: usize = 100_000;

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    /// A variable without a value.
    Nothing,
    /// Whole numbers as in `numbers`. `true` is 1, and characters are their codes.
    Int(i64),
    /// Also for an `f32`.
    Float(f64),
    Object(ObjectId),
    /// Of a record, tuple or `Array`.
    Parts(Box<[Value]>),
    /// The tag of a case, and its values.
    Case(i64, Box<[Value]>),
    /// For `mut`.
    Pointer(Box<Address>),
}

pub type ObjectId = u32;

#[derive(Debug, Clone, PartialEq)]
pub struct Address {
    root: Root,
    /// The way from there, by position.
    path: Vec<u32>,
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum Root {
    /// A variable, by its position in `stack`.
    Variable(usize),
    /// What is in a box, or in a `Vec`.
    Object(ObjectId),
}

#[derive(Debug, Clone)]
pub enum Data {
    Text(Box<str>),
    List(Vec<Value>),
    Box(Value),
    /// The function, and what it captured. Not all of that belongs to it.
    Function(usize, Box<[(Value, bool)]>),
    /// Nobody has it any more.
    Free,
}

#[derive(Debug)]
struct Object {
    /// If something has copied this to change the copy, and nobody has looked at this since then: the place in `Copies`, counted from one.
    copied: Cell<u32>,
    /// The number of owners. Zero is for constants, which are never changed or released.
    count: u32,
    data: Data,
}

/// Why there is no value.
#[derive(Debug, Clone, PartialEq)]
pub enum Failure {
    /// The compiler cannot do this, but the program can. This is what comes after "since".
    Impossible(String),
    /// The program would stop with this message, here or where the statement is.
    Stops(String, Option<Span>),
    /// There is an error about another constant already.
    Follows,
    /// Only for whole programs.
    Exits(i32),
}

pub type Done<T> = Result<T, Failure>;

pub fn impossible<T>(why: impl Into<String>) -> Done<T> {
    Err(Failure::Impossible(why.into()))
}

pub fn stops<T>(message: impl Into<String>) -> Done<T> {
    Err(Failure::Stops(message.into(), None))
}

// The translated form

#[derive(Debug)]
enum Step {
    Part(u32),
    Inside,
    Element(Index, Span),
}

#[derive(Debug)]
struct Place {
    local: usize,
    /// The variable has an address.
    is_pointer: bool,
    steps: Box<[Step]>,
}

#[derive(Debug)]
enum Operand {
    Copy(Place),
    Move(usize),
    /// Texts are objects without a count.
    Constant(Value),
}

#[derive(Debug)]
enum Input {
    Place(Place),
    Constant(Value),
}

#[derive(Debug)]
enum Arg {
    Own(Operand),
    Borrow(Input),
    Mut(Place),
}

#[derive(Debug)]
enum Expr {
    Use(Operand),
    Borrow(Place),
    Address(Place),
    Boxed(Operand),
    Negate(Prim, Input),
    Not(Input),
    Binary(Prim, Input, BinaryOp, Input),
    Convert(Prim, Prim, Input),
    Count(Prim, Input),
    Length(Place),
    /// The last one is whether it is in a box.
    Parts(Box<[Operand]>, bool),
    Case(i64, Box<[Operand]>, bool),
    List(Box<[Operand]>),
    /// With whether each captured value belongs to it.
    Closure(usize, Box<[(Arg, bool)]>),
    Call(usize, Box<[Arg]>),
    /// Of a function that is a value, which is the first argument.
    Apply(Box<[Arg]>),
    Panic(Input),
}

#[derive(Debug)]
enum Op {
    Assign(usize, Expr),
    Replace(Place, Operand),
    Unique(Place),
    Release(usize),
}

#[derive(Debug)]
enum End {
    Goto(usize),
    Branch(Input, usize, usize),
    IsCase(Place, Box<[i64]>, usize, usize),
    Return,
    Never,
}

#[derive(Debug)]
struct Code {
    params: usize,
    locals: usize,
    result: usize,
    captures: Box<[usize]>,
    blocks: Box<[(Box<[(Op, Span)]>, End)]>,
    /// The module that it was written in. `None` if nobody has written it.
    home: Option<usize>,
    /// Other modules must not depend on what is in it.
    is_hidden: bool,
}

#[derive(Clone)]
enum Entry {
    /// Nobody has called it yet.
    Known(Instance),
    Code(Rc<Code>),
    Native(Native),
    Constant(ConstId),
    /// `FuncDef::is_lazy`, only in a whole program
    Lazy(Rc<Code>),
    /// The methods of a `dyn`, whose address is the position of this among the functions here.
    DynTable,
    /// Calls one of them.
    DynCall(usize),
    /// Only in a whole program: `taskResult`. A task is its function here, which runs when somebody waits for it. It changes nothing outside, so
    /// nobody can tell.
    Task,
}

struct Frame {
    code: Rc<Code>,
    /// Where its variables start in `stack`.
    base: usize,
    block: usize,
    statement: usize,
    /// Where its result goes, in `stack`.
    target: usize,
    /// If it computes a constant.
    constant: Option<Task>,
    /// If the program only computes this once: its position in `entries`.
    lazy: Option<usize>,
}

/// A constant that is being computed. Each has limits of its own. So it makes no difference which of them comes first.
struct Task {
    id: ConstId,
    /// What the one that needs it has left.
    work: i64,
    depth: usize,
    /// Whether that one has used something hidden.
    has_hidden: bool,
}

pub enum State {
    Running,
    /// With whether it depends on something hidden.
    Known(Value, bool),
    /// There is no value, and an error that says why.
    Wrong,
}

pub enum Problem {
    DependsOnItself,
    /// The program would stop with this message.
    Stops(String),
    /// Only the program can compute it, since ...
    Impossible(String),
}

/// A constant without a value.
pub struct Mistake {
    pub id: ConstId,
    pub problem: Problem,
    /// The calls that led there with their modules, the last one first. The first is where it stops.
    pub places: Vec<(usize, Span)>,
}

/// Runs a whole program, for tests of all this.
#[derive(Default)]
pub struct Shown {
    pub text: Vec<u8>,
    pub errors: Vec<u8>,
    /// From `shouldStop`: what the message has to have in it when the program stops.
    pub wanted: Option<String>,
}

/// A place in the source code: the module, and the position in its text.
pub type Spot = (usize, usize);

/// Copies of a `Vec` or box that had other owners when it was changed.
#[derive(Default)]
pub struct Copies {
    by_spot: HashMap<Spot, u32>,
    pub all: Vec<CopiesAt>,
}

/// All of them in one place.
#[derive(Clone, Debug, Default)]
pub struct CopiesAt {
    pub spot: Spot,
    /// In the program, if that is in the library. Only of the first one.
    pub caller: Option<Spot>,
    pub times: u64,
    /// A box counts as one.
    pub elements: u64,
    pub of_constants: u64,
    /// How many of them nobody needed, since nobody looked at the other one until it was released. The value could have moved.
    pub unused: u64,
    pub unused_elements: u64,
    /// Where the first of these was released.
    pub released: Option<(Spot, Option<Spot>)>,
}

impl CopiesAt {
    /// Those of another run in the same place.
    pub fn add(&mut self, other: CopiesAt) {
        self.times += other.times;
        self.elements += other.elements;
        self.of_constants += other.of_constants;
        self.unused += other.unused;
        self.unused_elements += other.unused_elements;
        self.released = self.released.or(other.released);
    }
}

/// What was found out.
pub struct Finished {
    pub constants: HashMap<ConstId, State>,
    pub objects: Vec<Data>,
    /// What `Data::Function` means, and the types of what each captures.
    pub functions: Vec<(Instance, Vec<Ty>)>,
    pub mistakes: Vec<Mistake>,
    /// The modules whose functions were used.
    pub read: BTreeSet<usize>,
}

pub struct Machine<'w, 'a> {
    pub writer: &'w mut ModuleWriter<'a>,
    entries: Vec<Entry>,
    /// The same functions, and the types of what they capture if somebody has made them.
    functions: Vec<(Instance, Vec<Ty>)>,
    by_symbol: HashMap<String, usize>,
    objects: Vec<Object>,
    free: Vec<ObjectId>,
    stack: Vec<Value>,
    /// Space for the arguments of a `Native`, which is used again and again.
    args: Vec<Value>,
    frames: Vec<Frame>,
    pub work: i64,
    /// Frames below this one belong to something else that waits for a constant.
    depth: usize,
    /// Whether the constant that is being computed has used something hidden.
    has_hidden: bool,
    /// The values of `Entry::Lazy`, by their positions.
    lazy: HashMap<usize, Value>,
    pub constants: HashMap<ConstId, State>,
    pub mistakes: Vec<Mistake>,
    /// The modules whose functions were used.
    pub read: BTreeSet<usize>,
    /// If this runs a whole program, which can print something, and has no limits.
    pub shown: Option<Shown>,
    /// If somebody wants to know.
    pub copies: Option<Copies>,
}

impl<'w, 'a> Machine<'w, 'a> {
    pub fn new(writer: &'w mut ModuleWriter<'a>) -> Self {
        writer.instances = Some(Vec::new());
        Machine {
            writer,
            entries: Vec::new(),
            functions: Vec::new(),
            by_symbol: HashMap::new(),
            objects: Vec::new(),
            free: Vec::new(),
            stack: Vec::new(),
            args: Vec::new(),
            frames: Vec::new(),
            work: WORK,
            depth: 0,
            has_hidden: false,
            constants: HashMap::new(),
            lazy: HashMap::new(),
            mistakes: Vec::new(),
            read: BTreeSet::new(),
            shown: None,
            copies: None,
        }
    }

    // Objects

    pub fn new_object(&mut self, data: Data) -> Value {
        let object = Object { copied: Cell::new(0), count: 1, data };
        Value::Object(match self.free.pop() {
            Some(id) => {
                self.objects[id as usize] = object;
                id
            }
            None => {
                self.objects.push(object);
                self.objects.len() as ObjectId - 1
            }
        })
    }

    pub fn data(&self, value: &Value) -> &Data {
        let Value::Object(id) = value else { unreachable!("{:?} is no object", value) };
        let object = &self.objects[*id as usize];
        object.copied.set(0);
        &object.data
    }

    pub fn new_text(&mut self, text: impl Into<Box<str>>) -> Done<Value> {
        let text = text.into();
        self.work(text.len() / 16)?;
        Ok(self.new_object(Data::Text(text)))
    }

    pub fn text(&self, value: &Value) -> &str {
        match self.data(value) {
            Data::Text(text) => text,
            other => unreachable!("{:?} is no text", other),
        }
    }

    pub fn list(&self, value: &Value) -> &[Value] {
        match self.data(value) {
            Data::List(items) => items,
            other => unreachable!("{:?} is no `Vec`", other),
        }
    }

    /// The elements of a `Vec` in a variable, which has no other owners.
    pub fn own_list(&mut self, address: &Value) -> Done<&mut Vec<Value>> {
        let Value::Pointer(address) = address else { unreachable!("{:?} is no address", address) };
        let id = self.unique(address)?;
        match &mut self.objects[id as usize].data {
            Data::List(items) => Ok(items),
            other => unreachable!("{:?} is no `Vec`", other),
        }
    }

    pub fn work(&mut self, amount: usize) -> Done<()> {
        self.work -= amount as i64;
        if self.work < 0 { impossible("this takes too much work") } else { Ok(()) }
    }

    /// Another owner for everything in a value.
    pub fn retain(&mut self, value: &Value) {
        match value {
            Value::Object(id) => {
                let count = &mut self.objects[*id as usize].count;
                *count += (*count > 0) as u32;
            }
            Value::Parts(parts) | Value::Case(_, parts) => parts.iter().for_each(|part| self.retain(part)),
            _ => {}
        }
    }

    pub fn release(&mut self, value: Value) {
        // Without a recursion, since lists of boxes can be long.
        let mut waiting = Vec::new();
        let mut next = Some(value);
        while let Some(value) = next {
            match value {
                Value::Object(id) => {
                    let object = &mut self.objects[id as usize];
                    assert!(!matches!(object.data, Data::Free), "it was released before");
                    if object.count > 0 {
                        object.count -= 1;
                        if object.count == 0 {
                            let copied = object.copied.get();
                            if copied > 0 {
                                self.note_unused(copied, id);
                            }
                            let object = &mut self.objects[id as usize];
                            match std::mem::replace(&mut object.data, Data::Free) {
                                Data::List(items) => waiting.extend(items),
                                Data::Box(value) => waiting.push(value),
                                Data::Function(_, captured) => waiting.extend(captured.into_vec().into_iter().filter(|(_, is_own)| *is_own).map(|(value, _)| value)),
                                _ => {}
                            }
                            self.free.push(id);
                        }
                    }
                }
                Value::Parts(parts) | Value::Case(_, parts) => waiting.extend(parts.into_vec()),
                _ => {}
            }
            next = waiting.pop();
        }
    }

    /// Counts what it took to copy this.
    pub fn count_copy(&mut self, value: &Value) -> Done<()> {
        fn parts(value: &Value) -> usize {
            match value {
                Value::Parts(items) | Value::Case(_, items) => items.iter().map(parts).sum::<usize>() + 1,
                _ => 0,
            }
        }
        self.work(parts(value))
    }

    /// Copies a `Vec` or box in this place, if it has other owners.
    fn unique(&mut self, address: &Address) -> Done<ObjectId> {
        let Value::Object(id) = *self.at(address) else { unreachable!("there is no object at {:?}", address) };
        if self.objects[id as usize].count == 1 {
            self.objects[id as usize].copied.set(0);
            return Ok(id);
        }
        let data = match &self.objects[id as usize].data {
            Data::List(items) => {
                let items = items.clone();
                self.work(items.len())?;
                Data::List(items)
            }
            Data::Box(value) => Data::Box(value.clone()),
            other => unreachable!("{:?} never changes", other),
        };
        match &data {
            Data::List(items) => items.iter().for_each(|item| self.retain(item)),
            Data::Box(value) => self.retain(value),
            _ => {}
        }
        let copied = self.note_copy(id);
        let new = self.new_object(data);
        let old = std::mem::replace(self.at_mut(address), new.clone());
        self.objects[id as usize].copied.set(copied);
        self.release(old);
        let Value::Object(id) = new else { unreachable!("it was made here") };
        Ok(id)
    }

    /// Where this runs in the source code, and the closest place in the program itself if that is in the library.
    fn here(&self) -> (Spot, Option<Spot>) {
        let env = self.writer.program.env;
        let mut spots = self.frames.iter().rev().filter_map(|frame| {
            let span = &frame.code.blocks[frame.block].0.get(frame.statement)?.1;
            Some((frame.code.home?, span.start)).filter(|_| !span.is_empty())
        });
        let Some(first) = spots.next() else { return ((PRELUDE, 0), None) };
        let caller = if env.is_library(first.0) { spots.find(|spot| !env.is_library(spot.0)) } else { None };
        (first, caller)
    }

    fn length(&self, id: ObjectId) -> u64 {
        if let Data::List(items) = &self.objects[id as usize].data { items.len() as u64 } else { 1 }
    }

    /// This is copied right now, because it has other owners.
    fn note_copy(&mut self, id: ObjectId) -> u32 {
        let (length, is_constant) = (self.length(id), self.objects[id as usize].count == 0);
        if self.copies.is_none() || length == 0 {
            return 0;
        }
        let (spot, caller) = self.here();
        let copies = self.copies.as_mut().expect("that was asked");
        let count = copies.by_spot.len() as u32;
        let index = *copies.by_spot.entry(spot).or_insert(count);
        if index == count {
            copies.all.push(CopiesAt { spot, caller, ..CopiesAt::default() });
        }
        let found = &mut copies.all[index as usize];
        found.times += 1;
        found.elements += length;
        found.of_constants += is_constant as u64;
        index + 1
    }

    /// Its last owner is gone, and nobody has looked at it since it was copied.
    fn note_unused(&mut self, copied: u32, id: ObjectId) {
        let (length, here) = (self.length(id), self.here());
        let Some(copies) = &mut self.copies else { return };
        let found = &mut copies.all[copied as usize - 1];
        found.unused += 1;
        found.unused_elements += length;
        found.released.get_or_insert(here);
    }

    // Places

    fn root(&self, root: Root) -> &Value {
        match root {
            Root::Variable(at) => &self.stack[at],
            Root::Object(id) => match self.data(&Value::Object(id)) {
                Data::Box(value) => value,
                other => unreachable!("{:?} is no box", other),
            },
        }
    }

    fn at(&self, address: &Address) -> &Value {
        let mut path = &address.path[..];
        let mut value = match (address.root, path) {
            (Root::Object(id), [first, rest @ ..]) if matches!(self.objects[id as usize].data, Data::List(_)) => {
                path = rest;
                &self.list(&Value::Object(id))[*first as usize]
            }
            (root, _) => self.root(root),
        };
        for step in path {
            value = part(value, *step);
        }
        value
    }

    pub fn at_mut(&mut self, address: &Address) -> &mut Value {
        let mut path = &address.path[..];
        let mut value = match address.root {
            Root::Variable(at) => &mut self.stack[at],
            Root::Object(id) => match &mut self.objects[id as usize].data {
                Data::Box(value) => value,
                Data::List(items) => {
                    let first = path[0];
                    path = &path[1..];
                    &mut items[first as usize]
                }
                other => unreachable!("{:?} never changes", other),
            },
        };
        for step in path {
            value = match value {
                Value::Parts(parts) | Value::Case(_, parts) => &mut parts[*step as usize],
                other => unreachable!("{:?} has no parts", other),
            };
        }
        value
    }

    fn element(&self, index: &Index, base: usize, length: usize, span: &Span) -> Done<usize> {
        let index = match index {
            Index::Constant(index) => *index,
            Index::Local(id) => match self.stack[base + id] {
                Value::Int(index) => index,
                ref other => unreachable!("{:?} is no index", other),
            },
        };
        if index < 0 || index >= length as i64 {
            let message = match index == i32::MIN as i64 {
                true => format!("there is no such key in this Map with {} entries", length),
                false => format!("index {} is outside of the {} elements", index, length),
            };
            return Err(Failure::Stops(message, Some(span.clone())));
        }
        Ok(index as usize)
    }

    fn find(&self, base: usize, place: &Place) -> Done<&Value> {
        let mut value = &self.stack[base + place.local];
        if place.is_pointer {
            let Value::Pointer(address) = value else { unreachable!("{:?} is no address", value) };
            value = self.at(address);
        }
        for step in &place.steps {
            value = match (step, value) {
                (Step::Part(index), value) => part(value, *index),
                (Step::Inside, value) => match self.data(value) {
                    Data::Box(value) => value,
                    other => unreachable!("{:?} is no box", other),
                },
                (Step::Element(index, span), Value::Parts(items)) => &items[self.element(index, base, items.len(), span)?],
                (Step::Element(index, span), value) => {
                    let items = self.list(value);
                    &items[self.element(index, base, items.len(), span)?]
                }
            };
        }
        Ok(value)
    }

    fn address(&self, base: usize, place: &Place) -> Done<Address> {
        let mut address = match &self.stack[base + place.local] {
            Value::Pointer(address) if place.is_pointer => (**address).clone(),
            _ => Address { root: Root::Variable(base + place.local), path: Vec::new() },
        };
        for step in &place.steps {
            match step {
                Step::Part(index) => address.path.push(*index),
                Step::Inside => {
                    let Value::Object(id) = *self.at(&address) else { unreachable!("there is no box") };
                    address = Address { root: Root::Object(id), path: Vec::new() };
                }
                Step::Element(index, span) => match self.at(&address) {
                    Value::Parts(items) => {
                        let index = self.element(index, base, items.len(), span)?;
                        address.path.push(index as u32);
                    }
                    value => {
                        let index = self.element(index, base, self.list(value).len(), span)?;
                        let Value::Object(id) = *value else { unreachable!("{:?} is no `Vec`", value) };
                        address = Address { root: Root::Object(id), path: vec![index as u32] };
                    }
                },
            }
        }
        Ok(address)
    }

    // Values

    fn operand(&mut self, base: usize, operand: &Operand) -> Done<Value> {
        match operand {
            Operand::Constant(value) => Ok(value.clone()),
            Operand::Move(id) => Ok(std::mem::replace(&mut self.stack[base + id], Value::Nothing)),
            Operand::Copy(place) => {
                let value = self.borrowed(base, place)?;
                self.retain(&value);
                Ok(value)
            }
        }
    }

    fn borrowed(&mut self, base: usize, place: &Place) -> Done<Value> {
        let value = self.find(base, place)?.clone();
        self.count_copy(&value)?;
        Ok(value)
    }

    fn operands(&mut self, base: usize, operands: &[Operand]) -> Done<Vec<Value>> {
        self.work(operands.len())?;
        operands.iter().map(|operand| self.operand(base, operand)).collect()
    }

    fn input(&mut self, base: usize, input: &Input) -> Done<Value> {
        match input {
            Input::Constant(value) => Ok(value.clone()),
            Input::Place(place) => self.borrowed(base, place),
        }
    }

    fn int(&self, base: usize, input: &Input) -> Done<i64> {
        let value = match input {
            Input::Constant(value) => value,
            Input::Place(place) => self.find(base, place)?,
        };
        match value {
            Value::Int(value) => Ok(*value),
            other => unreachable!("{:?} is no whole number", other),
        }
    }

    fn float(&self, base: usize, input: &Input) -> Done<f64> {
        let value = match input {
            Input::Constant(value) => value,
            Input::Place(place) => self.find(base, place)?,
        };
        match value {
            Value::Float(value) => Ok(*value),
            other => unreachable!("{:?} is no number", other),
        }
    }

    fn arg(&mut self, base: usize, arg: &Arg) -> Done<Value> {
        match arg {
            Arg::Own(operand) => self.operand(base, operand),
            Arg::Borrow(input) => self.input(base, input),
            Arg::Mut(place) => Ok(Value::Pointer(Box::new(self.address(base, place)?))),
        }
    }

    fn right(&self, result: Result<i64, Wrong>) -> Done<Value> {
        match result {
            Ok(value) => Ok(Value::Int(value)),
            Err(Wrong::Stops(message)) => stops(message),
            Err(Wrong::DoesNotFit(prim)) => stops(format!("the value does not fit in `{}`", self.writer.program.env.show(&Ty::Prim(prim)))),
        }
    }

    /// The value of anything but a call.
    fn value(&mut self, base: usize, expr: &Expr) -> Done<Value> {
        let boxed = |machine: &mut Self, value: Value, is_boxed: bool| if is_boxed { machine.new_object(Data::Box(value)) } else { value };
        match expr {
            Expr::Use(operand) => self.operand(base, operand),
            Expr::Borrow(place) => self.borrowed(base, place),
            Expr::Address(place) => Ok(Value::Pointer(Box::new(self.address(base, place)?))),
            Expr::Boxed(operand) => {
                let value = self.operand(base, operand)?;
                Ok(self.new_object(Data::Box(value)))
            }
            Expr::Not(input) => Ok(Value::Int(1 - self.int(base, input)?)),
            Expr::Negate(Prim::Float(_), input) => Ok(Value::Float(-self.float(base, input)?)),
            Expr::Negate(prim, input) => self.right(numbers::negate(*prim, self.int(base, input)?)),
            Expr::Binary(Prim::String, left, op, right) => {
                let (left, right) = (self.input(base, left)?, self.input(base, right)?);
                self.work((self.text(&left).len() + self.text(&right).len()) / 16)?;
                let (left, right) = (self.text(&left), self.text(&right));
                match numbers::compares(*op, Some(left.cmp(right))) {
                    Some(found) => Ok(Value::Int(found as i64)),
                    None => {
                        let both = [left, right].concat();
                        self.new_text(both)
                    }
                }
            }
            Expr::Binary(Prim::Float(bits), left, op, right) => {
                let (left, right) = (self.float(base, left)?, self.float(base, right)?);
                match numbers::compares(*op, left.partial_cmp(&right)) {
                    Some(found) => Ok(Value::Int(found as i64)),
                    None => Ok(Value::Float(numbers::float(*bits, left, *op, right))),
                }
            }
            Expr::Binary(prim, left, op, right) => {
                let (left, right) = (self.int(base, left)?, self.int(base, right)?);
                self.right(numbers::binary(*prim, left, *op, right))
            }
            Expr::Convert(from, to, input) if from == to => self.input(base, input),
            Expr::Convert(Prim::Float(_), Prim::Float(bits), input) => {
                let value = self.float(base, input)?;
                Ok(Value::Float(if *bits == 32 { value as f32 as f64 } else { value }))
            }
            Expr::Convert(Prim::Float(_), to, input) => self.right(numbers::from_float(*to, self.float(base, input)?)),
            Expr::Convert(from, Prim::Float(bits), input) => Ok(Value::Float(numbers::to_float(*from, *bits, self.int(base, input)?))),
            Expr::Convert(from, to, input) => self.right(numbers::convert(*from, *to, self.int(base, input)?)),
            Expr::Count(to, input) => self.right(numbers::count(*to, self.int(base, input)?)),
            Expr::Length(place) => {
                let value = self.find(base, place)?;
                Ok(Value::Int(self.list(value).len() as i64))
            }
            Expr::Parts(items, is_boxed) => {
                let value = Value::Parts(self.operands(base, items)?.into());
                Ok(boxed(self, value, *is_boxed))
            }
            Expr::Case(number, items, is_boxed) => {
                let value = Value::Case(*number, self.operands(base, items)?.into());
                Ok(boxed(self, value, *is_boxed))
            }
            Expr::List(items) => {
                let items = self.operands(base, items)?;
                Ok(self.new_object(Data::List(items)))
            }
            Expr::Closure(entry, args) => {
                let mut captured = Vec::new();
                for (arg, is_own) in args {
                    captured.push((self.arg(base, arg)?, *is_own));
                }
                Ok(self.new_object(Data::Function(*entry, captured.into())))
            }
            Expr::Panic(message) => {
                let message = self.input(base, message)?;
                stops(self.text(&message))
            }
            Expr::Call(..) | Expr::Apply(_) => unreachable!("these are no values yet"),
        }
    }

    // Calls

    /// Call a function with arguments that are on the stack from `new` on. Its result goes to `target`, now or later.
    fn enter(&mut self, entry: usize, new: usize, target: usize) -> Done<()> {
        if let Entry::Known(instance) = &self.entries[entry] {
            let instance = instance.clone();
            self.entries[entry] = self.load(&instance)?;
        }
        if let Some(value) = self.lazy.get(&entry) {
            let value = value.clone();
            self.count_copy(&value)?;
            self.stack[target] = value;
            self.frames.last_mut().expect("somebody has called it").statement += 1;
            return Ok(());
        }
        let mut lazy = None;
        let code = match &self.entries[entry] {
            Entry::Lazy(code) => {
                lazy = Some(entry);
                code.clone()
            }
            Entry::Code(code) => code.clone(),
            Entry::Native(native) => {
                let (call, extra) = (native.call, native.extra);
                let mut args = std::mem::take(&mut self.args);
                args.extend(self.stack.drain(new..));
                let result = call(self, &args, extra);
                args.clear();
                self.args = args;
                self.stack[target] = result?;
                self.frames.last_mut().expect("somebody has called it").statement += 1;
                return Ok(());
            }
            Entry::Constant(id) => return self.enter_constant(*id, new, target),
            Entry::DynTable => {
                self.stack[target] = Value::Int(entry as i64);
                self.frames.last_mut().expect("somebody has called it").statement += 1;
                return Ok(());
            }
            Entry::DynCall(index) => {
                let index = *index;
                let object = match self.stack[new].clone() {
                    Value::Pointer(address) => self.at_mut(&address).clone(),
                    value => value,
                };
                let Value::Object(id) = object else { unreachable!("{:?} is no `dyn`", object) };
                let Data::Box(Value::Parts(parts)) = &self.objects[id as usize].data else { unreachable!("it is a box") };
                let Value::Int(table) = parts[0] else { unreachable!("{:?} is no table", parts[0]) };
                let Instance::Dyn(DynPart::Table, types) = self.functions[table as usize].0.clone() else { unreachable!("{:?} is no table", table) };
                let method = Instance::Dyn(DynPart::Method(index), types);
                let symbol = self.writer.symbol(&method);
                self.writer.reference(method).map_err(|message| Failure::Stops(message, None))?;
                let entry = self.entry(&symbol);
                return self.enter(entry, new, target);
            }
            Entry::Task => {
                let task = self.stack.pop().expect("it has an argument");
                return self.apply(&task, new, target);
            }
            Entry::Known(_) => unreachable!("it was loaded"),
        };
        debug_assert_eq!(self.stack.len() - new, code.params);
        if self.frames.len() - self.depth > DEPTH {
            return match self.shown {
                None => impossible("there are too many calls inside each other"),
                Some(_) => stops("too many calls inside each other, such as a recursion without an end"),
            };
        }
        self.work(code.locals / 8)?;
        self.has_hidden |= code.is_hidden;
        self.stack.resize(new + code.locals, Value::Nothing);
        self.frames.push(Frame { code, base: new, block: 0, statement: 0, target, constant: None, lazy });
        Ok(())
    }

    /// The same for a function that is a value.
    fn apply(&mut self, function: &Value, new: usize, target: usize) -> Done<()> {
        let Value::Object(id) = function else { unreachable!("{:?} is no function", function) };
        let Data::Function(entry, _) = self.objects[*id as usize].data else { unreachable!("{:?} is no function", function) };
        let depth = self.frames.len();
        self.enter(entry, new, target)?;
        if self.frames.len() > depth {
            let code = self.frames.last().expect("it was called").code.clone();
            let Data::Function(_, captured) = &self.objects[*id as usize].data else { unreachable!("it was one before") };
            for (local, (value, _)) in code.captures.iter().zip(captured) {
                self.stack[new + local] = value.clone();
            }
        }
        Ok(())
    }

    fn enter_constant(&mut self, id: ConstId, new: usize, target: usize) -> Done<()> {
        match self.constants.get(&id) {
            Some(State::Known(value, is_hidden)) => {
                self.has_hidden |= is_hidden;
                let value = value.clone();
                self.count_copy(&value)?;
                self.stack[target] = value;
                self.frames.last_mut().expect("somebody has called it").statement += 1;
                return Ok(());
            }
            Some(State::Wrong) => return Err(Failure::Follows),
            Some(State::Running) => {
                let tasks = self.frames.iter().filter_map(|frame| frame.constant.as_ref());
                let in_circle: Vec<ConstId> = tasks.map(|task| task.id).skip_while(|other| *other != id).collect();
                for id in in_circle {
                    self.mistakes.push(Mistake { id, problem: Problem::DependsOnItself, places: Vec::new() });
                    self.constants.insert(id, State::Wrong);
                }
                return Err(Failure::Follows);
            }
            None => {}
        }
        let def = self.writer.program.env.const_(id);
        if def.is_lazy && self.shown.is_none() {
            return impossible(format!("it needs {}, which is `lazy`", shown_constant(&def.name)));
        }
        let code = self.translated(&Instance::Const(id))?;
        self.constants.insert(id, State::Running);
        let task = Task { id, work: self.work, depth: self.depth, has_hidden: std::mem::take(&mut self.has_hidden) };
        if self.shown.is_none() {
            self.work = WORK;
        }
        self.depth = self.frames.len();
        self.stack.resize(new + code.locals, Value::Nothing);
        self.frames.push(Frame { code, base: new, block: 0, statement: 0, target, constant: Some(task), lazy: None });
        Ok(())
    }

    fn leave(&mut self) -> Done<()> {
        let frame = self.frames.last().expect("something runs");
        let (base, target, frame_lazy) = (frame.base, frame.target, frame.lazy);
        let result = std::mem::replace(&mut self.stack[base + frame.code.result], Value::Nothing);
        if let Some(task) = &frame.constant {
            let id = task.id;
            self.keep(&result)?;
            self.constants.insert(id, State::Known(result.clone(), self.has_hidden));
            let task = self.frames.last_mut().and_then(|frame| frame.constant.take()).expect("it was there before");
            self.depth = task.depth;
            self.has_hidden |= task.has_hidden;
            if self.shown.is_none() {
                self.work = task.work;
            }
        }
        if let Some(entry) = frame_lazy {
            self.keep(&result)?;
            self.lazy.insert(entry, result.clone());
        }
        self.frames.pop();
        self.stack.truncate(base);
        self.stack[target] = result;
        if let Some(caller) = self.frames.last_mut() {
            caller.statement += 1;
        }
        Ok(())
    }

    /// The value of a constant stays, and has no owners that somebody counts.
    fn keep(&mut self, value: &Value) -> Done<()> {
        let mut waiting = vec![value.clone()];
        while let Some(value) = waiting.pop() {
            match value {
                Value::Object(id) => {
                    let is_whole_program = self.shown.is_some();
                    let object = &mut self.objects[id as usize];
                    if std::mem::replace(&mut object.count, 0) == 0 {
                        continue;
                    }
                    match &object.data {
                        Data::List(items) => waiting.extend(items.iter().cloned()),
                        Data::Box(value) => waiting.push(value.clone()),
                        // Its code says where something is, and nobody sees when that changes. Its module is in `read`, since code from there has made it.
                        Data::Function(_, captured) if !is_whole_program => {
                            self.has_hidden = true;
                            waiting.extend(captured.iter().map(|(value, _)| value.clone()));
                        }
                        _ => {}
                    }
                }
                Value::Parts(parts) | Value::Case(_, parts) => waiting.extend(parts.into_vec()),
                _ => {}
            }
        }
        Ok(())
    }

    /// Go on until there are only so many frames.
    fn run(&mut self, until: usize) -> Done<()> {
        while self.frames.len() > until {
            let frame = self.frames.last_mut().expect("something runs");
            let (code, base) = (frame.code.clone(), frame.base);
            let (statements, end) = &code.blocks[frame.block];
            let mut at = frame.statement;
            let mut is_called = false;
            while let Some((op, _)) = statements.get(at) {
                // For the place of a failure.
                self.frames.last_mut().expect("it is still there").statement = at;
                self.work(1)?;
                match op {
                    Op::Assign(target, Expr::Call(entry, args)) => {
                        let new = self.stack.len();
                        for arg in args {
                            let value = self.arg(base, arg)?;
                            self.stack.push(value);
                        }
                        let depth = self.frames.len();
                        self.enter(*entry, new, base + target)?;
                        if self.frames.len() > depth {
                            is_called = true;
                            break;
                        }
                    }
                    Op::Assign(target, Expr::Apply(args)) => {
                        let new = self.stack.len();
                        let function = self.arg(base, &args[0])?;
                        for arg in &args[1..] {
                            let value = self.arg(base, arg)?;
                            self.stack.push(value);
                        }
                        let depth = self.frames.len();
                        self.apply(&function, new, base + target)?;
                        if self.frames.len() > depth {
                            is_called = true;
                            break;
                        }
                    }
                    Op::Assign(target, expr) => {
                        let value = self.value(base, expr)?;
                        self.stack[base + target] = value;
                    }
                    Op::Replace(place, operand) => {
                        let address = self.address(base, place)?;
                        let value = self.operand(base, operand)?;
                        let old = std::mem::replace(self.at_mut(&address), value);
                        self.release(old);
                    }
                    Op::Unique(place) => {
                        let address = self.address(base, place)?;
                        self.unique(&address)?;
                    }
                    Op::Release(id) => {
                        let value = std::mem::replace(&mut self.stack[base + id], Value::Nothing);
                        self.release(value);
                    }
                }
                at += 1;
            }
            if is_called {
                continue;
            }
            self.work(1)?;
            let next = match end {
                End::Goto(next) => *next,
                End::Branch(condition, yes, no) => if self.int(base, condition)? != 0 { *yes } else { *no },
                End::IsCase(place, wanted, yes, no) => {
                    let Value::Case(number, _) = self.find(base, place)? else { unreachable!("{:?} has no cases", place) };
                    if wanted.contains(number) { *yes } else { *no }
                }
                End::Return => {
                    self.leave()?;
                    continue;
                }
                End::Never => unreachable!("the compiler has made a mistake: nothing gets here"),
            };
            let frame = self.frames.last_mut().expect("it is still there");
            (frame.block, frame.statement) = (next, 0);
        }
        Ok(())
    }

    /// Compute a constant, unless that was done before.
    pub fn compute(&mut self, id: ConstId) {
        debug_assert!(self.frames.is_empty());
        if self.constants.contains_key(&id) {
            return;
        }
        self.stack = vec![Value::Nothing];
        let result = self.enter_constant(id, 1, 0).and_then(|()| self.run(0));
        if let Err(failure) = result {
            self.give_up(id, failure);
        }
        self.work = WORK;
        self.depth = 0;
        self.has_hidden = false;
    }

    /// Everything that waits for this constant is not possible either. `first` is what somebody has asked for.
    fn give_up(&mut self, first: ConstId, failure: Failure) {
        let frames = std::mem::take(&mut self.frames);
        let start = frames.iter().rposition(|frame| frame.constant.is_some()).unwrap_or(0);
        let failed = frames.get(start).and_then(|frame| frame.constant.as_ref()).map_or(first, |task| task.id);
        let (problem, mut place) = match failure {
            Failure::Impossible(why) => (Some(Problem::Impossible(why)), None),
            Failure::Stops(message, place) => (Some(Problem::Stops(message)), place),
            Failure::Follows | Failure::Exits(_) => (None, None),
        };
        if let Some(problem) = problem {
            let env = self.writer.program.env;
            let mut places = Vec::new();
            for frame in frames[start..].iter().rev() {
                // Only for the innermost one.
                let place = place.take();
                let Some(home) = frame.code.home.filter(|home| !env.is_library(*home)) else { continue };
                let statements = &frame.code.blocks[frame.block].0;
                let span = place.or_else(|| statements.get(frame.statement).map(|(_, span)| span.clone()));
                places.extend(span.filter(|span| !span.is_empty()).map(|span| (home, span)));
            }
            self.mistakes.push(Mistake { id: failed, problem, places });
        }
        for id in frames.iter().filter_map(|frame| frame.constant.as_ref()).map(|task| task.id).chain([failed]) {
            self.constants.insert(id, State::Wrong);
        }
        self.stack.clear();
    }

    /// Run a function of the program with these arguments, for a whole program.
    pub fn call(&mut self, instance: Instance, args: Vec<Value>) -> Done<Value> {
        self.stack = vec![Value::Nothing];
        self.stack.extend(args);
        let code = self.translated(&instance)?;
        self.stack.resize(1 + code.locals, Value::Nothing);
        self.frames.push(Frame { code, base: 1, block: 0, statement: 0, target: 0, constant: None, lazy: None });
        self.run(0)?;
        Ok(std::mem::replace(&mut self.stack[0], Value::Nothing))
    }

    /// Where a whole program has stopped.
    pub fn position(&self, failure: &Failure) -> Option<(usize, Span)> {
        let Failure::Stops(_, place) = failure else { return None };
        let frame = self.frames.iter().rev().find(|frame| frame.code.home.map_or(false, |home| !self.writer.program.env.is_library(home)))?;
        let is_last = std::ptr::eq(frame, self.frames.last()?);
        let span = place.clone().filter(|_| is_last);
        Some((frame.code.home?, span.or_else(|| Some(frame.code.blocks[frame.block].0.get(frame.statement)?.1.clone()))?))
    }

    pub fn finish(self) -> Finished {
        let objects = self.objects.into_iter().map(|object| object.data).collect();
        Finished { constants: self.constants, objects, functions: self.functions, mistakes: self.mistakes, read: self.read }
    }

    // Loading

    /// The number of a function that the writer has just given a name.
    fn entry(&mut self, symbol: &str) -> usize {
        for (symbol, instance) in self.writer.instances.iter_mut().flat_map(std::mem::take) {
            if !self.by_symbol.contains_key(&symbol) {
                self.by_symbol.insert(symbol, self.entries.len());
                self.functions.push((instance.clone(), Vec::new()));
                self.entries.push(Entry::Known(instance));
            }
        }
        self.by_symbol[symbol]
    }

    fn load(&mut self, instance: &Instance) -> Done<Entry> {
        if let Instance::Const(id) = instance {
            return Ok(Entry::Constant(*id));
        }
        if let Instance::Func(id, _) = instance {
            let program = self.writer.program;
            let Some(func) = program.known_func(*id) else { return Err(Failure::Follows) };
            let def = program.env.func(*id);
            if def.is_lazy() {
                if self.shown.is_none() {
                    return impossible(format!("it needs {}, which is `lazy`", shown_constant(&def.name)));
                }
                return Ok(Entry::Lazy(self.translated(instance)?));
            }
            if func.builtin {
                let name = &program.env.func(*id).name;
                if program.env.modules[id.module].has_c {
                    return impossible(format!("`{}` is written in C", name));
                }
                if self.shown.is_some() && name == "taskResult" {
                    return Ok(Entry::Task);
                }
                let signature = self.writer.signature(instance);
                let native = natives::find(name, &signature.params, &signature.result, self.shown.is_some());
                return native.map(Entry::Native).ok_or_else(|| Failure::Impossible("this only works in a running program".to_string()));
            }
        }
        match instance {
            // Nothing is between a `dyn` and its box here.
            Instance::Dyn(DynPart::Make, types) => Ok(Entry::Code(self.translated(&Instance::Dyn(DynPart::Box, types.clone()))?)),
            Instance::Dyn(DynPart::Table, _) => Ok(Entry::DynTable),
            Instance::Dyn(DynPart::Call(index), _) => Ok(Entry::DynCall(*index)),
            _ => Ok(Entry::Code(self.translated(instance)?)),
        }
    }

    fn translated(&mut self, instance: &Instance) -> Done<Rc<Code>> {
        let program = self.writer.program;
        let is_known = match instance {
            Instance::Const(id) => program.known_const(*id).is_some(),
            Instance::Func(id, _) | Instance::Next(id, _) => program.known_func(*id).is_some(),
            _ => true,
        };
        if !is_known {
            return Err(Failure::Follows);
        }
        let symbol = self.writer.symbol(instance);
        let signature = self.writer.signature(instance);
        // Such as a function that needs itself for ever larger types
        let built = self.writer.form(instance, &symbol, &signature).map_err(|message| match message == NOT_KNOWN {
            true => Failure::Follows,
            false => Failure::Stops(message, None),
        })?;
        let home = match instance {
            Instance::Func(..) | Instance::Next(..) | Instance::Const(_) | Instance::Closure(..) | Instance::Direct(_) => Some(self.writer.home(instance)),
            _ => None,
        };
        self.read.extend(home);
        // Like in `checker::hidden`. The functions inside of a constant belong to it, and everybody sees that.
        let is_hidden = match instance {
            Instance::Func(_, args) | Instance::Next(_, args) => args.is_empty(),
            Instance::Closure(id, args) => args.is_empty() && matches!(id.definition, Definition::Func(_)),
            _ => false,
        };
        let is_hidden = is_hidden && home.map_or(false, |home| !self.writer.program.env.is_library(home));
        let function = &built.function;
        self.work(function.blocks.len())?;
        let mut blocks = Vec::new();
        for block in &function.blocks {
            let mut statements = Vec::new();
            for statement in &block.statements {
                statements.push((self.op(function, &statement.op), statement.span.clone()));
            }
            blocks.push((statements.into(), self.end(function, &block.end)));
        }
        Ok(Rc::new(Code {
            params: function.params(),
            locals: function.locals.len(),
            result: function.result,
            captures: function.captures.clone().into(),
            blocks: blocks.into(),
            home,
            is_hidden,
        }))
    }

    fn shape(&self, ty: TypeId) -> &Shape {
        self.writer.interned.types.shape(ty)
    }

    fn prim(&self, ty: TypeId) -> Prim {
        match self.writer.interned.types.get(ty).ty {
            Ty::Prim(prim) => prim,
            ref other => unreachable!("{:?} is no number", other),
        }
    }

    fn place(&self, function: &mir::Function, place: &mir::Place) -> Place {
        self.typed_place(function, place).0
    }

    /// With the type of what is there.
    fn typed_place(&self, function: &mir::Function, place: &mir::Place) -> (Place, TypeId) {
        let local = &function.locals[place.local];
        let mut ty = local.ty;
        let mut steps = Vec::new();
        for step in &place.path {
            let next = match (step, self.shape(ty)) {
                (mir::Step::Inside, Shape::Box(contents)) => {
                    steps.push(Step::Inside);
                    *contents
                }
                (mir::Step::Field(index), Shape::Record(fields)) => {
                    steps.push(Step::Part(*index as u32));
                    fields[*index].ty
                }
                (mir::Step::Value(case, value), Shape::Enum(cases)) => {
                    steps.push(Step::Part(*value as u32));
                    cases[*case].values[*value].ty
                }
                // Cases have their numbers, which are the same in both.
                (mir::Step::Part(part), _) => *part,
                (mir::Step::Element(index, mir::At(span)), Shape::Vec(element) | Shape::Array(element, _)) => {
                    steps.push(Step::Element(*index, span.clone()));
                    *element
                }
                (step, shape) => unreachable!("{:?} in {:?}", step, shape),
            };
            ty = next;
        }
        (Place { local: place.local, is_pointer: local.kind == Kind::Pointer && !local.is_lent, steps: steps.into() }, ty)
    }

    fn constant(&mut self, constant: &mir::Constant, ty: TypeId) -> Value {
        match constant {
            mir::Constant::Int(value) => Value::Int(*value as i64),
            mir::Constant::Float(value) => Value::Float(if self.prim(ty) == Prim::Float(32) { *value as f32 as f64 } else { *value }),
            mir::Constant::Bool(value) => Value::Int(*value as i64),
            mir::Constant::Char(value) => Value::Int(*value as i64),
            mir::Constant::Str(text) => {
                let value = self.new_object(Data::Text(text.as_str().into()));
                let Value::Object(id) = value else { unreachable!("it was made here") };
                self.objects[id as usize].count = 0;
                value
            }
        }
    }

    fn new_operand(&mut self, function: &mir::Function, operand: &mir::Operand) -> Operand {
        match operand {
            mir::Operand::Copy(place) => Operand::Copy(self.place(function, place)),
            mir::Operand::Move(id) => Operand::Move(*id),
            mir::Operand::Constant(constant, ty) => Operand::Constant(self.constant(constant, *ty)),
        }
    }

    fn new_operands(&mut self, function: &mir::Function, operands: &[mir::Operand]) -> Box<[Operand]> {
        operands.iter().map(|operand| self.new_operand(function, operand)).collect()
    }

    /// With its type, if that is a number or the like.
    fn new_input(&mut self, function: &mir::Function, input: &mir::Input) -> (Input, TypeId) {
        match input {
            mir::Input::Constant(constant, ty) => (Input::Constant(self.constant(constant, *ty)), *ty),
            mir::Input::Place(place) => {
                let (place, ty) = self.typed_place(function, place);
                (Input::Place(place), ty)
            }
        }
    }

    fn new_arg(&mut self, function: &mir::Function, arg: &mir::Arg) -> Arg {
        match arg {
            mir::Arg::Own(operand) => Arg::Own(self.new_operand(function, operand)),
            mir::Arg::Borrow(input) => Arg::Borrow(self.new_input(function, input).0),
            mir::Arg::Mut(place) => Arg::Mut(self.place(function, place)),
            // The function itself, without another owner.
            mir::Arg::Lend(place) => Arg::Borrow(Input::Place(self.place(function, place))),
        }
    }

    fn op(&mut self, function: &mir::Function, op: &mir::Op) -> Op {
        match op {
            mir::Op::Assign(target, value) => {
                let expr = self.expr(function, function.locals[*target].ty, value);
                Op::Assign(*target, expr)
            }
            mir::Op::Replace(place, operand) => Op::Replace(self.place(function, place), self.new_operand(function, operand)),
            mir::Op::Unique(place) => Op::Unique(self.place(function, place)),
            mir::Op::Release(id) => Op::Release(*id),
        }
    }

    fn expr(&mut self, function: &mir::Function, ty: TypeId, value: &mir::Value) -> Expr {
        let (built, is_boxed) = match self.shape(ty) {
            Shape::Box(contents) => (*contents, true),
            _ => (ty, false),
        };
        match value {
            mir::Value::Use(operand) | mir::Value::Widen(operand) => Expr::Use(self.new_operand(function, operand)),
            mir::Value::Borrow(place) => Expr::Borrow(self.place(function, place)),
            mir::Value::Address(place) => Expr::Address(self.place(function, place)),
            mir::Value::Boxed(operand) => Expr::Boxed(self.new_operand(function, operand)),
            mir::Value::Negate(input) => Expr::Negate(self.prim(ty), self.new_input(function, input).0),
            mir::Value::Not(input) => Expr::Not(self.new_input(function, input).0),
            mir::Value::Binary(left, op, right) => {
                let (left, operand) = self.new_input(function, left);
                Expr::Binary(self.prim(operand), left, *op, self.new_input(function, right).0)
            }
            mir::Value::Convert(input) => {
                let (input, from) = self.new_input(function, input);
                Expr::Convert(self.prim(from), self.prim(ty), input)
            }
            mir::Value::Count(input) => Expr::Count(self.prim(ty), self.new_input(function, input).0),
            mir::Value::Length(place) => Expr::Length(self.place(function, place)),
            mir::Value::Record(items) => Expr::Parts(self.new_operands(function, items), is_boxed),
            mir::Value::Case(case, items) => {
                let Shape::Enum(cases) = self.shape(built) else { unreachable!("it has cases") };
                let number = cases[*case].number;
                Expr::Case(number, self.new_operands(function, items), is_boxed)
            }
            mir::Value::List(items) => {
                let items = self.new_operands(function, items);
                if let Shape::Array(..) = self.shape(ty) { Expr::Parts(items, false) } else { Expr::List(items) }
            }
            mir::Value::Func(symbol) => Expr::Closure(self.entry(symbol), Box::default()),
            mir::Value::Closure(symbol, params, args) => {
                let entry = self.entry(symbol);
                self.functions[entry].1 = params.iter().map(|param| self.writer.interned.types.get(param.ty).ty.clone()).collect();
                let captured = args.iter().map(|arg| (self.new_arg(function, arg), matches!(arg, mir::Arg::Own(_))));
                Expr::Closure(entry, captured.collect())
            }
            mir::Value::Call(callee, _, args) => {
                if let mir::Callee::Panic = callee {
                    let [mir::Arg::Borrow(message)] = &args[..] else { unreachable!("{:?}", args) };
                    return Expr::Panic(self.new_input(function, message).0);
                }
                let passed = args.iter().map(|arg| self.new_arg(function, arg)).collect();
                match callee {
                    mir::Callee::Func(symbol, _) => Expr::Call(self.entry(symbol), passed),
                    _ => Expr::Apply(passed),
                }
            }
        }
    }

    fn end(&mut self, function: &mir::Function, end: &mir::End) -> End {
        match end {
            mir::End::Goto(next) => End::Goto(*next),
            mir::End::Branch(condition, yes, no) => End::Branch(self.new_input(function, condition).0, *yes, *no),
            mir::End::IsCase(place, wanted, yes, no) => {
                let (place, ty) = self.typed_place(function, place);
                let Shape::Enum(cases) = self.shape(ty) else { unreachable!("it has cases") };
                End::IsCase(place, wanted.iter().map(|case| cases[*case].number).collect(), *yes, *no)
            }
            mir::End::Return => End::Return,
            mir::End::Unreachable | mir::End::Stop => End::Never,
        }
    }
}

/// A part of a record, tuple, `Array` or case.
fn part(value: &Value, index: u32) -> &Value {
    match value {
        Value::Parts(parts) | Value::Case(_, parts) => &parts[index as usize],
        other => unreachable!("{:?} has no parts", other),
    }
}
