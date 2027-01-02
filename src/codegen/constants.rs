//! Computes constants while compiling. Only those that are `lazy` are left to the program.
//!
//! All constants of a program are in a file of their own, `-constants`. It has a function for each, which either gives a value that is part of
//! the program, or computes it when it is first used, if it is `lazy`. Other modules only call that. They must not depend on the value, since that depends on the
//! bodies of functions in any module. A constant that is only made of numbers is different: everybody sees that (`Program::plain`).

use super::emit::{const_symbol, DynPart, Instance, ModuleWriter, Signature, BOX_HEADER, CLOSURE_CAPTURES, CLOSURE_CODE, CONSTANTS, VEC_ELEMENTS};
use super::run::{Copies, CopiesAt, Data, Failure, Finished, Machine, Mistake, ObjectId, Problem, Shown, Spot, State, Value};
use super::{const_ids, main_function, numbers, test_ending, Ending, File, Generated, ModuleGraphs, Program};
use crate::ast::{is_default, shown_constant};
use crate::checker::typed::{Checked, Definitions};
use crate::checker::types::*;
use crate::checker::ModuleError;
use crate::diagnostics::{Diagnostic, Note};
use crate::ir;
use crate::mir::{Field, Shape, TypeId};
use crate::parallel;
use std::cmp::Reverse;
use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::sync::{Arc, Mutex};

/// In bytes, with everything that belongs to it.
const LARGEST_VALUE: usize = 4 << 20;
/// Each module that uses such a value has its own copy, if they can have one.
const LARGEST_COPY: usize = 1 << 12;
/// How much a test may do before it is skipped, which takes some seconds. Some go through all days that there are, and others never end.
const TEST_WORK: i64 = 50_000_000;
/// Calls that lead to a mistake, and are shown.
const SHOWN_CALLS: usize = 4;

/// What was found out about constants.
#[derive(Default)]
pub struct Computed {
    constants: HashMap<ConstId, State>,
    objects: Vec<Data>,
    functions: Vec<(Instance, Vec<Ty>)>,
    mistakes: Vec<ModuleError>,
    /// The modules whose functions were used for that.
    read: BTreeSet<usize>,
    /// Those that every module can have itself, as they only depend on what all of them see: other constants, generic functions and the
    /// library. `changes::module_keys` stands for that.
    open: BTreeSet<ConstId>,
}

/// What a file has of these.
#[derive(Default)]
pub struct Writing {
    computed: Arc<Computed>,
    /// Objects that are in the file already.
    names: HashMap<ObjectId, String>,
    /// The modules of constants that the program has to compute.
    pub later: BTreeSet<usize>,
    /// Constants of the library that nobody has computed, since only the code of a `lazy` constant needs them.
    missing: BTreeSet<ConstId>,
}

impl Writing {
    pub fn new(computed: Arc<Computed>) -> Self {
        Writing { computed, ..Writing::default() }
    }
}

impl Computed {
    /// Compute the constants in these modules, as far as somebody wants to know. Those of the program are always there, so that mistakes are found.
    pub fn new(program: &Program, is_used: &dyn Fn(usize) -> bool, is_wanted: &dyn Fn(ConstId) -> bool) -> Computed {
        let env = program.env;
        let mut writer = ModuleWriter::new(program, CONSTANTS);
        let mut machine = Machine::new(&mut writer);
        for id in const_ids(env).filter(|id| is_used(id.module) && !env.const_(*id).is_lazy) {
            if (!env.is_library(id.module) || is_wanted(id)) && program.plain(id).is_none() {
                machine.compute(id);
            }
        }
        let finished = machine.finish();
        Computed::measured(&mut writer, finished)
    }

    /// Look how large the values are.
    fn measured(writer: &mut ModuleWriter, finished: Finished) -> Computed {
        let env = writer.program.env;
        let Finished { constants, objects, functions, mut mistakes, read } = finished;
        writer.instances = None;
        writer.constants = Writing::new(Arc::new(Computed { objects, functions, ..Computed::default() }));
        let mut open = BTreeSet::new();
        for (id, state) in &constants {
            let State::Known(value, is_hidden) = state else { continue };
            let mut size = 0;
            let ty = writer.intern(&writer.program.known(&env.const_(*id).ty, &[]));
            // Whatever is wrong with the type is an error of whoever uses it.
            let Ok(ty) = ty else { continue };
            size += writer.interned.types.get(ty).size as usize;
            writer.measure(value, ty, &mut HashSet::new(), &mut size);
            if size > LARGEST_VALUE {
                let why = format!("its value has more than {} MB", LARGEST_VALUE >> 20);
                mistakes.push(Mistake { id: *id, problem: Problem::Impossible(why), places: Vec::new() });
            } else if size <= LARGEST_COPY && !is_hidden {
                open.insert(*id);
            }
        }
        let mut found: Vec<ModuleError> = Vec::new();
        for (module, error) in mistakes.into_iter().map(|mistake| with_files(explained(env, false, mistake))) {
            // What a `const for` goes through can be a part of several constants.
            if !found.iter().any(|(other, known)| *other == module && known.span == error.span && known.message == error.message) {
                found.push((module, error));
            }
        }
        let mistakes = found;
        let Computed { objects, functions, .. } = Arc::into_inner(std::mem::take(&mut writer.constants).computed).expect("nobody else has it");
        Computed { constants, objects, functions, mistakes, read, open }
    }

    pub fn is_open(&self, id: ConstId) -> bool {
        self.open.contains(&id)
    }
}

/// The file of all constants.
pub struct Constants {
    pub generated: Generated,
    /// The modules whose texts it depends on.
    pub read: BTreeSet<usize>,
    /// If there are some, the file is not finished, and has to be written again once these are computed too.
    pub missing: BTreeSet<ConstId>,
}

/// The file with the constants that have these symbols, and what is wrong with any of them.
pub fn write(program: &Program, computed: Arc<Computed>, called: &BTreeSet<&str>, is_used: &dyn Fn(usize) -> bool) -> Constants {
    let env = program.env;
    let mut writer = ModuleWriter::new(program, CONSTANTS);
    writer.constants = Writing::new(computed.clone());
    // Without a value for each, there is no program.
    if computed.mistakes.is_empty() {
        for id in const_ids(env).filter(|id| program.plain(*id).is_none()) {
            // Those that are `lazy` are compiled in any case, because that can find mistakes too.
            let is_checked = env.const_(id).is_lazy && !env.is_library(id.module) && is_used(id.module);
            if is_checked || called.contains(const_symbol(env, id).as_str()) {
                writer.request(Instance::Const(id));
            }
        }
    }
    let (mut generated, Writing { later, missing, .. }) = writer.write();
    generated.errors.extend(computed.mistakes.iter().cloned());
    Constants { generated, read: computed.read.iter().copied().chain(later).collect(), missing }
}

/// Only the mistakes in constants of the program, without compiling anything.
pub fn mistakes(checked: &Checked, is_for_windows: bool, threads: usize) -> Vec<ModuleError> {
    let program = Program { is_for_windows, ..Program::new(checked, Vec::new()) };
    let env = program.env;
    let ids: Vec<ConstId> = const_ids(env).filter(|id| !env.is_library(id.module) && !env.const_(*id).is_lazy && program.plain(*id).is_none()).collect();
    if ids.is_empty() {
        return Vec::new();
    }
    let some: Vec<&[ConstId]> = ids.chunks(ids.len().div_ceil(threads)).collect();
    let found = parallel::map(threads, &some, |ids| {
        let mut writer = ModuleWriter::new(&program, CONSTANTS);
        let mut machine = Machine::new(&mut writer);
        ids.iter().for_each(|id| machine.compute(*id));
        let finished = machine.finish();
        Computed::measured(&mut writer, finished).mistakes
    });
    let mut errors = found.concat();
    errors.sort_by_key(|(module, error)| (*module, error.span.start, error.message.clone()));
    // Constants of two threads can need the same one.
    errors.dedup_by(|(module, error), (other, known)| module == other && error.span == known.span && error.message == known.message);
    errors.into_iter().map(|(module, error)| (module - 1, error)).collect()
}

/// The values of constants that are used as sizes, as far as they can be computed without some of the types, and what is wrong with the others.
pub fn sizes(env: &Env, definitions: &Definitions, ids: &[ConstId]) -> (BTreeMap<ConstId, i128>, Vec<ModuleError>) {
    let program = Program::early(env, definitions);
    let mut writer = ModuleWriter::new(&program, CONSTANTS);
    let mut machine = Machine::new(&mut writer);
    ids.iter().for_each(|id| machine.compute(*id));
    let finished = machine.finish();
    let values = ids.iter().filter_map(|id| {
        let (Some(State::Known(Value::Int(value), _)), Ty::Prim(prim)) = (finished.constants.get(id), &env.const_(*id).ty) else { return None };
        Some((*id, numbers::wide(*prim, *value)))
    });
    let is_size = |id: &ConstId| ids.contains(id);
    let wrong = finished.mistakes.into_iter().map(|mistake| explained(env, is_size(&mistake.id), mistake));
    (values.collect(), wrong.collect())
}

/// With the files of the program in notes, instead of modules.
fn with_files((module, mut error): ModuleError) -> ModuleError {
    error.notes.iter_mut().for_each(|note| note.file = note.file.map(|module| module - 1));
    (module, error)
}

/// The error for a constant without a value. Modules are those of `Env`, also in notes.
fn explained(env: &Env, is_size: bool, mistake: Mistake) -> ModuleError {
    let def = env.const_(mistake.id);
    let (name, what) = match def.nameless.is_some() {
        true => ("this `const`".to_string(), "this `const`".to_string()),
        false if is_default(&def.name) => (shown_constant(&def.name), shown_constant(&def.name)),
        false => (format!("`{}`", def.name), format!("the constant `{}`", def.name)),
    };
    let message = match mistake.problem {
        Problem::DependsOnItself if is_default(&def.name) => format!("{} depends on itself", name),
        Problem::DependsOnItself => format!("the value of {} depends on itself", name),
        Problem::Stops(message) => format!("{} cannot be computed: {}", what, message),
        Problem::Impossible(why) if is_size => format!("the size `{}` cannot be computed while compiling, since {}", def.name, why),
        Problem::Impossible(why) if def.nameless.is_some() => format!("{} cannot be computed while compiling, since {}. Leave out the `const`, and the program does it", what, why),
        Problem::Impossible(why) if is_default(&def.name) => {
            let name = def.name.trim_end_matches(" default").rsplit('.').next().unwrap_or_default();
            format!("{} cannot be computed while compiling, since {}. With `lazy {}: ...`, the program computes it once, when it first uses it", what, why, name)
        }
        Problem::Impossible(why) => format!(
            "the constant `{0}` cannot be computed while compiling, since {1}. With `def lazy {0}`, the program computes it when it first uses it",
            def.name, why
        ),
    };
    // What a trait offers is right for others, so this is about the type that asks for it.
    if def.is_asked {
        let error = Diagnostic::new(message.replacen("this `const`", "a `const` of what the trait offers", 1), def.span.clone());
        let places = mistake.places.iter().take(SHOWN_CALLS).enumerate().map(|(index, (module, span))| {
            let text = if index == 0 { "this is where it stops" } else { "called here" };
            Note { file: (*module != mistake.id.module).then_some(*module), ..Note::new(text.to_string(), span.clone()) }
        });
        return (mistake.id.module, Diagnostic { notes: places.collect(), ..error });
    }
    let Some(((module, span), calls)) = mistake.places.split_first() else {
        return (mistake.id.module, Diagnostic::new(message, def.span.clone()));
    };
    let mut error = Diagnostic::new(message, span.clone());
    let mut note = |text: String, place: &(usize, crate::diagnostics::Span)| {
        let mut note = Note::new(text, place.1.clone());
        note.file = (place.0 != *module).then_some(place.0);
        if !error.notes.contains(&note) {
            error.notes.push(note);
        }
    };
    if let Some((first, others)) = calls.split_last() {
        others.iter().take(SHOWN_CALLS).for_each(|call| note("called here".to_string(), call));
        note(if def.nameless.is_some() { "the `const` needs it here".to_string() } else { format!("`{}` needs it here", def.name) }, first);
    }
    (*module, error)
}

// Values as a part of the program

/// Bytes with the addresses of other objects in between.
struct Image {
    bytes: Vec<u8>,
    addresses: BTreeMap<usize, String>,
}

impl Image {
    fn new(size: usize) -> Self {
        Image { bytes: vec![0; size], addresses: BTreeMap::new() }
    }

    fn write(&mut self, at: usize, value: u64, size: usize) {
        self.bytes[at..at + size].copy_from_slice(&value.to_le_bytes()[..size]);
    }

    /// Its type in LLVM, and the value.
    fn text(&self) -> (String, String) {
        let (mut types, mut values) = (Vec::new(), Vec::new());
        let mut at = 0;
        let ends = [(self.bytes.len(), None)];
        for (end, address) in self.addresses.iter().map(|(at, name)| (*at, Some(name))).chain(ends) {
            if end > at {
                types.push(format!("[{} x i8]", end - at));
                let mut value = format!("[{} x i8] c\"", end - at);
                for byte in &self.bytes[at..end] {
                    let _ = write!(value, "\\{:02X}", byte);
                }
                values.push(value + "\"");
            }
            if let Some(name) = address {
                types.push("ptr".to_string());
                values.push(format!("ptr {}", name));
                at = end + 8;
            }
        }
        (format!("<{{ {} }}>", types.join(", ")), format!("<{{ {} }}>", values.join(", ")))
    }
}

impl ModuleWriter<'_> {
    /// Write the function for a constant that is known. `false` if the program should compute it.
    pub fn write_known(&mut self, id: ConstId, symbol: &str, signature: &Signature) -> Result<bool, String> {
        if self.program.env.const_(id).is_lazy {
            self.constants.later.insert(id.module);
            return Ok(false);
        }
        let computed = self.constants.computed.clone();
        if !computed.constants.contains_key(&id) && self.program.env.is_library(id.module) {
            self.constants.missing.insert(id);
            return Ok(false);
        }
        let Some(State::Known(value, _)) = computed.constants.get(&id) else { unreachable!("{} has no value, and no error", symbol) };
        let ty = self.intern(&signature.result)?;
        let found = self.interned.types.get(ty).clone();
        let mut image = Image::new(found.size as usize);
        self.put(value, ty, 0, &mut image);
        let (result, param, code) = match (found.scalar(), value) {
            (Some("ptr"), _) => ("ptr", "", format!("  ret ptr {}\n", image.addresses[&0])),
            (Some("i1"), Value::Int(value)) => ("i1", "", format!("  ret i1 {}\n", *value != 0)),
            (Some(llvm), Value::Int(value)) => (llvm, "", format!("  ret {} {}\n", llvm, value)),
            // LLVM writes both sizes as the bits of a `double`.
            (Some(llvm), Value::Float(value)) => (llvm, "", format!("  ret {} 0x{:016X}\n", llvm, value.to_bits())),
            (Some(_), other) => unreachable!("{:?} is not in a register", other),
            (None, _) if found.size == 0 => ("void", "", "  ret void\n".to_string()),
            (None, _) => {
                let name = self.image(&image);
                let copy = self.copy("%p0", &name, found.size, found.align);
                ("void", "ptr %p0", format!("  {}\n  ret void\n", copy))
            }
        };
        self.show_declaration(symbol, signature)?;
        self.define_constant(symbol, result, param, &code);
        Ok(true)
    }

    fn image(&mut self, image: &Image) -> String {
        let (ty, value) = image.text();
        self.global(&ty, &value)
    }

    /// Write a value into an image. What it has on the heap becomes objects of their own.
    fn put(&mut self, value: &Value, ty: TypeId, at: usize, image: &mut Image) {
        let ty = self.interned.types.get(ty).clone();
        match (&ty.shape, value) {
            (Shape::Plain(_), Value::Int(value)) => image.write(at, *value as u64, ty.size as usize),
            (Shape::Plain("float"), Value::Float(value)) => image.write(at, (*value as f32).to_bits() as u64, 4),
            (Shape::Plain(_), Value::Float(value)) => image.write(at, value.to_bits(), 8),
            (Shape::Enum(cases), Value::Case(number, _)) => {
                let size = match ty.tag {
                    "i8" => 1,
                    "i32" => 4,
                    _ => 8,
                };
                image.write(at, *number as u64, size);
                self.put_parts(value, &Shape::Enum(cases.clone()), at, image);
            }
            (shape, Value::Object(id)) => {
                let name = self.object(*id, shape);
                image.addresses.insert(at, name);
            }
            (shape, value) => self.put_parts(value, shape, at, image),
        }
    }

    fn put_parts(&mut self, value: &Value, shape: &Shape, at: usize, image: &mut Image) {
        for (part, ty, offset) in self.parts(value, shape) {
            self.put(part, ty, at + offset, image);
        }
    }

    /// The parts of a value, with their types and where they are in it.
    fn parts<'v>(&self, value: &'v Value, shape: &Shape) -> Vec<(&'v Value, TypeId, usize)> {
        let placed = |fields: &[Field], parts: &'v [Value]| fields.iter().zip(parts).map(|(field, part)| (part, field.ty, field.offset as usize)).collect();
        match (shape, value) {
            (Shape::Record(fields), Value::Parts(parts)) => placed(fields, parts),
            (Shape::Array(element, _), Value::Parts(parts)) => {
                let size = self.interned.types.get(*element).size as usize;
                parts.iter().enumerate().map(|(index, part)| (part, *element, index * size)).collect()
            }
            (Shape::Enum(cases), Value::Case(number, parts)) => {
                placed(&cases.iter().find(|case| case.number == *number).expect("it is one of the cases").values, parts)
            }
            (Shape::Plain(_), Value::Int(_) | Value::Float(_)) => Vec::new(),
            // Nobody sets a `()`, as with an `if` without an `else`.
            (Shape::Record(fields), Value::Nothing) if fields.is_empty() => Vec::new(),
            (shape, value) => unreachable!("{:?} as {:?}", value, shape),
        }
    }

    /// The type of what a function has captured, as it is stored.
    fn captured(&mut self, types: &[Ty]) -> TypeId {
        self.intern(&Ty::Tuple(types.to_vec())).expect("it was made before")
    }

    /// The table of a `dyn`, and the type of what is in its box: the address of that, and the value.
    fn dyn_contents(&mut self, functions: &[(Instance, Vec<Ty>)], parts: &[Value]) -> (Instance, TypeId) {
        let Value::Int(table) = parts[0] else { unreachable!("{:?} is no table", parts[0]) };
        let table = functions[table as usize].0.clone();
        let Instance::Dyn(DynPart::Table, types) = &table else { unreachable!("this is no table") };
        let boxed = Ty::Named(self.program.env.prelude_type(DYN_BOX).expect("the prelude has it"), vec![types[1].clone()]);
        let boxed = self.intern(&boxed).expect("it was made before");
        let Shape::Box(contents) = self.interned.types.shape(boxed) else { unreachable!("it is a box") };
        let contents = *contents;
        (table, contents)
    }

    /// Add the size of everything that a value has on the heap.
    fn measure(&mut self, value: &Value, ty: TypeId, seen: &mut HashSet<ObjectId>, size: &mut usize) {
        let shape = self.interned.types.shape(ty).clone();
        let Value::Object(id) = value else {
            self.parts(value, &shape).into_iter().for_each(|(part, ty, _)| self.measure(part, ty, seen, size));
            return;
        };
        if !seen.insert(*id) {
            return;
        }
        let computed = self.constants.computed.clone();
        let size_of = |writer: &Self, ty: TypeId| writer.interned.types.get(ty).size as usize;
        match (&computed.objects[*id as usize], &shape) {
            (Data::Text(text), _) => *size += text.len(),
            (Data::List(items), Shape::Vec(element)) => {
                *size += VEC_ELEMENTS as usize + items.len() * size_of(self, *element);
                items.iter().for_each(|item| self.measure(item, *element, seen, size));
            }
            (Data::Box(value), Shape::Box(contents)) => {
                *size += BOX_HEADER as usize + size_of(self, *contents);
                self.measure(value, *contents, seen, size);
            }
            (Data::Box(value @ Value::Parts(parts)), Shape::Handle) => {
                let (_, contents) = self.dyn_contents(&computed.functions, parts);
                *size += BOX_HEADER as usize + size_of(self, contents);
                self.measure(value, contents, seen, size);
            }
            (Data::Function(entry, captured), _) => {
                let ty = self.captured(&computed.functions[*entry].1);
                *size += CLOSURE_CAPTURES as usize + size_of(self, ty);
                self.measure(&whole(captured), ty, seen, size);
            }
            (data, shape) => unreachable!("{:?} as {:?}", data, shape),
        }
    }

    /// The name of an object, which is written if it is not there yet.
    fn object(&mut self, id: ObjectId, shape: &Shape) -> String {
        if let Some(name) = self.constants.names.get(&id) {
            return name.clone();
        }
        let computed = self.constants.computed.clone();
        let name = match (&computed.objects[id as usize], shape) {
            (Data::Text(text), _) => self.string(text),
            (Data::List(items), Shape::Vec(element)) => {
                let size = self.interned.types.get(*element).size as usize;
                let start = VEC_ELEMENTS as usize;
                // Nobody owns it, and it has just enough room.
                let mut image = Image::new(start + items.len() * size);
                image.write(8, items.len() as u64, 8);
                image.write(16, items.len() as u64, 8);
                for (index, item) in items.iter().enumerate() {
                    self.put(item, *element, start + index * size, &mut image);
                }
                self.image(&image)
            }
            (Data::Box(value), Shape::Box(contents)) => {
                let start = BOX_HEADER as usize;
                let mut image = Image::new(start + self.interned.types.get(*contents).size as usize);
                self.put(value, *contents, start, &mut image);
                self.image(&image)
            }
            // A `dyn`, whose methods are where the table of its type is.
            (Data::Box(value @ Value::Parts(parts)), Shape::Handle) => {
                let (table, contents) = self.dyn_contents(&computed.functions, parts);
                let start = BOX_HEADER as usize;
                let mut image = Image::new(start + self.interned.types.get(contents).size as usize);
                self.put(value, contents, start, &mut image);
                self.reference(table.clone()).expect("it was made before");
                image.addresses.insert(start, self.dyn_table(&table));
                self.image(&image)
            }
            (Data::Function(entry, captured), _) => {
                let (instance, types) = &computed.functions[*entry];
                let code = self.reference(instance.clone()).expect("it was made before");
                let ty = self.captured(types);
                let start = CLOSURE_CAPTURES as usize;
                let mut image = Image::new(start + self.interned.types.get(ty).size as usize);
                image.addresses.insert(CLOSURE_CODE as usize, code);
                // Nobody ever releases it, so nothing says how.
                self.put(&whole(captured), ty, start, &mut image);
                self.image(&image)
            }
            (data, shape) => unreachable!("{:?} as {:?}", data, shape),
        };
        self.constants.names.insert(id, name.clone());
        name
    }
}

/// What a function has captured, as a tuple.
fn whole(captured: &[(Value, bool)]) -> Value {
    Value::Parts(captured.iter().map(|(value, _)| value.clone()).collect())
}

// Constants without calls

impl Program<'_> {
    /// The value of a constant that is only made of literals, arithmetic and others like it. Every module can use that, since it depends on
    /// nothing but the texts of constants, which are never hidden (`changes::visible`).
    pub fn plain(&self, id: ConstId) -> Option<ir::Constant> {
        if self.env.const_(id).is_lazy {
            return None;
        }
        let ModuleGraphs { plain, .. } = &self.modules[id.module];
        plain[id.index].get_or_init(|| self.folded(id, &mut 1000)).clone()
    }

    fn folded(&self, id: ConstId, left: &mut usize) -> Option<ir::Constant> {
        // One that needs itself never ends, and others can be used twice by the next, and so on.
        *left = left.checked_sub(1)?;
        if self.env.const_(id).is_lazy {
            return None;
        }
        let graph = self.known_const(id)?;
        let [ir::Block { statements, end: ir::End::Return, .. }] = &graph.blocks[..] else { return None };
        let mut values: Vec<Option<ir::Constant>> = vec![None; graph.locals.len()];
        for statement in statements {
            let ir::Statement::Assign { target, value, .. } = statement else { continue };
            if !target.path.is_empty() {
                return None;
            }
            let ty = |local: usize| if let Ty::Prim(prim) = graph.locals[local].ty { Some(prim) } else { None };
            let read = |operand: &ir::Operand| match operand {
                ir::Operand::Constant(constant, Ty::Prim(prim)) => Some((constant.clone(), *prim)),
                ir::Operand::Place(place, _) if place.path.is_empty() => Some((values[place.local].clone()?, ty(place.local)?)),
                _ => None,
            };
            let to = ty(target.local)?;
            let whole = |value: i64| match to {
                Prim::Int(..) => Some(ir::Constant::Int(numbers::wide(to, value))),
                Prim::Bool => Some(ir::Constant::Bool(value != 0)),
                _ => None,
            };
            let found = match value {
                ir::Value::Use(operand) => read(operand).filter(|(_, prim)| *prim == to).map(|(constant, _)| constant),
                ir::Value::Const(other) if *other != id => self.folded(*other, left),
                ir::Value::Negate(operand) => match read(operand)? {
                    (ir::Constant::Int(value), prim) => whole(numbers::negate(prim, value as i64).ok()?),
                    (ir::Constant::Float(value), _) => Some(ir::Constant::Float(-value)),
                    _ => None,
                },
                ir::Value::Binary(left, op, right) => match (read(left)?, read(right)?) {
                    ((ir::Constant::Int(a), prim), (ir::Constant::Int(b), _)) => whole(numbers::binary(prim, a as i64, *op, b as i64).ok()?),
                    ((ir::Constant::Float(a), Prim::Float(bits)), (ir::Constant::Float(b), _)) => {
                        let single = |value: f64| if bits == 32 { value as f32 as f64 } else { value };
                        let (a, b) = (single(a), single(b));
                        match numbers::compares(*op, a.partial_cmp(&b)) {
                            Some(found) => whole(found as i64),
                            None => Some(ir::Constant::Float(numbers::float(bits, a, *op, b))),
                        }
                    }
                    _ => None,
                },
                _ => None,
            };
            values[target.local] = Some(found?);
        }
        values.pop()?
    }
}

/// What a program did that was not compiled.
pub struct Interpreted {
    pub code: i32,
    pub printed: Vec<u8>,
    pub errors: Vec<u8>,
}

/// Runs whole programs without compiling them, as a test of `run`.
pub struct Interpreter<'a> {
    program: Program<'a>,
    /// By place, if somebody wants to know.
    copies: Option<Mutex<BTreeMap<Spot, CopiesAt>>>,
}

impl<'a> Interpreter<'a> {
    pub fn new(checked: &'a Checked<'a>, sources: &[(String, &str)], is_for_windows: bool, finds_copies: bool) -> Self {
        let mut files = vec![File::new("library", crate::checker::PRELUDE_SOURCE)];
        files.extend(sources.iter().map(|(path, text)| File::new(path, text)));
        Interpreter { program: Program { is_for_windows, ..Program::new(checked, files) }, copies: finds_copies.then(Mutex::default) }
    }

    /// Run the program, or say what is not possible.
    pub fn main(&self) -> Result<Result<Interpreted, String>, Vec<ModuleError>> {
        let (main, ending) = main_function(self.program.env).map_err(|error| vec![(0, error)])?;
        Ok(self.run(main, ending, i64::MAX))
    }

    /// Where something was copied because it had other owners, those first that nobody needed. Nothing if nobody has asked for it.
    pub fn copies(&self) -> Option<String> {
        let mut all: Vec<CopiesAt> = self.copies.as_ref()?.lock().expect("all are done").values().cloned().collect();
        all.sort_by_key(|copies| Reverse((copies.unused_elements, copies.elements)));
        let place = |(module, start): Spot| self.program.files[module].position(start);
        let whole = |(spot, caller): (Spot, Option<Spot>)| match caller {
            Some(caller) => format!("{}, for {}", place(spot), place(caller)),
            None => place(spot),
        };
        let mut text = String::new();
        let titles = [(false, "copies that nobody needed, since no other owner used the value after that"), (true, "other copies")];
        let counted = |times: u64, elements: u64| {
            format!("{} time{}, {} element{}", times, if times == 1 { "" } else { "s" }, elements, if elements == 1 { "" } else { "s" })
        };
        for (is_needed, title) in titles {
            let some: Vec<&CopiesAt> = all.iter().filter(|copies| (copies.unused == 0) == is_needed).collect();
            let _ = writeln!(text, "\n{}:{}", title, if some.is_empty() { " none" } else { "" });
            for copies in some {
                let _ = write!(text, "  {}: {}", whole((copies.spot, copies.caller)), counted(copies.times, copies.elements));
                if copies.unused > 0 && copies.unused < copies.times {
                    let _ = write!(text, ", and without need {}", counted(copies.unused, copies.unused_elements));
                }
                if copies.of_constants > 0 {
                    let _ = write!(text, ", {} of a constant", copies.of_constants);
                }
                text.push('\n');
                if let Some(released) = copies.released {
                    let _ = writeln!(text, "      the other one was released in {}", whole(released));
                }
            }
        }
        Some(text)
    }

    /// Run one test. Each starts anew, as if it had a process of its own.
    pub fn test(&self, id: FuncId) -> Result<Result<Interpreted, String>, Vec<ModuleError>> {
        let ending = test_ending(self.program.env, id).map_err(|(module, error)| vec![(module - 1, error)])?;
        Ok(self.run(id, ending, TEST_WORK))
    }

    fn run(&self, id: FuncId, ending: Ending, work: i64) -> Result<Interpreted, String> {
        let mut writer = ModuleWriter::new(&self.program, id.module);
        let mut machine = Machine::new(&mut writer);
        machine.shown = Some(Shown::default());
        machine.work = work;
        machine.copies = self.copies.as_ref().map(|_| Copies::default());
        let result = machine.call(Instance::Func(id, Vec::new()), Vec::new()).and_then(|value| {
            let code = match ending {
                Ending::Report(report, error) => machine.call(Instance::Func(report, vec![error]), vec![value])?,
                Ending::Code | Ending::Success => value,
            };
            Ok(if let Value::Int(code) = code { code as i32 } else { 0 })
        });
        let position = result.as_ref().err().and_then(|failure| machine.position(failure));
        let Shown { text: printed, mut errors, wanted } = machine.shown.take().unwrap_or_default();
        if let (Some(all), Some(found)) = (&self.copies, machine.copies.take()) {
            let mut all = all.lock().expect("nobody stops while adding to it");
            for copies in found.all {
                match all.entry(copies.spot) {
                    Entry::Vacant(place) => drop(place.insert(copies)),
                    Entry::Occupied(mut place) => place.get_mut().add(copies),
                }
            }
        }
        let mut say = |line: String| errors.extend(line.bytes().chain([b'\n']));
        // The same as in the runtime.
        let code = match (result, wanted) {
            (Ok(0), Some(wanted)) => {
                say(format!("this should have stopped the program with: {}", wanted));
                1
            }
            (Ok(code) | Err(Failure::Exits(code)), _) => code,
            (Err(Failure::Impossible(why)), _) => return Err(why),
            (Err(Failure::Follows), _) => return Err("there is a mistake in a constant".to_string()),
            (Err(Failure::Stops(message, _)), wanted) => {
                let message = match position {
                    Some((module, span)) => format!("{}: {}", self.program.files[module].position(span.start), message),
                    None => message,
                };
                if wanted.as_ref().map_or(false, |wanted| message.contains(wanted)) {
                    0
                } else {
                    say(message);
                    if let Some(wanted) = wanted {
                        say(format!("the message should have this in it: {}", wanted));
                    }
                    101
                }
            }
        };
        Ok(Interpreted { code, printed, errors })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{library, module_system, parser};

    /// A program only finds mistakes in those that it uses.
    #[test]
    fn all_constants_of_the_library_have_a_value() {
        let directory = tempfile::tempdir().unwrap();
        let modules = std::fs::read_dir("src/library").unwrap().map(|entry| entry.unwrap().path());
        let names = modules.filter(|path| path.extension().map_or(false, |extension| extension == "end"));
        let imports: String = names.map(|path| format!("import std.{}.x\n", path.file_stem().unwrap().to_str().unwrap())).collect();
        let path = directory.path().join("all.end");
        std::fs::write(&path, imports + "def main() -> () = ()\n").unwrap();
        let mut files = module_system::load(&path).unwrap();
        library::add(&mut files);
        // They have no names `x`.
        files[0].text = "def main() -> () = ()\n".to_string();
        let programs: Vec<_> = files.iter().map(|file| parser::parse_program(&file.text).unwrap()).collect();
        let sources: Vec<_> = files.iter().zip(&programs).map(|(file, program)| {
            crate::checker::Source { path: file.module.clone(), imports: file.imports.clone(), has_c: file.c.is_some(), program }
        }).collect();
        let checked = crate::checker::check(&sources, 2).unwrap_or_else(|errors| panic!("{:?}", errors));
        let program = Program::new(&checked, Vec::new());
        let computed = Computed::new(&program, &|_| true, &|_| true);
        assert!(computed.mistakes.is_empty(), "{:?}", computed.mistakes);
        assert!(computed.constants.len() > 3 && files.len() > 20, "{} constants in {} files", computed.constants.len(), files.len());
    }
}
