//! Computes constants while compiling, where that is possible.
//!
//! All constants of a program are in a file of their own, `-constants`. It has a function for each, which either gives a value that is part of
//! the program, or computes it when it is first used. Other modules only call that. They must not depend on the value, since that depends on the
//! bodies of functions in any module. A constant that is only made of numbers is different: everybody sees that (`Program::plain`).

use super::emit::{const_symbol, Instance, ModuleWriter, Signature, BOX_HEADER, CONSTANTS, VEC_ELEMENTS};
use super::run::{Data, Failure, Machine, Mistake, ObjectId, Shown, State, Value};
use super::{const_ids, main_function, numbers, Ending, File, Generated, ModuleGraphs, Program};
use crate::checker::typed::Checked;
use crate::checker::types::*;
use crate::checker::ModuleError;
use crate::diagnostics::{Diagnostic, Note};
use crate::ir;
use crate::mir::{Shape, TypeId};
use crate::parallel;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::io::Write;
use std::sync::Arc;

/// In bytes, with everything that belongs to it. Something larger would only make the program larger.
const LARGEST_VALUE: usize = 1 << 20;
/// Each module that uses such a value has its own copy, if they can have one.
const LARGEST_COPY: usize = 1 << 12;
/// Calls that lead to a mistake, and are shown.
const SHOWN_CALLS: usize = 4;

/// What was found out about constants.
#[derive(Default)]
pub struct Computed {
    constants: HashMap<ConstId, State>,
    objects: Vec<Data>,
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
    /// Those of the constant that is being written.
    new: Vec<ObjectId>,
    /// The modules of constants that the program has to compute.
    pub later: BTreeSet<usize>,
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
        for id in const_ids(env).filter(|id| is_used(id.module)) {
            if (!env.is_library(id.module) || is_wanted(id)) && program.plain(id).is_none() {
                machine.compute(id);
            }
        }
        let (constants, objects, mistakes, read) = machine.finish();
        let mistakes = mistakes.into_iter().map(|mistake| explained(env, mistake)).collect();
        Computed { constants, objects, mistakes, read, open: BTreeSet::new() }
    }

    /// Find out which of them can be in every module.
    pub fn with_open(self, program: &Program) -> Computed {
        // Only to see how large they are.
        let mut writer = ModuleWriter::new(program, CONSTANTS);
        let computed = Arc::new(self);
        writer.constants = Writing::new(computed.clone());
        let mut open = BTreeSet::new();
        for (id, state) in &computed.constants {
            let State::Known(value, false) = state else { continue };
            let Ok(ty) = writer.intern(&program.env.const_(*id).ty.erased()) else { continue };
            let size = writer.interned.types.get(ty).size as usize;
            let mut left = LARGEST_COPY;
            if size <= left && writer.put(value, ty, 0, &mut Image::new(size), &mut left).is_ok() {
                open.insert(*id);
            }
            writer.constants.names.clear();
        }
        drop(writer);
        let computed = Arc::into_inner(computed).expect("the writer is gone");
        Computed { open, ..computed }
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
}

/// The file with the constants that have these symbols, and what is wrong with any of them.
pub fn write(program: &Program, computed: Arc<Computed>, called: &BTreeSet<&str>, says_why: bool) -> Constants {
    let env = program.env;
    let mut ids: Vec<ConstId> = const_ids(env).filter(|id| computed.constants.contains_key(id)).collect();
    if says_why {
        for id in &ids {
            if let State::Impossible(why) = &computed.constants[id] {
                println!("`{}` is computed when the program uses it: {}", const_symbol(env, *id), why);
            }
        }
    }
    // Those that the program has to compute are compiled in any case, because that can find mistakes too.
    let is_known = |id: &ConstId| matches!(computed.constants[id], State::Known(..));
    ids.retain(|id| called.contains(const_symbol(env, *id).as_str()) || !is_known(id) && !env.is_library(id.module));
    let mut writer = ModuleWriter::new(program, CONSTANTS);
    writer.constants = Writing::new(computed.clone());
    ids.into_iter().for_each(|id| writer.request(Instance::Const(id)));
    let (mut generated, later) = writer.write();
    generated.errors.extend(computed.mistakes.iter().cloned());
    Constants { generated, read: computed.read.iter().copied().chain(later).collect() }
}

/// Only the mistakes in constants of the program, without compiling anything.
pub fn mistakes(checked: &Checked, threads: usize) -> Vec<ModuleError> {
    let program = Program::new(checked, Vec::new());
    let env = program.env;
    let ids: Vec<ConstId> = const_ids(env).filter(|id| !env.is_library(id.module) && program.plain(*id).is_none()).collect();
    if ids.is_empty() {
        return Vec::new();
    }
    let some: Vec<&[ConstId]> = ids.chunks(ids.len().div_ceil(threads)).collect();
    let found = parallel::map(threads, &some, |ids| {
        let mut writer = ModuleWriter::new(&program, CONSTANTS);
        let mut machine = Machine::new(&mut writer);
        ids.iter().for_each(|id| machine.compute(*id));
        machine.finish().2.into_iter().map(|mistake| explained(env, mistake)).collect::<Vec<_>>()
    });
    let mut errors = found.concat();
    errors.sort_by_key(|(module, error)| (*module, error.span.start, error.message.clone()));
    // Constants of two threads can need the same one.
    errors.dedup();
    errors.into_iter().map(|(module, error)| (module - 1, error)).collect()
}

/// The error for a constant that would stop the program. Its module is that of `Env`, and files in notes are those of the program.
fn explained(env: &Env, mistake: Mistake) -> ModuleError {
    let def = env.const_(mistake.id);
    let Some(message) = mistake.message else {
        return (mistake.id.module, Diagnostic::new(format!("the value of `{}` depends on itself", def.name), def.span.clone()));
    };
    let message = format!("the constant `{}` cannot be computed: {}", def.name, message);
    let Some(((module, span), calls)) = mistake.places.split_first() else {
        return (mistake.id.module, Diagnostic::new(message, def.span.clone()));
    };
    let mut error = Diagnostic::new(message, span.clone());
    let mut note = |text: String, place: &(usize, crate::diagnostics::Span)| {
        let mut note = Note::new(text, place.1.clone());
        note.file = (place.0 != *module).then_some(place.0 - 1);
        if !error.notes.contains(&note) {
            error.notes.push(note);
        }
    };
    if let Some((first, others)) = calls.split_last() {
        others.iter().take(SHOWN_CALLS).for_each(|call| note("called here".to_string(), call));
        note(format!("`{}` needs it here", def.name), first);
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

/// It would make the program much larger.
struct TooLarge;

impl ModuleWriter<'_> {
    /// Write the function for a constant that is known. `false` if the program should compute it.
    pub fn write_known(&mut self, id: ConstId, symbol: &str, signature: &Signature) -> Result<bool, String> {
        let computed = self.constants.computed.clone();
        let Some(State::Known(value, _)) = computed.constants.get(&id) else {
            self.constants.later.insert(id.module);
            return Ok(false);
        };
        let ty = self.intern(&signature.result)?;
        let found = self.interned.types.get(ty).clone();
        let mut image = Image::new(found.size as usize);
        let mut left = LARGEST_VALUE;
        if self.put(value, ty, 0, &mut image, &mut left).is_err() {
            for id in std::mem::take(&mut self.constants.new) {
                self.constants.names.remove(&id);
            }
            self.constants.later.insert(id.module);
            return Ok(false);
        }
        self.constants.new.clear();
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
    fn put(&mut self, value: &Value, ty: TypeId, at: usize, image: &mut Image, left: &mut usize) -> Result<(), TooLarge> {
        let ty = self.interned.types.get(ty).clone();
        match (&ty.shape, value) {
            (Shape::Plain(_), Value::Int(value)) => image.write(at, *value as u64, ty.size as usize),
            (Shape::Plain("float"), Value::Float(value)) => image.write(at, (*value as f32).to_bits() as u64, 4),
            (Shape::Plain(_), Value::Float(value)) => image.write(at, value.to_bits(), 8),
            (Shape::Record(fields), Value::Parts(parts)) => {
                for (field, part) in fields.iter().zip(parts) {
                    self.put(part, field.ty, at + field.offset as usize, image, left)?;
                }
            }
            (Shape::Array(element, _), Value::Parts(parts)) => {
                let size = self.interned.types.get(*element).size as usize;
                for (index, part) in parts.iter().enumerate() {
                    self.put(part, *element, at + index * size, image, left)?;
                }
            }
            (Shape::Enum(cases), Value::Case(number, parts)) => {
                let size = match ty.tag {
                    "i8" => 1,
                    "i32" => 4,
                    _ => 8,
                };
                image.write(at, *number as u64, size);
                let case = cases.iter().find(|case| case.number == *number).expect("it is one of the cases");
                for (field, part) in case.values.iter().zip(parts) {
                    self.put(part, field.ty, at + field.offset as usize, image, left)?;
                }
            }
            (shape, Value::Object(id)) => {
                let name = self.object(*id, shape, left)?;
                image.addresses.insert(at, name);
            }
            (shape, value) => unreachable!("{:?} as {:?}", value, shape),
        }
        Ok(())
    }

    /// The name of an object, which is written if it is not there yet.
    fn object(&mut self, id: ObjectId, shape: &Shape, left: &mut usize) -> Result<String, TooLarge> {
        if let Some(name) = self.constants.names.get(&id) {
            return Ok(name.clone());
        }
        let mut take = |size: usize| {
            *left = left.checked_sub(size).ok_or(TooLarge)?;
            Ok(())
        };
        let computed = self.constants.computed.clone();
        let name = match (&computed.objects[id as usize], shape) {
            (Data::Text(text), _) => take(text.len()).map(|()| self.string(text)),
            (Data::List(items), Shape::Vec(element)) => {
                let size = self.interned.types.get(*element).size as usize;
                let start = VEC_ELEMENTS as usize;
                take(start + items.len() * size).and_then(|()| {
                    // Nobody owns it, and it has just enough room.
                    let mut image = Image::new(start + items.len() * size);
                    image.write(8, items.len() as u64, 8);
                    image.write(16, items.len() as u64, 8);
                    for (index, item) in items.iter().enumerate() {
                        self.put(item, *element, start + index * size, &mut image, left)?;
                    }
                    Ok(self.image(&image))
                })
            }
            (Data::Box(value), Shape::Box(contents)) => {
                let (size, start) = (self.interned.types.get(*contents).size as usize, BOX_HEADER as usize);
                take(start + size).and_then(|()| {
                    let mut image = Image::new(start + size);
                    self.put(value, *contents, start, &mut image, left)?;
                    Ok(self.image(&image))
                })
            }
            (data, shape) => unreachable!("{:?} as {:?}", data, shape),
        };
        let name = name?;
        self.constants.names.insert(id, name.clone());
        self.constants.new.push(id);
        Ok(name)
    }
}

// Constants without calls

impl Program<'_> {
    /// The value of a constant that is only made of literals, arithmetic and others like it. Every module can use that, since it depends on
    /// nothing but the texts of constants, which are never hidden (`changes::visible`).
    pub fn plain(&self, id: ConstId) -> Option<ir::Constant> {
        let ModuleGraphs { plain, .. } = &self.modules[id.module];
        plain[id.index].get_or_init(|| self.folded(id, &mut 1000)).clone()
    }

    fn folded(&self, id: ConstId, left: &mut usize) -> Option<ir::Constant> {
        // One that needs itself never ends, and others can be used twice by the next, and so on.
        *left = left.checked_sub(1)?;
        let graph = self.const_(id);
        let [ir::Block { statements, end: ir::End::Return }] = &graph.blocks[..] else { return None };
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
                            None => Some(numbers::float(bits, a, *op, b)).filter(|value| !value.is_nan()).map(ir::Constant::Float),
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

/// Run a whole program without compiling it, as a test of `run`. Gives its exit code, or says what is not possible.
pub fn interpret(checked: &Checked, sources: &[(String, &str)]) -> Result<Result<u8, String>, Vec<ModuleError>> {
    let mut files = vec![File::new("library", crate::checker::PRELUDE_SOURCE)];
    files.extend(sources.iter().map(|(path, text)| File::new(path, text)));
    let program = Program::new(checked, files);
    let (main, ending) = main_function(&checked.env).map_err(|error| vec![(0, error)])?;
    let mut writer = ModuleWriter::new(&program, PRELUDE + 1);
    let mut machine = Machine::new(&mut writer);
    machine.shown = Some(Shown::default());
    let result = machine.call(Instance::Func(main, Vec::new()), Vec::new()).and_then(|value| {
        let code = match ending {
            Ending::Report(report, error) => machine.call(Instance::Func(report, vec![error]), vec![value])?,
            Ending::Code | Ending::Success => value,
        };
        Ok(if let Value::Int(code) = code { code as i32 } else { 0 })
    });
    let position = result.as_ref().err().and_then(|failure| machine.position(failure));
    let shown = machine.shown.take().unwrap_or_default();
    let _ = std::io::stdout().write_all(&shown.text);
    Ok(match result {
        Ok(code) | Err(Failure::Exits(code)) => Ok(code as u8),
        Err(Failure::Impossible(why)) => Err(why),
        Err(Failure::Stops(message, _)) => {
            let place = position.map_or("?".to_string(), |(module, span)| program.files[module].position(span.start));
            eprintln!("{}: {}", place, message);
            Ok(101)
        }
    })
}
