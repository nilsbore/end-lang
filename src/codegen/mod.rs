//! Generates LLVM IR, one file for each module.
//!
//! A module's file has its own functions, and every version of a generic function that they need,
//! from whichever module. The linker keeps one copy of those. Files are therefore independent, and
//! are generated in parallel.

mod build;
mod characters;
mod constants;
mod debug;
mod emit;
mod layout;
mod natives;
pub mod numbers;
mod run;

pub use constants::{mistakes, sizes, Interpreter};

use crate::ast::{is_default, shown_constant, PartsKind};
use crate::checker::check_shape;
use crate::checker::typed::{Checked, Definitions};
use crate::checker::infer::{Implementation, Infer};
use crate::checker::types::*;
use crate::checker::ModuleError;
use crate::diagnostics::Diagnostic;
use crate::graph::cycles;
use crate::ir::{Callee, Constant, End, Function, Operand, Place, Statement, Step, Value};
use crate::lower::lower;
use crate::parallel;
use constants::Computed;
use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::{Arc, Mutex, OnceLock};

/// What the C files of the library can include as `system.h`.
pub const SYSTEM: &str = include_str!("system.h");
const RUNTIME: &str = concat!(include_str!("system.h"), include_str!("unicode.c"), include_str!("runtime.c"));
const POSIX: &str = concat!(include_str!("system.h"), include_str!("posix.c"));
const WINDOWS: &str = concat!(include_str!("system.h"), include_str!("windows.c"));

/// The C files that every program has, for one of `native::SYSTEMS`.
pub fn runtime(system: &str) -> [(&'static str, &'static str); 2] {
    match system {
        "windows" => [("runtime", RUNTIME), ("windows", WINDOWS)],
        _ => [("runtime", RUNTIME), ("posix", POSIX)],
    }
}

/// What programs need that check the functions of the runtime.
pub const PROMISES: &str = include_str!("promises.c");

/// Finds line numbers, for messages of the compiled program.
pub struct File {
    path: String,
    /// Offset of each line.
    lines: Vec<usize>,
}

impl File {
    pub fn new(path: &str, text: &str) -> Self {
        let ends = text.chars().enumerate().filter(|(_, c)| *c == '\n');
        let lines = std::iter::once(0).chain(ends.map(|(offset, _)| offset + 1)).collect();
        File { path: path.to_string(), lines }
    }

    /// The line and column, which both start at 1.
    pub fn line(&self, offset: usize) -> (usize, usize) {
        let line = self.lines.partition_point(|start| *start <= offset);
        (line, offset - self.lines[line - 1] + 1)
    }

    pub fn position(&self, offset: usize) -> String {
        let (line, column) = self.line(offset);
        format!("{}:{}:{}", self.path, line, column)
    }
}

/// The graphs of one module, in the order of the definitions. Each is made when somebody needs it.
#[derive(Debug)]
struct ModuleGraphs {
    /// Nothing for those that `Bodies::Early` cannot check.
    funcs: Vec<OnceLock<Option<Function>>>,
    consts: Vec<OnceLock<Option<Function>>>,
    /// The types of results that are only known as `FuncDef::hides`.
    hidden: Vec<OnceLock<Option<Vec<Ty>>>>,
    /// See `Program::plain`.
    plain: Vec<OnceLock<Option<Constant>>>,
}

struct Program<'a> {
    bodies: Bodies<'a>,
    env: &'a Env,
    modules: Vec<ModuleGraphs>,
    /// What is written once for all tuples or records, for the shapes that somebody needs.
    shapes: Mutex<HashMap<(FuncId, PartsShape), Arc<Function>>>,
    /// The prelude comes first, like in `env`.
    files: Vec<File>,
    /// Functions of the library that can stop the program because of how they are called. They are told where that is.
    placed: HashSet<FuncId>,
    /// Otherwise they are left out.
    has_tests: bool,
    /// Whether somebody wants to see the last form of its functions.
    shows_functions: bool,
    /// Whether each function of the runtime is checked when it is called.
    checks_promises: bool,
    /// The constants, if modules can have the values of those that are open. That lets LLVM see them. Without optimizations, it does not look, and
    /// they can be computed later, only as far as somebody needs them.
    inlined: Option<Arc<Computed>>,
    is_for_windows: bool,
    /// If debuggers can look at it.
    debug: Option<debug::Info>,
}

/// A graph that is there once, or that was made for one shape.
enum Graph<'a> {
    Written(&'a Function),
    Made(Arc<Function>),
}

impl std::ops::Deref for Graph<'_> {
    type Target = Function;

    fn deref(&self) -> &Function {
        match self {
            Graph::Written(graph) => graph,
            Graph::Made(graph) => graph,
        }
    }
}

/// Where the bodies of functions come from.
enum Bodies<'a> {
    Checked(&'a Checked<'a>),
    /// Each is checked when somebody needs it, and some types are not known yet.
    Early(&'a Definitions<'a>),
}

impl<'a> Program<'a> {
    fn new(checked: &'a Checked<'a>, files: Vec<File>) -> Self {
        Program::with(&checked.env, Bodies::Checked(checked), files)
    }

    fn early(env: &'a Env, definitions: &'a Definitions<'a>) -> Self {
        Program::with(env, Bodies::Early(definitions), Vec::new())
    }

    fn with(env: &'a Env, bodies: Bodies<'a>, files: Vec<File>) -> Self {
        let empty = |module: &Interface| ModuleGraphs {
            funcs: module.funcs.iter().map(|_| OnceLock::new()).collect(),
            consts: module.consts.iter().map(|_| OnceLock::new()).collect(),
            hidden: module.funcs.iter().map(|_| OnceLock::new()).collect(),
            plain: module.consts.iter().map(|_| OnceLock::new()).collect(),
        };
        Program {
            bodies,
            env,
            modules: env.modules.iter().map(empty).collect(),
            shapes: Mutex::default(),
            files,
            placed: HashSet::new(),
            has_tests: false,
            shows_functions: false,
            checks_promises: false,
            inlined: None,
            is_for_windows: cfg!(windows),
            debug: None,
        }
    }

    /// A type as the program has it, with these type arguments. This is the only place that looks up what is behind a result such as `-> Show`.
    fn known(&self, ty: &Ty, args: &[Ty]) -> Ty {
        let ty = ty.subst(args);
        if ty.any(&mut |ty| matches!(ty, Ty::Hidden(..))) { self.shown(&ty, 0).erased() } else { ty.erased() }
    }

    fn shown(&self, ty: &Ty, depth: usize) -> Ty {
        ty.map(&mut |ty| {
            let Ty::Hidden(id, args) = ty else { return None };
            // That it contains itself is an error, but sizes are computed before somebody has looked for that.
            if depth > 100 {
                return Some(Ty::Error);
            }
            let args: Vec<Ty> = args.iter().map(|ty| self.shown(ty, depth + 1)).collect();
            let func = match id.of {
                Giver::Func(func) => func,
                // Of the implementation for this type
                Giver::Member(trait_, member) => {
                    let args: Vec<Ty> = args.iter().map(Ty::erased).collect();
                    let (of_trait, own) = args.split_at(self.env.trait_(trait_).generics.len());
                    let wanted = TraitRef { id: trait_, args: of_trait[1..].to_vec() };
                    let Ok(Implementation::Impl { id: found, args, .. }) = Infer::erased(self.env).implementation(&of_trait[0], &wanted) else { return Some(Ty::Error) };
                    let given = self.env.impl_(found).given.get(&member).and_then(|types| types.get(id.part));
                    return Some(given.map_or(Ty::Error, |ty| self.shown(&ty.subst(&[&args[..], own].concat()), depth + 1)));
                }
            };
            // What a generator gives stays like that, and only `slots` knows what is in it.
            let is_generator = |body: &crate::checker::typed::Body| body.yields.is_some();
            let found = self.modules[func.module].hidden[func.index].get_or_init(|| match self.bodies {
                Bodies::Checked(checked) => match &checked.modules[func.module].funcs[func.index] {
                    body if is_generator(body) => Some(vec![Ty::Hidden(*id, Vec::new())]),
                    body => Some(body.hidden.clone()),
                },
                Bodies::Early(definitions) => match definitions.early_body(self.env, func)? {
                    body if is_generator(&body) => Some(vec![Ty::Hidden(*id, Vec::new())]),
                    body => Some(body.hidden),
                },
            });
            // Nothing after an error
            let found = found.as_ref().and_then(|found| found.get(id.part));
            if matches!(found, Some(Ty::Hidden(other, _)) if other == id) {
                return Some(Ty::Hidden(*id, args));
            }
            Some(found.map_or(Ty::Error, |found| self.shown(&found.subst(&args), depth + 1)))
        })
    }

    /// The types in the state of a generator, with these type arguments. Nothing if it cannot be checked yet.
    fn slots(&self, id: FuncId, args: &[Ty]) -> Option<Vec<Ty>> {
        let generator = self.known_func(id)?.generator.as_ref().expect("nothing else has a type like that");
        Some(generator.slots.iter().map(|ty| self.known(ty, args)).collect())
    }

    /// The types of what a function without a name has captured. Nothing if it cannot be checked yet.
    fn captured(&self, own: &OwnFunc) -> Option<Vec<Ty>> {
        let graph = match own.home {
            Home::Func(id) => self.known_func(id)?,
            Home::Const(id) => self.const_(id),
        };
        let path = graph.find(own.number)?;
        let whole = graph.generator.as_ref().map_or(graph, |generator| &generator.next);
        let inside = path.iter().fold(whole, |graph, index| &graph.closures[*index]);
        Some(inside.captures.iter().map(|id| self.known(&inside.locals[*id].ty, &own.args)).collect())
    }

    /// For something that is written once for all tuples or records: the shape of the one in these arguments, and the arguments of the function for that shape.
    fn shape_of(&self, id: FuncId, args: &[Ty]) -> Option<(PartsShape, Vec<Ty>)> {
        let whole = self.env.any_shape(id)?;
        let (shape, items) = PartsShape::of(&args[whole]);
        Some((shape, args[..whole].iter().cloned().chain(items).chain(args[whole + 1..].iter().cloned()).collect()))
    }

    /// The graph of a function, or of one around a function without a name.
    fn graph(&self, id: FuncId, shape: Option<&PartsShape>) -> Graph<'_> {
        match shape {
            None => Graph::Written(self.func(id)),
            Some(shape) => Graph::Made(self.of_shape(id, shape).expect("somebody has asked before if it is known")),
        }
    }

    /// Something that is written once for all tuples or records, for one shape.
    fn of_shape(&self, id: FuncId, shape: &PartsShape) -> Option<Arc<Function>> {
        let key = (id, shape.clone());
        if let Some(found) = self.shapes.lock().unwrap().get(&key) {
            return Some(found.clone());
        }
        let made = Arc::new(self.made_for(id, shape)?);
        Some(self.shapes.lock().unwrap().entry(key).or_insert(made).clone())
    }

    fn made_for(&self, id: FuncId, shape: &PartsShape) -> Option<Function> {
        let body = match self.bodies {
            Bodies::Checked(checked) => checked.body(id),
            Bodies::Early(definitions) => Cow::Owned(definitions.early_body(self.env, id)?),
        };
        let (def, body) = check_shape(self.env, id, &body, shape);
        Some(lower(self.env, Some(&def), &def.result, &body))
    }

    fn func(&self, id: FuncId) -> &Function {
        self.known_func(id).expect("somebody has asked before if it is known")
    }

    /// Nothing if it cannot be checked yet.
    fn known_func(&self, id: FuncId) -> Option<&Function> {
        let def = self.env.func(id);
        let found = self.modules[id.module].funcs[id.index].get_or_init(|| {
            if self.env.any_shape(id).is_some() {
                // One with a single value shows what it does.
                let shape = match def.rest {
                    Some(PartsKind::Fields) => PartsShape::Fields(vec!["name".to_string()]),
                    _ => PartsShape::Values(1),
                };
                return self.made_for(id, &shape);
            }
            let body = match self.bodies {
                Bodies::Checked(checked) => checked.body(id),
                Bodies::Early(definitions) => Cow::Owned(definitions.early_body(self.env, id)?),
            };
            Some(lower(self.env, Some(def), &def.result, &body))
        });
        found.as_ref()
    }

    fn is_inlined(&self, id: ConstId) -> bool {
        self.inlined.as_ref().map_or(false, |computed| computed.is_open(id))
    }

    fn const_(&self, id: ConstId) -> &Function {
        self.known_const(id).expect("somebody has asked before if it is known")
    }

    fn known_const(&self, id: ConstId) -> Option<&Function> {
        let ty = &self.env.const_(id).ty;
        let found = self.modules[id.module].consts[id.index].get_or_init(|| {
            Some(match self.bodies {
                Bodies::Checked(checked) => lower(self.env, None, ty, &checked.modules[id.module].consts[id.index]),
                Bodies::Early(definitions) => lower(self.env, None, ty, &definitions.early_constant(self.env, id)?),
            })
        });
        found.as_ref()
    }
}

/// What a program does when it starts.
enum Start {
    Main(FuncId, Ending),
    /// One of these.
    Tests(Vec<(FuncId, Ending)>),
}

/// The code of one module.
#[derive(Default)]
struct Generated {
    text: String,
    /// The last form of its functions, for people and other checkers.
    shown: String,
    errors: Vec<ModuleError>,
    /// What each generated function calls, by symbol.
    calls: Calls,
}

/// The symbols of functions, and of those that each of them calls.
pub type Calls = Vec<(String, Vec<String>)>;

/// Whether a module has to be compiled.
pub enum Need {
    Compile,
    /// It is no part of the program.
    Unused,
    /// An earlier build has done that. These are the calls in there.
    Known(Calls),
}

/// Of one module.
pub struct Code {
    pub llvm: String,
    /// Empty if nobody asked for it.
    pub mir: String,
    pub calls: Calls,
}

/// The code of a program.
pub struct Generation {
    /// Of every module that needs it, starting with the prelude.
    pub modules: Vec<Option<Code>>,
    pub constants: Constants,
}

/// The file of all constants (`constants.rs`).
pub enum Constants {
    /// `Known` has said that an earlier build has it, or that nobody needs one.
    Known,
    New {
        /// Nothing if nobody needs one.
        code: Option<Code>,
        /// What to ask `Known` for the next time.
        called: Vec<String>,
        /// The modules that it depends on in every way.
        read: Vec<usize>,
    },
}

/// Finds the file of constants of an earlier build. It gets the symbols of those that the program calls, and gives the calls in there.
pub type Known<'a> = &'a dyn Fn(&[String]) -> Option<Calls>;

/// The code of every module that needs it, starting with the prelude. `needs` has one for each, or nothing if all do. `sources` are the path and text of
/// the others. The first of them is the main module. With `tests`, the program runs one of them instead of `main`. `debug` has where all modules are on this computer,
/// also the prelude, if debuggers can look at the program.
pub fn generate(
    checked: &Checked,
    sources: &[(String, &str)],
    tests: Option<&[FuncId]>,
    needs: Vec<Need>,
    known: Known,
    threads: usize,
    trace: bool,
    shows_functions: bool,
    checks_promises: bool,
    is_optimized: bool,
    is_for_windows: bool,
    debug: Option<Vec<String>>,
) -> Result<Generation, Vec<ModuleError>> {
    let env = &checked.env;
    let modules: Vec<usize> = (0..env.modules.len()).collect();
    let mut files = vec![File::new("library", crate::checker::PRELUDE_SOURCE)];
    files.extend(sources.iter().map(|(path, text)| File::new(path, text)));
    let mut program = Program::new(checked, files);
    parallel::map(threads, &modules, |module| {
        for index in 0..env.modules[*module].funcs.len() {
            let id = FuncId { module: *module, index };
            if !checked.skipped.contains(&id) {
                program.func(id);
            }
        }
        for index in 0..env.modules[*module].consts.len() {
            program.const_(ConstId { module: *module, index });
        }
    });
    if trace {
        println!("{:#?}", program.modules);
    }
    program.is_for_windows = is_for_windows;
    program.debug = debug.map(|paths| debug::Info { paths, is_optimized });
    program.placed = placed_functions(&program);
    program.has_tests = tests.is_some();
    program.shows_functions = shows_functions;
    program.checks_promises = checks_promises;
    let is_used = |module: usize| !matches!(needs.get(module), Some(Need::Unused));
    if is_optimized {
        let computed = Computed::new(&program, &is_used, &|_| true);
        program.inlined = Some(Arc::new(computed));
    }
    let program = program;
    // The main module is the first of the sources.
    let needed = |module: usize| matches!(needs.get(module), None | Some(Need::Compile));
    let mut generated = parallel::map(threads, &modules, |module| {
        if !needed(*module) {
            return Generated::default();
        }
        let start = (*module == PRELUDE + 1).then(|| match tests {
            None => main_function(env).map(|(id, ending)| Start::Main(id, ending)).map_err(|error| (PRELUDE + 1, error)),
            Some(tests) => tests.iter().map(|id| Ok((*id, test_ending(env, *id)?))).collect::<Result<_, _>>().map(Start::Tests),
        });
        match start.transpose() {
            Ok(start) => emit::module(&program, *module, start),
            Err(error) => Generated { errors: vec![error], ..Generated::default() },
        }
    });

    let is_needed: Vec<bool> = modules.iter().map(|module| needed(*module)).collect();
    let is_used: Vec<bool> = modules.iter().map(|module| is_used(*module)).collect();
    for (generated, need) in generated.iter_mut().zip(needs) {
        if let Need::Known(calls) = need {
            generated.calls = calls;
        }
    }
    let mut errors: Vec<ModuleError> =
        generated.iter().flat_map(|generated| generated.errors.iter().cloned()).collect();
    let symbols: HashSet<String> = const_ids(env).filter(|id| program.plain(*id).is_none() && !program.is_inlined(*id)).map(|id| emit::const_symbol(env, id)).collect();
    let callees = generated.iter().flat_map(|generated| &generated.calls).flat_map(|(_, callees)| callees);
    let called: BTreeSet<&str> = callees.map(String::as_str).filter(|symbol| symbols.contains(*symbol)).collect();
    let called: Vec<String> = called.into_iter().map(str::to_string).collect();
    let constants = match known(&called) {
        Some(calls) => {
            generated.push(Generated { calls, ..Generated::default() });
            Constants::Known
        }
        None => {
            let wanted: BTreeSet<&str> = called.iter().map(String::as_str).collect();
            let is_wanted = |id| wanted.contains(emit::const_symbol(env, id).as_str());
            let mut missing = BTreeSet::new();
            let (mut found, read) = loop {
                let compute = || Arc::new(Computed::new(&program, &|module| is_used[module], &|id| is_wanted(id) || missing.contains(&id)));
                let computed = program.inlined.clone().unwrap_or_else(compute);
                let written = constants::write(&program, computed, &wanted, &|module| is_used[module]);
                if written.missing.is_empty() {
                    break (written.generated, written.read);
                }
                let known = missing.len();
                missing.extend(written.missing);
                assert!(missing.len() > known, "a constant of the library has no value: {:?}", missing);
            };
            errors.append(&mut found.errors);
            let code = (!found.calls.is_empty()).then(|| Code {
                llvm: std::mem::take(&mut found.text),
                mir: std::mem::take(&mut found.shown),
                calls: found.calls.clone(),
            });
            generated.push(found);
            Constants::New { code, called, read: read.into_iter().collect() }
        }
    };
    errors.extend(circular_constants(env, &generated));
    // Several modules can need the same function.
    errors.sort_by_key(|(module, error)| (*module, error.span.start, error.message.clone()));
    errors.dedup();
    if errors.is_empty() {
        let code = |generated: Generated| Code { llvm: generated.text, mir: generated.shown, calls: generated.calls };
        let modules = generated.into_iter().zip(is_needed).map(|(generated, is_needed)| is_needed.then(|| code(generated))).collect();
        Ok(Generation { modules, constants })
    } else {
        Err(errors.into_iter().map(|(module, error)| (module - 1, error)).collect())
    }
}

fn test_ending(env: &Env, id: FuncId) -> Result<Ending, ModuleError> {
    let def = env.func(id);
    let error = |message: String| Err((id.module, Diagnostic::new(message, def.span.clone())));
    match Ending::of(env, &def.result) {
        Ok(Ending::Code) | Err(None) => error("a test has no result, or a `Result[(), E]`".to_string()),
        Ok(ending) => Ok(ending),
        Err(Some(message)) => error(message.replace("`main`", "a test")),
    }
}

/// Those that call `panic`, look at an element that may not be there, or call one of the others.
fn placed_functions(program: &Program) -> HashSet<FuncId> {
    let env = program.env;
    fn has_element(place: &Place) -> bool {
        place.path.iter().any(|step| matches!(step, Step::Element(..)))
    }
    let is_element = |operand: &&Operand| matches!(operand, Operand::Place(place, _) if has_element(place));
    let mut placed = HashSet::new();
    let mut calls: Vec<(FuncId, Vec<FuncId>)> = Vec::new();
    let library = program.modules.iter().enumerate().filter(|(module, _)| env.is_library(*module));
    let funcs = library.flat_map(|(module, graphs)| {
        (0..graphs.funcs.len()).map(move |index| FuncId { module, index }).map(|id| (id, program.func(id)))
    });
    for (id, func) in funcs {
        let mut called = Vec::new();
        for block in &func.blocks {
            for statement in &block.statements {
                let stops = match statement {
                    Statement::Assign { target, value, .. } => {
                        if let Value::Call(Callee::Func(other, _), _) = value {
                            called.push(*other);
                        }
                        let (operands, places) = value.parts();
                        has_element(target) || operands.iter().any(is_element) || places.iter().any(|place| has_element(place))
                    }
                    Statement::Release(place) => has_element(place),
                    Statement::Keep(_) | Statement::Give(_) => false,
                };
                if stops {
                    placed.insert(id);
                }
            }
            if let End::IsVariant(place, ..) | End::IsType(place, ..) = &block.end {
                if has_element(place) {
                    placed.insert(id);
                }
            }
        }
        if called.iter().any(|other| env.is_prelude_func(*other, "panic")) {
            placed.insert(id);
        }
        calls.push((id, called));
    }
    loop {
        let before = placed.len();
        for (id, called) in &calls {
            if called.iter().any(|other| placed.contains(other)) {
                placed.insert(*id);
            }
        }
        if placed.len() == before {
            return placed;
        }
    }
}

/// The program starts at `main` in the main module.
fn main_function(env: &Env) -> Result<(FuncId, Ending), Diagnostic> {
    let module = PRELUDE + 1;
    let Some(Symbol::Func(id)) = env.modules[module].scope.get("main").copied() else {
        return Err(Diagnostic::new("the program needs a function `def main() -> i32`", 0..0));
    };
    let def = env.func(id);
    let ending = match Ending::of(env, &def.result) {
        Ok(ending) if def.params.is_empty() && def.generics.is_empty() && id.module == module => ending,
        Err(Some(message)) => return Err(Diagnostic::new(message, def.span.clone())),
        _ => {
            let message = "`main` must have the type `() -> ()`, `() -> i32` or `() -> Result[(), E]`";
            return Err(Diagnostic::new(message, def.span.clone()));
        }
    };
    Ok((id, ending))
}

/// How the result of `main` becomes the exit code of the program.
#[derive(Clone)]
enum Ending {
    Success,
    Code,
    /// This function of the library prints the error, which has this type.
    Report(FuncId, Ty),
}

impl Ending {
    fn of(env: &Env, result: &Ty) -> Result<Ending, Option<String>> {
        if result.is_unit() {
            return Ok(Ending::Success);
        }
        if *result == Ty::Prim(Prim::Int(32, true)) {
            return Ok(Ending::Code);
        }
        let mut infer = Infer::new(env, &[]);
        let Some((id, args)) = infer.as_enum(result) else { return Err(None) };
        if env.prelude_type("Result") != Some(id) || !args[0].is_unit() {
            return Err(None);
        }
        let error = &args[1];
        let to_string = env.prelude_trait("ToString").map(|id| TraitRef { id, args: Vec::new() });
        let message = [("message".to_string(), Ty::Prim(Prim::String))].into();
        let message = Ty::Meet(Meet { named: Default::default(), fields: message });
        let name = if to_string.map_or(false, |trait_| infer.implementation(error, &trait_).is_ok()) {
            "endWithText"
        } else if infer.coerce(error, &message) {
            "endWithMessage"
        } else {
            return Err(Some(format!(
                "`main` can fail with `{}`, which cannot be printed. It needs `ToString`, or a field `message: String`",
                env.show(error)
            )));
        };
        let Some(Symbol::Func(report)) = env.modules[PRELUDE].scope.get(name).copied() else { return Err(None) };
        Ok(Ending::Report(report, error.erased()))
    }
}

fn const_ids(env: &Env) -> impl Iterator<Item = ConstId> + '_ {
    let modules = env.modules.iter().enumerate();
    modules.flat_map(|(module, interface)| (0..interface.consts.len()).map(move |index| ConstId { module, index }))
}

/// Constants whose value needs the constant itself, directly or through functions.
fn circular_constants(env: &Env, generated: &[Generated]) -> Vec<ModuleError> {
    let mut calls: HashMap<&str, Vec<&str>> = HashMap::new();
    for (caller, callees) in generated.iter().flat_map(|generated| &generated.calls) {
        calls.insert(caller, callees.iter().map(String::as_str).collect());
    }
    let groups = cycles(&calls);
    let mut errors = Vec::new();
    for id in const_ids(env) {
        if groups.contains(&emit::const_symbol(env, id).as_str()) {
            let def = env.const_(id);
            let message = match is_default(&def.name) {
                true => format!("{} depends on itself", shown_constant(&def.name)),
                false => format!("the value of `{}` depends on itself", def.name),
            };
            errors.push((id.module, Diagnostic::new(message, def.span.clone())));
        }
    }
    // Those with type parameters are functions, with a value for each type.
    for (module, interface) in env.modules.iter().enumerate() {
        for (index, def) in interface.funcs.iter().enumerate().filter(|(_, def)| def.is_lazy()) {
            let symbol = format!("{}:{}[", interface.path, env.full_name(FuncId { module, index }));
            if groups.iter().any(|name| name.starts_with(&symbol)) {
                errors.push((module, Diagnostic::new(format!("{} depends on itself", shown_constant(&def.name)), def.span.clone())));
            }
        }
    }
    errors
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn positions_count_characters() {
        let file = File::new("a.end", "é\nxy\n\nz");
        let positions = [0, 1, 2, 4, 5, 6].map(|offset| file.position(offset));
        assert_eq!(positions, ["a.end:1:1", "a.end:1:2", "a.end:2:1", "a.end:2:3", "a.end:3:1", "a.end:4:1"]);
    }
}
