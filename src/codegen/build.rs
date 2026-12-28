//! Makes the last form of a function, `mir`, from its graph and the types that it is used with.
//!
//! Everything that happens to memory is a statement of its own there: conversions between types become new records, a shared `Vec` or box is
//! copied before something in it changes, and temporary values are released.

use super::emit::{passed_on, size, ClosureId, Definition, Instance, ModuleWriter, Signature, MAX_TYPE_SIZE};
use super::layout::{Kind as LayoutKind, Layout};
use crate::checker::infer::{Implementation, Infer};
use crate::checker::permissions::{value_passing, Passing};
use crate::checker::types::{FuncId, TraitId, TraitRef, Ty};
use crate::diagnostics::Span;
use crate::ir;
use crate::mir::*;
use std::collections::HashMap;
use std::rc::Rc;

/// The types that the functions of a module use so far.
#[derive(Default)]
pub struct Interned {
    pub types: Types,
    /// The type, and whether this is about the contents of its box.
    ids: HashMap<(Ty, bool), TypeId>,
    names: HashMap<String, usize>,
}

impl ModuleWriter<'_> {
    /// `ty` has no type parameters.
    pub fn intern(&mut self, ty: &Ty) -> Result<TypeId, String> {
        self.intern_as(ty, false)
    }

    fn intern_as(&mut self, ty: &Ty, is_contents: bool) -> Result<TypeId, String> {
        if let Some(id) = self.interned.ids.get(&(ty.clone(), is_contents)) {
            return Ok(*id);
        }
        // A function with such types says it better, so those come first.
        if size(ty) > 4 * MAX_TYPE_SIZE {
            let named = |ty: &Ty| if let Ty::Named(id, _) = ty { Some(*id) } else { None };
            ty.any(&mut |ty| {
                self.endless = self.endless.or(named(ty));
                self.endless.is_some()
            });
            return Err("this type contains infinitely many other types".to_string());
        }
        let layout = if is_contents { self.layouts.contents(ty)? } else { self.layouts.of(ty)? };
        // Types of other modules can have the same name, so theirs is said too, except for the library that everybody has.
        let mut name: String = self.program.env.symbol(ty).replace("-prelude.", "").chars().filter(|c| !c.is_whitespace()).collect();
        if is_contents {
            name.push('\'');
        }
        let count = self.interned.names.entry(name.clone()).or_default();
        *count += 1;
        if *count > 1 {
            name += &format!("~{}", count);
        }
        let id = self.interned.types.0.len();
        let tag = if let LayoutKind::Enum { tag, .. } = &layout.kind { tag } else { "" };
        let Layout { size, align, counted, .. } = *layout;
        // Types can contain themselves, so it has to be there already.
        let shape = Shape::Handle;
        let mut new = Type { name, ty: ty.clone(), size, align, tag, is_contents, counted, shape };
        self.interned.types.0.push(Rc::new(new.clone()));
        self.interned.ids.insert((ty.clone(), is_contents), id);
        new.shape = self.shape(ty, &layout)?;
        self.interned.types.0[id] = Rc::new(new);
        Ok(id)
    }

    fn shape(&mut self, ty: &Ty, layout: &Rc<Layout>) -> Result<Shape, String> {
        Ok(match &layout.kind {
            LayoutKind::Scalar("ptr") => Shape::Text,
            LayoutKind::Scalar(llvm) => Shape::Plain(llvm),
            LayoutKind::Boxed => Shape::Box(self.intern_as(ty, true)?),
            LayoutKind::Handle => Shape::Handle,
            LayoutKind::Func => Shape::Func(Box::new(self.value_signature(ty)?)),
            LayoutKind::Vec(element) => Shape::Vec(self.intern(element)?),
            LayoutKind::Array(element, count) => Shape::Array(self.intern(element)?, *count),
            LayoutKind::Tuple(items) => Shape::Record(self.fields(items)?),
            LayoutKind::Record(fields) => {
                let field = |(name, (offset, ty)): (&String, &(u64, Ty))| {
                    Ok::<_, String>(Field { name: name.clone(), offset: *offset, ty: self.intern(ty)? })
                };
                Shape::Record(fields.iter().map(field).collect::<Result<_, _>>()?)
            }
            LayoutKind::Enum { numbers, variants, .. } => {
                let env = self.program.env;
                let names: Vec<String> = match ty {
                    Ty::Union(types) => types.iter().map(|ty| env.show(ty).chars().filter(|c| !c.is_whitespace()).collect()).collect(),
                    _ => {
                        let id = Infer::new(env, &[]).as_enum(ty).map(|(id, _)| id);
                        id.and_then(|id| env.variants(id)).into_iter().flatten().map(|variant| variant.name.clone()).collect()
                    }
                };
                let mut cases = Vec::new();
                for ((name, number), values) in names.into_iter().zip(numbers).zip(variants) {
                    cases.push(Case { name, number: *number, values: self.fields(values)? });
                }
                Shape::Enum(cases)
            }
        })
    }

    fn fields(&mut self, items: &[(u64, Ty)]) -> Result<Vec<Field>, String> {
        let field = |(index, (offset, ty)): (usize, &(u64, Ty))| Ok(Field { name: index.to_string(), offset: *offset, ty: self.intern(ty)? });
        items.iter().enumerate().map(field).collect()
    }

    /// Of a function that is a value.
    fn value_signature(&mut self, ty: &Ty) -> Result<crate::mir::Signature, String> {
        let signature = self.signature_of_value(ty);
        self.concrete(&signature)
    }

    pub fn signature_of_value(&self, ty: &Ty) -> Signature {
        // Its type can have a name.
        let plain = match ty {
            Ty::Func(..) => Some(ty.clone()),
            _ => Infer::new(self.program.env, &[]).facts(ty).base,
        };
        let Some(Ty::Func(params, result)) = plain else { unreachable!("{:?} is not a function", ty) };
        let lent = params.iter().map(|ty| ty.as_param().0.is_changing()).collect();
        let params = params.iter().map(|ty| (ty.as_param().0.erased(), value_passing(ty))).collect();
        Signature { params, lent, result: result.erased(), gives_mut: false, is_value: true, is_placed: false }
    }

    pub fn concrete(&mut self, signature: &Signature) -> Result<crate::mir::Signature, String> {
        let mut params = Vec::new();
        for ((ty, passing), is_lent) in signature.params.iter().zip(&signature.lent) {
            let kind = match passing {
                _ if *is_lent => Kind::Pointer,
                Passing::Own => Kind::Owned,
                Passing::Borrow => Kind::Borrowed,
                Passing::Mut => Kind::Pointer,
            };
            params.push(Param { ty: self.intern(ty)?, kind, is_lent: *is_lent });
        }
        Ok(crate::mir::Signature { params, result: self.intern(&signature.result)?, gives_mut: signature.gives_mut })
    }
}

/// What the builder makes.
pub struct Built {
    pub function: Function,
    /// The names of the variables, for people.
    pub names: Vec<String>,
    /// The symbols of the functions that it calls.
    pub calls: Vec<String>,
}

struct Builder<'m, 'a> {
    module: &'m mut ModuleWriter<'a>,
    /// The module of the source code.
    home: usize,
    graph: &'m ir::Function,
    /// Where the graph is from, if it is in the program.
    definition: Option<&'m ClosureId>,
    args: &'m [Ty],
    locals: Vec<Local>,
    blocks: Vec<Block>,
    current: BlockId,
    span: Span,
    calls: Vec<String>,
    /// Which variables of the graph have the same value for as long as they have one.
    constant: Vec<bool>,
}

/// The variables that get a value only once, and that nothing else changes.
fn constants(graph: &ir::Function) -> Vec<bool> {
    let mut changes: Vec<usize> = (0..graph.locals.len()).map(|id| usize::from(id < graph.params || graph.captures.contains(&id))).collect();
    for statement in graph.blocks.iter().flat_map(|block| &block.statements) {
        let ir::Statement::Assign { target, value, .. } = statement else { continue };
        changes[target.local] += 1;
        let (_, places) = value.parts();
        for place in places.into_iter().chain(if let ir::Value::Address(place) = value { Some(place) } else { None }) {
            changes[place.local] += 1;
        }
    }
    changes.into_iter().map(|count| count <= 1).collect()
}

pub fn build(
    module: &mut ModuleWriter,
    home: usize,
    graph: &ir::Function,
    definition: Option<&ClosureId>,
    args: &[Ty],
    symbol: String,
    signature: &Signature,
) -> Result<Built, String> {
    let signature = module.concrete(signature)?;
    let mut builder = Builder {
        module,
        home,
        graph,
        definition,
        args,
        locals: Vec::new(),
        blocks: Vec::new(),
        current: 0,
        span: 0..0,
        calls: Vec::new(),
        constant: constants(graph),
    };
    for local in &graph.locals {
        let ty = local.ty.subst(args);
        let kind = match local.kind {
            ir::LocalKind::Owned => Kind::Owned,
            ir::LocalKind::Borrowed => Kind::Borrowed,
            ir::LocalKind::Pointer => Kind::Pointer,
        };
        let is_lent = ty.is_changing() && kind != Kind::Owned;
        let ty = builder.module.intern(&ty.erased())?;
        builder.locals.push(Local { ty, kind, is_lent });
    }
    // The others are added after them.
    builder.blocks.resize_with(graph.blocks.len(), Block::default);
    for (index, block) in graph.blocks.iter().enumerate() {
        builder.current = index;
        builder.block(block)?;
    }
    let Builder { mut locals, blocks, calls, .. } = builder;
    // Only parameters and captured variables are lent. Others say themselves what they came from.
    for (id, local) in locals.iter_mut().enumerate() {
        local.is_lent &= id < graph.params || graph.captures.contains(&id);
        if local.is_lent {
            local.kind = Kind::Pointer;
        }
    }
    let names = graph.locals.iter().map(|local| local.name.clone()).collect();
    let function = Function { symbol, signature, locals, captures: graph.captures.clone(), result: graph.result(), blocks };
    Ok(Built { function, names, calls })
}

/// The graph of a function that only calls another one, which owns some of what this one only borrows.
pub fn borrowing(signature: &Signature, owning: &Signature, id: FuncId, args: &[Ty]) -> ir::Function {
    let locals = passed_on(signature);
    let params = signature.params.len();
    let pass = |(local, (_, passing)): (usize, &(Ty, Passing))| match passing {
        Passing::Own => ir::Argument::Value(ir::Operand::Place(ir::Place::local(local), ir::Mode::Copy)),
        Passing::Borrow => ir::Argument::Value(ir::Operand::Place(ir::Place::local(local), ir::Mode::Borrow)),
        Passing::Mut => ir::Argument::Mut(ir::Place::local(local)),
    };
    let passed = owning.params.iter().enumerate().map(pass).collect();
    let value = ir::Value::Call(ir::Callee::Func(id, args.to_vec()), passed);
    let call = ir::Statement::Assign { target: ir::Place::local(params), value, span: 0..0 };
    let block = ir::Block { statements: vec![call], end: ir::End::Return };
    ir::Function { locals, params, blocks: vec![block], ..ir::Function::default() }
}

/// The graph of a function for an `A | B`, which calls the one for the type that the value has.
pub fn choosing(signature: &Signature, id: TraitId, member: usize, ty: &Ty) -> ir::Function {
    let params = signature.params.len();
    let mut blocks = Vec::new();
    let types = ty.members();
    for (index, ty) in types.iter().enumerate() {
        let first = ir::Place::local(0).then(ir::Step::As(ty.clone()));
        let mut args = vec![ir::Argument::Value(ir::Operand::Place(first, ir::Mode::Borrow))];
        for (local, (_, passing)) in signature.params.iter().enumerate().skip(1) {
            args.push(match passing {
                Passing::Mut => ir::Argument::Mut(ir::Place::local(local)),
                Passing::Own => ir::Argument::Value(ir::Operand::Place(ir::Place::local(local), ir::Mode::Move)),
                Passing::Borrow => ir::Argument::Value(ir::Operand::Place(ir::Place::local(local), ir::Mode::Borrow)),
            });
        }
        let callee = ir::Callee::Member { trait_: TraitRef { id, args: Vec::new() }, member, ty: ty.clone() };
        let value = ir::Value::Call(callee, args);
        let call = ir::Statement::Assign { target: ir::Place::local(params), value, span: 0..0 };
        let next = blocks.len() + 1;
        if index + 1 < types.len() {
            let end = ir::End::IsType(ir::Place::local(0), ty.clone(), next, next + 1);
            blocks.push(ir::Block { statements: Vec::new(), end });
        } else {
            // It has to be the last one. That is asked all the same, so that nobody has to believe it.
            let end = ir::End::IsType(ir::Place::local(0), ty.clone(), next, next + 1);
            blocks.push(ir::Block { statements: Vec::new(), end });
        }
        blocks.push(ir::Block { statements: vec![call], end: ir::End::Return });
    }
    blocks.push(ir::Block { statements: Vec::new(), end: ir::End::Unreachable });
    ir::Function { locals: passed_on(signature), params, blocks, ..ir::Function::default() }
}

impl Builder<'_, '_> {
    fn push(&mut self, op: Op) {
        let statement = Statement { op, span: self.span.clone() };
        self.blocks[self.current].statements.push(statement);
    }

    fn assign(&mut self, target: LocalId, value: Value) {
        self.push(Op::Assign(target, value));
    }

    fn new_block(&mut self) -> BlockId {
        self.blocks.push(Block::default());
        self.blocks.len() - 1
    }

    fn end_then(&mut self, end: End, next: BlockId) {
        self.blocks[self.current].end = end;
        self.current = next;
    }

    fn temporary(&mut self, ty: TypeId, kind: Kind) -> LocalId {
        self.locals.push(Local { ty, kind, is_lent: false });
        self.locals.len() - 1
    }

    /// A new variable with this value, which has to be used or released.
    fn made(&mut self, ty: TypeId, value: Value) -> LocalId {
        let made = self.temporary(ty, Kind::Owned);
        self.assign(made, value);
        made
    }

    fn types(&self) -> &Types {
        &self.module.interned.types
    }

    fn shape(&self, ty: TypeId) -> &Shape {
        self.types().shape(ty)
    }

    fn same(&self, a: TypeId, b: TypeId) -> bool {
        self.types().same(a, b)
    }

    fn is_counted(&self, ty: TypeId) -> bool {
        self.types().get(ty).counted
    }

    fn is_union(&self, ty: TypeId) -> bool {
        matches!(self.types().get(ty).ty, Ty::Union(_))
    }

    /// With what the type parameters stand for.
    fn known(&self, ty: &Ty) -> Ty {
        ty.subst(self.args).erased()
    }

    fn intern(&mut self, ty: &Ty) -> Result<TypeId, String> {
        let ty = self.known(ty);
        self.module.intern(&ty)
    }

    fn reference(&mut self, instance: Instance) -> Result<String, String> {
        let symbol = self.module.symbol(&instance);
        self.calls.push(symbol.clone());
        self.module.reference(instance)?;
        Ok(symbol)
    }

    // Places

    /// With `changes`, everything on the way there gets a single owner.
    fn place(&mut self, place: &ir::Place, changes: bool) -> Result<(Place, TypeId), String> {
        let mut at = Place::local(place.local);
        let mut ty = self.locals[place.local].ty;
        for step in &place.path {
            if changes && matches!(self.shape(ty), Shape::Box(_) | Shape::Vec(_)) {
                self.push(Op::Unique(at.clone()));
            }
            match step {
                ir::Step::As(part) => {
                    let part = self.intern(part)?;
                    if ty == part {
                        continue;
                    }
                    if self.is_union(part) {
                        at.path.push(Step::Part(part));
                    } else {
                        at.path.push(Step::Value(self.case_of(ty, part), 0));
                    }
                    ty = part;
                }
                ir::Step::Element(index, span) => {
                    let index = match &**index {
                        ir::Operand::Constant(Constant::Int(value), _) => Index::Constant(*value as i64),
                        ir::Operand::Place(place, _) if place.path.is_empty() => Index::Local(place.local),
                        other => unreachable!("{:?} is no index", other),
                    };
                    let (Shape::Vec(element) | Shape::Array(element, _)) = self.shape(ty) else { unreachable!("{:?}", place) };
                    ty = *element;
                    at.path.push(Step::Element(index, At(span.clone())));
                }
                ir::Step::Field(name) if self.is_union(ty) => (at, ty) = self.common_field(at, ty, name, changes)?,
                step => {
                    ty = self.inside(&mut at, ty);
                    let (step, next) = match (step, self.shape(ty)) {
                        (ir::Step::Field(name), Shape::Record(fields)) => {
                            let index = fields.iter().position(|field| field.name == *name).expect("the checker knows this field");
                            (Step::Field(index), fields[index].ty)
                        }
                        (ir::Step::Item(index), Shape::Record(fields)) => (Step::Field(*index), fields[*index].ty),
                        (ir::Step::Value(case, value), Shape::Enum(cases)) => (Step::Value(*case, *value), cases[*case].values[*value].ty),
                        _ => unreachable!("{:?} in {:?}", step, place),
                    };
                    at.path.push(step);
                    ty = next;
                }
            }
        }
        Ok((at, ty))
    }

    /// A place that a pointer leads to, after `place` has found it. The numbers of elements on the way there are in variables that nothing
    /// changes. So the pointer leads to the same place for as long as it is used.
    fn lasting(&mut self, mut at: Place) -> Place {
        let statements = &mut self.blocks[self.current].statements;
        let is_on_the_way = |statement: &Statement| matches!(&statement.op, Op::Unique(place) if place.local == at.local && at.path.starts_with(&place.path));
        let mut first = statements.iter().rposition(|statement| !is_on_the_way(statement)).map_or(0, |last| last + 1);
        for index in 0..at.path.len() {
            let Step::Element(Index::Local(old), _) = at.path[index] else { continue };
            // What is known about the cases of this element is not known about one with another number.
            let has_case = at.path[index..].iter().any(|step| matches!(step, Step::Value(..) | Step::Part(_)));
            if has_case || self.constant.get(old) == Some(&true) {
                continue;
            }
            self.locals.push(Local { is_lent: false, ..self.locals[old].clone() });
            let new = self.locals.len() - 1;
            self.locals[new].kind = Kind::Owned;
            let rename = |path: &mut [Step]| {
                if let Some(Step::Element(number, _)) = path.get_mut(index) {
                    *number = Index::Local(new);
                }
            };
            rename(&mut at.path);
            for statement in &mut statements[first..] {
                if let Op::Unique(place) = &mut statement.op {
                    rename(&mut place.path);
                }
            }
            let copy = Op::Assign(new, Value::Use(Operand::Copy(Place::local(old))));
            statements.insert(first, Statement { op: copy, span: self.span.clone() });
            first += 1;
        }
        at
    }

    /// Go into a box, if it is one.
    fn inside(&self, at: &mut Place, ty: TypeId) -> TypeId {
        let Shape::Box(contents) = self.shape(ty) else { return ty };
        at.path.push(Step::Inside);
        *contents
    }

    /// Which case of an `A | B` has values of this type.
    fn case_of(&self, union: TypeId, ty: TypeId) -> usize {
        let Shape::Enum(cases) = self.shape(union) else { unreachable!("{} is no `A | B`", self.types().get(union).name) };
        cases.iter().position(|case| case.values[0].ty == ty).expect("one of the types")
    }

    /// A field that all types of an `A | B` have, in generic code that only knows of this field. It can be somewhere else in each.
    fn common_field(&mut self, at: Place, ty: TypeId, name: &str, changes: bool) -> Result<(Place, TypeId), String> {
        let Shape::Enum(cases) = self.shape(ty).clone() else { unreachable!("it is an `A | B`") };
        let done = self.new_block();
        let mut found: Option<(LocalId, TypeId)> = None;
        for (index, case) in cases.iter().enumerate() {
            let (yes, no) = (self.new_block(), self.new_block());
            self.end_then(End::IsCase(at.clone(), vec![index], yes, no), yes);
            let mut at = at.clone().then(Step::Value(index, 0));
            let ty = case.values[0].ty;
            if changes && matches!(self.shape(ty), Shape::Box(_)) {
                self.push(Op::Unique(at.clone()));
            }
            let ty = self.inside(&mut at, ty);
            let Shape::Record(fields) = self.shape(ty) else { unreachable!("{} has no field `{}`", case.name, name) };
            let field = fields.iter().position(|field| field.name == *name).expect("all of the types have it");
            let ty = fields[field].ty;
            at.path.push(Step::Field(field));
            let kind = if changes { Kind::Pointer } else { Kind::Borrowed };
            let (local, _) = *found.get_or_insert_with(|| (self.temporary(ty, kind), ty));
            let value = if changes { Value::Address(self.lasting(at)) } else { Value::Borrow(at) };
            self.assign(local, value);
            self.end_then(End::Goto(done), no);
        }
        self.end_then(End::Unreachable, done);
        let (local, ty) = found.expect("an `A | B` has at least two types");
        Ok((Place::local(local), ty))
    }

    // Values

    /// A value of this type that belongs to whoever gets it.
    fn give(&mut self, operand: &ir::Operand, to: TypeId) -> Result<Operand, String> {
        let (place, mode) = match operand {
            ir::Operand::Constant(constant, ty) => return Ok(Operand::Constant(constant.clone(), self.intern(ty)?)),
            ir::Operand::Place(place, mode) => (place, *mode),
        };
        let (at, from) = self.place(place, false)?;
        if mode != ir::Mode::Move {
            return self.convert(at, from, to);
        }
        debug_assert!(at.path.is_empty());
        self.move_to(at.local, to)
    }

    /// Move a variable, as another type.
    fn move_to(&mut self, local: LocalId, to: TypeId) -> Result<Operand, String> {
        let from = self.locals[local].ty;
        if self.same(from, to) {
            return Ok(Operand::Move(local));
        }
        if self.widens(from, to) {
            return Ok(Operand::Move(self.made(to, Value::Widen(Operand::Move(local)))));
        }
        // Some fields may stay behind.
        let new = self.convert(Place::local(local), from, to)?;
        let new = self.made(to, Value::Use(new));
        self.release(local);
        Ok(Operand::Move(new))
    }

    fn release(&mut self, local: LocalId) {
        if self.is_counted(self.locals[local].ty) {
            self.push(Op::Release(local));
        }
    }

    /// Whether every type of one `A | B` is one of another.
    fn widens(&self, from: TypeId, to: TypeId) -> bool {
        let (Ty::Union(from), Ty::Union(to)) = (&self.types().get(from).ty, &self.types().get(to).ty) else { return false };
        from.iter().all(|ty| to.contains(ty))
    }

    /// Another owner of what is in a place, as a type that can have fewer fields.
    fn convert(&mut self, at: Place, from: TypeId, to: TypeId) -> Result<Operand, String> {
        if self.same(from, to) {
            return Ok(Operand::Copy(at));
        }
        if self.widens(from, to) {
            return Ok(Operand::Move(self.made(to, Value::Widen(Operand::Copy(at)))));
        }
        if self.is_union(from) {
            // It is known when the program runs what has to be converted.
            let Shape::Enum(cases) = self.shape(from).clone() else { unreachable!("it is an `A | B`") };
            let new = self.temporary(to, Kind::Owned);
            let done = self.new_block();
            for (index, case) in cases.iter().enumerate() {
                let (yes, no) = (self.new_block(), self.new_block());
                self.end_then(End::IsCase(at.clone(), vec![index], yes, no), yes);
                let value = self.convert(at.clone().then(Step::Value(index, 0)), case.values[0].ty, to)?;
                self.assign(new, Value::Use(value));
                self.end_then(End::Goto(done), no);
            }
            self.end_then(End::Unreachable, done);
            return Ok(Operand::Move(new));
        }
        if self.is_union(to) {
            let types = self.types().get(to).ty.members().to_vec();
            let index = Infer::erased(self.module.program.env).which(&self.types().get(from).ty, &types).expect("one of the types");
            let Shape::Enum(cases) = self.shape(to) else { unreachable!("it is an `A | B`") };
            let part = cases[index].values[0].ty;
            let value = self.convert(at, from, part)?;
            return Ok(Operand::Move(self.made(to, Value::Case(index, vec![value]))));
        }
        let mut at = at;
        let from = self.inside(&mut at, from);
        let contents = if let Shape::Box(contents) = self.shape(to) { *contents } else { to };
        if self.same(from, contents) {
            let value = if contents == to { Value::Use(Operand::Copy(at)) } else { Value::Boxed(Operand::Copy(at)) };
            return Ok(Operand::Move(self.made(to, value)));
        }
        let (Shape::Record(have), Shape::Record(need)) = (self.shape(from).clone(), self.shape(contents).clone()) else {
            unreachable!("a {} is not a {}", self.types().get(from).name, self.types().get(to).name)
        };
        let mut items = Vec::new();
        for field in need {
            let index = have.iter().position(|other| other.name == field.name).expect("it has this field");
            items.push(self.convert(at.clone().then(Step::Field(index)), have[index].ty, field.ty)?);
        }
        Ok(Operand::Move(self.made(to, Value::Record(items))))
    }

    fn input(&mut self, operand: &ir::Operand) -> Result<Input, String> {
        Ok(match operand {
            ir::Operand::Constant(constant, ty) => Input::Constant(constant.clone(), self.intern(ty)?),
            ir::Operand::Place(place, _) => Input::Place(self.place(place, false)?.0),
        })
    }

    /// The parts of a new value. They are written in one order, and stored in another.
    fn parts(&mut self, items: Vec<(usize, &ir::Operand)>, types: &[TypeId]) -> Result<Vec<Operand>, String> {
        let mut given = Vec::new();
        for (field, item) in items {
            given.push((field, self.give(item, types[field])?));
        }
        let is_ordered = given.windows(2).all(|pair| pair[0].0 < pair[1].0);
        if !is_ordered {
            for index in 0..given.len() {
                // Nothing may be copied from a variable that has moved before.
                let Operand::Copy(place) = &given[index].1 else { continue };
                let moves = given[index + 1..].iter().any(|(_, other)| matches!(other, Operand::Move(id) if *id == place.local));
                if moves {
                    let (field, value) = given[index].clone();
                    given[index].1 = Operand::Move(self.made(types[field], Value::Use(value)));
                }
            }
            given.sort_by_key(|(field, _)| *field);
        }
        Ok(given.into_iter().map(|(_, value)| value).collect())
    }

    // Statements

    fn block(&mut self, block: &ir::Block) -> Result<(), String> {
        let mut statements = block.statements.iter().peekable();
        while let Some(statement) = statements.next() {
            match statement {
                ir::Statement::Keep(_) | ir::Statement::Give(_) => {}
                ir::Statement::Release(place) => {
                    let is_place = !place.path.is_empty() || self.locals[place.local].kind == Kind::Pointer;
                    if !is_place {
                        self.release(place.local);
                        continue;
                    }
                    // The old value of a place. A new one always comes next.
                    let Some(ir::Statement::Assign { target, value: ir::Value::Use(value), span }) = statements.next() else {
                        unreachable!("{:?} stays empty", place)
                    };
                    debug_assert!(target.local == place.local && target.path.len() == place.path.len());
                    self.span = span.clone();
                    let (at, ty) = self.place(target, true)?;
                    // Its value was computed before, so it does not matter that this comes later.
                    let value = self.give(value, ty)?;
                    self.push(Op::Replace(at, value));
                }
                ir::Statement::Assign { target, value, span } => {
                    self.span = span.clone();
                    debug_assert!(target.path.is_empty(), "{:?}", statement);
                    self.statement(target.local, value)?;
                }
            }
        }
        let end = match &block.end {
            ir::End::Goto(target) => End::Goto(*target),
            // Such as that of an endless loop.
            ir::End::Branch(ir::Operand::Constant(Constant::Bool(is_yes), _), yes, no) => End::Goto(if *is_yes { *yes } else { *no }),
            ir::End::Branch(condition, yes, no) => End::Branch(self.input(condition)?, *yes, *no),
            ir::End::IsVariant(place, case, yes, no) => {
                let (mut at, ty) = self.place(place, false)?;
                self.inside(&mut at, ty);
                End::IsCase(at, vec![*case], *yes, *no)
            }
            ir::End::IsType(place, part, yes, no) => {
                let (at, ty) = self.place(place, false)?;
                let part = self.intern(part)?;
                if ty == part {
                    End::Goto(*yes)
                } else {
                    let Shape::Enum(cases) = self.shape(ty) else { unreachable!("{:?} is no `A | B`", place) };
                    let members = self.types().get(part).ty.members();
                    let is_part = |case: &Case| members.contains(&self.types().get(case.values[0].ty).ty);
                    let found = cases.iter().enumerate().filter(|(_, case)| is_part(case)).map(|(index, _)| index);
                    End::IsCase(at, found.collect(), *yes, *no)
                }
            }
            ir::End::Return => End::Return,
            ir::End::Unreachable => End::Unreachable,
        };
        self.blocks[self.current].end = end;
        // Nothing comes after a call that stops the program, also no releases.
        let block = &mut self.blocks[self.current];
        let is_last = |statement: &Statement| matches!(statement.op, Op::Assign(_, Value::Call(Callee::Panic, ..)));
        if let Some(last) = block.statements.iter().position(is_last) {
            block.statements.truncate(last + 1);
            block.end = End::Unreachable;
        }
        Ok(())
    }

    fn statement(&mut self, target: LocalId, value: &ir::Value) -> Result<(), String> {
        let ty = self.locals[target].ty;
        let value = match value {
            ir::Value::Call(callee, args) => return self.call(target, callee, args),
            ir::Value::Address(place) => {
                let (at, _) = self.place(place, true)?;
                Value::Address(self.lasting(at))
            }
            ir::Value::Use(ir::Operand::Place(place, ir::Mode::Borrow)) if self.locals[target].kind == Kind::Borrowed => {
                let (at, from) = self.place(place, false)?;
                assert!(self.same(from, ty), "a `{}` cannot be borrowed as a `{}`", self.types().get(from).name, self.types().get(ty).name);
                Value::Borrow(at)
            }
            ir::Value::Use(operand) => Value::Use(self.give(operand, ty)?),
            ir::Value::OneOf(member, operand) => {
                let member = self.intern(member)?;
                // A type parameter can be an `A | B` itself, or all that there is.
                let is_member = member != ty && self.types().get(ty).ty.members().contains(&self.types().get(member).ty);
                match is_member {
                    true => Value::Case(self.case_of(ty, member), vec![self.give(operand, member)?]),
                    false => Value::Use(self.give(operand, ty)?),
                }
            }
            ir::Value::Tuple(_) | ir::Value::Record(_) | ir::Value::Variant(..) => {
                let built = if let Shape::Box(contents) = self.shape(ty) { *contents } else { ty };
                match (value, self.shape(built).clone()) {
                    (ir::Value::Tuple(items), Shape::Record(fields)) => {
                        let types: Vec<_> = fields.iter().map(|field| field.ty).collect();
                        Value::Record(self.parts(items.iter().enumerate().collect(), &types)?)
                    }
                    (ir::Value::Record(items), Shape::Record(fields)) => {
                        let types: Vec<_> = fields.iter().map(|field| field.ty).collect();
                        let position = |name: &String| fields.iter().position(|field| field.name == *name).expect("it has this field");
                        Value::Record(self.parts(items.iter().map(|(name, item)| (position(name), item)).collect(), &types)?)
                    }
                    (ir::Value::Variant(case, items), Shape::Enum(cases)) => {
                        let types: Vec<_> = cases[*case].values.iter().map(|field| field.ty).collect();
                        Value::Case(*case, self.parts(items.iter().enumerate().collect(), &types)?)
                    }
                    (value, _) => unreachable!("{:?} as {}", value, self.types().get(ty).name),
                }
            }
            ir::Value::List(items) => {
                let (Shape::Vec(element) | Shape::Array(element, _)) = self.shape(ty) else { unreachable!("{:?}", value) };
                let types = vec![*element; items.len()];
                Value::List(self.parts(items.iter().enumerate().collect(), &types)?)
            }
            ir::Value::Size(size) => {
                let Ty::Size(size) = size.subst(self.args) else { unreachable!("{:?} is not known", size) };
                if size > i32::MAX as u64 {
                    return Err(format!("a size can be at most {}", i32::MAX));
                }
                Value::Use(Operand::Constant(Constant::Int(size as i128), ty))
            }
            ir::Value::Length(operand) => {
                let ir::Operand::Place(place, _) = operand else { unreachable!("{:?} has no length", operand) };
                let (at, found) = self.place(place, false)?;
                match self.shape(found) {
                    Shape::Array(_, count) => Value::Use(Operand::Constant(Constant::Int(*count as i128), ty)),
                    _ => Value::Length(at),
                }
            }
            ir::Value::Convert(operand) => Value::Convert(self.input(operand)?),
            ir::Value::Not(operand) => Value::Not(self.input(operand)?),
            ir::Value::Negate(operand) => Value::Negate(self.input(operand)?),
            ir::Value::Binary(left, op, right) => Value::Binary(self.input(left)?, *op, self.input(right)?),
            ir::Value::Func(id, args) => {
                let args = args.iter().map(|ty| self.known(ty)).collect();
                Value::Func(self.reference(Instance::Borrowing(*id, args))?)
            }
            ir::Value::Closure(index, values) => self.closure(*index, values)?,
            ir::Value::Const(id) => {
                let graph = &self.module.program.modules[id.module].consts[id.index];
                if let [ir::Block { statements, .. }] = &graph.blocks[..] {
                    if let [ir::Statement::Assign { value: ir::Value::Use(ir::Operand::Constant(constant, _)), .. }] = &statements[..] {
                        self.assign(target, Value::Use(Operand::Constant(constant.clone(), ty)));
                        return Ok(());
                    }
                }
                let instance = Instance::Const(*id);
                let result = self.module.signature(&instance).result;
                let (symbol, found) = (self.reference(instance)?, self.module.intern(&result)?);
                if !self.same(found, ty) {
                    let made = self.made(found, Value::Const(symbol));
                    let value = self.move_to(made, ty)?;
                    self.assign(target, Value::Use(value));
                    return Ok(());
                }
                Value::Const(symbol)
            }
        };
        self.assign(target, value);
        Ok(())
    }

    fn closure(&mut self, index: usize, values: &[ir::Argument]) -> Result<Value, String> {
        let mut id = self.definition.cloned().expect("only definitions have functions inside");
        id.path.push(index);
        let graph = &self.graph.closures[index];
        let mut params = Vec::new();
        let mut args = Vec::new();
        for (capture, value) in graph.captures.iter().zip(values) {
            let local = &graph.locals[*capture];
            let is_lent = local.ty.subst(self.args).is_changing();
            let ty = self.intern(&local.ty)?;
            let kind = match value {
                ir::Argument::Value(operand) => {
                    args.push(Arg::Own(self.give(operand, ty)?));
                    Kind::Borrowed
                }
                ir::Argument::Mut(place) => {
                    args.push(if is_lent { Arg::Lend(self.place(place, false)?.0) } else { Arg::Mut(self.place(place, true)?.0) });
                    Kind::Pointer
                }
            };
            params.push(Param { ty, kind, is_lent });
        }
        let symbol = self.reference(Instance::Closure(id, self.args.to_vec()))?;
        Ok(Value::Closure(symbol, params, args))
    }

    fn callee(&mut self, callee: &ir::Callee) -> Result<(Callee, Signature, Option<Built>), String> {
        let instance = match callee {
            ir::Callee::Value(operand) => {
                let ir::Operand::Place(place, _) = operand else { unreachable!("{:?} is no function", operand) };
                let (at, ty) = self.place(place, false)?;
                let ty = self.types().get(ty).ty.clone();
                return Ok((Callee::Value(at), self.module.signature_of_value(&ty), None));
            }
            ir::Callee::Func(id, args) => Instance::Func(*id, args.iter().map(|ty| self.known(ty)).collect()),
            ir::Callee::Member { trait_, member, ty } => {
                let env = self.module.program.env;
                let ty = self.known(ty);
                let args = trait_.args.iter().map(|ty| self.known(ty)).collect();
                let trait_ = TraitRef { id: trait_.id, args };
                match Infer::erased(env).implementation(&ty, &trait_) {
                    Ok(Implementation::Impl { id, args, .. }) => {
                        let name = &env.trait_(trait_.id).members[*member].name;
                        Instance::Func(env.impl_(id).methods[name], args)
                    }
                    Ok(Implementation::Each) => Instance::Choose(trait_.id, *member, ty),
                    other => unreachable!("{:?} for {:?}", other, ty),
                }
            }
        };
        let signature = self.module.signature(&instance);
        // A call that says where it stopped says it better than the function that stops.
        let is_panic = matches!(&instance, Instance::Func(id, _) if self.module.program.env.is_prelude_func(*id, "panic"));
        if signature.gives_mut {
            if let Some(built) = self.inlined(&instance, &signature)? {
                return Ok((Callee::Panic, signature, Some(built)));
            }
        }
        let symbol = self.reference(instance)?;
        Ok((if is_panic { Callee::Panic } else { Callee::Func(symbol, signature.is_placed) }, signature, None))
    }

    /// Functions that give a `mut` are usually only a few lines that find a place, such as `map.mut.at(key)`. They become a part of whoever calls them, where it
    /// is clear which place that is. Not if they call themselves.
    fn inlined(&mut self, instance: &Instance, signature: &Signature) -> Result<Option<Built>, String> {
        let Instance::Func(id, args) = instance else { return Ok(None) };
        let graph = &self.module.program.modules[id.module].funcs[id.index];
        // Messages of the library are about the call, and others have to be from the same file.
        let is_found = id.module == self.home || self.module.program.env.is_library(id.module);
        if graph.builtin || !is_found || signature.lent.contains(&true) || self.module.inlining.contains(instance) {
            return Ok(None);
        }
        self.module.inlining.push(instance.clone());
        let definition = ClosureId { definition: Definition::Func(*id), path: Vec::new() };
        let mut built = build(self.module, id.module, graph, Some(&definition), args, String::new(), signature);
        self.module.inlining.pop();
        if let (Ok(built), true) = (&mut built, id.module != self.home) {
            let span = self.span.clone();
            built.function.each_span(&mut |other| *other = span.clone());
        }
        let calls_one = |statement: &Statement| matches!(&statement.op, Op::Assign(_, Value::Call(_, signature, _)) if signature.gives_mut);
        Ok(Some(built?).filter(|built| !built.function.blocks.iter().flat_map(|block| &block.statements).any(calls_one)))
    }

    /// Put a function here instead of a call. Its variables and blocks come after the others.
    fn put(&mut self, target: LocalId, built: Built, args: Vec<Arg>) {
        let Built { mut function, calls, .. } = built;
        let (locals, blocks) = (self.locals.len(), self.blocks.len());
        let result = locals + function.result;
        // It has the one of the caller.
        function.locals[function.result].kind = Kind::Borrowed;
        function.each_local(&mut |id| *id = if *id + locals == result { target } else { *id + locals });
        self.locals.extend(function.locals);
        for (index, arg) in args.into_iter().enumerate() {
            let value = match arg {
                Arg::Own(operand) => Value::Use(operand),
                Arg::Borrow(Input::Constant(constant, ty)) => Value::Use(Operand::Constant(constant, ty)),
                Arg::Borrow(Input::Place(place)) => Value::Borrow(place),
                Arg::Mut(place) => Value::Address(place),
                Arg::Lend(_) => unreachable!("{:?} is not lent to such a function", arg),
            };
            self.assign(locals + index, value);
        }
        self.calls.extend(calls);
        let done = blocks + function.blocks.len();
        for mut block in function.blocks {
            match &mut block.end {
                End::Return => block.end = End::Goto(done),
                end => end.targets_mut().into_iter().for_each(|target| *target += blocks),
            }
            self.blocks.push(block);
        }
        self.blocks.push(Block::default());
        self.end_then(End::Goto(blocks), done);
    }

    fn call(&mut self, target: LocalId, callee: &ir::Callee, args: &[ir::Argument]) -> Result<(), String> {
        let (callee, signature, inlined) = self.callee(callee)?;
        let signature = self.module.concrete(&signature)?;
        let mut passed = Vec::new();
        // Made for the call, but only borrowed by it.
        let mut made = Vec::new();
        for (arg, param) in args.iter().zip(&signature.params) {
            let read;
            let operand = match arg {
                ir::Argument::Mut(place) if param.kind == Kind::Pointer && !param.is_lent => {
                    let (at, _) = self.place(place, true)?;
                    passed.push(Arg::Mut(if inlined.is_some() { self.lasting(at) } else { at }));
                    continue;
                }
                // Generic code lets a function change this, but the one of this type only reads it.
                ir::Argument::Mut(place) => {
                    read = ir::Operand::Place(place.clone(), ir::Mode::Borrow);
                    &read
                }
                ir::Argument::Value(operand) => operand,
            };
            if param.kind == Kind::Owned {
                passed.push(Arg::Own(self.give(operand, param.ty)?));
                continue;
            }
            let ir::Operand::Place(place, _) = operand else {
                passed.push(Arg::Borrow(self.input(operand)?));
                continue;
            };
            let pass = |place: Place| if param.is_lent { Arg::Lend(place) } else { Arg::Borrow(Input::Place(place)) };
            let (at, from) = self.place(place, false)?;
            if self.same(from, param.ty) {
                passed.push(pass(at));
                continue;
            }
            let value = self.convert(at, from, param.ty)?;
            let local = match value {
                Operand::Move(local) => local,
                value => self.made(param.ty, Value::Use(value)),
            };
            made.push(local);
            passed.push(pass(Place::local(local)));
        }
        if let Some(built) = inlined {
            self.put(target, built, passed);
            made.into_iter().for_each(|local| self.release(local));
            return Ok(());
        }
        let (result, ty) = (signature.result, self.locals[target].ty);
        let is_direct = signature.gives_mut || self.same(result, ty);
        // The result can be a supertype's when the method belongs to one.
        let destination = if is_direct { target } else { self.temporary(result, Kind::Owned) };
        self.assign(destination, Value::Call(callee, Box::new(signature), passed));
        made.into_iter().for_each(|local| self.release(local));
        if !is_direct {
            let value = self.move_to(destination, ty)?;
            self.assign(target, Value::Use(value));
        }
        Ok(())
    }
}
