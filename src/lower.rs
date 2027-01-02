//! Turns a typed tree into a control-flow graph.

use crate::ast::{AccessOp, BinaryOp, Literal, UnaryOp};
use crate::checker::infer::Infer;
use crate::checker::borrows::bound;
use crate::checker::permissions::{copyable, declared, is_lent_function, is_mut, passing, value_passing, Passing, Path};
use crate::checker::typed::{self, Expr, ExprKind, Holding, Pattern};
use crate::checker::types::*;
use crate::diagnostics::Span;
use crate::generator;
use crate::ir::*;
use crate::release::release;
use std::collections::HashMap;

/// `func` is `None` for a constant, which is like a function without parameters.
pub fn lower(env: &Env, func: Option<&FuncDef>, result: &Ty, body: &typed::Body) -> Function {
    let kind = |param: &ParamDef| match passing(param) {
        Passing::Own => LocalKind::Owned,
        Passing::Borrow => LocalKind::Borrowed,
        Passing::Mut => LocalKind::Pointer,
    };
    let params = func.iter().flat_map(|func| func.params.iter().map(kind));
    if let Some(item) = &body.yields {
        let params: Vec<LocalKind> = params.collect();
        let option = Ty::Named(env.prelude_type("Option").expect("the prelude has it"), vec![item.clone()]);
        // It has all of its arguments itself.
        let next = lower_body(env, vec![LocalKind::Owned; params.len()], Vec::new(), Vec::new(), false, &option, body);
        return generator::split(env, next, &params, result);
    }
    let gives_mut = func.map_or(false, |func| is_mut(&func.result_permission));
    let lent = func.iter().flat_map(|func| func.params.iter().enumerate());
    let lent = lent.filter(|(_, param)| is_lent_function(env, param)).map(|(id, _)| id).collect();
    lower_body(env, params.collect(), Vec::new(), lent, gives_mut, result, body)
}

/// Whoever calls a function without a name does not know which one it is, so it owns nothing.
/// `lent` are the captured variables with functions that somebody else has.
fn lower_closure(env: &Env, closure: &typed::Closure, lent: Vec<LocalId>) -> Function {
    let kind = |local: &typed::Local| match is_mut(&local.permission) {
        true => LocalKind::Pointer,
        false => LocalKind::Borrowed,
    };
    let params = closure.body.locals[..closure.params].iter().map(kind).collect();
    let captures = closure.captures.iter().map(|capture| (capture.id, capture.changes)).collect();
    lower_body(env, params, captures, lent, false, &closure.result, &closure.body)
}

fn lower_body(
    env: &Env,
    params: Vec<LocalKind>,
    captures: Vec<(LocalId, bool)>,
    lent: Vec<LocalId>,
    gives_mut: bool,
    result: &Ty,
    body: &typed::Body,
) -> Function {
    let mut locals: Vec<LocalDef> = body
        .locals
        .iter()
        .map(|local| LocalDef { name: local.name.clone(), ..LocalDef::new(local.ty.clone(), LocalKind::Owned) })
        .collect();
    for (local, kind) in locals.iter_mut().zip(&params) {
        local.kind = *kind;
    }
    // The function value keeps them, and exists for as long as the call.
    for (id, changes) in &captures {
        locals[*id].kind = if *changes { LocalKind::Pointer } else { LocalKind::Borrowed };
    }
    lent.into_iter().for_each(|id| locals[id].is_lent = true);
    let captures = captures.into_iter().map(|(id, _)| id).collect();
    // The result comes last, which is known when all temporaries are. Until then it is this.
    const RESULT: LocalId = usize::MAX;
    let mut lowering = Lowering {
        env,
        variables: &body.locals,
        gives: &body.gives,
        gives_mut,
        is_generator: body.yields.is_some(),
        locals,
        renamed: HashMap::new(),
        blocks: vec![Block::default()],
        current: 0,
        result: RESULT,
        closures: Vec::new(),
        kept: Vec::new(),
        leaving: Vec::new(),
        loops: Vec::new(),
        rounds: Vec::new(),
    };
    let builtin = matches!(body.value.kind, ExprKind::Builtin);
    if !builtin {
        lowering.own_changed_params(&body.value);
        (0..params.len()).for_each(|id| lowering.keep(id));
        match &body.yields {
            None => lowering.store(&body.value, Place::local(RESULT)),
            Some(_) => lowering.effect(&body.value),
        }
        lowering.end_kept(0);
        lowering.done(&body.value.span);
        lowering.end(End::Return);
    }
    let Lowering { mut locals, blocks, closures, .. } = lowering;
    let result_id = locals.len();
    let kind = if gives_mut { LocalKind::Pointer } else { LocalKind::Owned };
    locals.push(LocalDef::new(result.clone(), kind));
    let mut blocks = if builtin { Vec::new() } else { reachable(blocks) };
    for block in &mut blocks {
        for statement in &mut block.statements {
            // Nothing reads the result, so it only appears as a target.
            if let Statement::Assign { target, .. } = statement {
                if target.local == RESULT {
                    target.local = result_id;
                }
            }
        }
    }
    let params = params.len();
    let mut function = Function { locals, params, blocks, builtin, captures, closures, generator: None };
    if body.yields.is_none() {
        release(&mut function);
    }
    function
}

/// Drop the blocks that follow a `return`, and renumber the others.
fn reachable(mut blocks: Vec<Block>) -> Vec<Block> {
    let mut numbers = vec![None; blocks.len()];
    let mut order = Vec::new();
    let mut stack = vec![0];
    while let Some(id) = stack.pop() {
        if numbers[id].is_none() {
            numbers[id] = Some(order.len());
            order.push(id);
            let targets = blocks[id].end.targets_mut().into_iter().map(|target| *target);
            stack.extend(targets.collect::<Vec<_>>().into_iter().rev());
        }
    }
    let mut kept = Vec::new();
    for id in order {
        let mut block = std::mem::take(&mut blocks[id]);
        for target in block.end.targets_mut() {
            *target = numbers[*target].expect("targets of reachable blocks are reachable");
        }
        kept.push(block);
    }
    kept
}

struct Lowering<'a> {
    env: &'a Env,
    variables: &'a [typed::Local],
    gives: &'a typed::Gives,
    /// The function gives a pointer.
    gives_mut: bool,
    /// The function gives values with `yield`, and nothing at its end.
    is_generator: bool,
    locals: Vec<LocalDef>,
    /// Borrowed parameters that are assigned to, and the variables that replace them.
    renamed: HashMap<LocalId, LocalId>,
    blocks: Vec<Block>,
    current: BlockId,
    result: LocalId,
    closures: Vec<Function>,
    /// Variables of the blocks around this point that keep their values until the end of those.
    kept: Vec<LocalId>,
    /// For each `Otherwise` around this, where its second part starts, and how many variables were kept before it.
    leaving: Vec<(BlockId, usize)>,
    /// The same for each `Loop` and what comes after it, with its type and where its value goes.
    loops: Vec<(BlockId, usize, Ty, Place)>,
    /// The same for the end of each `Round`.
    rounds: Vec<(BlockId, usize)>,
}

/// Whether evaluating an expression can change a place, or move it.
fn changes(env: &Env, expr: &Expr, place: &Expr) -> bool {
    let mut found = match &expr.kind {
        ExprKind::Access(AccessOp::Mut, target) | ExprKind::Assign(target, _) => disturbs(env, target, place),
        _ => false,
    };
    if let ExprKind::Closure(closure) = &expr.kind {
        let mut changed = closure.captures.iter().filter(|capture| capture.changes);
        found = changed.any(|capture| disturbs(env, &capture.place, place));
    }
    expr.children(&mut |child| found |= changes(env, child, place));
    found
}

/// Whether a place is not the same any more after changing another one. Fields next to each other do not matter, but what is on the
/// heap can be copied before something in it is changed. Then its other fields are somewhere else too.
fn disturbs(env: &Env, changed: &Expr, place: &Expr) -> bool {
    let (Some(changed_path), Some(path)) = (Path::of(changed), Path::of(place)) else {
        // Something that was just made.
        return false;
    };
    if changed_path.root != path.root {
        return false;
    }
    if changed_path.overlaps(&path) {
        return true;
    }
    // What both are a part of.
    let mut whole = changed.whole();
    while let Some(object) = whole {
        let is_shared = Path::of(object).map_or(true, |object| path.fields.starts_with(&object.fields));
        let is_direct = !matches!(object.kind, ExprKind::Index(..)) && match &object.ty {
            Ty::Named(id, _) => !env.is_recursive(*id),
            Ty::Tuple(_) => true,
            // Generic code does not know.
            _ => false,
        };
        if is_shared && !is_direct {
            return true;
        }
        whole = object.whole();
    }
    false
}

/// Whether a variable can stand for this place without another owner. Behind a `ref`, nothing
/// keeps the place itself from changing. Behind a type parameter, a field can have a more specific
/// type than the expression says, and would have to be converted.
fn can_be_borrowed(place: &Expr) -> bool {
    let is_direct = match &place.kind {
        ExprKind::Field(object, _) | ExprKind::Index(object, _) => {
            !matches!(object.ty, Ty::Param(_) | Ty::Hidden(..) | Ty::Held(..)) && can_be_borrowed(object)
        }
        _ => true,
    };
    // The variable itself can hold a `ref`, and get another one while its contents are used.
    is_direct && !matches!(place.ty, Ty::Held(..))
}

/// Without conversions that whoever uses the value does as well.
fn unconverted(expr: &Expr) -> &Expr {
    match &expr.kind {
        ExprKind::Coerce(inner) | ExprKind::Access(AccessOp::Give | AccessOp::Share | AccessOp::Ref, inner) => {
            unconverted(inner)
        }
        _ => expr,
    }
}

/// A list that is in a slice while a call changes that.
struct Taken {
    list: Place,
    part: Place,
    give_back: Callee,
}

/// Whether this is a `.share` of a place, which does not change with it.
fn is_share(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Access(AccessOp::Share, _) => true,
        ExprKind::Coerce(inner) | ExprKind::Access(AccessOp::Give | AccessOp::Ref, inner) => is_share(inner),
        _ => false,
    }
}

/// The place that an expression reads without a conversion.
fn unconverted_place(expr: &Expr) -> Option<&Expr> {
    root(expr).map(|_| expr)
}

fn root(expr: &Expr) -> Option<LocalId> {
    match &expr.kind {
        ExprKind::Local(id) => Some(*id),
        ExprKind::Field(object, _) | ExprKind::Index(object, _) => root(object),
        _ => None,
    }
}

impl<'a> Lowering<'a> {
    fn new_block(&mut self) -> BlockId {
        self.blocks.push(Block::default());
        self.blocks.len() - 1
    }

    /// Finish the current block. What follows is unreachable until another block is entered.
    fn end(&mut self, end: End) {
        self.blocks[self.current].end = end;
        self.current = self.new_block();
    }

    /// Finish the current block and continue in `next`.
    fn end_then(&mut self, end: End, next: BlockId) {
        self.blocks[self.current].end = end;
        self.current = next;
    }

    fn temporary(&mut self, ty: &Ty) -> Place {
        self.locals.push(LocalDef::new(ty.clone(), LocalKind::Owned));
        Place::local(self.locals.len() - 1)
    }

    fn assign(&mut self, target: Place, value: Value, span: &Span) {
        let statement = Statement::Assign { target, value, span: span.clone() };
        self.blocks[self.current].statements.push(statement);
    }

    /// A parameter that is assigned to needs a value of its own.
    fn own_changed_params(&mut self, expr: &Expr) {
        if let ExprKind::Assign(target, _) = &expr.kind {
            if let ExprKind::Local(id) = target.kind {
                if self.locals[id].kind == LocalKind::Borrowed && !self.renamed.contains_key(&id) {
                    let own = self.temporary(&self.locals[id].ty.clone());
                    self.renamed.insert(id, own.local);
                    let param = Operand::Place(Place::local(id), Mode::Copy);
                    self.assign(own, Value::Use(param), &expr.span);
                }
            }
        }
        expr.children(&mut |child| self.own_changed_params(child));
    }

    /// The value of an expression. A variable is read where the operand is used, so `later` are
    /// the expressions that are evaluated in between, or could change it during the call.
    fn operand(&mut self, expr: &Expr, mode: Mode, later: &[&Expr]) -> Operand {
        if let Some(constant) = constant(expr) {
            return constant;
        }
        let source = unconverted(expr);
        if root(source).is_some() {
            if !later.iter().any(|other| self.can_change(other, expr)) {
                return Operand::Place(self.place(source), mode);
            }
        }
        // An expression that never finishes still needs something to stand for its value.
        let ty = if expr.ty == Ty::Never { Ty::unit() } else { expr.ty.clone() };
        let target = self.temporary(&ty);
        self.store(expr, target.clone());
        Operand::Place(target, mode)
    }

    /// Whether a value that is read from a variable has to be read before `later` runs.
    fn can_change(&self, later: &Expr, value: &Expr) -> bool {
        let source = unconverted(value);
        // Nothing can change what is only borrowed, but this is independent of the variable that it comes from.
        let is_independent = || is_share(value) || copyable(self.env, source.ty.unheld());
        changes(self.env, later, source) || (self.changes_other(later, source) && is_independent())
    }

    /// Whether an expression changes something through another variable, that can be the same as this place. With `let q = v.mut`,
    /// both `q` and `v` stand for it.
    fn changes_other(&self, expr: &Expr, place: &Expr) -> bool {
        let is_other = |changed: &Expr| match (root(changed), root(place)) {
            (Some(changed), Some(place)) => changed != place && (self.is_alias(changed) || self.is_alias(place)),
            // Such as what a call lends.
            (None, _) => true,
            _ => false,
        };
        let mut found = match &expr.kind {
            ExprKind::Access(AccessOp::Mut, target) | ExprKind::Assign(target, _) => is_other(target),
            ExprKind::Closure(closure) => closure.captures.iter().any(|capture| capture.changes && is_other(&capture.place)),
            _ => false,
        };
        expr.children(&mut |child| found |= self.changes_other(child, place));
        found
    }

    /// Whether a variable can stand for a part of another one. Different parameters never do.
    fn is_alias(&self, id: LocalId) -> bool {
        let variable = &self.variables[id];
        !variable.is_param && (variable.holding != Holding::Own || self.env.is_borrowing(&variable.ty))
    }

    /// Operands of built-in operators, which need their exact type.
    fn exact(&mut self, expr: &Expr, later: &[&Expr]) -> Operand {
        if unconverted(expr).ty == expr.ty {
            return self.operand(expr, Mode::Borrow, later);
        }
        let target = self.temporary(&expr.ty);
        self.store(expr, target.clone());
        Operand::Place(target, Mode::Borrow)
    }

    /// The parts of a new value.
    fn parts<'e>(&mut self, exprs: impl Iterator<Item = &'e Expr>) -> Vec<Operand> {
        let exprs: Vec<&Expr> = exprs.collect();
        exprs
            .iter()
            .enumerate()
            .map(|(index, expr)| self.operand(expr, Mode::Copy, &exprs[index + 1..]))
            .collect()
    }

    /// From here on, a variable keeps its value until the end of its block, if anyone can notice when
    /// that is released. Where it is given away, `release` ends that.
    fn keep(&mut self, id: LocalId) {
        let variable = &self.variables[id];
        if !self.env.is_kept(&variable.ty) {
            return;
        }
        let id = self.renamed.get(&id).copied().unwrap_or(id);
        let local = &self.locals[id];
        // A part of a new value keeps that. Other variables that borrow do not own anything.
        let is_owner = match local.kind {
            LocalKind::Owned => true,
            LocalKind::Borrowed => local.needs.iter().any(|needed| *needed >= self.variables.len()),
            LocalKind::Pointer => false,
        };
        if is_owner {
            self.kept.push(id);
        }
    }

    /// The end of a block, where this many variables were kept before it. The last one goes first.
    fn end_kept(&mut self, outside: usize) {
        for id in self.kept.split_off(outside).into_iter().rev() {
            self.blocks[self.current].statements.push(Statement::Keep(id));
        }
    }

    /// Leave all blocks around this up to one that had only this many variables which are kept.
    fn jump(&mut self, to: BlockId, outside: usize) {
        let kept = self.kept.clone();
        self.end_kept(outside);
        self.kept = kept;
        self.end(End::Goto(to));
    }

    /// A generator has nothing more to give.
    fn done(&mut self, span: &Span) {
        if self.is_generator {
            self.assign(Place::local(self.result), Value::Variant(0, Vec::new()), span);
        }
    }

    /// Evaluate an expression and ignore its value.
    fn effect(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Literal(_) | ExprKind::Local(_) => {}
            _ => {
                self.operand(expr, Mode::Borrow, &[]);
            }
        }
    }

    /// For branches, whose values are not used when the whole has none.
    fn branch(&mut self, expr: &Expr, ty: &Ty, target: &Place) {
        if ty.is_unit() || *ty == Ty::Never {
            self.effect(expr);
        } else {
            self.store(expr, target.clone());
        }
    }

    /// The place that an expression names. Values without a place get a temporary one.
    fn place(&mut self, expr: &Expr) -> Place {
        if let Some(ids) = root(expr).and_then(|root| self.gives.get(&(expr.span.start, expr.span.end, root))) {
            // Whoever has something without a `Cleanup` does not decide when that of the whole is released.
            let is_cleaning = self.env.is_kept(&expr.ty) || expr.ty.any(&mut |ty| matches!(ty, Ty::Param(_)));
            for id in ids.iter().filter(|_| is_cleaning) {
                let id = self.renamed.get(id).copied().unwrap_or(*id);
                self.blocks[self.current].statements.push(Statement::Give(id));
            }
        }
        match &expr.kind {
            ExprKind::Local(id) => Place::local(self.renamed.get(id).copied().unwrap_or(*id)),
            ExprKind::Field(object, name) => {
                let step = match object.ty.unheld() {
                    // Only in what is written once for all tuples.
                    Ty::Tuple(_) => Step::Item(name.parse().expect("the values of a tuple are named by position")),
                    _ => Step::Field(name.clone()),
                };
                self.place(object).then(step)
            }
            ExprKind::Index(object, index) => {
                let object = self.place(object);
                // The variables in it may change before the place is used.
                let index = constant(index).unwrap_or_else(|| {
                    let value = self.temporary(&index.ty);
                    self.store(index, value.clone());
                    Operand::Place(value, Mode::Borrow)
                });
                object.then(Step::Element(Box::new(index), expr.span.clone()))
            }
            ExprKind::Access(_, inner) => self.place(inner),
            ExprKind::Call(..) if self.is_mut_call(expr) => {
                let pointer = self.temporary(&expr.ty);
                self.point(pointer.local, expr);
                pointer
            }
            _ => {
                let target = self.temporary(&expr.ty);
                self.store(expr, target.clone());
                target
            }
        }
    }

    /// Whether a call gives a pointer instead of a value.
    fn is_mut_call(&self, expr: &Expr) -> bool {
        expr.gives_mut(self.env)
    }

    /// Make a variable point at `x.mut`, or at what a call gives.
    fn point(&mut self, id: LocalId, expr: &Expr) {
        let value = match &expr.kind {
            ExprKind::Access(AccessOp::Mut, place) => Value::Address(self.place(place)),
            _ => self.call_value(expr),
        };
        // A call can give a pointer into anything that it can change.
        self.locals[id].kind = LocalKind::Pointer;
        self.locals[id].needs = value.parts().1.iter().map(|place| place.local).collect();
        self.assign(Place::local(id), value, &expr.span);
    }

    /// Make a variable stand for a place, without another owner.
    fn borrow(&mut self, id: LocalId, place: Place, span: &Span) {
        self.locals[id].kind = LocalKind::Borrowed;
        self.locals[id].needs = vec![place.local];
        self.locals[id].is_lent = self.locals[place.local].is_lent;
        self.assign(Place::local(id), Value::Use(Operand::Place(place, Mode::Borrow)), span);
    }

    /// The variables that a function which this expression gives can change.
    fn changed_by(&self, expr: &Expr, found: &mut Vec<LocalId>) {
        match &expr.kind {
            ExprKind::Local(id) if expr.ty.is_changing() => found.push(*id),
            ExprKind::Closure(closure) => {
                let changed = closure.captures.iter().filter(|capture| capture.changes);
                let roots = changed.filter_map(|capture| root(&capture.place));
                found.extend(roots.map(|id| self.renamed.get(&id).copied().unwrap_or(id)));
            }
            _ => expr.children(&mut |child| self.changed_by(child, found)),
        }
    }

    /// Whether this is a function that somebody else has, and that nobody can keep.
    fn is_lent(&self, place: &Expr) -> bool {
        matches!(unconverted(place).kind, ExprKind::Local(id) if self.locals[id].is_lent)
    }

    /// Evaluate an expression and store its value.
    fn store(&mut self, expr: &Expr, target: Place) {
        let span = &expr.span;
        if let ExprKind::Closure(closure) = &unconverted(expr).kind {
            // What it has borrowed has to be there for as long as somebody has it, and it can only be lent itself.
            let lent = closure.captures.iter().filter(|capture| !capture.changes && self.is_lent(&capture.place));
            let needed: Vec<_> = lent.filter_map(|capture| root(&capture.place)).collect();
            if !needed.is_empty() {
                self.locals[target.local].is_lent = true;
                self.locals[target.local].needs.extend(needed);
            }
        }
        if expr.ty.is_changing() && target.local != self.result {
            // What it changes must be there for as long as it can be called.
            let mut needed = Vec::new();
            self.changed_by(expr, &mut needed);
            self.locals[target.local].needs.extend(needed);
        }
        if self.gives_mut && target.local == self.result {
            match &expr.kind {
                ExprKind::Access(AccessOp::Mut, place) => {
                    let place = self.place(place);
                    return self.assign(target, Value::Address(place), span);
                }
                ExprKind::Call(..) => {
                    let value = self.call_value(expr);
                    return self.assign(target, value, span);
                }
                // The others have such expressions at their ends.
                _ => {}
            }
        } else if self.is_mut_call(expr) {
            let place = self.place(expr);
            return self.assign(target, Value::Use(Operand::Place(place, Mode::Copy)), span);
        }
        if let Some(constant) = constant(expr) {
            return self.assign(target, Value::Use(constant), span);
        }
        match &expr.kind {
            ExprKind::Literal(_) => unreachable!("literals are constants"),
            ExprKind::Builtin | ExprKind::Fixed(..) | ExprKind::Fields(_) | ExprKind::Variants(_) | ExprKind::TypeName(_) | ExprKind::Default(_) | ExprKind::PerField { .. } | ExprKind::Build { .. } | ExprKind::Error => unreachable!("{:?}", expr),
            ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..) => {
                let place = self.place(expr);
                self.assign(target, Value::Use(Operand::Place(place, Mode::Copy)), span);
            }
            ExprKind::Access(_, inner) => self.store(inner, target),
            ExprKind::Const(id) => self.assign(target, Value::Const(*id), span),
            ExprKind::Size(size) => self.assign(target, Value::Size(size.clone()), span),
            ExprKind::Func(id, args) => {
                self.assign(target, Value::Func(*id, args.clone()), span)
            }
            ExprKind::Closure(closure) => {
                let capture = |capture: &typed::Capture| match capture.changes {
                    true => Argument::Mut(self.place(&capture.place)),
                    false if self.is_lent(&capture.place) => Argument::Value(Operand::Place(self.place(&capture.place), Mode::Borrow)),
                    false => Argument::Value(self.operand(&capture.place, Mode::Copy, &[])),
                };
                let captures = closure.captures.iter().map(capture).collect();
                let lent: Vec<_> = closure.captures.iter().filter(|capture| !capture.changes && self.is_lent(&capture.place)).collect();
                let lent = lent.into_iter().map(|capture| capture.id).collect();
                self.closures.push(lower_closure(self.env, closure, lent));
                self.assign(target, Value::Closure(self.closures.len() - 1, captures), span);
            }
            ExprKind::Tuple(items) => {
                let items = self.parts(items.iter());
                self.assign(target, Value::Tuple(items), span);
            }
            ExprKind::List(items) => {
                let items = self.parts(items.iter());
                self.assign(target, Value::List(items), span);
            }
            ExprKind::Convert(inner) => {
                let inner = self.exact(inner, &[]);
                self.assign(target, Value::Convert(inner), span);
            }
            ExprKind::Record(fields) => {
                let values = self.parts(fields.iter().map(|(_, value)| value));
                let fields = fields.iter().map(|(name, _)| name.clone()).zip(values).collect();
                self.assign(target, Value::Record(fields), span);
            }
            ExprKind::Variant(index, values) => {
                let values = self.parts(values.iter());
                self.assign(target, Value::Variant(*index, values), span);
            }
            ExprKind::Dyn(inner) => {
                let value = self.operand(inner, Mode::Copy, &[]);
                let callee = Callee::Dyn(expr.ty.clone(), inner.ty.clone());
                self.assign(target, Value::Call(callee, vec![Argument::Value(value)]), span);
            }
            ExprKind::OneOf(inner) => {
                let value = self.operand(inner, Mode::Copy, &[]);
                self.assign(target, Value::OneOf(inner.ty.clone(), value), span);
            }
            ExprKind::Name(inner) | ExprKind::Coerce(inner) => {
                let value = self.operand(inner, Mode::Copy, &[]);
                self.assign(target, Value::Use(value), span);
            }
            ExprKind::Unary(op, inner) => {
                let inner = self.exact(inner, &[]);
                let value = match op {
                    UnaryOp::Neg => Value::Negate(inner),
                    UnaryOp::Not => Value::Not(inner),
                };
                self.assign(target, value, span);
            }
            ExprKind::Binary(left, op @ (BinaryOp::And | BinaryOp::Or), right) => {
                // Not the target itself, which may be the result and is never read.
                let both = self.temporary(&expr.ty);
                self.store(left, both.clone());
                let (more, done) = (self.new_block(), self.new_block());
                let left = Operand::Place(both.clone(), Mode::Borrow);
                let end = match op {
                    BinaryOp::And => End::Branch(left, more, done),
                    _ => End::Branch(left, done, more),
                };
                self.end_then(end, more);
                self.store(right, both.clone());
                self.end_then(End::Goto(done), done);
                self.assign(target, Value::Use(Operand::Place(both, Mode::Copy)), span);
            }
            ExprKind::Binary(left, op, right) => {
                let (number, left) = (&left.ty, self.exact(left, &[&**right]));
                let mut operand = self.exact(right, &[]);
                // How far something is shifted is always an `i32`, and here, both have the same type.
                if matches!(op, BinaryOp::ShiftLeft | BinaryOp::ShiftRight) && right.ty != *number {
                    let count = self.temporary(number);
                    self.assign(count.clone(), Value::Count(operand), span);
                    operand = Operand::Place(count, Mode::Copy);
                }
                self.assign(target, Value::Binary(left, *op, operand), span);
            }
            ExprKind::Call(..) if expr.ty == Ty::Never => {
                let value = self.call_value(expr);
                let nothing = self.temporary(&Ty::unit());
                self.assign(nothing, value, span);
                self.end(End::Unreachable);
            }
            ExprKind::Call(..) => {
                let value = self.call_value(expr);
                self.assign(target, value, span);
            }
            ExprKind::Block(items) => {
                let has_value = !expr.ty.is_unit() && expr.ty != Ty::Never;
                let outside = self.kept.len();
                for (index, item) in items.iter().enumerate() {
                    if has_value && index + 1 == items.len() {
                        self.store(item, target.clone());
                    } else {
                        self.effect(item);
                    }
                    declared(item).into_iter().for_each(|id| self.keep(id));
                }
                self.end_kept(outside);
            }
            ExprKind::Let(id, value) => {
                // `let x = x + 1` makes a new variable, so the value never reads the target.
                let source = unconverted_place(value);
                match self.variables[*id].holding {
                    Holding::Pointer => self.point(*id, value),
                    Holding::Borrow if source.map_or(false, can_be_borrowed) => {
                        let place = self.place(value);
                        self.borrow(*id, place, span);
                    }
                    // Another name for a function that changes variables, which nobody can have twice.
                    _ if (value.ty.is_changing() || self.is_lent(value)) && source.map_or(false, |source| matches!(source.kind, ExprKind::Local(_))) => {
                        let place = self.place(value);
                        self.borrow(*id, place, span);
                    }
                    _ => self.store(value, Place::local(*id)),
                }
            }
            ExprKind::Destructure(pattern, value, otherwise) => {
                let exact = unconverted_place(value).map_or(false, can_be_borrowed);
                // In `let _ = x.give`, nothing else would use the value, and `x` would release it after its last use before that.
                if matches!((pattern, &value.kind), (Pattern::Any, ExprKind::Access(AccessOp::Give, _))) {
                    let nobody = self.temporary(&value.ty);
                    self.store(value, nobody);
                    return;
                }
                let value = self.place(unconverted(value));
                if let Some(otherwise) = otherwise {
                    let (no, fits) = (self.new_block(), self.new_block());
                    self.test(pattern, &value, no);
                    self.end_then(End::Goto(fits), no);
                    self.effect(otherwise);
                    self.end_then(End::Unreachable, fits);
                }
                self.bind(pattern, &value, span, exact);
            }
            ExprKind::Assign(variable, value) => {
                // Finish the new value before the old one is released, which it may be made from.
                let new = self.temporary(&variable.ty);
                self.store(value, new.clone());
                let variable = self.place(variable);
                let is_whole = variable.path.is_empty();
                if is_whole && self.kept.contains(&variable.local) {
                    // The old value stays until now.
                    self.blocks[self.current].statements.push(Statement::Keep(variable.local));
                }
                if !is_whole || self.locals[variable.local].kind == LocalKind::Pointer {
                    self.blocks[self.current].statements.push(Statement::Release(variable.clone()));
                }
                self.assign(variable, Value::Use(Operand::Place(new, Mode::Copy)), span);
            }
            ExprKind::Yield(value) => {
                let value = self.operand(value, Mode::Copy, &[]);
                self.assign(Place::local(self.result), Value::Variant(1, vec![value]), span);
                let next = self.new_block();
                self.end_then(End::Yield(next), next);
            }
            ExprKind::Return(value) => {
                if let Some(value) = value {
                    self.store(value, Place::local(self.result));
                }
                let kept = self.kept.clone();
                self.end_kept(0);
                self.kept = kept;
                self.done(span);
                self.end(End::Return);
            }
            ExprKind::If(condition, then, otherwise) => {
                let condition = self.operand(condition, Mode::Borrow, &[]);
                let (yes, no, done) = (self.new_block(), self.new_block(), self.new_block());
                self.end_then(End::Branch(condition, yes, no), yes);
                self.branch(then, &expr.ty, &target);
                self.end_then(End::Goto(done), no);
                if let Some(otherwise) = otherwise {
                    self.branch(otherwise, &expr.ty, &target);
                }
                self.end_then(End::Goto(done), done);
            }
            ExprKind::Otherwise(first, second) => {
                let (no, done) = (self.new_block(), self.new_block());
                self.leaving.push((no, self.kept.len()));
                self.branch(first, &expr.ty, &target);
                self.leaving.pop();
                self.end_then(End::Goto(done), no);
                self.branch(second, &expr.ty, &target);
                self.end_then(End::Goto(done), done);
            }
            ExprKind::Leave => {
                let (no, outside) = *self.leaving.last().expect("there is an `Otherwise` around this");
                self.jump(no, outside);
            }
            ExprKind::Loop(loop_, otherwise) => {
                let done = self.new_block();
                self.loops.push((done, self.kept.len(), expr.ty.clone(), target.clone()));
                self.effect(loop_);
                self.loops.pop();
                if let Some(otherwise) = otherwise {
                    self.branch(otherwise, &expr.ty, &target);
                }
                if loop_.ty == Ty::Never {
                    // Only a `break` leads out of this, so there is no value here. What the blocks around it keep stays until then.
                    let from = self.current;
                    self.jump(done, 0);
                    self.blocks[from].end = End::Unreachable;
                }
                self.end_then(End::Goto(done), done);
            }
            ExprKind::Break(value) => {
                let (done, outside, ty, target) = self.loops.last().expect("there is a loop around this").clone();
                if let Some(value) = value {
                    self.branch(value, &ty, &target);
                }
                self.jump(done, outside);
            }
            ExprKind::Round(body) => {
                let end = self.new_block();
                self.rounds.push((end, self.kept.len()));
                self.effect(body);
                self.rounds.pop();
                self.end_then(End::Goto(end), end);
            }
            ExprKind::Continue => {
                let (end, outside) = *self.rounds.last().expect("there is a loop around this");
                self.jump(end, outside);
            }
            // An endless loop has an end here as well. What the block keeps until its end stays that long.
            ExprKind::While(condition, body) => {
                let (start, again, done) = (self.new_block(), self.new_block(), self.new_block());
                self.end_then(End::Goto(start), start);
                let condition = self.operand(condition, Mode::Borrow, &[]);
                self.end_then(End::Branch(condition, again, done), again);
                self.effect(body);
                self.end_then(End::Goto(start), done);
            }
            ExprKind::For(id, values, body) => self.for_(*id, values, body, span),
            ExprKind::Match(value, arms) => {
                // The variables of a pattern are set before its arm can change the value.
                let exact = unconverted_place(value).map_or(false, can_be_borrowed);
                let value = self.place(unconverted(value));
                let done = self.new_block();
                for (pattern, body) in arms {
                    let next = self.new_block();
                    self.test(pattern, &value, next);
                    self.bind(pattern, &value, span, exact);
                    let outside = self.kept.len();
                    let mut variables = Vec::new();
                    bound(pattern, &mut variables);
                    variables.into_iter().for_each(|id| self.keep(id));
                    self.branch(body, &expr.ty, &target);
                    self.end_kept(outside);
                    self.end_then(End::Goto(done), next);
                }
                // The arms cover every value.
                self.end_then(End::Unreachable, done);
            }
        }
    }

    fn call_value(&mut self, expr: &Expr) -> Value {
        let ExprKind::Call(callee, args) = &expr.kind else { unreachable!("{:?}", expr) };
        let env = self.env;
        let all: Vec<&Expr> = args.iter().map(|(_, arg)| arg).collect();
        let (callee, passed): (Callee, Vec<Passing>) = match callee {
            typed::Callee::Func(id, type_args) => {
                let func = env.func(*id);
                let passed = func.params.iter().map(passing).collect();
                (Callee::Func(*id, type_args.clone()), passed)
            }
            typed::Callee::TraitMember { trait_, member, ty } => {
                let params = &env.trait_(trait_.id).members[*member].params;
                let callee = Callee::Member { trait_: trait_.clone(), member: *member, ty: ty.clone() };
                (callee, params.iter().map(passing).collect())
            }
            typed::Callee::Value(function) => {
                let passed = function.ty.function_params().iter().map(value_passing).collect();
                // One that changes variables is never replaced, and cannot be copied.
                let later = if function.ty.is_changing() { &[][..] } else { &all[..] };
                let value = self.operand(function, Mode::Borrow, later);
                (Callee::Value(value), passed)
            }
        };
        let (lent, others): (Vec<_>, Vec<_>) = args.iter().partition(|(index, arg)| passed[*index] == Passing::Mut && arg.is_lent(env));
        let mut taken = Vec::new();
        // Evaluated in the order they are written, except for what another call lends, and passed in the order of the parameters.
        let mut args: Vec<_> = others
            .into_iter()
            .chain(lent)
            .map(|(index, arg)| match passed[*index] {
                Passing::Mut if arg.is_lent_part(env) => (*index, Argument::Mut(self.take_part(arg, &mut taken))),
                Passing::Mut => (*index, Argument::Mut(self.place(arg))),
                Passing::Own => (*index, Argument::Value(self.operand(arg, Mode::Copy, &all))),
                _ => (*index, Argument::Value(self.operand(arg, Mode::Borrow, &all))),
            })
            .collect();
        args.sort_by_key(|(index, _)| *index);
        let args = args.into_iter().map(|(_, arg)| arg).collect();
        let call = Value::Call(callee, args);
        if taken.is_empty() {
            return call;
        }
        let ty = if expr.ty == Ty::Never { Ty::unit() } else { expr.ty.clone() };
        let result = self.temporary(&ty);
        self.assign(result.clone(), call, &expr.span);
        for Taken { list, part, give_back } in taken.into_iter().rev() {
            let nothing = self.temporary(&Ty::unit());
            let args = vec![Argument::Mut(list), Argument::Value(Operand::Place(part, Mode::Copy))];
            self.assign(nothing, Value::Call(give_back, args), &expr.span);
        }
        Value::Use(Operand::Place(result, Mode::Copy))
    }

    /// For `list[a..b].mut`, the list moves into a slice, which is changed and then moved back. Nobody can look at the list in between, as it is borrowed.
    fn take_part(&mut self, part: &Expr, taken: &mut Vec<Taken>) -> Place {
        let ExprKind::Call(typed::Callee::Func(id, type_args), args) = &part.kind else { unreachable!("{:?}", part) };
        // These can still look at the list.
        let mut all = Vec::new();
        for (_, arg) in &args[1..] {
            let value = self.temporary(&arg.ty);
            self.store(arg, value.clone());
            all.push(Argument::Value(Operand::Place(value, Mode::Borrow)));
        }
        let place = match args[0].1.is_lent_part(self.env) {
            true => self.take_part(&args[0].1, taken),
            false => self.place(&args[0].1),
        };
        let list = self.temporary(&args[0].1.ty);
        self.locals[list.local].kind = LocalKind::Pointer;
        self.locals[list.local].needs = vec![place.local];
        self.assign(list.clone(), Value::Address(place), &part.span);
        let method = |name: &str| {
            let (head, _) = self.env.methods.iter().find(|(_, other)| *other == id).expect("it is a method");
            Callee::Func(self.env.methods[&(head.0.clone(), name.to_string())], type_args.clone())
        };
        let name = if self.env.func(*id).name == "mutPartOf" { "takePart" } else { "takeRest" };
        let (take, give_back) = (method(name), method("giveBack"));
        all.insert(0, Argument::Mut(list.clone()));
        let slice = self.temporary(part.ty.unheld());
        self.assign(slice.clone(), Value::Call(take, all), &part.span);
        taken.push(Taken { list, part: slice.clone(), give_back });
        slice
    }

    /// Go to `otherwise` if the value does not match.
    fn test(&mut self, pattern: &Pattern, value: &Place, otherwise: BlockId) {
        if let Pattern::Held(_, inner) = pattern {
            self.test(inner, value, otherwise);
        }
        if let Pattern::Or(patterns) = pattern {
            let matched = self.new_block();
            for (index, pattern) in patterns.iter().enumerate() {
                let is_last = index + 1 == patterns.len();
                let next = if is_last { matched } else { self.new_block() };
                self.test(pattern, value, if is_last { otherwise } else { next });
                self.end_then(End::Goto(matched), next);
            }
        }
        if let Pattern::Is(literal) = pattern {
            // The type of the value can be based on the one of the literal.
            let Place { local: value_, .. } = self.temporary(&literal.ty);
            self.borrow(value_, value.clone(), &literal.span);
            let same = self.temporary(&Ty::Prim(Prim::Bool));
            let read = |id: LocalId| Operand::Place(Place::local(id), Mode::Borrow);
            let expected = constant(literal).expect("a literal is a constant");
            self.assign(same.clone(), Value::Binary(read(value_), BinaryOp::Eq, expected), &literal.span);
            let matched = self.new_block();
            self.end_then(End::Branch(read(same.local), matched, otherwise), matched);
        }
        if let Pattern::Tuple(values) = pattern {
            for (position, pattern) in values.iter().enumerate() {
                self.test(pattern, &value.clone().then(Step::Item(position)), otherwise);
            }
        }
        if let Pattern::Fields { fields, .. } = pattern {
            for (name, pattern) in fields {
                self.test(pattern, &value.clone().then(Step::Field(name.clone())), otherwise);
            }
        }
        if let Pattern::Several { part, inner, .. } = pattern {
            let matched = self.new_block();
            for ty in part.members() {
                let next = self.new_block();
                self.end_then(End::IsType(value.clone(), ty.clone(), matched, next), next);
            }
            self.end_then(End::Goto(otherwise), matched);
            self.test(inner, &value.clone().then(Step::As(part.clone())), otherwise);
            return;
        }
        if let Pattern::Variant { of: Cases::Union(types), index, values } = pattern {
            let matched = self.new_block();
            let ty = &types[*index];
            self.end_then(End::IsType(value.clone(), ty.clone(), matched, otherwise), matched);
            self.test(&values[0], &value.clone().then(Step::As(ty.clone())), otherwise);
            return;
        }
        if let Pattern::Variant { index, values, .. } = pattern {
            let matched = self.new_block();
            self.end_then(End::IsVariant(value.clone(), *index, matched, otherwise), matched);
            for (position, pattern) in values.iter().enumerate() {
                self.test(pattern, &value.clone().then(Step::Value(*index, position)), otherwise);
            }
        }
    }

    /// `exact` if the value is a variable that can be borrowed from.
    fn bind(&mut self, pattern: &Pattern, value: &Place, span: &Span, exact: bool) {
        match pattern {
            Pattern::Each { .. } => unreachable!("{:?}", pattern),
            Pattern::Any | Pattern::Is(_) | Pattern::Or(_) => {}
            Pattern::Bind(id) if self.variables[*id].holding == Holding::Pointer => {
                self.locals[*id].kind = LocalKind::Pointer;
                self.locals[*id].needs = vec![value.local];
                self.assign(Place::local(*id), Value::Address(value.clone()), span);
            }
            Pattern::Bind(id) if exact && self.variables[*id].holding == Holding::Borrow => {
                self.borrow(*id, value.clone(), span);
            }
            Pattern::Bind(id) => {
                let value = Value::Use(Operand::Place(value.clone(), Mode::Copy));
                self.assign(Place::local(*id), value, span);
            }
            Pattern::Part(ty, inner) | Pattern::Several { part: ty, inner, .. } => {
                self.bind(inner, &value.clone().then(Step::As(ty.clone())), span, exact);
            }
            // What it came from may get another `ref` while this is used.
            Pattern::Held(_, inner) => self.bind(inner, value, span, false),
            Pattern::Tuple(values) => {
                for (position, pattern) in values.iter().enumerate() {
                    self.bind(pattern, &value.clone().then(Step::Item(position)), span, exact);
                }
            }
            Pattern::Fields { fields, .. } => {
                for (name, pattern) in fields {
                    self.bind(pattern, &value.clone().then(Step::Field(name.clone())), span, exact);
                }
            }
            Pattern::Variant { of: Cases::Union(types), index, values } => {
                self.bind(&values[0], &value.clone().then(Step::As(types[*index].clone())), span, exact);
            }
            Pattern::Variant { index, values, .. } => {
                for (position, pattern) in values.iter().enumerate() {
                    let part = value.clone().then(Step::Value(*index, position));
                    self.bind(pattern, &part, span, exact);
                }
            }
        }
    }

    fn for_(&mut self, id: LocalId, values: &Expr, body: &Expr, span: &Span) {
        let i32_ = Ty::Prim(Prim::Int(32, true));
        let is_range = Infer::new(self.env, &[]).element(&values.ty).is_none();
        let exact = match &values.kind {
            ExprKind::Access(AccessOp::Mut, _) => false,
            _ => unconverted_place(values).map_or(false, can_be_borrowed),
        };
        let source = unconverted(values);
        let place = if is_share(values) && self.can_change(body, values) {
            // The loop goes through what it had before. One more owner is enough for that.
            let own = self.temporary(&source.ty);
            self.store(source, own.clone());
            own
        } else {
            self.place(source)
        };
        // The body can change its variable without affecting the loop.
        let (next, end) = (self.temporary(&i32_), self.temporary(&i32_));
        let read = |place: &Place| Operand::Place(place.clone(), Mode::Borrow);
        let zero = Operand::Constant(Constant::Int(0), i32_.clone());
        let start = match is_range {
            true => read(&place.clone().then(Step::Field("start".to_string()))),
            false => zero,
        };
        self.assign(next.clone(), Value::Use(start), span);
        if is_range {
            let last = read(&place.clone().then(Step::Field("end".to_string())));
            self.assign(end.clone(), Value::Use(last), span);
        }
        let more = self.temporary(&Ty::Prim(Prim::Bool));

        let (start, again, done) = (self.new_block(), self.new_block(), self.new_block());
        self.end_then(End::Goto(start), start);
        if !is_range {
            self.assign(end.clone(), Value::Length(read(&place)), span);
        }
        let compare = Value::Binary(read(&next), BinaryOp::Less, read(&end));
        self.assign(more.clone(), compare, span);
        self.end_then(End::Branch(read(&more), again, done), again);
        if is_range {
            self.assign(Place::local(id), Value::Use(read(&next)), span);
        } else {
            let element = place.then(Step::Element(Box::new(read(&next)), span.clone()));
            self.bind(&Pattern::Bind(id), &element, span, exact);
        }
        // Cannot overflow, because `next` is less than `end`.
        let one = Operand::Constant(Constant::Int(1), i32_);
        self.assign(next.clone(), Value::Binary(read(&next), BinaryOp::Add, one), span);
        let outside = self.kept.len();
        self.keep(id);
        self.effect(body);
        self.end_kept(outside);
        self.end_then(End::Goto(start), done);
    }
}

fn constant(expr: &Expr) -> Option<Operand> {
    let (literal, negative) = match &expr.kind {
        ExprKind::Literal(literal) => (literal, false),
        // `-128` fits in an `i8`, although `128` does not.
        ExprKind::Unary(UnaryOp::Neg, inner) => match &inner.kind {
            ExprKind::Literal(literal) => (literal, true),
            _ => return None,
        },
        _ => return None,
    };
    let is_float = matches!(expr.ty, Ty::Prim(Prim::Float(_)));
    let sign = if negative { -1.0 } else { 1.0 };
    let constant = match literal {
        Literal::Nat(value) if is_float => Constant::Float(*value as f64 * sign),
        Literal::Nat(value) => Constant::Int(*value as i128 * if negative { -1 } else { 1 }),
        Literal::Real(value) => Constant::Float(value * sign),
        Literal::Bool(value) => Constant::Bool(*value),
        Literal::Char(value) => Constant::Char(*value),
        Literal::Str(value) => Constant::Str(value.clone()),
    };
    Some(Operand::Constant(constant, expr.ty.clone()))
}
