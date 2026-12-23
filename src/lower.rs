//! Turns a typed tree into a control-flow graph.

use crate::ast::{AccessOp, BinaryOp, Literal, UnaryOp};
use crate::checker::permissions::is_mut;
use crate::checker::typed::{self, Expr, ExprKind, Pattern};
use crate::checker::types::*;
use crate::diagnostics::Span;
use crate::ir::*;

/// `params` are empty for a constant, which is like a function without parameters.
pub fn lower(params: &[ParamDef], result: &Ty, body: &typed::Body) -> Function {
    let mut locals: Vec<LocalDef> = body
        .locals
        .iter()
        .map(|local| LocalDef { ty: local.ty.clone(), by_pointer: false })
        .collect();
    for (local, param) in locals.iter_mut().zip(params) {
        local.by_pointer = is_mut(param);
    }
    // The result comes last, which is known when all temporaries are. Until then it is this.
    const RESULT: LocalId = usize::MAX;
    let mut lowering =
        Lowering { locals, blocks: vec![Block::default()], current: 0, result: RESULT };
    let builtin = matches!(body.value.kind, ExprKind::Builtin);
    if !builtin {
        lowering.store(&body.value, Place::local(RESULT));
        lowering.end(End::Return);
    }
    let Lowering { mut locals, blocks, .. } = lowering;
    let result_id = locals.len();
    locals.push(LocalDef { ty: result.clone(), by_pointer: false });
    let mut blocks = if builtin { Vec::new() } else { reachable(blocks) };
    for block in &mut blocks {
        for statement in &mut block.statements {
            // Nothing reads the result, so it only appears as a target.
            if statement.target.local == RESULT {
                statement.target.local = result_id;
            }
        }
    }
    Function { locals, params: params.len(), blocks, builtin }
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

struct Lowering {
    locals: Vec<LocalDef>,
    blocks: Vec<Block>,
    current: BlockId,
    result: LocalId,
}

impl Lowering {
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
        self.locals.push(LocalDef { ty: ty.clone(), by_pointer: false });
        Place::local(self.locals.len() - 1)
    }

    fn assign(&mut self, target: Place, value: Value, span: &Span) {
        let statement = Statement { target, value, span: span.clone() };
        self.blocks[self.current].statements.push(statement);
    }

    /// The value of an expression, as it is now. Later changes to variables do not affect it.
    fn operand(&mut self, expr: &Expr) -> Operand {
        if let Some(constant) = constant(expr) {
            return constant;
        }
        // An expression that never finishes still needs something to stand for its value.
        let ty = if expr.ty == Ty::Never { Ty::unit() } else { expr.ty.clone() };
        let target = self.temporary(&ty);
        self.store(expr, target.clone());
        Operand::Place(target)
    }

    fn operands(&mut self, exprs: &[Expr]) -> Vec<Operand> {
        exprs.iter().map(|expr| self.operand(expr)).collect()
    }

    /// Evaluate an expression and ignore its value.
    fn effect(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Literal(_) | ExprKind::Local(_) => {}
            _ => {
                self.operand(expr);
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
        match &expr.kind {
            ExprKind::Local(id) => Place::local(*id),
            ExprKind::Field(object, name) => self.place(object).then(Step::Field(name.clone())),
            ExprKind::Access(_, inner) => self.place(inner),
            _ => {
                let target = self.temporary(&expr.ty);
                self.store(expr, target.clone());
                target
            }
        }
    }

    /// Evaluate an expression and store its value.
    fn store(&mut self, expr: &Expr, target: Place) {
        let span = &expr.span;
        if let Some(constant) = constant(expr) {
            return self.assign(target, Value::Use(constant), span);
        }
        match &expr.kind {
            ExprKind::Literal(_) => unreachable!("literals are constants"),
            ExprKind::Builtin | ExprKind::Error => unreachable!("{:?}", expr),
            ExprKind::Local(_) | ExprKind::Field(..) => {
                let place = self.place(expr);
                self.assign(target, Value::Use(Operand::Place(place)), span);
            }
            ExprKind::Access(_, inner) => self.store(inner, target),
            ExprKind::Const(id) => self.assign(target, Value::Const(*id), span),
            ExprKind::Func(id, args) => {
                self.assign(target, Value::Func(*id, args.clone()), span)
            }
            ExprKind::Tuple(items) => {
                let items = self.operands(items);
                self.assign(target, Value::Tuple(items), span);
            }
            ExprKind::Record(fields) => {
                let fields = fields
                    .iter()
                    .map(|(name, value)| (name.clone(), self.operand(value)))
                    .collect();
                self.assign(target, Value::Record(fields), span);
            }
            ExprKind::Variant(index, values) => {
                let values = self.operands(values);
                self.assign(target, Value::Variant(*index, values), span);
            }
            ExprKind::Name(inner) => {
                let value = self.operand(inner);
                self.assign(target, Value::Use(value), span);
            }
            ExprKind::Coerce(inner) => {
                let value = match inner.kind {
                    ExprKind::Local(_) | ExprKind::Field(..) => Operand::Place(self.place(inner)),
                    _ => self.operand(inner),
                };
                self.assign(target, Value::Use(value), span);
            }
            ExprKind::Unary(op, inner) => {
                let inner = self.operand(inner);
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
                let left = Operand::Place(both.clone());
                let end = match op {
                    BinaryOp::And => End::Branch(left, more, done),
                    _ => End::Branch(left, done, more),
                };
                self.end_then(end, more);
                self.store(right, both.clone());
                self.end_then(End::Goto(done), done);
                self.assign(target, Value::Use(Operand::Place(both)), span);
            }
            ExprKind::Binary(left, op, right) => {
                let left = self.operand(left);
                let right = self.operand(right);
                self.assign(target, Value::Binary(left, *op, right), span);
            }
            ExprKind::Call(callee, args) => {
                let callee = match callee {
                    typed::Callee::Func(id, args) => Callee::Func(*id, args.clone()),
                    typed::Callee::TraitMember { trait_, member, ty } => {
                        Callee::Member { trait_: *trait_, member: *member, ty: ty.clone() }
                    }
                    typed::Callee::Value(function) => Callee::Value(self.operand(function)),
                };
                // Evaluated in the order they are written, passed in the order of the parameters.
                let mut args: Vec<_> = args
                    .iter()
                    .map(|(index, arg)| match &arg.kind {
                        ExprKind::Access(AccessOp::Mut, place) => {
                            (*index, Argument::Mut(self.place(place)))
                        }
                        _ => (*index, Argument::Value(self.operand(arg))),
                    })
                    .collect();
                args.sort_by_key(|(index, _)| *index);
                let args = args.into_iter().map(|(_, arg)| arg).collect();
                self.assign(target, Value::Call(callee, args), span);
            }
            ExprKind::Block(items) => {
                let has_value = !expr.ty.is_unit() && expr.ty != Ty::Never;
                for (index, item) in items.iter().enumerate() {
                    if has_value && index + 1 == items.len() {
                        self.store(item, target.clone());
                    } else {
                        self.effect(item);
                    }
                }
            }
            ExprKind::Let(id, value) => {
                // `let x = x + 1` makes a new variable, so the value never reads the target.
                self.store(value, Place::local(*id));
            }
            ExprKind::Assign(variable, value) => {
                let value = self.operand(value);
                let variable = self.place(variable);
                self.assign(variable, Value::Use(value), span);
            }
            ExprKind::Return(value) => {
                if let Some(value) = value {
                    self.store(value, Place::local(self.result));
                }
                self.end(End::Return);
            }
            ExprKind::If(condition, then, otherwise) => {
                let condition = self.operand(condition);
                let (yes, no, done) = (self.new_block(), self.new_block(), self.new_block());
                self.end_then(End::Branch(condition, yes, no), yes);
                self.branch(then, &expr.ty, &target);
                self.end_then(End::Goto(done), no);
                if let Some(otherwise) = otherwise {
                    self.branch(otherwise, &expr.ty, &target);
                }
                self.end_then(End::Goto(done), done);
            }
            ExprKind::While(condition, body) => {
                let (start, again, done) = (self.new_block(), self.new_block(), self.new_block());
                self.end_then(End::Goto(start), start);
                let condition = self.operand(condition);
                self.end_then(End::Branch(condition, again, done), again);
                self.effect(body);
                self.end_then(End::Goto(start), done);
            }
            ExprKind::For(id, values, body) => self.for_(*id, values, body, span),
            ExprKind::Match(value, arms) => {
                let value = match value.kind {
                    // The arms may change a variable that is being matched, so use a copy.
                    ExprKind::Local(_) | ExprKind::Field(..) => {
                        let copy = self.temporary(&value.ty);
                        self.store(value, copy.clone());
                        copy
                    }
                    _ => self.place(value),
                };
                let done = self.new_block();
                for (pattern, body) in arms {
                    let next = self.new_block();
                    self.test(pattern, &value, next);
                    self.bind(pattern, &value, span);
                    self.branch(body, &expr.ty, &target);
                    self.end_then(End::Goto(done), next);
                }
                // The arms cover every value.
                self.end_then(End::Unreachable, done);
            }
        }
    }

    /// Go to `otherwise` if the value does not match.
    fn test(&mut self, pattern: &Pattern, value: &Place, otherwise: BlockId) {
        if let Pattern::Variant { index, values, .. } = pattern {
            let matched = self.new_block();
            self.end_then(End::IsVariant(value.clone(), *index, matched, otherwise), matched);
            for (position, pattern) in values.iter().enumerate() {
                self.test(pattern, &value.clone().then(Step::Value(*index, position)), otherwise);
            }
        }
    }

    fn bind(&mut self, pattern: &Pattern, value: &Place, span: &Span) {
        match pattern {
            Pattern::Any => {}
            Pattern::Bind(id) => {
                let value = Value::Use(Operand::Place(value.clone()));
                self.assign(Place::local(*id), value, span);
            }
            Pattern::Variant { index, values, .. } => {
                for (position, pattern) in values.iter().enumerate() {
                    self.bind(pattern, &value.clone().then(Step::Value(*index, position)), span);
                }
            }
        }
    }

    fn for_(&mut self, id: LocalId, values: &Expr, body: &Expr, span: &Span) {
        let i32_ = Ty::Prim(Prim::Int(32, true));
        let range = Operand::Place(self.place(values));
        let field = |name: &str| match &range {
            Operand::Place(place) => Operand::Place(place.clone().then(Step::Field(name.into()))),
            Operand::Constant(..) => unreachable!("a range is not a constant"),
        };
        // The body can change its variable without affecting the loop.
        let (next, end) = (self.temporary(&i32_), self.temporary(&i32_));
        self.assign(next.clone(), Value::Use(field("start")), span);
        self.assign(end.clone(), Value::Use(field("end")), span);
        let more = self.temporary(&Ty::Prim(Prim::Bool));

        let (start, again, done) = (self.new_block(), self.new_block(), self.new_block());
        self.end_then(End::Goto(start), start);
        let next = Operand::Place(next);
        let compare = Value::Binary(next.clone(), BinaryOp::Less, Operand::Place(end));
        self.assign(more.clone(), compare, span);
        self.end_then(End::Branch(Operand::Place(more), again, done), again);
        self.assign(Place::local(id), Value::Use(next.clone()), span);
        // Cannot overflow, because `next` is less than `end`.
        let one = Operand::Constant(Constant::Int(1), i32_);
        let Operand::Place(target) = next.clone() else { unreachable!() };
        self.assign(target, Value::Binary(next, BinaryOp::Add, one), span);
        self.effect(body);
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
