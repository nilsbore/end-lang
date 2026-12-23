//! Who owns a value, and who may change it.
//!
//! Reading a variable borrows it. A value is needed for good when it becomes part of another
//! value, or is given to a `given` parameter. Then it must be a new value, or be moved with
//! `.give`, or get another owner with `.share`. Types without parts on the heap that need a single
//! owner are simply copied. After a move the variable cannot be used until it gets a new value.
//!
//! This walks the typed tree in the order it runs, and tracks what was moved.

use super::infer::Infer;
use super::typed::*;
use super::types::*;
use crate::ast::{AccessOp, BinaryOp, Permission, PermissionKind};
use crate::diagnostics::{Diagnostic, Span};
use std::collections::HashMap;

/// How a parameter gets its value.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Passing {
    /// The caller keeps the value, and does not change it during the call.
    Borrow,
    /// The function owns the value.
    Own,
    /// The function changes the caller's variable.
    Mut,
}

fn written(permission: &Option<Permission>) -> Option<PermissionKind> {
    permission.as_ref().map(|permission| permission.kind)
}

pub fn is_mut(permission: &Option<Permission>) -> bool {
    written(permission) == Some(PermissionKind::Mut)
}

/// For a member of a trait.
pub fn member_passing(param: &ParamDef) -> Passing {
    match written(&param.permission) {
        Some(PermissionKind::Mut) => Passing::Mut,
        Some(PermissionKind::Given | PermissionKind::Shared) => Passing::Own,
        Some(PermissionKind::Ref) | None => Passing::Borrow,
    }
}

pub fn passing(func: &FuncDef, param: &ParamDef) -> Passing {
    match (&param.permission, &param.ty) {
        // `x: T` takes whatever `T` is, unless it is the receiver or a trait decides.
        (None, Ty::Param(_)) => match func.owner {
            Owner::Impl(_) => Passing::Borrow,
            _ if param.name.as_deref() == Some("self") => Passing::Borrow,
            _ => Passing::Own,
        },
        _ => member_passing(param),
    }
}

/// Whether values can be copied without anyone noticing: they have no parts that contain
/// themselves, and their type is known.
pub fn copyable(env: &Env, ty: &Ty) -> bool {
    match ty {
        Ty::Prim(_) | Ty::Func(..) | Ty::Never | Ty::Error => true,
        Ty::Param(_) | Ty::Meta(_) => false,
        Ty::Tuple(items) => items.iter().all(|ty| copyable(env, ty)),
        Ty::Named(id, _) if env.is_recursive(*id) => false,
        Ty::Named(..) | Ty::Meet(_) => {
            let infer = Infer::new(env, &[]);
            if let Some((id, args)) = infer.as_enum(ty) {
                let variants = env.variants(id).unwrap_or_default();
                return variants
                    .iter()
                    .flat_map(|variant| &variant.values)
                    .all(|value| copyable(env, &value.subst(&args)));
            }
            let facts = infer.facts(ty);
            let base = facts.base.as_ref().map_or(!facts.fields.is_empty(), |ty| copyable(env, ty));
            let recursive = facts.named.iter().any(|(id, ..)| env.is_recursive(*id));
            base && !recursive && facts.fields.values().all(|ty| copyable(env, ty))
        }
    }
}

/// `func` is `None` for a constant.
pub fn check(env: &Env, func: Option<&FuncDef>, body: &Body) -> Vec<Diagnostic> {
    let mut checker = Checker {
        env,
        locals: &body.locals,
        modes: vec![Mode::Owned; body.locals.len()],
        aliases: HashMap::new(),
        state: State::default(),
        gives_borrowed: false,
        copyable: HashMap::new(),
        errors: Vec::new(),
    };
    if let Some(func) = func {
        checker.gives_borrowed = written(&func.result_permission) == Some(PermissionKind::Ref);
        for (id, param) in func.params.iter().enumerate() {
            checker.modes[id] = match passing(func, param) {
                Passing::Mut => Mode::Mut,
                Passing::Own if written(&param.permission) == Some(PermissionKind::Shared) => {
                    Mode::Shared
                }
                Passing::Own => Mode::Owned,
                Passing::Borrow => Mode::Borrowed,
            };
        }
    }
    checker.result(&body.value);
    checker.errors
}

/// What a function may do with a variable.
#[derive(Copy, Clone, Debug, PartialEq)]
enum Mode {
    /// Anything.
    Owned,
    /// Read it, and make more owners.
    Shared,
    /// Read it.
    Borrowed,
    /// Read and change it. It belongs to the caller.
    Mut,
}

/// What is needed from the value of an expression.
#[derive(Copy, Clone, Debug, PartialEq)]
enum Need {
    Read,
    Own,
    /// Like `Own`, but variables are moved without `.give`, because the function ends here.
    Result,
}

/// A variable, or a field reached through it.
#[derive(Clone, Debug, PartialEq)]
struct Path {
    root: LocalId,
    fields: Vec<String>,
}

impl Path {
    fn of(expr: &Expr) -> Option<Path> {
        match &expr.kind {
            ExprKind::Local(id) => Some(Path { root: *id, fields: Vec::new() }),
            ExprKind::Field(object, name) => {
                let mut path = Path::of(object)?;
                path.fields.push(name.clone());
                Some(path)
            }
            _ => None,
        }
    }

    /// Whether one is part of the other.
    fn overlaps(&self, other: &Path) -> bool {
        self.root == other.root && self.fields.iter().zip(&other.fields).all(|(a, b)| a == b)
    }

    fn contains(&self, other: &Path) -> bool {
        self.overlaps(other) && self.fields.len() <= other.fields.len()
    }
}

#[derive(Clone, Debug, PartialEq)]
struct Moved {
    path: Path,
    span: Span,
    /// Moved through a variable that a pattern bound to a part of it.
    by_part: bool,
}

#[derive(Clone, Debug, Default, PartialEq)]
struct State {
    moved: Vec<Moved>,
    /// After a `return`.
    unreachable: bool,
}

impl State {
    /// The state where two ways through the code meet.
    fn join(self, other: State) -> State {
        if self.unreachable {
            return other;
        }
        if other.unreachable {
            return self;
        }
        let mut moved = self.moved;
        for item in other.moved {
            if !moved.contains(&item) {
                moved.push(item);
            }
        }
        State { moved, unreachable: false }
    }
}

struct Checker<'a> {
    env: &'a Env,
    locals: &'a [Local],
    modes: Vec<Mode>,
    /// What the variables of a pattern are part of.
    aliases: HashMap<LocalId, Path>,
    state: State,
    /// The function returns a `ref`.
    gives_borrowed: bool,
    copyable: HashMap<Ty, bool>,
    errors: Vec<Diagnostic>,
}

impl<'a> Checker<'a> {
    fn error(&mut self, error: Diagnostic) {
        // The bodies of loops are visited more than once.
        if !self.errors.contains(&error) {
            self.errors.push(error);
        }
    }

    fn fail(&mut self, message: impl Into<String>, span: &Span) {
        self.error(Diagnostic::new(message, span.clone()));
    }

    fn copyable(&mut self, ty: &Ty) -> bool {
        if let Some(known) = self.copyable.get(ty) {
            return *known;
        }
        let result = copyable(self.env, ty);
        self.copyable.insert(ty.clone(), result);
        result
    }

    fn show(&self, path: &Path) -> String {
        let mut text = self.locals[path.root].name.clone();
        for field in &path.fields {
            text = format!("{}.{}", text, field);
        }
        text
    }

    /// The value that a function returns.
    fn result(&mut self, expr: &Expr) {
        if self.gives_borrowed {
            self.expr(expr, Need::Read);
        } else {
            let mode = self.expr(expr, Need::Result);
            self.must_own(expr, mode);
        }
    }

    /// Variables were already checked. This is for a call that gives a `ref`.
    fn must_own(&mut self, expr: &Expr, mode: Mode) {
        if matches!(mode, Mode::Borrowed | Mode::Mut) && expr.ty != Ty::Never && !self.copyable(&expr.ty) {
            self.fail("this is only borrowed, use `.share` for another owner", &expr.span);
        }
    }

    /// Check an expression. The answer says what may be done with the value.
    fn expr(&mut self, expr: &Expr, need: Need) -> Mode {
        if let Some(path) = Path::of(expr) {
            return self.path(&path, &expr.ty, need, &expr.span);
        }
        match &expr.kind {
            ExprKind::Local(_) => unreachable!("a path"),
            ExprKind::Literal(_) | ExprKind::Builtin | ExprKind::Error => Mode::Owned,
            ExprKind::Const(_) => Mode::Shared,
            ExprKind::Func(id, _) => {
                let func = self.env.func(*id);
                if func.params.iter().any(|param| passing(func, param) == Passing::Mut) {
                    let message = format!(
                        "`{}` has a `mut` parameter, so it cannot be used as a value yet",
                        func.name
                    );
                    self.fail(message, &expr.span);
                }
                Mode::Owned
            }
            ExprKind::Tuple(items) | ExprKind::Variant(_, items) => {
                items.iter().for_each(|item| self.own(item));
                Mode::Owned
            }
            ExprKind::Record(fields) => {
                fields.iter().for_each(|(_, value)| self.own(value));
                Mode::Owned
            }
            ExprKind::Name(inner) => self.expr(inner, need),
            ExprKind::Coerce(inner) => {
                // Keeping only parts that can be copied leaves the original alone.
                if self.copyable(&expr.ty) {
                    self.expr(inner, Need::Read);
                    return Mode::Owned;
                }
                self.expr(inner, need)
            }
            // A part of a new value.
            ExprKind::Field(object, _) => self.expr(object, Need::Read),
            ExprKind::Access(op, inner) => self.access(*op, inner, &expr.span),
            ExprKind::Unary(_, inner) => {
                self.expr(inner, Need::Read);
                Mode::Owned
            }
            ExprKind::Binary(left, op, right) => {
                self.expr(left, Need::Read);
                let before = self.state.clone();
                self.expr(right, Need::Read);
                if let BinaryOp::And | BinaryOp::Or = op {
                    self.join(before);
                }
                Mode::Owned
            }
            ExprKind::Call(callee, args) => self.call(callee, args),
            ExprKind::Block(items) => self.block(items, &expr.ty, need),
            ExprKind::Let(id, value) => {
                self.let_(*id, value);
                Mode::Owned
            }
            ExprKind::Assign(target, value) => {
                self.own(value);
                self.assign(target);
                Mode::Owned
            }
            ExprKind::Return(value) => {
                if let Some(value) = value {
                    self.result(value);
                }
                self.state.unreachable = true;
                Mode::Owned
            }
            ExprKind::If(condition, then, otherwise) => {
                self.expr(condition, Need::Read);
                let need = if expr.ty.is_unit() { Need::Read } else { need };
                let before = self.state.clone();
                let mut mode = self.expr(then, need);
                let after = std::mem::replace(&mut self.state, before);
                if let Some(otherwise) = otherwise {
                    let other = self.expr(otherwise, need);
                    mode = weakest((&then.ty, mode), (&otherwise.ty, other));
                }
                self.join(after);
                mode
            }
            ExprKind::While(condition, body) => {
                self.repeat(|checker| {
                    checker.expr(condition, Need::Read);
                    let done = checker.state.clone();
                    checker.expr(body, Need::Read);
                    done
                });
                Mode::Owned
            }
            ExprKind::For(id, values, body) => {
                self.expr(values, Need::Read);
                self.repeat(|checker| {
                    let done = checker.state.clone();
                    checker.declare(*id, Mode::Owned);
                    checker.expr(body, Need::Read);
                    done
                });
                Mode::Owned
            }
            ExprKind::Match(value, arms) => self.match_(value, arms, &expr.ty, need),
        }
    }

    fn own(&mut self, expr: &Expr) {
        let mode = self.expr(expr, Need::Own);
        self.must_own(expr, mode);
    }

    fn join(&mut self, other: State) {
        let state = std::mem::take(&mut self.state);
        self.state = state.join(other);
    }

    /// Run a loop until nothing new is moved. `once` returns the state in which the loop can end.
    fn repeat(&mut self, mut once: impl FnMut(&mut Self) -> State) {
        loop {
            let before = self.state.clone();
            let done = once(self);
            self.join(before.clone());
            if self.state.moved.len() == before.moved.len() {
                self.state = done;
                return;
            }
        }
    }

    /// A variable starts a new life.
    fn declare(&mut self, id: LocalId, mode: Mode) {
        self.modes[id] = mode;
        self.aliases.remove(&id);
        self.state.moved.retain(|moved| moved.path.root != id);
    }

    fn let_(&mut self, id: LocalId, value: &Expr) {
        let written = written(&self.locals[id].permission);
        let need = match written {
            Some(PermissionKind::Given | PermissionKind::Shared) => Need::Own,
            _ => Need::Read,
        };
        let mode = self.expr(value, need);
        let ty = &self.locals[id].ty;
        let mode = match written {
            Some(PermissionKind::Given) => Mode::Owned,
            Some(PermissionKind::Shared) => Mode::Shared,
            Some(_) => Mode::Borrowed,
            None if self.copyable(ty) => Mode::Owned,
            None => mode,
        };
        self.declare(id, mode);
    }

    fn block(&mut self, items: &[Expr], ty: &Ty, need: Need) -> Mode {
        let mut mode = Mode::Owned;
        for (index, item) in items.iter().enumerate() {
            let is_value = index + 1 == items.len() && !ty.is_unit() && *ty != Ty::Never;
            if !is_value {
                self.expr(item, Need::Read);
                continue;
            }
            // Variables of the block end with it, so they can be moved out like results.
            let own = |path: Path| items.iter().any(|item| matches!(item.kind, ExprKind::Let(id, _) if id == path.root));
            let ends_here = value_path(item).map_or(false, own);
            let movable = ends_here && self.modes[value_path(item).expect("a path").root] == Mode::Owned;
            mode = self.expr(item, if movable { Need::Result } else { need });
        }
        mode
    }

    fn access(&mut self, op: AccessOp, inner: &Expr, span: &Span) -> Mode {
        let path = Path::of(inner);
        match op {
            AccessOp::Mut => {
                self.fail("`.mut` is only supported on an argument for a `mut` parameter for now", span);
                Mode::Owned
            }
            AccessOp::Share => {
                self.expr(inner, Need::Read);
                Mode::Shared
            }
            AccessOp::Give => match path {
                None => self.expr(inner, Need::Own),
                Some(path) => {
                    self.read(&path, span);
                    let mode = self.modes[path.root];
                    match mode {
                        Mode::Owned => self.give(&path, span),
                        Mode::Shared => {}
                        Mode::Borrowed | Mode::Mut if self.copyable(&inner.ty) => {}
                        Mode::Borrowed | Mode::Mut => self.not_owned(&path, span),
                    }
                    Mode::Owned
                }
            },
        }
    }

    fn not_owned(&mut self, path: &Path, span: &Span) {
        let name = &self.locals[path.root].name;
        let message = match self.modes[path.root] {
            Mode::Mut => format!(
                "`{}` belongs to the caller, so it cannot be moved. Use `{0}.share` for another owner",
                self.show(path)
            ),
            _ => format!(
                "`{}` is only borrowed here, so it cannot be moved. Use `{0}.share` for another owner{}",
                self.show(path),
                match self.is_param(path.root) {
                    true => format!(", or take `{}: given ...`", name),
                    false => String::new(),
                }
            ),
        };
        self.fail(message, span);
    }

    /// Parameters are never the target of a `let`, and come first.
    fn is_param(&self, id: LocalId) -> bool {
        self.locals[id].is_param
    }

    fn path(&mut self, path: &Path, ty: &Ty, need: Need, span: &Span) -> Mode {
        self.read(path, span);
        let mode = self.modes[path.root];
        match (need, mode) {
            (_, Mode::Shared) => return Mode::Shared,
            // The variable keeps the value.
            (Need::Read, _) => return Mode::Borrowed,
            _ => {}
        }
        if self.copyable(ty) {
            return Mode::Owned;
        }
        match (need, mode) {
            (Need::Result, Mode::Owned) => self.give(path, span),
            (_, Mode::Owned) => {
                let message = format!(
                    "`{}` gets a new owner here. Write `{0}.give` to move it, or `{0}.share` to keep it too",
                    self.show(path)
                );
                self.fail(message, span);
            }
            _ => self.not_owned(path, span),
        }
        Mode::Owned
    }

    /// Using a value requires that no part of it was moved.
    fn read(&mut self, path: &Path, span: &Span) {
        if self.state.unreachable {
            return;
        }
        let Some(index) = self.state.moved.iter().position(|moved| moved.path.overlaps(path)) else {
            return;
        };
        let moved = self.state.moved.remove(index);
        let message = match moved.path == *path {
            true => format!("`{}` is used after it was moved", self.show(path)),
            false => format!("`{}` is used after `{}` was moved", self.show(path), self.show(&moved.path)),
        };
        let error = Diagnostic::new(message, span.clone()).with_note("moved here", moved.span);
        self.error(error);
    }

    fn give(&mut self, path: &Path, span: &Span) {
        self.moved(path, span, false);
        // Moving a part that a pattern found also moves it out of the whole.
        let mut path = path.clone();
        while let Some(whole) = self.aliases.get(&path.root).cloned() {
            let direct = |moved: &&Moved| !moved.by_part && moved.path.overlaps(&whole);
            if let Some(moved) = self.state.moved.iter().find(direct).cloned() {
                let message = format!("`{}` was already moved", self.show(&whole));
                self.error(Diagnostic::new(message, span.clone()).with_note("moved here", moved.span));
                return;
            }
            self.moved(&whole, span, true);
            path = whole;
        }
    }

    fn moved(&mut self, path: &Path, span: &Span, by_part: bool) {
        let moved = Moved { path: path.clone(), span: span.clone(), by_part };
        if !self.state.moved.contains(&moved) {
            self.state.moved.push(moved);
        }
    }

    fn call(&mut self, callee: &Callee, args: &[(usize, Expr)]) -> Mode {
        let env = self.env;
        let (passed, result): (Vec<Passing>, &Option<Permission>) = match callee {
            Callee::Func(id, _) => {
                let func = env.func(*id);
                let passed = func.params.iter().map(|param| passing(func, param)).collect();
                (passed, &func.result_permission)
            }
            Callee::TraitMember { trait_, member, .. } => {
                let member = &env.trait_(*trait_).members[*member];
                (member.params.iter().map(member_passing).collect(), &member.result_permission)
            }
            Callee::Value(function) => {
                self.expr(function, Need::Read);
                (vec![Passing::Borrow; args.len()], &None)
            }
        };
        let mut changed: Vec<(Path, &Span)> = Vec::new();
        for (index, arg) in args {
            match passed[*index] {
                Passing::Borrow => {
                    self.expr(arg, Need::Read);
                }
                Passing::Own => self.own(arg),
                Passing::Mut => {
                    if let Some(path) = self.mut_argument(arg) {
                        if changed.iter().any(|(other, _)| other.overlaps(&path)) {
                            let message = format!("`{}` is passed as `mut` twice in one call", self.show(&path));
                            self.fail(message, &arg.span);
                        }
                        changed.push((path, &arg.span));
                    }
                }
            }
        }
        // A later argument could have moved it.
        for (path, span) in changed {
            self.read(&path, span);
        }
        match written(result) {
            Some(PermissionKind::Shared) => Mode::Shared,
            Some(PermissionKind::Ref) => Mode::Borrowed,
            _ => Mode::Owned,
        }
    }

    fn mut_argument(&mut self, arg: &Expr) -> Option<Path> {
        match &arg.kind {
            ExprKind::Access(AccessOp::Mut, place) => {
                if let Some(path) = Path::of(place) {
                    self.read(&path, &arg.span);
                }
                self.changeable(place).then(|| Path::of(place))?
            }
            ExprKind::Coerce(inner) if matches!(inner.kind, ExprKind::Access(AccessOp::Mut, _)) => {
                let message = format!(
                    "a `mut` argument must have exactly the type of the parameter for now: expected `{}`, found `{}`",
                    self.env.show(&arg.ty),
                    self.env.show(&inner.ty)
                );
                self.fail(message, &arg.span);
                None
            }
            _ => {
                self.fail("this can be changed by the call, so it must be passed as `x.mut`", &arg.span);
                self.expr(arg, Need::Read);
                None
            }
        }
    }

    fn assign(&mut self, target: &Expr) {
        let Some(path) = Path::of(target) else {
            self.fail("only a variable or its fields can be changed", &target.span);
            return;
        };
        if path.fields.is_empty() {
            // The variable gets a value of its own, which was checked to be owned.
            if self.modes[path.root] != Mode::Mut {
                self.modes[path.root] = Mode::Owned;
                self.aliases.remove(&path.root);
            }
        } else if self.changeable(target) {
            // What the field is part of must still be there.
            let whole = Path { root: path.root, fields: path.fields[..path.fields.len() - 1].to_vec() };
            if self.state.moved.iter().any(|moved| moved.path.contains(&whole)) {
                self.read(&whole, &target.span);
            }
        }
        self.state.moved.retain(|moved| !path.contains(&moved.path));
    }

    /// Whether this function may change a variable, or a field of one.
    fn changeable(&mut self, place: &Expr) -> bool {
        let mut root = place;
        while let ExprKind::Field(object, name) = &root.kind {
            // The type argument can have a more specific type for the field than its bound says.
            if let (Ty::Param(param), Ty::Named(..) | Ty::Meet(_)) = (&object.ty, &root.ty) {
                let message = format!(
                    "field `{}` of a `{}` cannot be changed, because its exact type is not known",
                    name, param.name
                );
                self.fail(message, &place.span);
                return false;
            }
            root = object;
        }
        let ExprKind::Local(id) = root.kind else {
            self.fail("only a variable or its fields can be changed", &place.span);
            return false;
        };
        let name = &self.locals[id].name;
        let message = match self.modes[id] {
            Mode::Owned | Mode::Mut => return true,
            Mode::Shared => format!("`{}` is shared, so it cannot be changed", name),
            Mode::Borrowed if self.is_param(id) => {
                format!("`{0}` can only be read here. To change it, declare it as `{0}: mut ...`", name)
            }
            Mode::Borrowed => format!("`{}` is only borrowed here, so it cannot be changed", name),
        };
        self.fail(message, &place.span);
        false
    }

    fn match_(&mut self, value: &Expr, arms: &[(Pattern, Expr)], ty: &Ty, need: Need) -> Mode {
        let source = value_path(value);
        let read = self.expr(value, Need::Read);
        let mode = match source.as_ref().map_or(read, |path| self.modes[path.root]) {
            Mode::Mut => Mode::Borrowed,
            mode => mode,
        };
        let need = if ty.is_unit() { Need::Read } else { need };
        let before = self.state.clone();
        let mut after = State { moved: Vec::new(), unreachable: true };
        let mut found: Option<(&Ty, Mode)> = None;
        for (pattern, body) in arms {
            self.state = before.clone();
            self.bind(pattern, mode, &source);
            // Parts of a new value end with the arm, so they can be moved out like results.
            let is_new = value_path(body).map_or(false, |path| {
                source.is_none() && mode == Mode::Owned && binds(pattern, path.root)
            });
            let arm = self.expr(body, if is_new { Need::Result } else { need });
            found = Some(match found {
                None => (&body.ty, arm),
                Some(other) => (if *other.0 == Ty::Never { &body.ty } else { other.0 }, weakest(other, (&body.ty, arm))),
            });
            after = after.join(std::mem::take(&mut self.state));
        }
        self.state = after;
        found.map_or(Mode::Owned, |(_, mode)| mode)
    }

    fn bind(&mut self, pattern: &Pattern, mode: Mode, source: &Option<Path>) {
        match pattern {
            Pattern::Any => {}
            Pattern::Bind(id) => {
                let ty = &self.locals[*id].ty;
                let copied = self.copyable(ty);
                self.declare(*id, if copied { Mode::Owned } else { mode });
                if let (Some(source), Mode::Owned, false) = (source, mode, copied) {
                    self.aliases.insert(*id, source.clone());
                }
            }
            Pattern::Variant { values, .. } => {
                values.iter().for_each(|value| self.bind(value, mode, source));
            }
        }
    }
}

fn binds(pattern: &Pattern, id: LocalId) -> bool {
    match pattern {
        Pattern::Any => false,
        Pattern::Bind(other) => *other == id,
        Pattern::Variant { values, .. } => values.iter().any(|value| binds(value, id)),
    }
}

/// The variable or field that an expression gives, also when its type changes.
fn value_path(expr: &Expr) -> Option<Path> {
    match &expr.kind {
        ExprKind::Coerce(inner) | ExprKind::Name(inner) => value_path(inner),
        _ => Path::of(expr),
    }
}

/// What can be done with a value that comes from one of two places.
fn weakest(a: (&Ty, Mode), b: (&Ty, Mode)) -> Mode {
    let modes = match (a, b) {
        ((Ty::Never, _), (_, mode)) | ((_, mode), (Ty::Never, _)) => return mode,
        ((_, a), (_, b)) => [a, b],
    };
    [Mode::Borrowed, Mode::Mut, Mode::Shared].into_iter().find(|mode| modes.contains(mode)).unwrap_or(Mode::Owned)
}
