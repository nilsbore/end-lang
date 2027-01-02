//! Who owns a value, and who may change it.
//!
//! Reading a variable borrows it. A value is needed for good when it becomes part of another
//! value, or is given to a `given` parameter. Then it must be a new value, or be moved with
//! `.give`, or get another owner with `.share`. Types without parts on the heap that need a single
//! owner are simply copied. After a move the variable cannot be used until it gets a new value.
//!
//! This walks the typed tree in the order it runs, and tracks what was moved.

use super::borrows::{bound, takes};
use super::infer::Infer;
use super::offers::{is_part_name, part_name};
use super::typed::*;
use super::types::*;
use crate::ast::{AccessOp, BinaryOp, Permission, PermissionKind};
use crate::diagnostics::{Diagnostic, Note, Span};
use std::collections::{HashMap, HashSet};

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

/// Every parameter is borrowed, unless it says something else.
pub fn passing(param: &ParamDef) -> Passing {
    match written(&param.permission) {
        Some(PermissionKind::Mut) => Passing::Mut,
        Some(PermissionKind::Given) => Passing::Own,
        Some(PermissionKind::Ref) | None => Passing::Borrow,
    }
}

/// Whether the type is that of a function, which can have a name.
pub fn is_function(env: &Env, ty: &Ty) -> bool {
    match ty {
        Ty::Func(..) => true,
        Ty::Named(..) | Ty::Meet(_) => matches!(Infer::new(env, &[]).facts(ty).base, Some(Ty::Func(..))),
        _ => false,
    }
}

/// A parameter that is a function which can be called and passed on, but not kept. So whoever passes one needs no place on the heap. That goes by what is
/// written: for a parameter of type `T`, nobody knows that it is a function.
pub fn is_lent_function(env: &Env, param: &ParamDef) -> bool {
    passing(param) == Passing::Borrow && is_function(env, &param.ty)
}

/// For a function that is called through a value. Its type only tells what it changes.
pub fn value_passing(param: &Ty) -> Passing {
    if param.as_param().1 { Passing::Mut } else { Passing::Borrow }
}

/// Whether values can be copied without anyone noticing: they have no parts that contain
/// themselves, and their type is known.
pub fn copyable(env: &Env, ty: &Ty) -> bool {
    match ty {
        Ty::Held(Hold::Mut, _) => false,
        Ty::Prim(_) | Ty::Func(..) | Ty::Held(..) | Ty::Never | Ty::Error => true,
        Ty::Param(_) | Ty::Meta(_) | Ty::Size(_) | Ty::Sum(..) | Ty::Dyn(_) | Ty::Hidden(..) => false,
        Ty::Tuple(items) | Ty::Union(items) => items.iter().all(|ty| copyable(env, ty)),
        Ty::Named(id, _) if env.is_recursive(*id) => false,
        Ty::Named(..) | Ty::Meet(_) => {
            let infer = Infer::new(env, &[]);
            // Such as `Vec` and `Cleanup` of the library.
            if infer.facts(ty).named.iter().any(|(id, ..)| env.type_(*id).without_copy) {
                return false;
            }
            if let Some((id, args)) = infer.as_enum(ty) {
                let variants = env.variants(id).unwrap_or_default();
                return variants
                    .iter()
                    .flat_map(|variant| &variant.values)
                    .all(|value| copyable(env, &value.subst(&args)));
            }
            if infer.is_handle(ty) {
                return true;
            }
            if let Some((element, _)) = infer.as_array(ty) {
                return copyable(env, &element);
            }
            let facts = infer.facts(ty);
            let base = facts.base.as_ref().map_or(!facts.fields.is_empty(), |ty| copyable(env, ty));
            let recursive = facts.named.iter().any(|(id, ..)| env.is_recursive(*id));
            base && !recursive && facts.fields.values().all(|ty| copyable(env, ty))
        }
    }
}

/// Whether a function only borrows this, which is a function itself.
fn is_lending_to(env: &Env, param: &ParamDef) -> bool {
    passing(param) == Passing::Borrow && (param.ty.is_changing() || is_function(env, &param.ty))
}

/// The name of the variable that a loop over an iterator has, for messages. Nothing can be written that finds it.
pub const LOOP: &str = "the iterator of this loop";

/// What was found out about a body, for the check of its borrows.
pub struct Ownership {
    pub errors: Vec<Diagnostic>,
    pub modes: Vec<Mode>,
    /// The variables and fields that are moved where they are used.
    pub moves: HashSet<*const Expr>,
    /// The variables that each of these belongs to, by where it is.
    pub gives: Gives,
    /// What each function without a name can do with the variables that it captures.
    pub captured: HashMap<*const Closure, Vec<(LocalId, Mode)>>,
}

/// `func` is `None` for a constant.
pub fn check(
    env: &Env,
    func: Option<&FuncDef>,
    body: &Body,
    captured: &[(LocalId, Mode)],
) -> Ownership {
    let mut checker = Checker {
        env,
        locals: &body.locals,
        modes: vec![Mode::Owned; body.locals.len()],
        aliases: HashMap::new(),
        origins: HashMap::new(),
        state: State::default(),
        is_closure: func.map_or(false, |func| func.name.is_empty()),
        gives: Need::Result,
        copyable: HashMap::new(),
        moves: HashSet::new(),
        given_away: Gives::new(),
        leaving: Vec::new(),
        loops: Vec::new(),
        rounds: Vec::new(),
        stopped: HashSet::new(),
        captured: HashMap::new(),
        is_lending: false,
        errors: Vec::new(),
    };
    if let Some(func) = func {
        checker.gives = match written(&func.result_permission) {
            Some(PermissionKind::Ref) => Need::Read,
            Some(PermissionKind::Mut) => Need::Change,
            _ => Need::Result,
        };
        for (id, param) in func.params.iter().enumerate() {
            checker.modes[id] = match passing(param) {
                Passing::Mut => Mode::Mut,
                Passing::Own => Mode::Owned,
                // The type of a function does not say what it does with another one, so those without a name can keep it.
                Passing::Borrow if !checker.is_closure && is_lent_function(env, param) => Mode::Lent,
                Passing::Borrow => Mode::Borrowed,
            };
            if checker.modes[id] == Mode::Lent && body.yields.is_some() {
                let (name, ty) = (param.name.clone().unwrap_or_default(), env.show(&param.ty));
                checker.fail(format!("this function keeps `{}` for as long as somebody asks for its values. Take `{0}: given {}`", name, ty), &param.span);
                checker.modes[id] = Mode::Owned;
            }
        }
    }
    for (id, mode) in captured {
        checker.modes[*id] = *mode;
    }
    checker.result(&body.value);
    let Checker { errors, modes, moves, given_away: gives, captured, .. } = checker;
    Ownership { errors, modes, moves, gives, captured }
}

/// What a function may do with a variable.
#[derive(Copy, Clone, Debug, PartialEq)]
pub enum Mode {
    /// Anything.
    Owned,
    /// Read it, and make more owners. It comes from a constant.
    Shared,
    /// Read it.
    Borrowed,
    /// Read and change it. It belongs to the caller, or to another variable.
    Mut,
    /// Call it, and pass it on. It is a function that somebody else has, or that uses one.
    Lent,
}

/// What is needed from the value of an expression.
#[derive(Copy, Clone, Debug, PartialEq)]
enum Need {
    Read,
    Own,
    /// Like `Own`, but variables are moved without `.give`, because the function ends here. Also for the
    /// parts of a new value.
    Result,
    /// A variable that can be changed through the result, written `x.mut`.
    Change,
}

/// A variable, or a field reached through it.
#[derive(Clone, Debug, PartialEq)]
pub struct Path {
    pub root: LocalId,
    pub fields: Vec<String>,
}

/// Stands for the elements of a `Vec` in a path.
const ELEMENT: &str = "[]";
/// The same for the fields of a type, in what a trait offers. The name of the variable for the field comes after it.
const PART: &str = "()";

impl Path {
    fn is_element(&self) -> bool {
        self.fields.iter().any(|field| field == ELEMENT) || self.is_part()
    }

    fn is_part(&self) -> bool {
        self.fields.iter().any(|field| field.starts_with(PART))
    }

    /// As it would be written, except for indices.
    pub fn show(&self, variable: &str) -> String {
        let mut text = variable.to_string();
        for (index, field) in self.fields.iter().enumerate() {
            match field.as_str() {
                // `map[key]` is an element of these private fields.
                "allValues" if self.fields.get(index + 1).map_or(false, |next| next == ELEMENT) => {}
                "kept" if self.fields.get(index + 1).map_or(false, |next| next == "allValues") => {}
                ELEMENT => text.push_str("[...]"),
                // A value of a tuple after `*pair`, which has no name.
                field if field.starts_with(|c: char| c.is_ascii_digit()) => {}
                field if field.starts_with(PART) => text = format!("{}.of({})", &field[PART.len()..], text),
                field => {
                    text.push('.');
                    text.push_str(field);
                }
            }
        }
        text
    }

    pub fn of(expr: &Expr) -> Option<Path> {
        match &expr.kind {
            ExprKind::Local(id) => Some(Path { root: *id, fields: Vec::new() }),
            ExprKind::Field(object, name) => {
                let mut path = Path::of(object)?;
                path.fields.push(name.clone());
                Some(path)
            }
            // Which element it is may not be known, so all of them count as the same.
            ExprKind::Index(object, _) => {
                let mut path = Path::of(object)?;
                path.fields.push(match &expr.ty {
                    Ty::Param(param) if is_part_name(&param.name) => format!("{}{}", PART, &param.name[part_name("").len()..]),
                    _ => ELEMENT.to_string(),
                });
                Some(path)
            }
            _ => None,
        }
    }

    /// Whether one is part of the other.
    pub fn overlaps(&self, other: &Path) -> bool {
        self.root == other.root && self.fields.iter().zip(&other.fields).all(|(a, b)| a == b || a.starts_with(PART) && b.starts_with(PART))
    }

    pub fn contains(&self, other: &Path) -> bool {
        self.overlaps(other) && self.fields.len() <= other.fields.len()
    }
}

/// What a variable was borrowed from.
#[derive(Clone, Debug)]
struct Origin {
    shown: String,
    how: Taken,
    /// Whether that could have been moved, or changed, instead.
    can_move: bool,
    can_change: bool,
}

#[derive(Copy, Clone, Debug, PartialEq)]
enum Taken {
    Let,
    Pattern,
    Loop,
}

#[derive(Clone, Debug, PartialEq)]
struct Moved {
    path: Path,
    span: Span,
    /// Moved through a variable that a pattern bound to a part of it.
    by_part: bool,
    /// Nobody wrote `.give`, but such a part was changed. This is what to write instead.
    by_change: Option<String>,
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

/// A loop with a `break`.
struct LoopState {
    /// What is needed from its value.
    need: Need,
    has_value: bool,
    /// Its variables.
    inside: HashSet<LocalId>,
    /// The state after a `break`.
    after: State,
    /// The type of the values so far, and what may be done with all of them.
    value: (Ty, Mode),
}

struct Checker<'a> {
    env: &'a Env,
    locals: &'a [Local],
    modes: Vec<Mode>,
    /// What the variables of a pattern are part of.
    aliases: HashMap<LocalId, Path>,
    /// Where variables come from that only borrow because nobody wrote a word, for advice.
    origins: HashMap<LocalId, Origin>,
    state: State,
    /// The function has no name, so its parameters cannot say how they are passed.
    is_closure: bool,
    /// What a function needs from the value that it returns.
    gives: Need,
    copyable: HashMap<Ty, bool>,
    moves: HashSet<*const Expr>,
    given_away: Gives,
    /// For each `Otherwise` around this, the state where its second part starts.
    leaving: Vec<State>,
    loops: Vec<LoopState>,
    /// For each `Round` around this, the state at its end after a `continue`.
    rounds: Vec<State>,
    /// The iterators of loops with a `break`.
    stopped: HashSet<LocalId>,
    captured: HashMap<*const Closure, Vec<(LocalId, Mode)>>,
    /// The next expression is called, or passed to somebody who only borrows it. So it can be a function that is lent.
    is_lending: bool,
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
        path.show(&self.locals[path.root].name)
    }

    /// The value that a function returns.
    fn result(&mut self, expr: &Expr) {
        let mode = self.expr(expr, self.gives);
        if self.gives == Need::Result {
            self.must_own(expr, mode);
        }
    }

    /// Whether all variables that become this value, or a part of it, are among these and own what they have.
    fn is_from(&mut self, value: &Expr, inside: &HashSet<LocalId>) -> bool {
        if let Some(path) = value_path(value) {
            return self.copyable(&value.ty) || inside.contains(&path.root) && self.modes[path.root] == Mode::Owned;
        }
        match &value.kind {
            ExprKind::Record(fields) => fields.iter().all(|(_, value)| self.is_from(value, inside)),
            ExprKind::Coerce(inner) | ExprKind::Name(inner) => self.is_from(inner, inside),
            // The variables in there are not only parts of the value.
            ExprKind::If(..) | ExprKind::Match(..) | ExprKind::Block(_) | ExprKind::Otherwise(..) | ExprKind::Loop(..) => false,
            _ => value.parts().iter().all(|part| self.is_from(part, inside)),
        }
    }

    /// Variables were already checked. This is for a call that gives a `ref`.
    fn must_own(&mut self, expr: &Expr, mode: Mode) {
        if matches!(mode, Mode::Borrowed | Mode::Mut) && expr.ty != Ty::Never && !self.copyable(&expr.ty) {
            // A function with a name that stands for `fn(x) => f(x)` (`wrapped_function`). Nobody else can make variables with such names.
            let is_wrapped = matches!(&unconverted(expr).kind, ExprKind::Call(_, args) if args.iter().any(|(_, arg)| {
                matches!(unconverted(arg).kind, ExprKind::Local(id) if self.locals[id].name.starts_with(|c: char| c.is_ascii_digit()))
            }));
            let is_slice = matches!(&unconverted(expr).kind, ExprKind::Call(callee, _) if self.is_slice_of(callee));
            let message = match is_wrapped {
                _ if is_slice && !self.is_own_list(expr) => "this slice only borrows the list. Use `.share` for another owner of it",
                _ if is_slice => "this slice only borrows the list. Use `.share` to keep both, or `.give` to move the whole list into the slice",
                true => "this function gives a `ref`, but one that gives a value of its own is needed. Write `fn(x) => f(x).share`, where `f` is this function",
                false => "this is only borrowed, use `.share` for another owner",
            };
            self.fail(message, &expr.span);
        }
    }

    /// The mode of a variable, and nothing special for everything else.
    fn local_mode(&self, expr: &Expr) -> Mode {
        if let ExprKind::Local(id) = expr.kind { self.modes[id] } else { Mode::Owned }
    }

    /// Whether this is a function that is only lent, or one without a name that uses such a function.
    fn is_lent(&self, expr: &Expr) -> bool {
        match &unconverted(expr).kind {
            ExprKind::Closure(closure) => closure.captures.iter().any(|capture| self.local_mode(&capture.place) == Mode::Lent),
            _ => self.local_mode(unconverted(expr)) == Mode::Lent,
        }
    }

    /// A function that somebody else has would be kept.
    fn kept(&mut self, id: LocalId, span: &Span) {
        let Local { name, ty, .. } = &self.locals[id];
        let message = match self.is_param(id) {
            true => format!("`{}` is only borrowed here, so it can be called and passed on, but not kept. To keep it, take `{0}: given {}`", name, self.env.show(ty)),
            false => format!("`{}` uses a function that is only borrowed, so it can be called and passed on, but not kept. To keep it, take that function as `given`", name),
        };
        self.fail(message, span);
    }

    fn kept_inside(&mut self, place: &Expr, span: &Span) {
        let ExprKind::Local(id) = place.kind else { return };
        let Local { name, ty, .. } = &self.locals[id];
        let advice = match self.is_param(id) {
            true => format!("take `{}: given {}`", name, self.env.show(ty)),
            false => format!("take what `{}` uses as `given`", name),
        };
        self.fail(format!("this function uses `{}`, which is only borrowed. So it can be passed on, but not kept. To keep it, {}", name, advice), span);
    }

    /// Check an expression. The answer says what may be done with the value.
    fn expr(&mut self, expr: &Expr, need: Need) -> Mode {
        let is_lending = std::mem::take(&mut self.is_lending);
        if let ExprKind::Coerce(_) | ExprKind::Name(_) = expr.kind {
            self.is_lending = is_lending;
        }
        if let (ExprKind::Local(id), Mode::Lent) = (&expr.kind, self.local_mode(expr)) {
            if !is_lending {
                self.kept(*id, &expr.span);
            }
            return Mode::Owned;
        }
        if let (Need::Change, false) = (need, can_be_mut(expr)) {
            let message = "the result can be changed by the caller, so it must be a variable with `.mut`";
            self.fail(message, &expr.span);
            return Mode::Mut;
        }
        if let Some(path) = Path::of(expr) {
            self.indices(expr);
            return self.path(&path, expr, need);
        }
        match &expr.kind {
            ExprKind::Local(_) => unreachable!("a path"),
            ExprKind::Literal(_) | ExprKind::Size(_) | ExprKind::Fields(_) | ExprKind::Variants(_) | ExprKind::TypeName(_) | ExprKind::Builtin | ExprKind::Error => Mode::Owned,
            ExprKind::Const(_) | ExprKind::Fixed(..) => Mode::Shared,
            ExprKind::Func(id, args) => {
                let func = self.env.func(*id);
                self.owning_function(func, args, &expr.span);
                let borrows = matches!(written(&func.result_permission), Some(PermissionKind::Ref | PermissionKind::Mut))
                    || self.env.is_borrowing(&func.result);
                if borrows && func.params.iter().any(|param| passing(param) == Passing::Mut) {
                    let message = format!(
                        "the result of `{}` can borrow from what it changes, so it cannot be used as a value",
                        func.name
                    );
                    self.fail(message, &expr.span);
                }
                Mode::Owned
            }
            ExprKind::Closure(closure) => {
                let mut captured = Vec::new();
                let lent = closure.captures.iter().find(|capture| self.local_mode(&capture.place) == Mode::Lent);
                if let (Some(Capture { place, .. }), false) = (lent, is_lending) {
                    self.kept_inside(place, &expr.span);
                }
                for Capture { place, id, changes } in &closure.captures {
                    if self.local_mode(place) == Mode::Lent {
                        captured.push((*id, Mode::Lent));
                        continue;
                    }
                    if *changes {
                        self.expr(place, Need::Read);
                        match place.kind {
                            _ if place.ty.is_changing() => {}
                            ExprKind::Local(id)
                                if self.modes[id] == Mode::Borrowed && self.copyable(&place.ty) =>
                            {
                                let name = &self.locals[id].name;
                                let message = format!(
                                    "`{}` can only be read here. Use `let {0} = {0}` first to change a copy",
                                    name
                                );
                                self.fail(message, &place.span);
                            }
                            _ => {
                                self.changeable(place);
                            }
                        }
                        captured.push((*id, Mode::Mut));
                        continue;
                    }
                    // Copies and other owners are made with the function. The rest is borrowed.
                    let mode = match self.expr(place, Need::Read) {
                        Mode::Shared => Mode::Shared,
                        _ => Mode::Borrowed,
                    };
                    captured.push((*id, mode));
                }
                self.captured.insert(&**closure, captured);
                Mode::Owned
            }
            ExprKind::Dyn(_) | ExprKind::OneOf(_) | ExprKind::Tuple(_) | ExprKind::List(_) | ExprKind::Variant(..) => {
                self.parts(&expr.parts().iter().collect::<Vec<_>>(), need);
                Mode::Owned
            }
            ExprKind::Record(fields) => {
                self.parts(&fields.iter().map(|(_, value)| value).collect::<Vec<_>>(), need);
                Mode::Owned
            }
            ExprKind::Name(inner) => self.expr(inner, need),
            ExprKind::Default(field) => {
                self.expr(field, Need::Read);
                Mode::Owned
            }
            ExprKind::Coerce(inner) => {
                // A `ref T` is used as a `T`, or the other way around.
                match (&inner.ty, &expr.ty) {
                    (_, Ty::Held(Hold::Ref, _)) => {
                        self.expr(inner, Need::Read);
                        return Mode::Owned;
                    }
                    (Ty::Held(..), _) if !self.copyable(expr.ty.unheld()) => {
                        let is_slice = matches!(&inner.kind, ExprKind::Call(callee, _) if self.is_slice_of(callee));
                        return match is_slice && need == Need::Result {
                            true => self.expr(inner, need),
                            false => {
                                self.expr(inner, Need::Read);
                                Mode::Borrowed
                            }
                        };
                    }
                    _ => {}
                }
                // Keeping only parts that can be copied leaves the original alone.
                let is_copied = self.copyable(&expr.ty);
                let mode = self.expr(inner, if is_copied { Need::Read } else { need });
                self.check_kept(inner, mode, &|name| Infer::new(self.env, &[]).facts(&expr.ty).fields.contains_key(name));
                if is_copied { Mode::Owned } else { mode }
            }
            // A part of a new value.
            ExprKind::Field(object, name) => {
                let mode = self.expr(object, Need::Read);
                self.check_kept(object, mode, &|other| other == name);
                mode
            }
            ExprKind::Index(object, index) => {
                let mode = self.expr(object, Need::Read);
                self.expr(index, Need::Read);
                mode
            }
            ExprKind::Convert(inner) => {
                self.expr(inner, Need::Read);
                Mode::Owned
            }
            ExprKind::Access(op, inner) => self.access(*op, inner, need, &expr.span),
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
            ExprKind::Call(callee, args) => {
                if expr.is_lent_part(self.env) {
                    let message = "a part of a list that can be changed is only possible as an argument, as in `sort(list[a..b].mut)` and `list[a..b].mut.sort()`, or in a loop, as in `for x in list[a..b].mut`";
                    self.fail(message, &expr.span);
                    self.call(callee, args, &expr.ty, Need::Read);
                    return Mode::Owned;
                }
                let mode = self.call(callee, args, &expr.ty, need);
                if need == Need::Change && mode != Mode::Mut {
                    self.fail("the result of this call cannot be changed through", &expr.span);
                }
                self.state.unreachable |= expr.ty == Ty::Never;
                mode
            }
            ExprKind::Block(items) => self.block(items, &expr.ty, need),
            ExprKind::Let(id, value) => {
                self.let_(*id, value);
                Mode::Owned
            }
            ExprKind::Destructure(pattern, value, otherwise) => {
                let is_mut = matches!(value.kind, ExprKind::Access(AccessOp::Mut, _));
                let mode = self.expr(value, if is_mut { Need::Change } else { Need::Read });
                if let Some(otherwise) = otherwise {
                    let before = self.state.clone();
                    self.expr(otherwise, Need::Read);
                    self.state = before;
                }
                self.bind(pattern, mode, &None);
                let mut variables = Vec::new();
                bound(pattern, &mut variables);
                self.comes_from(&variables, value, Taken::Pattern);
                // Whoever shares a value still has all of it.
                if mode == Mode::Owned && !matches!(value.kind, ExprKind::Access(AccessOp::Share, _)) {
                    self.check_left_out(pattern);
                }
                Mode::Owned
            }
            ExprKind::Assign(target, value) => {
                self.own(value);
                if let (ExprKind::Local(id), Mode::Lent) = (&target.kind, self.local_mode(target)) {
                    let message = format!("`{}` is a function that is only borrowed, so it cannot become another one. Use a new variable for that", self.locals[*id].name);
                    self.fail(message, &target.span);
                    return Mode::Owned;
                }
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
            // The function goes on, so nothing moves by itself.
            ExprKind::Yield(value) => {
                self.own(value);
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
            ExprKind::Otherwise(first, second) => {
                let need = if expr.ty.is_unit() { Need::Read } else { need };
                self.leaving.push(State { moved: Vec::new(), unreachable: true });
                let mode = self.expr(first, need);
                let left = self.leaving.pop().expect("it was just added");
                let after = std::mem::replace(&mut self.state, left);
                let other = self.expr(second, need);
                self.join(after);
                weakest((&first.ty, mode), (&second.ty, other))
            }
            ExprKind::Loop(loop_, otherwise) => {
                let need = if expr.ty.is_unit() { Need::Read } else { need };
                let mut inside = HashSet::new();
                variables(loop_, &mut inside);
                if let ExprKind::Block(items) = &loop_.kind {
                    self.stopped.extend(items.first().map(declared).unwrap_or_default());
                }
                let after = State { moved: Vec::new(), unreachable: true };
                self.loops.push(LoopState { need, has_value: !expr.ty.is_unit(), inside, after, value: (Ty::Never, Mode::Owned) });
                self.expr(loop_, Need::Read);
                let LoopState { after, value: (ty, mut mode), .. } = self.loops.pop().expect("it was just added");
                if let Some(otherwise) = otherwise {
                    let other = self.expr(otherwise, need);
                    mode = weakest((&ty, mode), (&otherwise.ty, other));
                }
                self.join(after);
                mode
            }
            ExprKind::Break(value) => {
                if let Some(value) = value {
                    let loop_ = self.loops.pop().expect("there is a loop around this");
                    let (need, has_value) = (loop_.need, loop_.has_value);
                    // Variables of the loop end here, so they can be moved out like results.
                    let is_movable = self.is_from(value, &loop_.inside);
                    self.loops.push(loop_);
                    let mode = self.expr(value, if is_movable && has_value { Need::Result } else { need });
                    let loop_ = self.loops.last_mut().expect("there is a loop around this");
                    let mode = weakest((&loop_.value.0, loop_.value.1), (&value.ty, mode));
                    if value.ty != Ty::Never {
                        loop_.value = (value.ty.clone(), mode);
                    }
                }
                let state = self.state.clone();
                let loop_ = self.loops.last_mut().expect("there is a loop around this");
                loop_.after = std::mem::take(&mut loop_.after).join(state);
                self.state.unreachable = true;
                Mode::Owned
            }
            ExprKind::PerField { body, .. } => self.expr(body, if body.ty.is_unit() { Need::Read } else { need }),
            ExprKind::Build { field, value, .. } => {
                self.repeat(|checker| {
                    let done = checker.state.clone();
                    checker.declare(*field, Mode::Owned);
                    checker.own(value);
                    done
                });
                Mode::Owned
            }
            ExprKind::Round(body) => {
                self.rounds.push(State { moved: Vec::new(), unreachable: true });
                self.expr(body, Need::Read);
                let left = self.rounds.pop().expect("it was just added");
                self.join(left);
                Mode::Owned
            }
            ExprKind::Continue => {
                let left = self.rounds.pop().expect("there is a loop around this");
                self.rounds.push(left.join(self.state.clone()));
                self.state.unreachable = true;
                Mode::Owned
            }
            ExprKind::Leave => {
                let left = self.leaving.pop().expect("there is an `Otherwise` around this");
                self.leaving.push(left.join(self.state.clone()));
                self.state.unreachable = true;
                Mode::Owned
            }
            ExprKind::While(condition, body) => {
                self.repeat(|checker| {
                    checker.expr(condition, Need::Read);
                    let done = checker.state.clone();
                    checker.expr(body, Need::Read);
                    done
                });
                self.state.unreachable |= expr.ty == Ty::Never;
                Mode::Owned
            }
            ExprKind::For(id, values, body) => {
                let is_mut = matches!(values.kind, ExprKind::Access(AccessOp::Mut, _));
                let mode = self.expr(values, if is_mut { Need::Change } else { Need::Read });
                let is_copied = mode != Mode::Mut && self.copyable(&self.locals[*id].ty);
                let mode = if is_copied { Mode::Owned } else { mode };
                self.repeat(|checker| {
                    let done = checker.state.clone();
                    checker.declare(*id, mode);
                    checker.comes_from(&[*id], values, Taken::Loop);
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

    /// The parts of a new value. If a function returns that, variables in it are moved without `.give`
    /// as well, unless a later part still uses them.
    fn parts(&mut self, items: &[&Expr], need: Need) {
        for (index, item) in items.iter().enumerate() {
            let need = if need == Need::Result { Need::Result } else { Need::Own };
            let mut used = Vec::new();
            if need == Need::Result {
                mentioned(item, &mut used);
                // Numbers and the like never move.
                used.retain(|path| !self.copyable(&self.locals[path.root].ty));
            }
            let mut later = Vec::new();
            if !used.is_empty() {
                items[index + 1..].iter().for_each(|item| mentioned(item, &mut later));
            }
            let is_needed = used.iter().any(|path| later.iter().any(|other| path.overlaps(other)));
            let mode = self.expr(item, if is_needed { Need::Own } else { need });
            self.must_own(item, mode);
        }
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
        self.origins.remove(&id);
        self.state.moved.retain(|moved| moved.path.root != id);
    }

    fn let_(&mut self, id: LocalId, value: &Expr) {
        let written = written(&self.locals[id].permission);
        let is_changeable = matches!(value.kind, ExprKind::Access(AccessOp::Mut, _) | ExprKind::Call(..));
        if written == Some(PermissionKind::Mut) && !is_changeable {
            self.fail("this variable is `mut`, so its value must be written as `x.mut`", &value.span);
        }
        if let ExprKind::Access(AccessOp::Mut, place) = &value.kind {
            // Without a `break`, there is no way out of a loop but the end and `return`. So it always uses up an iterator that belongs to this function,
            // and another loop over it would do nothing.
            let path = Path::of(place).filter(|path| self.locals[id].name == LOOP && !self.stopped.contains(&id) && !self.locals[path.root].is_captured);
            if let Some(path) = path.filter(|path| self.mode_of(path, place) == Mode::Owned) {
                let message = format!(
                    "this loop uses up `{}`, so write `{0}.give`. `.mut` is for an iterator that belongs to somebody else, who can go on with it",
                    self.show(&path)
                );
                self.fail(message, &value.span);
                return self.declare(id, Mode::Owned);
            }
            self.expr(value, Need::Change);
            return self.declare(id, Mode::Mut);
        }
        let need = match written {
            Some(PermissionKind::Given) => Need::Own,
            _ => Need::Read,
        };
        let known = self.errors.len();
        if self.is_lent(value) {
            self.is_lending = true;
            self.expr(value, Need::Read);
            return self.declare(id, Mode::Lent);
        }
        let mode = self.expr(value, need);
        // Not for what a call in there needs, as in `for (i, line) in file.enumerate()`.
        let is_loop = self.locals[id].name == LOOP && Path::of(value).is_some();
        if let (true, Some(error)) = (is_loop, self.errors.get_mut(known)) {
            if let Some((name, _)) = error.message.split_once(" gets a new owner here") {
                let name = name.trim_matches('`');
                error.message = format!(
                    "this loop uses up `{}`. Write `{0}.give` if nothing else needs it, or `{0}.share` to go through the same items again later",
                    name
                );
            } else if let Some((name, _)) = error.message.split_once(" belongs to the caller") {
                let name = name.trim_matches('`');
                error.message = format!(
                    "this loop moves `{}` forward, which belongs to the caller. Write `{0}.mut` to do that, or `{0}.share` to leave it where it is",
                    name
                );
            }
        }
        let ty = &self.locals[id].ty;
        let mode = match written {
            Some(PermissionKind::Given) => Mode::Owned,
            Some(PermissionKind::Ref) if !self.copyable(ty) => Mode::Borrowed,
            Some(PermissionKind::Mut) => Mode::Mut,
            // Pointing at what a call gives `mut` access to.
            None if mode == Mode::Mut && matches!(value.kind, ExprKind::Call(..)) => Mode::Mut,
            _ if self.copyable(ty) => Mode::Owned,
            _ => mode,
        };
        self.declare(id, mode);
        self.comes_from(&[id], value, Taken::Let);
    }

    /// Remember for advice what these variables borrow from.
    fn comes_from(&mut self, ids: &[LocalId], value: &Expr, how: Taken) {
        let is_plain = matches!(value.kind, ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..));
        let Some(path) = Path::of(value).filter(|_| is_plain && hold_on_the_way(value).is_none()) else { return };
        let mode = self.modes[path.root];
        let origin = Origin {
            shown: self.show(&path),
            how,
            can_move: mode == Mode::Owned && !path.is_element(),
            can_change: matches!(mode, Mode::Owned | Mode::Mut) && !path.is_element(),
        };
        for id in ids {
            if self.modes[*id] == Mode::Borrowed && self.locals[*id].name != LOOP {
                self.origins.insert(*id, origin.clone());
            }
        }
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
            let own = |path: Path| items.iter().any(|item| declared(item).contains(&path.root));
            let ends_here = value_path(item).map_or(false, own);
            let movable = ends_here && self.modes[value_path(item).expect("a path").root] == Mode::Owned;
            mode = self.expr(item, if movable { Need::Result } else { need });
        }
        mode
    }

    fn access(&mut self, op: AccessOp, inner: &Expr, need: Need, span: &Span) -> Mode {
        let path = Path::of(inner);
        match op {
            AccessOp::Mut => {
                // With a `mut` to it, something would only change the reference, and not what it is for.
                if let Ty::Held(Hold::Ref, _) = inner.ty {
                    self.indices(inner);
                    self.fail(self.is_reference(inner), &inner.span);
                    return Mode::Mut;
                }
                if need != Need::Change {
                    let message = "`.mut` is for arguments, results and variables that change something, \
                                   not for values";
                    self.fail(message, span);
                }
                self.indices(inner);
                if let Some(path) = &path {
                    self.read(path, span);
                }
                self.changeable(inner);
                Mode::Mut
            }
            AccessOp::Share => {
                self.expr(inner, Need::Read);
                Mode::Owned
            }
            AccessOp::Ref => {
                self.expr(inner, Need::Read);
                Mode::Owned
            }
            AccessOp::Give => match path {
                None => self.expr(inner, Need::Own),
                Some(path) => {
                    self.indices(inner);
                    self.read(&path, span);
                    match self.mode_of(&path, inner) {
                        _ if path.is_element() && self.copyable(&inner.ty) => {}
                        Mode::Owned => self.give(&path, inner, span),
                        Mode::Shared => {}
                        Mode::Lent => self.kept(path.root, span),
                        Mode::Borrowed | Mode::Mut if self.copyable(&inner.ty) => {}
                        Mode::Borrowed | Mode::Mut => self.not_owned(&path, span),
                    }
                    Mode::Owned
                }
            },
        }
    }

    /// Check the indices in a place, which are values.
    fn indices(&mut self, place: &Expr) {
        match place.whole() {
            Some(whole) => self.indices(whole),
            // As in `people.mut.at(id).name = ...`
            None if place.gives_mut(self.env) => drop(self.expr(place, Need::Read)),
            None => {}
        }
        if let ExprKind::Index(_, index) = &place.kind {
            self.expr(index, Need::Read);
        }
    }

    /// What may be done with a variable, or with a part of it that can be behind a `ref`.
    fn mode_of(&self, path: &Path, expr: &Expr) -> Mode {
        match hold_on_the_way(expr) {
            Some(Hold::Ref) => Mode::Borrowed,
            // Nothing is reached through a function.
            Some(Hold::Mut | Hold::MutParam) | None => self.modes[path.root],
        }
    }

    fn not_owned(&mut self, path: &Path, span: &Span) {
        let name = &self.locals[path.root].name;
        let is_given = |checker: &Self| {
            // The parameters of a function without a name are always borrowed.
            checker.is_param(path.root) && path.fields.is_empty() && !checker.is_closure
        };
        let message = match self.modes[path.root] {
            _ if self.locals[path.root].is_captured => format!(
                "`{}` is borrowed from the function around this one, so it cannot be moved. Use `{0}.share` \
                 for another owner",
                self.show(path)
            ),
            Mode::Mut => {
                let why = if self.is_param(path.root) { "belongs to the caller" } else { "is only borrowed here" };
                let shown = self.show(path);
                match path.is_element() {
                    true => format!("`{}` {}, so it cannot be moved. Use `.share` for another owner, or take it out with `pop`, `remove` or `replace`", shown, why),
                    false => format!(
                        "`{}` {}, so it cannot be moved. Use `{0}.share` for another owner, or `replace({0}.mut, ...)` to put something else there",
                        shown, why
                    ),
                }
            }
            _ if self.origins.get(&path.root).map_or(false, |origin| origin.can_move) => {
                let Origin { shown, how, .. } = &self.origins[&path.root];
                let instead = match how {
                    Taken::Let => format!("Write `let {} = {}.give`", name, shown),
                    Taken::Pattern => format!("Take `{}.give` apart", shown),
                    Taken::Loop => format!("Loop over `{}.give`", shown),
                };
                format!(
                    "`{}` is only borrowed here, so it cannot be moved. {} if nothing else needs `{}`, or use `{0}.share` for another owner",
                    self.show(path),
                    instead,
                    shown
                )
            }
            _ => format!(
                "`{}` is only borrowed here, so it cannot be moved. Use `{0}.share` for another owner{}",
                self.show(path),
                match is_given(self) {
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

    fn path(&mut self, path: &Path, expr: &Expr, need: Need) -> Mode {
        let (ty, span) = (&expr.ty, &expr.span);
        self.read(path, span);
        let mode = self.mode_of(path, expr);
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
            (Need::Result, Mode::Owned) => self.give(path, expr, span),
            (_, Mode::Owned) => {
                let message = format!(
                    "`{}` gets a new owner here. Write `{0}.give` to move it, or `{0}.share` to keep it too{}",
                    self.show(path),
                    // Something that can be a `ref T`.
                    if need == Need::Own && !self.is_iterator(ty) { ", or `.ref` to only borrow it" } else { "" }
                );
                self.fail(message, span);
            }
            _ => self.not_owned(path, span),
        }
        Mode::Owned
    }

    /// Whoever calls a function value only lends the arguments. Nobody would see that a function which owns them gets shares.
    fn owning_function(&mut self, func: &FuncDef, args: &[Ty], span: &Span) {
        let can_replace = |param: &ParamDef| passing(param) == Passing::Mut && !self.env.is_slice(&param.ty) && self.env.is_slice(&param.ty.subst(args));
        if func.params.iter().any(can_replace) {
            self.fail("this function could put another list in the place of a part, which has a fixed length. So its parameter has to be a `mut Slice[...]`, and not any type", span);
        }
        let is_shared = |param: &&ParamDef| passing(param) == Passing::Own && !copyable(self.env, &param.ty.subst(args));
        let Some(first) = func.params.iter().find(is_shared) else { return };
        let name = |param: &ParamDef| param.name.clone().unwrap_or_else(|| "x".to_string());
        let names: Vec<_> = func.params.iter().map(name).collect();
        let passed = func.params.iter().map(|param| match passing(param) {
            Passing::Mut => format!("{}.mut", name(param)),
            _ if is_shared(&param) => format!("{}.share", name(param)),
            _ => name(param),
        });
        let message = format!(
            "`{}` takes `{}` over, but a function that is used as a value only borrows. Write `fn({}) => {0}({})` to give it another owner",
            func.name,
            name(first),
            names.join(", "),
            passed.collect::<Vec<_>>().join(", ")
        );
        self.fail(message, span);
    }

    /// Nobody can get items from it if it is only borrowed.
    fn is_iterator(&self, ty: &Ty) -> bool {
        let Some(id) = self.env.prelude_trait("Iterate") else { return false };
        let mut infer = Infer::new(self.env, &[]);
        let trait_ = TraitRef { id, args: vec![infer.fresh_any()] };
        infer.implementation(ty, &trait_).is_ok()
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
        let by_change = moved.by_change;
        let message = match &by_change {
            Some(whole) => format!("{}. To change what is in `{}`, take `{1}.mut` apart", message, whole),
            None => message,
        };
        let error = Diagnostic::new(message, span.clone());
        self.error(match moved.span == *span {
            _ if by_change.is_some() => error.with_note("changing this part takes it out", moved.span),
            true => error.with_label("moved here, when the loop came by before"),
            false => error.with_note("moved here", moved.span),
        });
    }

    fn give(&mut self, path: &Path, expr: &Expr, span: &Span) {
        if path.is_element() {
            let message = match path.is_part() {
                true => format!("`{}` cannot be moved out, because the others stay. Use `.share` for another owner", self.show(path)),
                false => format!(
                    "`{}` cannot be moved out, because the other elements stay. Use `.share` for another owner, or take it out \
                     with `pop`, `remove` or `replace`",
                    self.show(path)
                ),
            };
            return self.fail(message, span);
        }
        self.moves.insert(expr);
        let place = (expr.span.start, expr.span.end, path.root);
        self.given_away.entry(place).or_default().push(path.root);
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
            self.given_away.entry(place).or_default().push(whole.root);
            path = whole;
        }
    }

    fn moved(&mut self, path: &Path, span: &Span, by_part: bool) {
        let moved = Moved { path: path.clone(), span: span.clone(), by_part, by_change: None };
        self.add_moved(moved);
    }

    fn add_moved(&mut self, moved: Moved) {
        if !self.state.moved.contains(&moved) {
            self.state.moved.push(moved);
        }
    }

    /// Whether the list of this slice could move.
    fn is_own_list(&self, slice: &Expr) -> bool {
        let ExprKind::Call(_, args) = &unconverted(slice).kind else { return false };
        Path::of(&args[0].1).map_or(false, |path| !path.is_element() && self.mode_of(&path, &args[0].1) == Mode::Owned)
    }

    /// Whether this is a part of a list that belongs to somebody else, who still needs the rest of it.
    fn is_others_part(&self, arg: &Expr) -> bool {
        if !self.env.is_slice(arg.ty.unheld()) {
            return false;
        }
        let place = if let ExprKind::Access(AccessOp::Mut, place) = &arg.kind { place } else { arg };
        match Path::of(place) {
            Some(path) => path.fields.is_empty() && self.modes[path.root] == Mode::Mut,
            None => true,
        }
    }

    /// Whether this is what `list[a..b]` calls
    fn is_slice_of(&self, callee: &Callee) -> bool {
        let Callee::Func(id, _) = callee else { return false };
        id.module == PRELUDE && matches!(&self.env.func(*id).name[..], "partOf" | "restOf" | "wholeOf")
    }

    fn call(&mut self, callee: &Callee, args: &[(usize, Expr)], ty: &Ty, need: Need) -> Mode {
        let env = self.env;
        let (passed, result): (Vec<Passing>, &Option<Permission>) = match callee {
            Callee::Func(id, _) => {
                let func = env.func(*id);
                let passed = func.params.iter().map(passing).collect();
                (passed, &func.result_permission)
            }
            Callee::TraitMember { trait_, member, .. } => {
                let member = &env.trait_(trait_.id).members[*member];
                (member.params.iter().map(passing).collect(), &member.result_permission)
            }
            Callee::Value(function) => {
                self.is_lending = true;
                self.expr(function, Need::Read);
                (function.ty.function_params().iter().map(value_passing).collect(), &None)
            }
        };
        let mut changed: Vec<(Path, &Span)> = Vec::new();
        // In the order of the program
        let (lent, others): (Vec<_>, Vec<_>) = args.iter().partition(|(index, arg)| passed[*index] == Passing::Mut && arg.is_lent(env));
        for (index, arg) in others.into_iter().chain(lent) {
            let known = self.errors.len();
            self.is_lending = match callee {
                Callee::Func(id, _) => is_lending_to(env, &env.func(*id).params[*index]),
                Callee::TraitMember { trait_, member, .. } => is_lending_to(env, &env.trait_(trait_.id).members[*member].params[*index]),
                Callee::Value(function) => function.ty.function_params()[*index].is_changing(),
            };
            match passed[*index] {
                Passing::Borrow | Passing::Own if matches!(unconverted(arg).kind, ExprKind::Access(AccessOp::Mut, _)) || arg.is_lent_part(env) => {
                    self.fail("the function does not change this, so it is passed without `.mut`", &arg.span);
                }
                // `return list[1..]` moves the whole list, like `return list` does.
                Passing::Borrow if need == Need::Result && self.is_slice_of(callee) && Path::of(arg).map_or(false, |path| !path.is_element() && self.mode_of(&path, arg) == Mode::Owned) => {
                    self.expr(arg, Need::Result);
                    return Mode::Owned;
                }
                Passing::Borrow => {
                    let mode = self.expr(arg, Need::Read);
                    if mode == Mode::Owned && self.is_released(arg) && self.can_borrow_from(callee, *index, ty) {
                        self.fail(
                            format!(
                                "this would release the `{}` right away, but what this call gives can borrow from it. Keep it in a variable first",
                                self.env.show(&arg.ty)
                            ),
                            &arg.span,
                        );
                    }
                }
                Passing::Own => self.own(arg),
                Passing::Mut => {
                    if self.is_others_part(arg) {
                        let is_slice = match callee {
                            Callee::Func(id, _) => env.is_slice(&env.func(*id).params[*index].ty),
                            Callee::TraitMember { .. } => false,
                            Callee::Value(_) => true,
                        };
                        if !is_slice {
                            let message = "this function could put another list in the place of this part, which has a fixed length. So its parameter has to be a `mut Slice[...]`, and not any type";
                            self.fail(message, &arg.span);
                        }
                    }
                    // A part of a part is only there during the same call.
                    let is_part_of_it = matches!(callee, Callee::Func(id, _) if id.module == PRELUDE && matches!(&env.func(*id).name[..], "mutPartOf" | "mutRestOf"));
                    if arg.is_lent_part(env) && !is_part_of_it && matches!(written(result), Some(PermissionKind::Mut)) {
                        self.fail("what this call gives would be in a part that is only there during the call. Change the elements by their positions in the list", &arg.span);
                    }
                    if let Some(path) = self.mut_argument(arg) {
                        if changed.iter().any(|(other, _)| other.overlaps(&path)) {
                            let message = format!("`{}` is passed as `mut` twice in one call", self.show(&path));
                            self.fail(message, &arg.span);
                        }
                        changed.push((path, &arg.span));
                    }
                }
            }
            self.explain_passing(callee, *index, arg, passed[*index], known);
        }
        // A later argument could have moved it.
        for (path, span) in changed {
            self.read(&path, span);
        }
        match written(result) {
            Some(PermissionKind::Ref) => Mode::Borrowed,
            Some(PermissionKind::Mut) => Mode::Mut,
            _ => Mode::Owned,
        }
    }

    /// Whether a function says that its result can borrow from this argument. Without names, it can be from each.
    fn can_borrow_from(&self, callee: &Callee, index: usize, ty: &Ty) -> bool {
        let (params, permission, origins, result) = match callee {
            Callee::Func(id, _) => {
                let func = self.env.func(*id);
                (&func.params, &func.result_permission, &func.origins, &func.result)
            }
            Callee::TraitMember { trait_, member, .. } => {
                let member = &self.env.trait_(trait_.id).members[*member];
                (&member.params, &member.result_permission, &member.origins, &member.result)
            }
            Callee::Value(_) => return self.env.is_referring(ty),
        };
        let is_named = |origins: &Vec<crate::ast::Place>| origins.iter().any(|place| params[index].name.as_ref() == Some(&place.root));
        (permission.is_some() || self.env.is_referring(result)) && origins.as_ref().map_or(true, is_named)
    }

    /// Show what the parameter says, for new errors about this argument.
    fn explain_passing(&mut self, callee: &Callee, index: usize, arg: &Expr, passed: Passing, known: usize) {
        let (module, param) = match callee {
            Callee::Func(id, _) => (id.module, &self.env.func(*id).params[index]),
            Callee::TraitMember { trait_, member, .. } => (trait_.id.module, &self.env.trait_(trait_.id).members[*member].params[index]),
            Callee::Value(_) => return,
        };
        let note = match passed {
            Passing::Borrow => "it is only read, as this says",
            Passing::Mut => "it can be changed, as this says",
            Passing::Own => "it gets a new owner, as this says",
        };
        for mut error in self.errors.split_off(known) {
            if error.span == arg.span && error.notes.is_empty() {
                error.notes.push(Note::within(note, param.span.clone(), module));
            }
            self.error(error);
        }
    }

    fn mut_argument(&mut self, arg: &Expr) -> Option<Path> {
        match &arg.kind {
            ExprKind::Access(AccessOp::Mut, place) => {
                self.indices(place);
                if let Some(path) = Path::of(place) {
                    self.read(&path, &arg.span);
                }
                self.changeable(place).then(|| Path::of(place))?
            }
            ExprKind::Coerce(inner) if matches!(inner.kind, ExprKind::Access(AccessOp::Mut, _)) => {
                if let (ExprKind::Access(_, place), Ty::Held(Hold::Ref, _)) = (&inner.kind, &inner.ty) {
                    self.fail(self.is_reference(place), &place.span);
                    return None;
                }
                let message = format!(
                    "a `mut` argument must have exactly the type of the parameter for now: expected `{}`, found `{}`",
                    self.env.show(&arg.ty),
                    self.env.show(&inner.ty)
                );
                self.fail(message, &arg.span);
                None
            }
            ExprKind::Call(callee, args) if arg.is_lent_part(self.env) => {
                self.call(callee, args, &arg.ty, Need::Read);
                None
            }
            // Passing on what another call gives access to.
            ExprKind::Call(callee, _) if !self.is_slice_of(callee) => {
                if self.expr(arg, Need::Read) != Mode::Mut {
                    self.fail("only a variable or its fields can be changed", &arg.span);
                }
                None
            }
            _ => {
                // A list that became a slice
                let list = match &unconverted(arg).kind {
                    ExprKind::Call(callee, args) if self.is_slice_of(callee) => Some((Path::of(&args[0].1), args.len() > 1)),
                    _ => None,
                };
                let name = match list {
                    Some((Some(path), is_part)) => self.show(&path) + if is_part { "[a..b]" } else { "" },
                    _ => Path::of(arg).map_or("x".to_string(), |path| self.show(&path)),
                };
                self.fail(format!("this can be changed by the call, so it must be passed as `{}.mut`", name), &arg.span);
                self.expr(arg, Need::Read);
                None
            }
        }
    }

    fn assign(&mut self, target: &Expr) {
        if self.is_others_part(target) {
            self.fail("this can be a part of a longer list, so it cannot become another list. Change its elements, as in `for x in part.mut: x = ...`", &target.span);
        }
        self.indices(target);
        let Some(path) = Path::of(target) else {
            self.changeable(target);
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
        while let Some(object) = root.whole() {
            // The type argument can have a more specific type for the field than its bound says.
            if let (ExprKind::Field(_, name), Ty::Param(_) | Ty::Hidden(..), Ty::Named(..) | Ty::Meet(_)) =
                (&root.kind, &object.ty, &root.ty)
            {
                let message = format!(
                    "field `{}` of a `{}` cannot be changed, because its exact type is not known",
                    name, self.env.show(&object.ty)
                );
                self.fail(message, &place.span);
                return false;
            }
            root = object;
        }
        let is_lent = root.gives_mut(self.env);
        if !is_lent && !matches!(root.kind, ExprKind::Local(_)) {
            self.fail(unchangeable(place), &place.span);
            return false;
        }
        if hold_on_the_way(place).is_some() {
            let message = match &root.ty {
                Ty::Held(Hold::Ref, _) => self.is_reference(root),
                _ => "this is behind a `ref`, so it cannot be changed".to_string(),
            };
            self.fail(message, &place.span);
            return false;
        }
        let ExprKind::Local(id) = root.kind else { return true };
        let name = &self.locals[id].name;
        let message = match self.modes[id] {
            Mode::Owned | Mode::Mut => return true,
            Mode::Lent => format!("`{}` is a function that is only borrowed, so it cannot be changed", name),
            Mode::Shared if !self.is_param(id) && !self.locals[id].is_captured && self.locals[id].name != LOOP => {
                format!("`{0}` comes from a constant, so it cannot be changed. With `.share` after the constant, `{0}` is independent of it", name)
            }
            Mode::Shared => format!("`{}` comes from a constant, so it cannot be changed", name),
            Mode::Borrowed if self.is_param(id) && !self.is_closure => {
                // A `ref` would only be copied as one.
                let is_copied = !matches!(root.ty, Ty::Held(..)) && self.copyable(&root.ty);
                let own = match is_copied {
                    true => format!(". Or write `let {0} = {0}` first to change a copy", name),
                    false if self.is_single(&root.ty) => String::new(),
                    false => format!(". Or write `let {0} = {0}.share` first to change one of your own", name),
                };
                format!("`{0}` can only be read here. To change it, declare it as `{0}: mut ...`{1}", name, own)
            }
            Mode::Borrowed => format!("`{}` is only borrowed here, so it cannot be changed{}", name, self.how_to_change(id)),
        };
        self.fail(message, &place.span);
        false
    }

    /// Whether a type is `without copy` although everything in it could be copied, such as `Random`. Then a second one is most likely
    /// a mistake, and nothing should suggest it.
    fn is_single(&self, ty: &Ty) -> bool {
        let facts = Infer::new(self.env, &[]).facts(ty.unheld());
        !facts.fields.is_empty() && facts.fields.values().all(|ty| copyable(self.env, ty))
    }

    /// What to write instead, for a variable that only borrows.
    /// Why something with the type `ref T` cannot be changed.
    fn is_reference(&self, place: &Expr) -> String {
        match &place.kind {
            ExprKind::Local(id) => {
                let name = &self.locals[*id].name;
                let how = self.how_to_change(*id);
                let how = if how.is_empty() { format!(". Write `.share` where `{}` gets its value for one of your own", name) } else { how };
                format!("`{}` is a `ref`, so it cannot be changed{}", name, how)
            }
            _ => "this gives a `ref`, which cannot be changed. Put a `.share` of it into a variable for one of your own".to_string(),
        }
    }

    fn how_to_change(&self, id: LocalId) -> String {
        let local = &self.locals[id];
        match self.origins.get(&id).filter(|origin| origin.can_change) {
            Some(Origin { shown, how: Taken::Let, .. }) => {
                let own = match self.is_single(&local.ty) {
                    true => String::new(),
                    false => format!(", or `let {} = {}.share` for one of your own", local.name, shown),
                };
                format!(". Write `let {} = {}.mut` to change `{1}`{}", local.name, shown, own)
            }
            Some(Origin { shown, how: Taken::Pattern, .. }) => {
                format!(". Take `{}.mut` apart to change `{0}`, or `{0}.share` for one of your own", shown)
            }
            // Loops and `match` know that already.
            _ => local.item.clone().unwrap_or_default(),
        }
    }

    fn match_(&mut self, value: &Expr, arms: &[(Pattern, Expr)], ty: &Ty, need: Need) -> Mode {
        // With `match x.mut`, the variables of the pattern can change parts of `x`.
        let is_mut = matches!(value.kind, ExprKind::Access(AccessOp::Mut, _));
        let mut source = value_path(value);
        let read = self.expr(value, if is_mut { Need::Change } else { Need::Read });
        let mode = match source.as_ref().map_or(read, |path| self.mode_of(path, unconverted(value))) {
            Mode::Mut if source.is_some() => Mode::Borrowed,
            mode => mode,
        };
        if hold_on_the_way(unconverted(value)).is_some() {
            source = None;
        }
        // The variable has a `ref`, but not what is behind it.
        let mode = match unconverted(value).ty {
            Ty::Held(..) => {
                source = None;
                Mode::Borrowed
            }
            _ => mode,
        };
        let need = if ty.is_unit() { Need::Read } else { need };
        let before = self.state.clone();
        let mut after = State { moved: Vec::new(), unreachable: true };
        let mut found: Option<(&Ty, Mode)> = None;
        for (pattern, body) in arms {
            self.state = before.clone();
            self.bind(pattern, mode, &source);
            // Changing a part that is not `mut` takes it out of the whole, which would keep the
            // old one.
            if let (Some(source), Mode::Owned) = (&source, mode) {
                if let Some(span) = changed_part(pattern, body) {
                    if self.aliases.values().any(|alias| alias == source) {
                        // `x.mut` is no advice if the part is needed for good.
                        let is_given = gives_part(pattern, body);
                        let is_plain = !matches!(value.kind, ExprKind::Access(..));
                        let by_change = (is_plain && !is_given).then(|| self.show(source));
                        self.add_moved(Moved { path: source.clone(), span, by_part: true, by_change });
                    }
                }
            }
            // Parts of a new value end with the arm, so they can be moved out like results.
            let is_new = value_path(body).map_or(false, |path| {
                source.is_none() && mode == Mode::Owned && binds(pattern, path.root)
            });
            let arm = self.expr(body, if is_new { Need::Result } else { need });
            let is_taken = source.is_none() || takes(pattern, body, &self.moves);
            if is_taken && mode == Mode::Owned && !matches!(value.kind, ExprKind::Access(AccessOp::Share, _)) {
                self.check_left_out(pattern);
            }
            // Variables that are only read stay part of the whole.
            if source.is_some() && mode == Mode::Owned && !is_taken {
                let mut variables = Vec::new();
                bound(pattern, &mut variables);
                for id in variables {
                    if !self.copyable(&self.locals[id].ty) {
                        self.modes[id] = Mode::Borrowed;
                    }
                }
            }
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
            Pattern::Any | Pattern::Is(_) | Pattern::Or(_) => {}
            Pattern::Bind(id) => {
                let ty = &self.locals[*id].ty;
                let copied = mode != Mode::Mut && self.copyable(ty);
                self.declare(*id, if copied { Mode::Owned } else { mode });
                if let (Some(source), Mode::Owned, false) = (source, mode, copied) {
                    self.aliases.insert(*id, source.clone());
                }
            }
            Pattern::Each { variant, is_first, values, .. } => {
                if *is_first {
                    self.declare(*variant, Mode::Owned);
                }
                values.iter().for_each(|id| self.declare(*id, Mode::Borrowed));
            }
            Pattern::Held(_, inner) => self.bind(inner, Mode::Borrowed, &None),
            Pattern::Part(_, inner) | Pattern::Several { inner, .. } => self.bind(inner, mode, source),
            Pattern::Variant { values, .. } | Pattern::Tuple(values) => {
                values.iter().for_each(|value| self.bind(value, mode, source));
            }
            Pattern::Fields { fields, .. } => fields.iter().for_each(|(_, value)| self.bind(value, mode, source)),
        }
    }

    /// Whether something runs when a new value is released. A share leaves the original.
    fn is_released(&self, value: &Expr) -> bool {
        let is_share = matches!(value.kind, ExprKind::Access(AccessOp::Share, _));
        !is_share && !matches!(value.ty, Ty::Held(..)) && self.env.is_cleaning(&value.ty)
    }

    /// The same if only some fields of a new or moved value are used.
    fn check_kept(&mut self, value: &Expr, mode: Mode, is_kept: &dyn Fn(&str) -> bool) {
        if mode != Mode::Owned || !self.is_released(value) {
            return;
        }
        if cleaning_field(self.env, &value.ty, is_kept).is_none() {
            return;
        }
        let place = match &unconverted(value).kind {
            ExprKind::Access(AccessOp::Give, place) => place,
            _ => value,
        };
        let variable = Path::of(unconverted(place)).filter(|path| !self.locals[path.root].name.is_empty());
        let message = match variable {
            Some(path) => format!(
                "this would release the rest of `{}` right away. Only move the fields that are needed, and it keeps the others",
                self.show(&path)
            ),
            None => released(self.env, &value.ty),
        };
        self.fail(message, &value.span);
    }

    /// What a pattern does not mention is released once the value is taken apart. For a `Cleanup`, that has to be written.
    fn check_left_out(&mut self, pattern: &Pattern) {
        match pattern {
            // What this leaves out is found out for each enum.
            Pattern::Any | Pattern::Is(_) | Pattern::Bind(_) | Pattern::Each { .. } | Pattern::Held(..) => {}
            Pattern::Part(_, inner) | Pattern::Several { inner, .. } => self.check_left_out(inner),
            Pattern::Variant { values, .. } | Pattern::Tuple(values) | Pattern::Or(values) => values.iter().for_each(|value| self.check_left_out(value)),
            Pattern::Fields { of, fields, span } => {
                fields.iter().for_each(|(_, value)| self.check_left_out(value));
                if let Some(name) = cleaning_field(self.env, of, &|name| fields.iter().any(|(other, _)| other == name)) {
                    let message = format!("this would release `{}` right away. Keep the whole value in a variable and take that apart", name);
                    // Other modules cannot write the name of a private one.
                    let mut named = of.members().iter().flat_map(|ty| Infer::new(self.env, &[]).facts(ty).named);
                    let message = match named.any(|(id, ..)| self.env.type_(id).private.contains(&name)) {
                        true => message,
                        false => format!("{}, or write `{} = _`", message, name),
                    };
                    self.error(Diagnostic::new(message, span.clone()));
                }
            }
        }
    }
}

/// A field with a `Cleanup` in it that is not kept.
pub fn cleaning_field(env: &Env, ty: &Ty, is_kept: &dyn Fn(&str) -> bool) -> Option<String> {
    let infer = Infer::new(env, &[]);
    let mut fields = ty.members().iter().flat_map(|ty| infer.facts(ty).fields);
    fields.find(|(name, ty)| !is_kept(name) && env.is_cleaning(ty)).map(|(name, _)| name)
}

/// The error for using a part of a new value with a `Cleanup`.
pub fn released(env: &Env, ty: &Ty) -> String {
    format!("this would release the `{}` right away, before its parts are used. Keep it in a variable first", env.show(ty))
}

/// Why a place cannot start with this. For a variable, there is no reason.
pub fn not_a_place(start: &Expr) -> Option<&'static str> {
    Some(match &start.kind {
        ExprKind::Local(_) => return None,
        ExprKind::Call(..) if matches!(start.ty, Ty::Held(Hold::Ref, _)) => "what this call gives is a `ref`, which can only be read",
        ExprKind::Call(..) => "what this call gives is a value of its own, so nobody would see the change. Put it into a variable first",
        ExprKind::Coerce(inner) if matches!(inner.ty.unheld(), Ty::Union(_)) => {
            "the fields of an `A | B` can only be read. Use `match x.mut` to change them"
        }
        ExprKind::Block(_) => "this map comes from a call, so its values can only be changed after it was put into a variable",
        _ => "only a variable, a field, or what a call gives as a `mut` can be assigned to",
    })
}

/// Why something cannot be changed that is not a variable or a part of one.
fn unchangeable(place: &Expr) -> &'static str {
    let root = place.start();
    match &root.kind {
        ExprKind::Call(..) | ExprKind::Block(_) | ExprKind::Coerce(_) => not_a_place(root).expect("it is no variable"),
        _ => "only a variable or its fields can be changed",
    }
}

/// Whether an expression has a `.give` of something that the pattern found.
fn gives_part(pattern: &Pattern, body: &Expr) -> bool {
    let mut found = match &body.kind {
        ExprKind::Access(AccessOp::Give, place) => Path::of(place).map_or(false, |path| binds(pattern, path.root)),
        _ => false,
    };
    body.children(&mut |child| found |= gives_part(pattern, child));
    found
}

/// The variables that a statement adds to its block.
pub fn declared(item: &Expr) -> Vec<LocalId> {
    let mut found = Vec::new();
    match &item.kind {
        ExprKind::Let(id, _) => found.push(*id),
        ExprKind::Destructure(pattern, ..) => bound(pattern, &mut found),
        _ => {}
    }
    found
}

/// All variables that are declared in an expression.
pub fn variables(expr: &Expr, found: &mut HashSet<LocalId>) {
    found.extend(declared(expr));
    match &expr.kind {
        ExprKind::For(id, ..) | ExprKind::Build { field: id, .. } => drop(found.insert(*id)),
        ExprKind::Match(_, arms) => {
            let mut variables = Vec::new();
            arms.iter().for_each(|(pattern, _)| bound(pattern, &mut variables));
            found.extend(variables);
        }
        _ => {}
    }
    expr.children(&mut |child| variables(child, found));
}

/// Whether the value could be changed through the result: a `.mut`, or something that ends in one.
fn can_be_mut(expr: &Expr) -> bool {
    expr.ty == Ty::Never
        || matches!(
            expr.kind,
            ExprKind::Access(AccessOp::Mut, _)
                | ExprKind::Call(..)
                | ExprKind::Block(_)
                | ExprKind::If(..)
                | ExprKind::Match(..)
                | ExprKind::Otherwise(..)
                | ExprKind::Return(_)
        )
}

/// If a place is reached through a `ref`, or is one that is used as its contents.
pub fn hold_on_the_way(expr: &Expr) -> Option<Hold> {
    let object = expr.whole()?;
    hold_on_the_way(object).or(match object.ty {
        Ty::Held(hold, _) => Some(hold),
        _ => None,
    })
}

pub fn unconverted(expr: &Expr) -> &Expr {
    match &expr.kind {
        ExprKind::Coerce(inner) | ExprKind::Name(inner) => unconverted(inner),
        _ => expr,
    }
}

/// Where an arm changes a variable of its pattern.
pub fn changed_part(pattern: &Pattern, body: &Expr) -> Option<Span> {
    let place = match &body.kind {
        ExprKind::Access(AccessOp::Mut, place) | ExprKind::Assign(place, _) => Path::of(place),
        ExprKind::Closure(closure) => {
            let mut changed = closure.captures.iter().filter(|capture| capture.changes);
            changed.find_map(|capture| Path::of(&capture.place).filter(|path| binds(pattern, path.root)))
        }
        _ => None,
    };
    if place.map_or(false, |path| binds(pattern, path.root)) {
        return Some(body.span.clone());
    }
    let mut found = None;
    body.children(&mut |child| found = found.take().or_else(|| changed_part(pattern, child)));
    found
}

pub fn binds(pattern: &Pattern, id: LocalId) -> bool {
    match pattern {
        Pattern::Any | Pattern::Is(_) | Pattern::Or(_) => false,
        Pattern::Bind(other) => *other == id,
        Pattern::Each { values, .. } => *values == Some(id),
        Pattern::Held(_, inner) | Pattern::Part(_, inner) | Pattern::Several { inner, .. } => binds(inner, id),
        Pattern::Variant { values, .. } | Pattern::Tuple(values) => {
            values.iter().any(|value| binds(value, id))
        }
        Pattern::Fields { fields, .. } => fields.iter().any(|(_, value)| binds(value, id)),
    }
}

/// The variables and fields that an expression uses.
fn mentioned(expr: &Expr, found: &mut Vec<Path>) {
    match Path::of(expr) {
        Some(path) => found.push(path),
        None => expr.children(&mut |child| mentioned(child, found)),
    }
}

/// The variable or field that an expression gives, also when its type changes.
fn value_path(expr: &Expr) -> Option<Path> {
    Path::of(unconverted(expr))
}

/// What can be done with a value that comes from one of two places.
fn weakest(a: (&Ty, Mode), b: (&Ty, Mode)) -> Mode {
    let modes = match (a, b) {
        ((Ty::Never, _), (_, mode)) | ((_, mode), (Ty::Never, _)) => return mode,
        ((_, a), (_, b)) => [a, b],
    };
    [Mode::Borrowed, Mode::Mut, Mode::Shared].into_iter().find(|mode| modes.contains(mode)).unwrap_or(Mode::Owned)
}
