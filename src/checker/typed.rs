//! The result of type checking: every name, method, conversion and type argument is resolved.


use super::body::{check_const, check_func};
use super::constants;
use super::index::Index;
use super::names::Names;
use super::permissions::is_mut;
use super::types::*;
use crate::ast::{AccessOp, BinaryOp, Literal, Permission, UnaryOp};
use crate::diagnostics::{Diagnostic, Span};
use std::collections::{BTreeMap, HashSet};
use std::borrow::Cow;

/// All modules, checked. This is what later compiler stages work from.
#[derive(Debug)]
pub struct Checked<'a> {
    pub env: Env,
    pub modules: Vec<CheckedModule>,
    /// The modules that each of them imports.
    pub imports: Vec<Vec<usize>>,
    /// Functions that an earlier build has checked. Their bodies here mean nothing, but `body` can check them again.
    pub skipped: HashSet<FuncId>,
    pub(super) sources: Definitions<'a>,
}

/// Where the bodies of functions come from.
pub struct Definitions<'a>(pub(super) Vec<Names<'a>>);

impl std::fmt::Debug for Definitions<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "{} modules", self.0.len())
    }
}

impl Definitions<'_> {
    /// A body before all types are known. Nothing if there is a mistake in it, or a type that is not known yet.
    pub fn early_body(&self, env: &Env, id: FuncId) -> Option<Body> {
        whole(check_func(env, &self.0, id)).map(constants::called)
    }

    pub fn early_constant(&self, env: &Env, id: ConstId) -> Option<Body> {
        whole(check_const(env, &self.0, id, &self.0[id.module].consts[id.index].value)).map(constants::called)
    }
}

fn whole((mut body, errors): (Body, Vec<Diagnostic>)) -> Option<Body> {
    let mut is_whole = errors.is_empty() && !body.locals.iter().any(|local| local.ty.has_error());
    body.visit(&mut |ty| is_whole &= !ty.has_error(), &mut |_| {});
    is_whole.then_some(body)
}

impl Checked<'_> {
    /// The body of a function, also if it was skipped. An earlier build has found no mistakes in it then.
    pub fn body(&self, id: FuncId) -> Cow<'_, Body> {
        if !self.skipped.contains(&id) {
            return Cow::Borrowed(&self.modules[id.module].funcs[id.index]);
        }
        let (body, errors) = check_func(&self.env, &self.sources.0, id);
        assert!(errors.is_empty(), "this was right before: {:?}", errors);
        Cow::Owned(body)
    }

    /// An error for each function with a `yield`, since there is no code for them yet. Files do not include the library.
    pub fn generators(&self) -> Vec<(usize, Diagnostic)> {
        let bodies = self.modules.iter().enumerate().flat_map(|(module, checked)| checked.funcs.iter().enumerate().map(move |(index, body)| (FuncId { module, index }, body)));
        let found = bodies.filter(|(_, body)| body.yields.is_some());
        let message = "functions with a `yield` can be checked, but not compiled yet";
        found.map(|(id, _)| (id.module - 1, Diagnostic::new(message, self.env.func(id).span.clone()))).collect()
    }
}

/// Bodies are in the order of their definitions in the interface.
#[derive(Debug, Default)]
pub struct CheckedModule {
    pub funcs: Vec<Body>,
    pub consts: Vec<Body>,
}

/// The variables that an expression gives away, or a part of them, by where it is, and the variable that it starts from. The same place can be there
/// several times, once for each round of a `const for`.
pub type Gives = BTreeMap<(usize, usize, LocalId), Vec<LocalId>>;

#[derive(Debug, Clone)]
pub struct Body {
    /// The parameters, then the variables in the order they appear.
    pub locals: Vec<Local>,
    pub value: Expr,
    /// The type that others only know as `FuncDef::hides`, with the type parameters of the function.
    pub hidden: Option<Ty>,
    /// The type of the values that a generator gives. Then `value` has none, and nobody knows `hidden` yet.
    pub yields: Option<Ty>,
    /// Each `const` in it, like a function without parameters that is only called once, by the compiler. Of what is around it, it only captures variables for
    /// variants, in the order of `ExprKind::Fixed`. It can use those before it.
    pub fixed: Vec<Closure>,
    pub gives: Gives,
    /// Each `**order` and `*pair`, as they are in errors about their fields or values.
    pub spreads: Vec<(Span, String)>,
    /// What names in it refer to, if somebody wants to know.
    pub index: Option<Box<Index>>,
}

#[derive(Debug, Clone)]
pub struct Local {
    pub name: String,
    /// Where its name was written first.
    pub origin: Option<Span>,
    pub ty: Ty,
    /// As written in a `let`, as in `let x: ref T = ...`. `given` is only for those that the compiler makes.
    pub permission: Option<Permission>,
    /// Its value comes from outside, also if it is captured.
    pub is_param: bool,
    /// It is a variable of the function around this one.
    pub is_captured: bool,
    /// For an item of a loop, or a part of what a `match` takes apart: how to change the original, or nothing if that is not possible.
    pub item: Option<String>,
    /// The same for a `let` whose value is another variable, or a part of one. Such a variable can get another value for its own use, so
    /// this is only about changes of its fields.
    pub copy_of: Option<String>,
    /// What a `match` without `.mut` takes apart, if that is a variable, or a part of one. A change moves this part out of it.
    pub part_of: Option<String>,
    /// How the compiler gets its value.
    pub known: Option<Box<Known>>,
    /// It is the field of a `const for` in something that a trait offers. This parameter stands for the type of that field. For a variant, it is a tuple with
    /// references to its values, and the next parameter is a tuple of the values themselves.
    pub part: Option<Param>,
    pub holding: Holding,
}

/// A variable whose value the compiler knows, so that a `const` can use it. Only while a body is checked.
#[derive(Debug, Clone)]
pub struct Known {
    pub value: KnownValue,
    /// What takes that apart, and which variable of it this is.
    pub pattern: Pattern,
    pub id: LocalId,
    /// For a `const let`, which only the compiler has: how many normal branches and loops are around it.
    pub variable: Option<usize>,
}

#[derive(Debug, Clone)]
pub enum KnownValue {
    /// Without any variables in it.
    Is(Expr),
    /// The item of this loop over a list.
    Item(usize),
    /// In a `const`, another variable of that.
    Outside(LocalId),
    /// The variable for the variant of a `match` in something that a trait offers, by its type parameter. It is known once that is written out.
    Variant(Param),
    /// What a `const let` is at the start of a round of this loop, which has several of them.
    State(usize, usize),
    /// What this gives, with the values of its first variables. It is only computed if something needs it.
    Of(Box<Closure>, Vec<(LocalId, Box<Known>)>),
    /// One of `Body::fixed`.
    Fixed(Box<FixedValue>),
}

#[derive(Debug, Clone)]
pub struct FixedValue {
    pub number: usize,
    /// In loops over lists, it is a table, and is read at the position of the round in each of these.
    pub loops: Vec<usize>,
    /// The type parameters of the variants that it needs.
    pub variants: Vec<usize>,
    /// Inside of a `const if`, it is an `Option`, with a value if the compiler gets there.
    pub is_guarded: bool,
    /// The type of the value, and that of the constant.
    pub ty: Ty,
    pub whole: Ty,
}

/// What a variable is at run time.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Holding {
    /// It has a value of its own.
    Own,
    /// It can only be read, and what it was borrowed from stays the same while it is used.
    Borrow,
    /// It points at another variable, or a part of one, which can be changed through it.
    Pointer,
}

/// Position in `Body::locals`.
pub type LocalId = usize;

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Literal(Literal),
    Local(LocalId),
    Const(ConstId),
    /// The number that a type parameter like `N: size` stands for.
    Size(Ty),
    /// `T.fields`, a `Vec` of all fields. Gone once all types are known, except in what a trait offers.
    Fields(Ty),
    /// `T.variants`, the same for an enum.
    Variants(Ty),
    /// `T.name`, which is gone at the same time.
    TypeName(Ty),
    /// `field.default`, an `Option`. It is gone once somebody knows which field that is.
    Default(Box<Expr>),
    /// The body of a loop over fields. In something that a trait offers, nobody knows yet which ones there are, and the parameter stands for the type of
    /// this one. Its value in `x` is an `Index`.
    PerField { field: LocalId, part: Ty, body: Box<Expr> },
    /// A value of a type with these parts, made in a loop over all of them: `T(const for field in T.fields: field = ...)`. For a variant, that is the variable for
    /// it. The value is a `PerField` for this field. Only in something that is written once for all such types.
    Build { field: LocalId, variant: Option<LocalId>, value: Box<Expr> },
    /// A function used as a value.
    Func(FuncId, Vec<Ty>),
    /// A function without a name.
    Closure(Box<Closure>),
    /// `const f(x)`, by its position in `Body::fixed`. In something that a trait offers, it can need variables for the variants around it, which are known once that is
    /// written out. `constants::collect` turns it into a `Const`.
    Fixed(usize, Vec<Expr>),
    Tuple(Vec<Expr>),
    /// Every field of the expression's type, in the order they are evaluated.
    Record(Vec<(String, Expr)>),
    /// Position of the variant in the enum.
    Variant(usize, Vec<Expr>),
    /// `x.dyn`, whose type says for which trait.
    Dyn(Box<Expr>),
    /// An `A` as an `A | B`. The type of the value is exactly one of those.
    OneOf(Box<Expr>),
    /// Gives the value a name. The representation stays the same.
    Name(Box<Expr>),
    Field(Box<Expr>, String),
    /// An element of a `Vec`.
    Index(Box<Expr>, Box<Expr>),
    /// The elements of a new `Vec`.
    List(Vec<Expr>),
    /// To another number type, or between `char` and numbers. Stops the program if it does not fit.
    Convert(Box<Expr>),
    Access(AccessOp, Box<Expr>),
    /// Operands are always built-in types. Other operators are method calls.
    Unary(UnaryOp, Box<Expr>),
    Binary(Box<Expr>, BinaryOp, Box<Expr>),
    /// Each argument with the position of its parameter, in the order they are evaluated.
    Call(Callee, Vec<(usize, Expr)>),
    /// Converts a value to a supertype, by keeping only the fields that the type has. Or from an
    /// `A | B` to one with more types, or to something that all of its types are.
    Coerce(Box<Expr>),
    /// The value is that of the last expression, or none if the block has the type `()`.
    Block(Vec<Expr>),
    Let(LocalId, Box<Expr>),
    /// `let (a, b) = value`. If the pattern does not match every value, the last expression is for the others, and never finishes.
    Destructure(Pattern, Box<Expr>, Option<Box<Expr>>),
    /// The first is a `Local` or a `Field` of one.
    Assign(Box<Expr>, Box<Expr>),
    Return(Option<Box<Expr>>),
    If(Box<Expr>, Box<Expr>, Option<Box<Expr>>),
    While(Box<Expr>, Box<Expr>),
    /// The iterated value is a `Range` or a `Vec`.
    For(LocalId, Box<Expr>, Box<Expr>),
    Match(Box<Expr>, Vec<(Pattern, Expr)>),
    /// The first, but the second where that gets to a `Leave`. For conditions that share an `else`, and for the end of a `while let`.
    Otherwise(Box<Expr>, Box<Expr>),
    /// Go to the second part of the `Otherwise` around this. In between are only `If`, `Match` and `While`, and no variables but
    /// those of patterns.
    Leave,
    /// A loop that a `Break` can stop, with what happens if none does. The value is that of the `Break`, or of the second part.
    Loop(Box<Expr>, Option<Box<Expr>>),
    /// The body of a loop, which a `Continue` ends.
    Round(Box<Expr>),
    /// Leave the `Loop` around this, with a value if that has one.
    Break(Option<Box<Expr>>),
    /// Go to the end of the `Round` around this.
    Continue,
    /// The next value of a generator, which goes on from here when somebody asks for another one.
    Yield(Box<Expr>),
    /// The body of a prelude function that the compiler supplies.
    Builtin,
    /// An error was reported here.
    Error,
}

#[derive(Debug, Clone)]
pub struct Closure {
    pub captures: Vec<Capture>,
    /// The first of its variables are the parameters.
    pub params: usize,
    pub result: Ty,
    pub body: Body,
}

/// A variable of the function around it that the body uses, or a field of one.
#[derive(Debug, Clone)]
pub struct Capture {
    pub place: Expr,
    /// What it is in the body.
    pub id: LocalId,
    pub changes: bool,
}

#[derive(Debug, Clone)]
pub enum Callee {
    Func(FuncId, Vec<Ty>),
    /// A member of a trait, for a type that is or contains a type parameter. The function is
    /// known once the type arguments are.
    TraitMember { trait_: TraitRef, member: usize, ty: Ty },
    Value(Box<Expr>),
}

#[derive(Debug, Clone)]
pub enum Pattern {
    Any,
    Bind(LocalId),
    /// Exactly this literal, whose type is the built-in one that the value has or is based on.
    Is(Box<Expr>),
    Tuple(Vec<Pattern>),
    /// Some fields of a value of this type, which can be an `A | B`.
    Fields { of: Ty, fields: Vec<(String, Pattern)>, span: Span },
    /// The value is behind a `ref`.
    Held(Hold, Box<Pattern>),
    /// For an `A | B`, the only value is the one of that type.
    Variant { of: Cases, index: usize, values: Vec<Pattern> },
    /// For an `A | B | C`, any of the types that a name stands for, such as `B | C`. What is in it is for all of them.
    Several { of: Vec<Ty>, part: Ty, inner: Box<Pattern> },
    /// The value of an `A | B | C` can only have this type here, such as `B | C`, since the arms above
    /// have the others.
    Part(Ty, Box<Pattern>),
    /// `variant(*values)` in something that a trait offers to every enum. The type parameter `part` stands for a tuple with references to these values. If it
    /// `is_first`, the arm is there for each variant, and this sets the variable for it. Otherwise it is the same one again.
    Each { variant: LocalId, part: Ty, is_first: bool, values: Option<LocalId> },
    /// Any of these, which have no variables.
    Or(Vec<Pattern>),
}

impl Body {
    /// Every type and expression in it, also in what the compiler computes.
    pub fn visit(&mut self, on_type: &mut dyn FnMut(&mut Ty), on_expr: &mut dyn FnMut(&mut Expr)) {
        self.value.visit(on_type, on_expr);
        self.fixed.iter_mut().for_each(|closure| closure.visit(on_type, on_expr));
    }
}

impl Closure {
    pub fn visit(&mut self, on_type: &mut dyn FnMut(&mut Ty), on_expr: &mut dyn FnMut(&mut Expr)) {
        self.captures.iter_mut().for_each(|capture| capture.place.visit(on_type, on_expr));
        self.body.value.visit(on_type, on_expr);
        self.body.locals.iter_mut().for_each(|local| on_type(&mut local.ty));
        on_type(&mut self.result);
    }
}

impl Expr {
    /// For a field or an element, what it is a part of.
    pub fn whole(&self) -> Option<&Expr> {
        match &self.kind {
            ExprKind::Field(object, _) | ExprKind::Index(object, _) => Some(object),
            _ => None,
        }
    }

    /// The variable or value that a place starts with.
    pub fn start(&self) -> &Expr {
        self.whole().map_or(self, Expr::start)
    }

    /// Whether this is a call whose result is a `mut`.
    pub fn gives_mut(&self, env: &Env) -> bool {
        let ExprKind::Call(callee, _) = &self.kind else { return false };
        match callee {
            Callee::Func(id, _) => is_mut(&env.func(*id).result_permission),
            Callee::TraitMember { trait_, member, .. } => is_mut(&env.trait_(trait_.id).members[*member].result_permission),
            Callee::Value(_) => false,
        }
    }

    /// Whether this is `list[a..b].mut`, which is only an argument, and lends something that is there until the call is done.
    pub fn is_lent_part(&self, env: &Env) -> bool {
        matches!(&self.kind, ExprKind::Call(Callee::Func(id, _), _) if id.module == PRELUDE && matches!(&env.func(*id).name[..], "mutPartOf" | "mutRestOf"))
    }

    /// Whether an argument is what another call lends, or a part of that, or an element. This is only looked up when the call with this argument starts, after
    /// all others, because these could use or change what it is a part of.
    pub fn is_lent(&self, env: &Env) -> bool {
        fn has_index(place: &Expr) -> bool {
            matches!(place.kind, ExprKind::Index(..)) || place.whole().map_or(false, has_index)
        }
        match &self.kind {
            ExprKind::Access(AccessOp::Mut, place) => place.start().gives_mut(env) || has_index(place),
            _ => self.gives_mut(env),
        }
    }

    /// The values that a new one is made from.
    pub fn parts(&self) -> &[Expr] {
        match &self.kind {
            ExprKind::Tuple(items) | ExprKind::List(items) | ExprKind::Variant(_, items) => items,
            ExprKind::Dyn(inner) | ExprKind::OneOf(inner) => std::slice::from_ref(inner),
            _ => &[],
        }
    }

    /// Call `each` on the expressions directly inside this one.
    pub fn children(&self, each: &mut dyn FnMut(&Expr)) {
        match &self.kind {
            ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Const(_)
            | ExprKind::Size(_)
            | ExprKind::Fields(_)
            | ExprKind::Variants(_)
            | ExprKind::TypeName(_)
            | ExprKind::Func(..)
            | ExprKind::Return(None)
            | ExprKind::Leave
            | ExprKind::Continue
            | ExprKind::Break(None)
            | ExprKind::Builtin
            | ExprKind::Error => {}
            ExprKind::Tuple(items)
            | ExprKind::List(items)
            | ExprKind::Variant(_, items)
            | ExprKind::Block(items) => {
                items.iter().for_each(each)
            }
            // The body has variables of its own, so it is not a part of this expression.
            ExprKind::Closure(closure) => closure.captures.iter().for_each(|capture| each(&capture.place)),
            ExprKind::Fixed(_, variants) => variants.iter().for_each(each),
            ExprKind::Record(fields) => fields.iter().for_each(|(_, expr)| each(expr)),
            ExprKind::Name(inner)
            | ExprKind::Dyn(inner)
            | ExprKind::OneOf(inner)
            | ExprKind::Field(inner, _)
            | ExprKind::Convert(inner)
            | ExprKind::Access(_, inner)
            | ExprKind::Unary(_, inner)
            | ExprKind::Coerce(inner)
            | ExprKind::Default(inner)
            | ExprKind::Let(_, inner)
            | ExprKind::Round(inner)
            | ExprKind::Yield(inner)
            | ExprKind::PerField { body: inner, .. }
            | ExprKind::Build { value: inner, .. }
            | ExprKind::Break(Some(inner))
            | ExprKind::Return(Some(inner)) => each(inner),
            ExprKind::Binary(a, _, b)
            | ExprKind::Index(a, b)
            | ExprKind::Assign(a, b)
            | ExprKind::Otherwise(a, b)
            | ExprKind::While(a, b)
            | ExprKind::For(_, a, b) => {
                each(a);
                each(b);
            }
            ExprKind::Destructure(_, value, otherwise) | ExprKind::Loop(value, otherwise) => {
                each(value);
                otherwise.iter().for_each(|expr| each(expr));
            }
            ExprKind::If(condition, then, otherwise) => {
                each(condition);
                each(then);
                otherwise.iter().for_each(|expr| each(expr));
            }
            ExprKind::Match(value, arms) => {
                each(value);
                arms.iter().for_each(|(_, expr)| each(expr));
            }
            ExprKind::Call(callee, args) => {
                if let Callee::Value(function) = callee {
                    each(function);
                }
                args.iter().for_each(|(_, expr)| each(expr));
            }
        }
    }

    /// Like `children`, to change them.
    pub fn children_mut(&mut self, each: &mut dyn FnMut(&mut Expr)) {
        match &mut self.kind {
            ExprKind::Literal(_)
            | ExprKind::Local(_)
            | ExprKind::Const(_)
            | ExprKind::Size(_)
            | ExprKind::Fields(_)
            | ExprKind::Variants(_)
            | ExprKind::TypeName(_)
            | ExprKind::Func(..)
            | ExprKind::Return(None)
            | ExprKind::Leave
            | ExprKind::Continue
            | ExprKind::Break(None)
            | ExprKind::Builtin
            | ExprKind::Error => {}
            ExprKind::Tuple(items)
            | ExprKind::List(items)
            | ExprKind::Variant(_, items)
            | ExprKind::Block(items) => {
                items.iter_mut().for_each(each)
            }
            // The body has variables of its own, so it is not a part of this expression.
            ExprKind::Closure(closure) => closure.captures.iter_mut().for_each(|capture| each(&mut capture.place)),
            ExprKind::Fixed(_, variants) => variants.iter_mut().for_each(each),
            ExprKind::Record(fields) => fields.iter_mut().for_each(|(_, expr)| each(expr)),
            ExprKind::Name(inner)
            | ExprKind::Dyn(inner)
            | ExprKind::OneOf(inner)
            | ExprKind::Field(inner, _)
            | ExprKind::Convert(inner)
            | ExprKind::Access(_, inner)
            | ExprKind::Unary(_, inner)
            | ExprKind::Coerce(inner)
            | ExprKind::Default(inner)
            | ExprKind::Let(_, inner)
            | ExprKind::Round(inner)
            | ExprKind::Yield(inner)
            | ExprKind::PerField { body: inner, .. }
            | ExprKind::Build { value: inner, .. }
            | ExprKind::Break(Some(inner))
            | ExprKind::Return(Some(inner)) => each(inner),
            ExprKind::Binary(a, _, b)
            | ExprKind::Index(a, b)
            | ExprKind::Assign(a, b)
            | ExprKind::Otherwise(a, b)
            | ExprKind::While(a, b)
            | ExprKind::For(_, a, b) => {
                each(a);
                each(b);
            }
            ExprKind::Destructure(_, value, otherwise) | ExprKind::Loop(value, otherwise) => {
                each(value);
                otherwise.iter_mut().for_each(|expr| each(expr));
            }
            ExprKind::If(condition, then, otherwise) => {
                each(condition);
                each(then);
                otherwise.iter_mut().for_each(|expr| each(expr));
            }
            ExprKind::Match(value, arms) => {
                each(value);
                arms.iter_mut().for_each(|(_, expr)| each(expr));
            }
            ExprKind::Call(callee, args) => {
                if let Callee::Value(function) = callee {
                    each(function);
                }
                args.iter_mut().for_each(|(_, expr)| each(expr));
            }
        }
    }

    /// Visit every type and expression below and including this one, children first. Also goes into
    /// the bodies of functions without a name.
    pub fn visit(&mut self, on_type: &mut dyn FnMut(&mut Ty), on_expr: &mut dyn FnMut(&mut Expr)) {
        self.children_mut(&mut |child| child.visit(on_type, on_expr));
        if let ExprKind::Closure(closure) = &mut self.kind {
            closure.body.value.visit(on_type, on_expr);
        }
        self.own_types(on_type);
        on_expr(self);
    }

    /// All types that are part of this expression, but not of those inside it.
    pub fn own_types(&mut self, on_type: &mut dyn FnMut(&mut Ty)) {
        match &mut self.kind {
            ExprKind::Func(_, args) | ExprKind::Call(Callee::Func(_, args), _) => {
                args.iter_mut().for_each(|ty| on_type(ty))
            }
            ExprKind::Size(ty) | ExprKind::Fields(ty) | ExprKind::Variants(ty) | ExprKind::TypeName(ty) => on_type(ty),
            ExprKind::Call(Callee::TraitMember { ty, trait_, .. }, _) => {
                on_type(ty);
                trait_.args.iter_mut().for_each(|ty| on_type(ty));
            }
            ExprKind::Closure(closure) => {
                closure.body.locals.iter_mut().for_each(|local| on_type(&mut local.ty));
                on_type(&mut closure.result);
            }
            ExprKind::Match(_, arms) => arms.iter_mut().for_each(|(pattern, _)| pattern.types(on_type)),
            ExprKind::Destructure(pattern, ..) => pattern.types(on_type),
            _ => {}
        }
        on_type(&mut self.ty);
    }
}

impl Pattern {
    /// Change which variables it sets.
    pub fn variables(&mut self, each: &mut dyn FnMut(&mut LocalId)) {
        match self {
            Pattern::Any | Pattern::Is(_) => {}
            Pattern::Bind(id) => each(id),
            Pattern::Each { variant, values, .. } => {
                each(variant);
                values.iter_mut().for_each(each);
            }
            Pattern::Held(_, inner) | Pattern::Part(_, inner) | Pattern::Several { inner, .. } => inner.variables(each),
            Pattern::Tuple(values) | Pattern::Variant { values, .. } | Pattern::Or(values) => values.iter_mut().for_each(|value| value.variables(each)),
            Pattern::Fields { fields, .. } => fields.iter_mut().for_each(|(_, value)| value.variables(each)),
        }
    }

    pub fn types(&mut self, on_type: &mut dyn FnMut(&mut Ty)) {
        match self {
            Pattern::Each { part, .. } => on_type(part),
            Pattern::Any | Pattern::Bind(_) => {}
            Pattern::Is(value) => value.visit(on_type, &mut |_| {}),
            Pattern::Held(_, inner) => inner.types(on_type),
            Pattern::Part(ty, inner) => {
                on_type(ty);
                inner.types(on_type);
            }
            Pattern::Several { of, part, inner } => {
                of.iter_mut().for_each(|ty| on_type(ty));
                on_type(part);
                inner.types(on_type);
            }
            Pattern::Tuple(values) | Pattern::Or(values) => values.iter_mut().for_each(|value| value.types(on_type)),
            Pattern::Fields { of, fields, .. } => {
                on_type(of);
                fields.iter_mut().for_each(|(_, value)| value.types(on_type));
            }
            Pattern::Variant { of, values, .. } => {
                if let Cases::Union(types) = of {
                    types.iter_mut().for_each(|ty| on_type(ty));
                }
                values.iter_mut().for_each(|value| value.types(on_type));
            }
        }
    }
}
