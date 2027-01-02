//! Step 4: check one function body or constant, using only the merged interfaces.
//!
//! Checking is bidirectional. `expr` finds the type of an expression, with the type that the
//! context expects as a hint. `check` also requires the result to fit that type.

use super::borrows;
use super::captures;
use super::constants;
use super::foreign;
use super::index::{self, Index, Kind as Suggested, Suggestion, Target, Use, MARKER};
use super::infer::{Implementation, Infer, Kind, IGNORED_RESULT};
use super::interface::{count, how_many, was, Resolver, TypeParam};
use super::names::Names;
use super::offers;
use super::patterns;
use super::permissions;
use super::typed::{self, Callee, Expr, ExprKind, Holding, Known, KnownValue, Local, LocalId, Pattern};
use super::types::*;
use crate::ast::{self, AssignExpr, PartsKind, Permission, BinaryOp, BlockExpr, ControlExpr, Literal, Statement, UnaryOp};
use crate::diagnostics::{Diagnostic, Note, Span, Spanned};
use crate::hints;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// At a type that was written, for a value that does not fit.
const BECAUSE: &str = "this asks for it";

/// For a `let` with an `else`.
const ALWAYS_FITS: &str = "this fits every value, so the `else` would never be used. Leave it out";

/// What happens to the value of a block or branch.
#[derive(Clone)]
enum Want {
    /// It is not used.
    Nothing,
    /// It is used, and its type decides that of the whole.
    Value,
    /// It must have this type.
    Type(Ty),
}

/// A bound that the type arguments of a call must satisfy. Checked at the end of the body, when
/// all types are known.
struct Obligation {
    ty: Ty,
    bound: Bound,
    span: Span,
    /// What asks for it, and where it says so.
    asked_by: (String, Written),
    /// What all parts have to be, of a tuple or record.
    of_parts: Option<(PartsKind, Bound)>,
}

/// The variables of one function.
struct Frame {
    locals: Vec<Local>,
    scopes: Vec<HashMap<String, LocalId>>,
    result: Ty,
    /// What a function without a name uses of the one around it: the variable there, the variable
    /// here, and where.
    captures: Vec<(LocalId, LocalId, Span)>,
    /// The loops around this.
    loops: Vec<Loop>,
    /// It is a `const`, which no `return` can leave.
    is_const: bool,
    /// It is what a `const for` goes through, which the program or the compiler computes.
    is_head: bool,
}

/// What a `const for` goes through, if that is a list.
struct ConstList {
    /// How the compiler gets it, with the variables of other loops that it uses.
    list: typed::Closure,
    known: Vec<(LocalId, Box<Known>)>,
    /// The loops around it that it depends on.
    needs: BTreeSet<usize>,
    item: Ty,
    /// Each `const let` that the loop changes: a list with what it is at the start of each round, and its type.
    states: Vec<(Known, Ty)>,
    /// Each `const if` around the loop.
    guards: Vec<Guard>,
    /// Something needs the position of the round.
    is_counted: bool,
}

fn is(value: bool) -> Known {
    let value = Expr { kind: ExprKind::Literal(Literal::Bool(value)), ty: Ty::Prim(Prim::Bool), span: 0..0 };
    condition(KnownValue::Is(value))
}

fn condition(value: KnownValue) -> Known {
    Known { value, pattern: Pattern::Bind(0), id: 0, variable: None }
}

/// What this branch always leaves, if it does.
fn what_leaves(branch: &Expr) -> Option<Leaves> {
    if let ExprKind::If(_, yes, Some(no)) = &branch.kind {
        // All branches of an `elif`. If they leave different things, only what is certain counts.
        return match (what_leaves(yes), what_leaves(no)) {
            (Some(a), Some(b)) => Some(if a == b { a } else { Leaves::Function }),
            _ => None,
        };
    }
    if branch.ty != Ty::Never {
        return None;
    }
    Some(match last(branch).kind {
        ExprKind::Continue => Leaves::Round,
        ExprKind::Break(_) => Leaves::Loop,
        _ => Leaves::Function,
    })
}

/// The condition of a `const if`, and what it has to be here.
type Guard = (Known, bool);

/// What a branch of a `const if` leaves, as with `const if x == 2: continue`.
#[derive(Clone, Copy, PartialEq)]
enum Leaves {
    Round,
    Loop,
    Function,
}

struct Left {
    what: Leaves,
    /// The position of its condition in `guards`.
    guard: usize,
    /// What each `const let` was there.
    scopes: Vec<HashMap<String, LocalId>>,
}

/// The variables for the item and the states of loops over lists, where a constant is computed for each round.
/// Also those for a variant in something that a trait offers, by the position of its type parameter.
type Items = BTreeMap<(usize, Option<usize>), (LocalId, Ty)>;

/// No loop has such a number.
const VARIANT: usize = usize::MAX;

/// No state either. This is for how many rounds there were before.
const POSITION: usize = usize::MAX;

/// What a `const for` over tuples takes from them in each round.
enum Part {
    /// One value of the tuple with this position in the list of all.
    Of(usize),
    /// Which round this is.
    Position,
    /// A field of this type, with the names of all.
    Field(Ty, Vec<(String, Ty)>),
    /// A variant of this enum, with the names of all.
    Variant(Ty, Vec<String>),
    Both(Box<Part>, Box<Part>),
}

/// Instead of the number of rounds, for something that is written once for all tuples.
const ANY_LENGTH: usize = usize::MAX;

/// What is after the `in` of a `const for`.
enum Source {
    /// The part of each round, all tuples, and how many rounds there are.
    Tuples(Part, Vec<Expr>, usize),
    Other(Expr),
}

impl Part {
    /// There are more tuples before those of this one.
    fn shift(&mut self, by: usize) {
        match self {
            Part::Of(tuple) => *tuple += by,
            Part::Position | Part::Field(..) | Part::Variant(..) => {}
            Part::Both(a, b) => {
                a.shift(by);
                b.shift(by);
            }
        }
    }

    /// The type of the variable in this round, if it is a single one that has a type of its own.
    fn type_in(&self, round: usize, types: &[Vec<Ty>]) -> Option<Ty> {
        match self {
            Part::Of(tuple) => Some(types[*tuple][round].clone()),
            Part::Field(_, fields) => Some(fields[round].1.clone()),
            _ => None,
        }
    }

    /// The types in this round.
    fn shown(&self, round: usize, types: &[Vec<Ty>], checker: &BodyChecker) -> String {
        match self {
            Part::Of(tuple) => checker.described(&types[*tuple][round]),
            Part::Position => "the position".to_string(),
            Part::Field(_, fields) => format!("`{}`, which is {}", fields[round].0, checker.described(&fields[round].1)),
            Part::Variant(_, variants) => format!("`{}`", variants[round]),
            Part::Both(a, b) => format!("{} and {}", a.shown(round, types, checker), b.shown(round, types, checker)),
        }
    }
}

struct Loop {
    /// Each `break` and the `else`.
    branches: Branches,
    /// It never ends without a `break`, or has an `else`. So it always has a value.
    is_covered: bool,
    /// Not in what it goes through, or its conditions.
    is_in_body: bool,
    /// While the value of a `break` is checked.
    is_in_break: bool,
    has_break: bool,
    has_continue: bool,
    /// A `break` with a value, and one without.
    given: Option<Span>,
    plain: Option<Span>,
}

impl Frame {
    fn new(result: Ty) -> Self {
        Frame { locals: Vec::new(), scopes: vec![HashMap::new()], result, captures: Vec::new(), loops: Vec::new(), is_const: false, is_head: false }
    }

    fn find(&self, name: &str) -> Option<LocalId> {
        self.scopes.iter().rev().find_map(|scope| scope.get(name)).copied()
    }
}

pub struct BodyChecker<'a> {
    /// The definition that this is the body of, and its type parameters, if functions without a name can have types of their own in there.
    home: Option<(Home, &'a [GenericParam])>,
    /// How many of them have one.
    numbers: usize,
    /// What the result has to be, if that is only known as a function.
    hides: Vec<Option<Ty>>,
    /// For the next function without a name: `.dyn` comes after it.
    is_on_heap: bool,
    env: &'a Env,
    names: &'a [Names<'a>],
    module: usize,
    infer: Infer<'a>,
    frame: Frame,
    /// Results of functions without a name that never return. Nothing may say what they are.
    endless: Vec<Ty>,
    /// Obligations whose traits have arguments, which can decide types that are not known yet.
    deciding: Vec<usize>,
    /// Values that nothing is done with. If they are a `Result`, that is a mistake.
    ignored: Vec<(Ty, Option<FuncId>, Span)>,
    /// What an `if let` or `while let` takes apart without an `else`, and the name at the start of the pattern.
    left_out: Vec<(Ty, String, &'static str, Span)>,
    /// The variables of the current pattern that are for an `A | B`.
    unions: Vec<(LocalId, Vec<Ty>)>,
    /// How the pattern that is being checked gets its values, and what an arm has to start with for `*values` in it: `let values = (a.ref, b.ref)`.
    taking: Taking,
    gathered: Vec<Expr>,
    /// The variable of a `const for` around an arm, until the pattern has it.
    first_variant: Option<LocalId>,
    /// While the second pattern of `A(x) | B(x)` or a later one is checked: where the first one has the variables. For editors, they are the same.
    same_names: HashMap<String, Span>,
    /// How often the program has the code that is being checked, because of such patterns around it.
    copies: usize,
    /// How many of these loops over the variants of a known type there are around this.
    in_variants: usize,
    /// Names for the types of fields, from `const for field: F in ...`.
    type_names: Vec<(String, Ty)>,
    /// Each `const if` around this, and how many normal branches and loops there are, which the compiler cannot decide.
    guards: Vec<Guard>,
    runtime: usize,
    /// Each `const if` before this that has left a round, loop or function. The rest is only reached if its condition is not so.
    left: Vec<Left>,
    /// How the compiler gets the values of the tuples that a `const for` goes through, if they are written there: `(n, 1)`.
    written: Vec<Vec<Option<KnownValue>>>,
    /// A constant has no function that `?` could return from.
    is_constant: bool,
    /// Where the function says what it gives.
    result_span: Option<Span>,
    /// Something was wrong that another error is about.
    has_hidden_error: bool,
    /// Arguments that were checked to find out which method is called, by their address.
    checked: HashMap<*const Spanned<ast::Expr>, Expr>,
    /// Values after `**` that are not a variable, which have to be there before the call.
    hoisted: Vec<Expr>,
    spreads: Vec<(Span, String)>,
    /// Those of them whose type is a type parameter, until the call around them has looked. There can be more fields than the bound has.
    open_spreads: Vec<(Span, String, String)>,
    /// The type of the result, if others only know its traits.
    hidden: Vec<Ty>,
    /// The type of the values that this function gives with `yield`.
    yields: Option<Ty>,
    /// This is the default of a field or parameter.
    in_default: bool,
    /// Each `const` so far.
    fixed: Vec<typed::Closure>,
    /// `Local::item` of the loop that starts here.
    item: String,
    /// All `const for` over lists so far, and the one that starts here.
    lists: Vec<ConstList>,
    known_loop: Option<usize>,
    /// Which obligations are from which round of a `const for`, and what to say about it.
    rounds: Vec<(std::ops::Range<usize>, Note, bool)>,
    /// The type parameter for those that ask, in what a trait offers.
    offered_to: Option<Ty>,
    /// The functions around the one that is being checked, outermost first.
    outer: Vec<Frame>,
    obligations: Vec<Obligation>,
    /// Integer literals, to check that they fit their type.
    integers: Vec<(Ty, u64, bool, Span)>,
    /// Unknowns that an annotation would settle, with what to say if nothing does.
    unknowns: Vec<(Ty, String, Span)>,
    errors: Vec<Diagnostic>,
    /// What names refer to, if somebody wants to know, and the types that they have.
    index: Option<Box<Index>>,
    shown: Vec<(usize, Ty)>,
}

type Args = [(Option<Spanned<String>>, Spanned<ast::Expr>)];

/// Where something that is called is defined, for errors.
#[derive(Clone, Default)]
struct Places {
    module: usize,
    whole: Option<Span>,
    params: Vec<Span>,
}

impl Places {
    fn of(module: usize, whole: &Span, params: &[ParamDef]) -> Self {
        Places { module, whole: Some(whole.clone()), params: params.iter().map(|param| param.span.clone()).collect() }
    }
}

/// Stands for a body that nobody looks at.
pub fn nothing() -> typed::Body {
    typed::Body { locals: Vec::new(), value: error_expr(&(0..0)), gives: Default::default(), hidden: Vec::new(), yields: None, fixed: Vec::new(), spreads: Vec::new(), index: None }
}

pub fn check_func(env: &Env, names: &[Names], id: FuncId) -> (typed::Body, Vec<Diagnostic>) {
    let def = env.func(id);
    let (offer, args) = match &def.made {
        None if !env.is_offer(id) => {
            let (body, errors, _) = check_written(env, names, id);
            return (body, errors);
        }
        None => {
            // Nobody calls it like this.
            let (body, errors, _) = check_written(env, names, id);
            let locals = body.locals.into_iter().take(def.params.len()).collect();
            let value = unit_expr(ExprKind::Block(Vec::new()), &(0..0));
            return (typed::Body { locals, value, index: body.index, ..nothing() }, errors);
        }
        Some(Made { offer, args }) => (*offer, args),
    };
    let (body, errors, extra) = check_written(env, names, offer);
    // These are reported once, where they are written.
    if !errors.is_empty() {
        return (nothing(), Vec::new());
    }
    let mut body = offers::write_out(env, &def.generics, offered_to(env, offer), &body, args, extra);
    if let Some((param, _)) = constants::open_type(&mut body) {
        let message = format!("`{}` cannot be made for this type, since it has a `const` that depends on `{}`. Write it yourself", def.name, param);
        return (nothing(), vec![Diagnostic::new(message, def.span.clone())]);
    }
    // This finds out again what is moved, now that each field is a place of its own. What is an error in a loop cannot be one without it, except that a
    // change can be useless if there is no next round.
    // But only now, it is known if there is a `Cleanup`.
    let mut wrong = permissions::check(env, Some(def), &body, &[]).errors;
    if let Some(error) = wrong.drain(..).next() {
        let message = format!("`{}` cannot be made for this type, so write it yourself. In what the trait offers, {}", def.name, error.message);
        return (nothing(), vec![Diagnostic::new(message, def.span.clone())]);
    }
    check_ownership(env, Some(def), &mut body);
    (body, Vec::new())
}

fn offered_to(env: &Env, offer: FuncId) -> usize {
    match env.func(offer).owner {
        Owner::Impl(id) => env.impl_(id).offered_to.expect("it is an offer"),
        _ => unreachable!("only traits offer something"),
    }
}

/// The body of something that is written once for all tuples or records, for this shape. It is right, since the values can be of any type there.
pub fn check_shape(env: &Env, id: FuncId, body: &typed::Body, shape: &PartsShape) -> (FuncDef, typed::Body) {
    let (def, mut body) = offers::for_shape(env, id, body, shape);
    // This finds out again what is moved, now that each value is a place of its own.
    let wrong = permissions::check(env, Some(&def), &body, &[]).errors;
    assert!(wrong.is_empty(), "this was right for all of them: {:?}", wrong);
    check_ownership(env, Some(&def), &mut body);
    (def, body)
}

/// Also gives how many type parameters were added for the fields of a type.
fn check_written(env: &Env, names: &[Names], id: FuncId) -> (typed::Body, Vec<Diagnostic>, usize) {
    let func = names[id.module].funcs[id.index].func;
    let def = env.func(id);
    let is_foreign = foreign::is_foreign(env, id, &func.body);
    if is_foreign || env.is_library(id.module) && is_builtin(&func.body) {
        let locals = def.params.iter().map(|param| Local {
            name: param.name.clone().unwrap_or_default(),
            origin: None,
            ty: param.ty.clone(),
            permission: None,
            is_param: true,
            is_captured: false,
            holding: Holding::Own,
            item: None,
            copy_of: None,
            part_of: None,
            body: None,
            known: None,
            part: None,
        });
        let value =
            Expr { kind: ExprKind::Builtin, ty: def.result.clone(), span: func.ident_span.clone() };
        return (typed::Body { locals: locals.collect(), value, gives: Default::default(), hidden: Vec::new(), yields: None, fixed: Vec::new(), spreads: Vec::new(), index: None }, if is_foreign { foreign::check(env, id) } else { Vec::new() }, 0);
    }
    let body = &func.body;
    let mut checker = BodyChecker::new(env, names, id.module, &def.generics, def.given());
    if func.has_yield {
        checker.generator(def, &func.rtn);
    } else if !def.hides.is_empty() {
        // The first value decides, and all others have to be the same.
        checker.hidden = def.hides.iter().map(|_| checker.infer.fresh_any()).collect();
        checker.frame.result = def.given().with_hidden(&checker.hidden);
        checker.hides = def.hides.iter().map(|part| part.bound.ty.as_ref().filter(|ty| matches!(ty, Ty::Func(..))).map(|ty| ty.with_hidden(&checker.hidden))).collect();
    }
    checker.in_default = ast::is_default(&def.name);
    // What is written out for several types or shapes would have the same function several times.
    if env.any_shape(id).is_none() && !env.is_offer(id) {
        checker.home = Some((Home::Func(id), &def.generics));
    }
    for param in &def.params {
        let id = checker.declare(param.name.clone().unwrap_or_default(), param.ty.clone());
        checker.frame.locals[id].is_param = true;
    }
    for (id, item) in func.args.iter().enumerate() {
        checker.declared(id, &item.name_span);
    }
    if let Owner::Impl(owner) = def.owner {
        checker.offered_to = env.impl_(owner).offered_to.map(|_| env.impl_(owner).target.clone());
    }
    let want = Want::Type(checker.frame.result.clone());
    checker.result_span = Some(func.rtn.1.clone());
    let before = checker.errors.len();
    let value = checker.assigned(body, want);
    let because = if func.has_yield { "a `yield` gives the values of this, so there is none at the end" } else { BECAUSE };
    checker.explain_since(before, &results(body), None, Some(Note::new(because, func.rtn.1.clone())));
    let with = |arg: &Ty| arg.with_hidden(&checker.hidden);
    let bounds = def.hides.iter().map(|HiddenPart { bound, .. }| {
        let traits = bound.traits.iter().map(|trait_| TraitRef { id: trait_.id, args: trait_.args.iter().map(with).collect() }).collect();
        Bound { ty: bound.ty.as_ref().map(with), traits }
    });
    let bounds: Vec<Bound> = bounds.collect();
    // In `-> Iterate[Iterate[i32]]`, the first says what the second is.
    for (ty, bound) in checker.hidden.clone().iter().zip(&bounds) {
        if checker.infer.open_kind(ty).is_none() {
            for trait_ in &bound.traits {
                let _ = checker.infer.implementation(ty, trait_);
            }
        }
    }
    for ((ty, part), bound) in checker.hidden.clone().into_iter().zip(&def.hides).zip(bounds) {
        checker.hides(ty, &bound, part, &func.rtn.1, &value, &results(body));
    }
    let extra = checker.infer.generics.len() - def.generics.len();
    let (mut body, mut errors) = checker.finish(value);
    if let (Some((part, span)), true) = (offers::escaping(&body.value, def.generics.len()), errors.is_empty()) {
        errors.push(Diagnostic::new(format!("this has the `{}`, which is another one in each round of the loop. So it cannot be used outside of that", part.name), span));
    }
    if let (Some((param, span)), true) = (constants::open_type(&mut body).filter(|_| !env.is_offer(id)), errors.is_empty()) {
        let message = format!("a `const` is computed once, so it cannot depend on `{}`", param);
        errors.push(Diagnostic::new(message, span));
    }
    if errors.is_empty() {
        errors = check_ownership(env, Some(def), &mut body);
    }
    (body, errors, extra)
}

fn check_ownership(env: &Env, func: Option<&FuncDef>, body: &mut typed::Body) -> Vec<Diagnostic> {
    let mut errors = check_ownership_with(env, func, body, &[]);
    // Several fields of one `**order` have the same place, and so have the values of a `*pair`.
    let mut reported: Vec<Span> = Vec::new();
    // A `const for` in brackets leads to several values with the same mistake.
    let mut seen: Vec<(Span, String)> = Vec::new();
    errors.retain(|error| {
        let this = (error.span.clone(), error.message.clone());
        let is_new = !seen.contains(&this);
        seen.push(this);
        is_new
    });
    errors.retain_mut(|error| {
        let Some((span, shown)) = body.spreads.iter().find(|(span, _)| *span == error.span) else { return true };
        let field = error.message.split('`').nth(1).and_then(|path| path.rsplit('.').next()).unwrap_or_default().to_string();
        let (part, all) = match shown.starts_with("**") {
            true => (format!("field `{}`", field), "fields"),
            false => (format!("a value in `{}`", shown), "values"),
        };
        if error.message.contains(" gets a new owner here") {
            error.message = format!("{} gets a new owner here. Write `{1}.give` to move the {2}, or `{1}.share` to keep them too", part, shown, all);
        } else if error.message.contains("so it cannot be moved") {
            error.message = format!("{} cannot be moved from here. Write `{}.share` for another owner", part, shown);
        }
        let is_first = !reported.contains(span);
        reported.push(span.clone());
        is_first
    });
    errors
}

/// `captured` says what a function without a name can do with the variables of the one around it.
fn check_ownership_with(
    env: &Env,
    func: Option<&FuncDef>,
    body: &mut typed::Body,
    captured: &[(LocalId, permissions::Mode)],
) -> Vec<Diagnostic> {
    let found = permissions::check(env, func, body, captured);
    if !found.errors.is_empty() {
        return found.errors;
    }
    body.gives = found.gives.clone();
    for (local, mode) in body.locals.iter_mut().zip(&found.modes) {
        local.holding = match mode {
            permissions::Mode::Owned | permissions::Mode::Shared => Holding::Own,
            permissions::Mode::Borrowed => Holding::Borrow,
            permissions::Mode::Mut => Holding::Pointer,
        };
    }
    let mut errors = borrows::check(env, func, body, &found);
    check_closures(env, &mut body.value, &found, &mut errors);
    errors
}

/// Functions without a name are checked like others, once it is known what they capture.
fn check_closures(
    env: &Env,
    expr: &mut Expr,
    found: &permissions::Ownership,
    errors: &mut Vec<Diagnostic>,
) {
    expr.children_mut(&mut |child| check_closures(env, child, found, errors));
    let ExprKind::Closure(closure) = &mut expr.kind else { return };
    let captured = found.captured.get(&(&**closure as *const _)).cloned().unwrap_or_default();
    let func = borrows::signature(closure, &expr.span);
    errors.append(&mut check_ownership_with(env, Some(&func), &mut closure.body, &captured));
}

fn is_builtin(body: &AssignExpr) -> bool {
    match body {
        AssignExpr::Expr(expr) => match &expr.0 {
            ast::Expr::QualifiedIdent(name) => name.to_string() == "builtin",
            _ => false,
        },
        _ => false,
    }
}

pub fn check_const(
    env: &Env,
    names: &[Names],
    id: ConstId,
    value: &Spanned<ast::Expr>,
) -> (typed::Body, Vec<Diagnostic>) {
    let ty = &env.const_(id).ty;
    let mut checker = BodyChecker::new(env, names, id.module, &[], ty.clone());
    checker.is_constant = true;
    checker.in_default = ast::is_default(&env.const_(id).name);
    checker.home = Some((Home::Const(id), &[]));
    let value = checker.check(value, ty);
    let (mut body, mut errors) = checker.finish(value);
    if errors.is_empty() {
        errors = check_ownership(env, None, &mut body);
    }
    (body, errors)
}

impl<'a> BodyChecker<'a> {
    fn new(
        env: &'a Env,
        names: &'a [Names<'a>],
        module: usize,
        generics: &'a [GenericParam],
        result: Ty,
    ) -> Self {
        BodyChecker {
            home: None,
            numbers: 0,
            hides: Vec::new(),
            is_on_heap: false,
            hidden: Vec::new(),
            yields: None,
            env,
            names,
            module,
            infer: Infer::seen_from(env, generics, module),
            frame: Frame::new(result),
            endless: Vec::new(),
            deciding: Vec::new(),
            checked: HashMap::new(),
            hoisted: Vec::new(),
            spreads: Vec::new(),
            open_spreads: Vec::new(),
            in_default: false,
            fixed: Vec::new(),
            item: String::new(),
            lists: Vec::new(),
            known_loop: None,
            rounds: Vec::new(),
            offered_to: None,
            ignored: Vec::new(),
            left_out: Vec::new(),
            is_constant: false,
            result_span: None,
            has_hidden_error: false,
            unions: Vec::new(),
            taking: Taking::Ref,
            gathered: Vec::new(),
            first_variant: None,
            same_names: HashMap::new(),
            copies: 1,
            in_variants: 0,
            type_names: Vec::new(),
            guards: Vec::new(),
            runtime: 0,
            left: Vec::new(),
            written: Vec::new(),
            outer: Vec::new(),
            obligations: Vec::new(),
            integers: Vec::new(),
            unknowns: Vec::new(),
            errors: Vec::new(),
            index: names[PRELUDE].is_indexing.then(Default::default),
            shown: Vec::new(),
        }
    }

    /// The type that says that its values must be used, if this is based on one or can be one.
    fn must_use(&mut self, ty: &Ty) -> Option<TypeId> {
        let trait_ = TraitRef { id: self.env.prelude_trait("MustUse")?, args: Vec::new() };
        let mut found = None;
        for ty in ty.unheld().members().iter().filter(|ty| !ty.has_error()) {
            if self.infer.implementation(ty, &trait_).is_ok() {
                found = self.infer.facts(ty).named.first().map(|(id, ..)| *id);
            }
        }
        found
    }

    /// Settle what is still open, and put the final types into the tree.
    fn finish(mut self, value: Expr) -> (typed::Body, Vec<Diagnostic>) {
        // Bounds can decide types, so try them before literals fall back to a default.
        for index in 0..self.obligations.len() {
            let Obligation { ty, bound, .. } = &self.obligations[index];
            let (ty, needed) = (ty.clone(), bound.ty.clone());
            if let (Some(needed), None) = (needed, self.infer.open_kind(&ty)) {
                match (self.infer.function_shape(&ty), &needed) {
                    (Some(shape), Ty::Func(..)) => self.infer.coerce_functions(&shape, &needed),
                    _ => self.infer.coerce(&ty, &needed),
                };
            }
        }
        self.decide_bounds();
        self.infer.default_all_literals();
        self.decide_bounds();
        for ty in std::mem::take(&mut self.endless) {
            if self.infer.open_kind(&ty) == Some(Kind::Any) {
                self.infer.unify(&ty, &Ty::unit());
            }
        }

        let mut reported = Vec::new();
        for (a, b, span) in std::mem::take(&mut self.infer.different) {
            // Several parts can find out the same.
            if std::mem::replace(&mut reported, vec![span.clone()]).contains(&span) {
                continue;
            }
            let message = format!("these sizes have to be the same, but one is `{}`, and the other `{}`", self.show(&a), self.show(&b));
            self.error(message, &span);
        }

        // A type that does not implement a trait cannot tell its arguments either. That is reported below.
        let mut is_refused = false;
        for index in 0..self.obligations.len() {
            let Obligation { ty, bound, .. } = &self.obligations[index];
            let (ty, traits) = (ty.clone(), bound.traits.clone());
            is_refused |= self.infer.open_kind(&ty).is_none()
                && !ty.has_error()
                && traits.iter().any(|trait_| matches!(self.infer.implementation(&ty, trait_), Err(ways) if ways.is_empty()));
        }
        for (ty, what, span) in std::mem::take(&mut self.unknowns) {
            if !is_refused && self.errors.is_empty() && !self.has_hidden_error && self.infer.open_kind(&ty).is_some() {
                let example = match &what[..] {
                    "the type of the elements" => ", such as `let v: Vec[i32] = ...`".to_string(),
                    what => match what.strip_prefix("the type of `").and_then(|rest| rest.strip_suffix('`')) {
                        Some(name) => format!(", such as `{}: i32`", name),
                        None => String::new(),
                    },
                };
                self.error(format!("cannot tell what {} is here. Add a type annotation{}", what, example), &span);
            }
        }
        for (ty, func, span) in std::mem::take(&mut self.ignored) {
            let ty = self.infer.resolve(&ty);
            let found = self.must_use(&ty);
            let message = match (found, func) {
                _ if ty.has_error() => continue,
                (Some(id), _) if self.env.prelude_type("Result") == Some(id) => IGNORED_RESULT.to_string(),
                (Some(id), _) if self.env.cleanup == Some(id) => {
                    "nobody has this `Cleanup`, so it happens at once, or a timer stops. Keep it in a variable".to_string()
                }
                (Some(id), _) => format!(
                    "a `{}` has to be used, but nothing is done with this one. `let _ = ...` says that it does not matter",
                    self.env.type_(id).name
                ),
                (None, Some(id)) if self.env.func(id).must_use || self.env.gives_iterator(id) => format!(
                    "`{}` only gives a result, and nothing is done with that. `let _ = ...` says that it does not matter",
                    self.env.func(id).name
                ),
                _ => continue,
            };
            self.error(message, &span);
        }
        for (ty, pattern, instead, span) in std::mem::take(&mut self.left_out) {
            let ty = self.infer.resolve(&ty);
            let Some(id) = self.must_use(&ty) else { continue };
            let advice = match &pattern[..] {
                _ if self.env.prelude_type("Result") != Some(id) => "",
                "Ok" => ". If the error does not matter, write `let Some(...) = value.ok()`",
                "Err" => ". If only the error matters, write `let Some(...) = value.err()`",
                _ => "",
            };
            let name = &self.env.type_(id).name;
            let message = format!("a `{}` has to be used, but this ignores one that does not fit. {}{}", name, instead, advice);
            self.error(message, &span);
        }
        let rounds = std::mem::take(&mut self.rounds);
        for (index, obligation) in std::mem::take(&mut self.obligations).into_iter().enumerate() {
            let Obligation { ty, bound, span, asked_by: (name, written), of_parts } = obligation;
            let ty = self.infer.resolve(&ty);
            // An `E | Timeout` with an unknown `E` is reported as that.
            let is_open = ty.members().iter().any(|ty| self.infer.open_kind(ty).is_some());
            if is_open || ty.has_error() {
                continue;
            }
            let problem = match &of_parts {
                Some((kind, each)) => self.infer.unsatisfied_parts(&ty, *kind, each),
                None => self.infer.unsatisfied(&ty, &bound),
            };
            if let Some(problem) = problem {
                self.error(problem, &span);
                match (written.module, self.errors.last_mut()) {
                    (PRELUDE, Some(error)) if name == "shownText" => error.label = Some("a value in a text needs it".to_string()),
                    (PRELUDE, Some(error)) => error.label = Some(format!("`{}` asks for it", name)),
                    _ => self.add_note(Some(Note::within(format!("`{}` asks for it here", name), written.span, written.module))),
                }
                self.add_note(rounds.iter().rev().find(|(of, ..)| of.contains(&index)).map(|(_, note, _)| note.clone()));
            }
        }
        for (ty, value, negative, span) in std::mem::take(&mut self.integers) {
            if let Ty::Prim(Prim::Int(bits, signed)) = self.infer.resolve(&ty) {
                let largest = if signed { (1u128 << (bits - 1)) - 1 } else { (1u128 << bits) - 1 };
                let limit = match negative {
                    true if signed => largest + 1,
                    true => 0,
                    false => largest,
                };
                if value as u128 > limit {
                    let sign = if negative { "-" } else { "" };
                    let ty = self.show(&ty);
                    self.error(format!("`{}{}` does not fit in `{}`", sign, value, ty), &span);
                }
            }
        }

        if let Some(index) = &mut self.index {
            for (used, ty) in std::mem::take(&mut self.shown) {
                index.uses[used].shown = self.env.show(&self.infer.resolve(&ty));
            }
        }
        let infer = &self.infer;
        let mut on_type = |ty: &mut Ty| *ty = infer.resolve(ty);
        let mut on_expr = |expr: &mut Expr| {
            // Conversions are added before types are known. Drop those that do nothing.
            if let ExprKind::Coerce(inner) | ExprKind::OneOf(inner) = &mut expr.kind {
                if inner.ty == expr.ty {
                    let inner = std::mem::replace(&mut **inner, error_expr(&expr.span));
                    *expr = inner;
                }
            }
        };
        let mut whole = typed::Body { value, fixed: std::mem::take(&mut self.fixed), ..nothing() };
        whole.visit(&mut on_type, &mut on_expr);
        offers::fill(infer, &mut whole);
        write_bits(self.env, &mut whole);
        captures::split(&mut whole.value);
        whole.fixed.iter_mut().for_each(|closure| captures::split(&mut closure.body.value));
        let typed::Body { value, fixed, .. } = whole;
        for local in &mut self.frame.locals {
            local.known = None;
            local.ty = infer.resolve(&local.ty);
        }
        // If something else is wrong, that is why nobody knows the type.
        let is_known = |error: &Diagnostic| !["the type must be known before", "the type of this value is not known here"].iter().any(|start| error.message.starts_with(start));
        if self.has_hidden_error || self.errors.iter().any(is_known) {
            self.errors.retain(is_known);
        }
        if let Some(index) = &mut self.index {
            // In each round, and for both meanings of `n` in `const n += 1`
            let mut known = HashSet::new();
            index.uses.retain(|found| known.insert((found.span.start, found.span.end, found.target.clone())));
        }
        if !rounds.is_empty() {
            // The same mistake is there in each round.
            let mut reported: Vec<Span> = Vec::new();
            self.errors.retain(|error| {
                let is_first = !reported.contains(&error.span);
                reported.push(error.span.clone());
                is_first
            });
        }
        let hidden = self.hidden.iter().map(|ty| self.infer.resolve(ty)).collect();
        let yields = self.yields.as_ref().map(|ty| self.infer.resolve(ty));
        (typed::Body { locals: self.frame.locals, value, hidden, yields, fixed, gives: Default::default(), spreads: self.spreads, index: self.index }, self.errors)
    }

    fn error(&mut self, message: impl Into<String>, span: &Span) {
        self.errors.push(Diagnostic::new(message, span.clone()));
    }

    fn failed(&mut self, message: impl Into<String>, span: &Span) -> Expr {
        self.error(message, span);
        error_expr(span)
    }

    fn show(&self, ty: &Ty) -> String {
        match self.infer.open_kind(ty) {
            Some(Kind::Int) => "integer".to_string(),
            Some(Kind::Float) => "number".to_string(),
            _ => self.env.show(&self.infer.resolve(ty)),
        }
    }

    /// For the middle of a sentence.
    fn described(&self, ty: &Ty) -> String {
        match self.infer.open_kind(ty) {
            Some(Kind::Int) => "an integer".to_string(),
            Some(Kind::Float) => "a number".to_string(),
            Some(Kind::Any) => "a value whose type is not known".to_string(),
            _ => format!("`{}`", self.show(ty)),
        }
    }

    // Variables

    fn declare(&mut self, name: String, ty: Ty) -> LocalId {
        let id = self.frame.locals.len();
        self.frame.locals.push(Local {
            name: name.clone(),
            origin: None,
            ty,
            permission: None,
            is_param: false,
            is_captured: false,
            holding: Holding::Own,
            item: None,
            copy_of: None,
            part_of: None,
            body: None,
            known: None,
            part: None,
        });
        self.frame.scopes.last_mut().expect("there is always a scope").insert(name, id);
        id
    }

    /// Remember where a variable is written for the first time.
    fn declared(&mut self, id: LocalId, span: &Span) {
        let first = self.same_names.get(&self.frame.locals[id].name).cloned();
        let is_first = first.is_none();
        let origin = first.unwrap_or_else(|| span.clone());
        self.frame.locals[id].origin = Some(origin.clone());
        let ty = self.frame.locals[id].ty.clone();
        self.refers(span, Target::Local(self.module, origin.start), Some(ty), is_first);
    }

    /// Note what a name refers to.
    fn refers(&mut self, span: &Span, target: Target, ty: Option<Ty>, is_definition: bool) {
        let Some(index) = &mut self.index else { return };
        if let Some(ty) = ty {
            self.shown.push((index.uses.len(), ty));
        }
        index.uses.push(Use { span: span.clone(), target, shown: String::new(), is_definition });
    }

    /// The same for a name at the start of something.
    fn refers_at(&mut self, name: &str, span: &Span, symbol: Symbol) {
        let span = span.start..span.start + name.chars().count();
        self.refers(&span, Target::Symbol(symbol), None, false);
    }

    fn refers_to_field(&mut self, object: &Ty, name: &Spanned<String>, ty: &Ty) {
        if self.index.is_none() {
            return;
        }
        let types = match self.infer.shallow(object).unheld() {
            Ty::Union(types) => types.clone(),
            ty => vec![ty.clone()],
        };
        for of in types {
            let named = self.infer.facts(&of).named;
            if let Some(id) = index::owner_of_field(self.names, named.iter().map(|(id, ..)| *id), &name.0) {
                self.refers(&name.1, Target::Field(id, name.0.clone()), Some(ty.clone()), false);
            }
        }
    }

    /// What could be written where the marker is, after a dot. A type itself has functions without `self`.
    fn suggest_members(&mut self, ty: &Ty, is_type: bool) {
        if self.index.is_none() {
            return;
        }
        self.infer.default_literals(ty);
        let found = self.members(ty, is_type);
        if let Some(index) = &mut self.index {
            index.suggestions = found;
        }
    }

    /// Everything that can come after a `.`
    fn members(&mut self, ty: &Ty, is_type: bool) -> Vec<Suggestion> {
        let ty = self.infer.resolve(ty);
        let mut found = Vec::new();
        let facts = self.infer.facts(&ty);
        let own = |module: usize, exported: bool| exported || module == self.module;
        let slice = self.env.prelude_type("Slice").filter(|_| self.infer.as_vec(&ty).is_some());
        let heads: Vec<Head> = facts.named.iter().map(|(id, ..)| Head::Named(*id)).chain(slice.map(Head::Named)).chain(match &facts.base {
            Some(Ty::Prim(prim)) => Some(Head::Prim(*prim)),
            _ => None,
        }).collect();
        let is_method = |func: &FuncDef| func.params.first().map_or(false, |param| param.name.as_deref() == Some("self"));
        for ((head, name), id) in &self.env.methods {
            let func = self.env.func(*id);
            if heads.contains(head) && own(id.module, func.exported) && is_method(func) != is_type {
                found.push(Suggestion { name: name.clone(), kind: Suggested::Method, detail: index::signature(self.env, func, !is_type) });
            }
        }
        if !is_type {
            let mut fields = facts.fields;
            if let Ty::Union(types) = ty.unheld() {
                fields = self.infer.facts(&types[0]).fields;
                fields.retain(|name, _| types.iter().all(|ty| self.infer.facts(ty).fields.contains_key(name)));
            }
            for (name, ty) in fields {
                found.push(Suggestion { name, kind: Suggested::Field, detail: self.show(&ty) });
            }
            for (module, interface) in self.env.modules.iter().enumerate() {
                for (index, def) in interface.traits.iter().enumerate() {
                    let id = TraitId { module, index };
                    let args = (1..def.generics.len()).map(|_| self.infer.fresh_any()).collect();
                    if module == PRELUDE && !interface.exported.contains(&def.name) || ty.has_error() {
                        continue;
                    }
                    if !self.infer.implementations(&ty, &TraitRef { id, args }, 0).is_empty() {
                        let names = def.members.iter().map(|member| member.name.clone());
                        found.extend(names.map(|name| Suggestion { name, kind: Suggested::Method, detail: def.name.clone() }));
                    }
                }
            }
            for name in ["mut", "share", "give", "ref", "dyn"] {
                found.push(Suggestion { name: name.to_string(), kind: Suggested::Keyword, detail: String::new() });
            }
        }
        found
    }

    /// The same where a value could start.
    fn suggest_names(&mut self) {
        if self.index.is_none() {
            return;
        }
        let mut found: Vec<Suggestion> = Vec::new();
        for frame in self.outer.iter().chain([&self.frame]).rev() {
            for (name, id) in frame.scopes.iter().rev().flatten() {
                if !name.is_empty() && !found.iter().any(|other| other.name == *name) {
                    let detail = self.show(&frame.locals[*id].ty);
                    found.push(Suggestion { name: name.clone(), kind: Suggested::Variable, detail });
                }
            }
        }
        for param in self.infer.generics.iter().filter(|param| param.is_size) {
            found.push(Suggestion { name: param.name.to_string(), kind: Suggested::Constant, detail: "size".to_string() });
        }
        let others = index::in_scope(self.env, self.module, false);
        found.extend(others.into_iter().filter(|other| other.name != MARKER));
        if let Some(index) = &mut self.index {
            index.suggestions = found;
        }
    }

    fn local(&mut self, name: &str, span: &Span) -> Option<LocalId> {
        let id = self.local_at(self.outer.len(), name, span)?;
        if let (true, Some(origin)) = (self.index.is_some(), self.frame.locals[id].origin.clone()) {
            let ty = self.frame.locals[id].ty.clone();
            let span = span.start..span.start + name.chars().count();
            self.refers(&span, Target::Local(self.module, origin.start), Some(ty), false);
        }
        Some(id)
    }

    /// Find a variable in a function or, by capturing it, in the ones around that.
    fn local_at(&mut self, level: usize, name: &str, span: &Span) -> Option<LocalId> {
        let frame = self.outer.get(level).unwrap_or(&self.frame);
        if let Some(id) = frame.find(name) {
            return Some(id);
        }
        let outer = self.local_at(level.checked_sub(1)?, name, span)?;
        let local = Local {
            is_param: true,
            is_captured: true,
            permission: None,
            item: None,
            copy_of: None,
            part_of: None,
            body: None,
            ..self.outer[level - 1].locals[outer].clone()
        };
        let frame = self.outer.get_mut(level).unwrap_or(&mut self.frame);
        let id = frame.locals.len();
        frame.locals.push(local);
        frame.scopes[0].insert(name.to_string(), id);
        frame.captures.push((outer, id, span.clone()));
        Some(id)
    }

    fn scoped<T>(&mut self, check: impl FnOnce(&mut Self) -> T) -> T {
        self.frame.scopes.push(HashMap::new());
        let result = check(self);
        self.frame.scopes.pop();
        result
    }

    /// A type written inside the body.
    fn annotation(&mut self, ty: &Spanned<ast::Type>) -> Ty {
        let (result, permission) = self.permitted_annotation(ty);
        if permission.is_some() {
            self.error("a permission is not supported here yet", &ty.1);
        }
        result
    }

    fn permitted_annotation(&mut self, ty: &Spanned<ast::Type>) -> (Ty, Option<ast::Permission>) {
        self.resolved(ty, false)
    }

    fn resolved(&mut self, ty: &Spanned<ast::Type>, is_size: bool) -> (Ty, Option<ast::Permission>) {
        let env = self.env;
        let mut resolver = Resolver::new(self.names, self.module, &env.modules[self.module].scope);
        resolver.params = self.infer.generics.iter().map(TypeParam::of).collect();
        resolver.aliases = self.type_names.clone();
        let (ty, permission) = match is_size {
            true => (resolver.arg(ty, true), None),
            false => resolver.permitted(ty),
        };
        let claims = std::mem::take(&mut resolver.claims);
        self.errors.append(&mut resolver.errors);
        if let Some(index) = &mut self.index {
            index.add(std::mem::take(&mut resolver.index));
        }
        for (problem, span) in self.infer.check_claims(&claims) {
            self.error(problem, &span);
        }
        (ty, permission)
    }

    // Types

    /// Require a value to fit a type, converting it if needed.
    fn fit(&mut self, value: Expr, expected: &Ty) -> Expr {
        if let (Some(element), Some(found)) = (self.infer.as_slice(expected), self.infer.as_vec(&value.ty)) {
            if self.infer.unify(&found, &element) {
                if matches!(value.kind, ExprKind::Access(ast::AccessOp::Mut, _)) || self.gives_mut(&value) {
                    let span = value.span.clone();
                    return self.mut_slice(value, "mut", None, None, Vec::new(), &span);
                }
                let slice = self.as_slice(value);
                return self.fit(slice, expected);
            }
        }
        if !self.infer.coerce(&value.ty, expected) {
            if let Some(value) = self.fit_result(&value, expected) {
                return value;
            }
            if !value.ty.has_error() && !expected.has_error() {
                if value.ty.is_changing() && !expected.is_changing() {
                    self.only_called(&value);
                } else {
                    // A text in the program is no number that somebody typed in.
                    let message = match &value.kind {
                        ExprKind::Literal(Literal::Str(_)) if self.infer.is_number(expected) => self.infer.explain(&value.ty, expected),
                        _ => self.infer.explain_with_advice(&value.ty, expected),
                    };
                    self.error(message, &value.span);
                }
            }
            return Expr { ty: Ty::Error, ..value };
        }
        if value.ty == Ty::Never {
            return value;
        }
        let span = value.span.clone();
        // `A` as `A | B` is a new value, like that of an enum.
        if let Ty::Union(types) = self.infer.shallow(expected) {
            let from = self.infer.shallow(&value.ty);
            if !matches!(from.unheld(), Ty::Union(_) | Ty::Meta(_) | Ty::Error) {
                if let Some(index) = self.infer.which(&from, &types) {
                    let value = self.fit(value, &types[index]);
                    return Expr { kind: ExprKind::OneOf(Box::new(value)), ty: expected.clone(), span };
                }
            }
        }
        Expr { kind: ExprKind::Coerce(Box::new(value)), ty: expected.clone(), span }
    }

    /// Where an `A | B` is expected, what a literal or a variant is meant to be.
    fn meant(&mut self, expr: &ast::Expr, types: &[Ty]) -> Option<Ty> {
        let mut fitting: Vec<Ty> = Vec::new();
        for ty in types {
            let fits = match expr {
                ast::Expr::Object(fields) => {
                    let expected = self.infer.unhidden(|infer| infer.facts(ty).fields);
                    (expected.len() == fields.len() || has_several(expr))
                        && fields.iter().filter_map(|(name, _)| name.as_ref()).all(|(name, _)| expected.contains_key(name))
                }
                ast::Expr::List(_) => self.infer.element(ty).is_some(),
                ast::Expr::QualifiedIdent(name) => self.has_variant(ty, name),
                ast::Expr::Call(callee, _) => match &callee.0 {
                    ast::Expr::QualifiedIdent(name) => self.has_variant(ty, name) || self.is_name_of(ty, name),
                    _ => false,
                },
                _ => false,
            };
            if fits {
                fitting.push(ty.clone());
            }
        }
        fitting.pop().filter(|_| fitting.is_empty())
    }

    fn has_variant(&self, ty: &Ty, name: &ast::QualifiedType) -> bool {
        let variants = self.infer.as_enum(ty).and_then(|(id, _)| self.env.variants(id));
        name.path.len() == 1 && variants.map_or(false, |all| all.iter().any(|variant| variant.name == name.path[0].0))
    }

    fn is_name_of(&self, ty: &Ty, name: &ast::QualifiedType) -> bool {
        let found = self.env.lookup(self.module, &name.path[0].0);
        name.path.len() == 1 && matches!((ty, found), (Ty::Named(id, _), Some(Symbol::Type(other))) if *id == other)
    }

    /// The error for storing or copying a function that changes something.
    fn only_called(&mut self, value: &Expr) {
        let what = match &value.kind {
            ExprKind::Local(id) => format!("`{}` changes what it captured", self.frame.locals[*id].name),
            ExprKind::Closure(closure) => {
                let changed = closure.captures.iter().filter(|capture| capture.changes);
                let name = |capture: &typed::Capture| match capture.place.kind {
                    ExprKind::Local(id) => format!("`{}`", self.frame.locals[id].name),
                    _ => "a variable".to_string(),
                };
                format!("this function changes {}", changed.map(name).collect::<Vec<_>>().join(" and "))
            }
            _ => "this function changes what it captured".to_string(),
        };
        let message = format!(
            "{}, so it can only be called, or passed to a parameter of the type `{}`",
            what,
            // That is what a parameter asks for.
            self.show(&value.ty).replacen("mut dyn ", "mut ", 1)
        );
        self.error(message, &value.span);
    }

    /// A value that becomes a part of another one.
    fn stored(&mut self, value: Expr) -> Expr {
        if !value.ty.is_changing() {
            return value;
        }
        self.only_called(&value);
        error_expr(&value.span)
    }

    fn check(&mut self, expr: &Spanned<ast::Expr>, expected: &Ty) -> Expr {
        if let (ast::Expr::Control(control), false) = (&expr.0, self.checked.contains_key(&(expr as *const _))) {
            return self.block_expr(control, &expr.1, Want::Type(expected.clone()));
        }
        if let Some(count) = self.needed_params(expr, expected) {
            return self.calling(expr, count, expected);
        }
        if let Some(asked) = self.asked_by_param(expected) {
            return self.function_arg(expr, expected, &asked);
        }
        let obligations = (self.obligations.len(), self.deciding.len(), self.unknowns.len());
        let value = self.expr(expr, Some(expected));
        // One in a variable would be on the heap then, for which somebody has to write `.dyn`.
        let is_dyn = matches!(self.infer.shallow(expected), Ty::Func(..));
        if matches!(value.kind, ExprKind::Func(..)) || matches!(value.kind, ExprKind::Local(_)) && !is_dyn {
            if let Some(value) = self.wrapped_function(&value, expr, expected, obligations) {
                return value;
            }
        }
        self.fit(value, expected)
    }

    /// For a function with a name or in a variable, `rows.map(total)` means `rows.map(fn(row) => total(row))` if a row has more than `total` asks for, or if what it gives has to
    /// convert. `None` if that is not needed, or does not help.
    fn wrapped_function(&mut self, value: &Expr, expr: &Spanned<ast::Expr>, expected: &Ty, before: (usize, usize, usize)) -> Option<Expr> {
        // A variable that changes something has another type.
        if value.ty.is_changing() {
            return None;
        }
        let Some(Ty::Func(own, _)) = self.infer.function_shape(&value.ty) else { return None };
        let asked = self.asked_by_param(expected);
        let is_read = match value.kind {
            ExprKind::Func(id, _) => {
                self.env.func(id).params.iter().all(|param| matches!(permissions::passing(param), permissions::Passing::Borrow))
            }
            _ => own.iter().all(|param| permissions::value_passing(param) == permissions::Passing::Borrow),
        };
        let needed = self.infer.shallow(expected);
        let needed = match &needed {
            Ty::Held(Hold::Mut, inner) => self.infer.shallow(inner),
            _ => needed,
        };
        let Ty::Func(params, _) = asked.clone().unwrap_or(needed) else { return None };
        if !is_read || params.len() != own.len() || params.iter().any(|param| matches!(param, Ty::Held(Hold::MutParam, _))) {
            return None;
        }
        if asked.is_none() && self.infer.attempt(|infer| infer.coerce(&value.ty, expected)) {
            return None;
        }
        // The type arguments of the function are found again.
        let obligations = self.obligations.split_off(before.0);
        let deciding = self.deciding.split_off(before.1);
        let unknowns = self.unknowns.split_off(before.2);
        let (errors, index) = (self.errors.len(), self.index.take());
        let value = self.calling(expr, params.len(), expected);
        self.index = index;
        if self.errors.len() == errors {
            return Some(value);
        }
        self.errors.truncate(errors);
        self.obligations.truncate(before.0);
        self.deciding.truncate(before.1);
        self.unknowns.truncate(before.2);
        self.unknowns.extend(unknowns);
        self.obligations.extend(obligations);
        self.deciding.extend(deciding);
        None
    }

    /// `fn(x) => f(x)`, with this many parameters
    fn calling(&mut self, function: &Spanned<ast::Expr>, count: usize, expected: &Ty) -> Expr {
        let span = &function.1;
        // Nobody can write these names.
        let names: Vec<_> = (0..count).map(|index| (format!("{}", index), span.clone())).collect();
        let params = match expected {
            Ty::Func(params, _) => &params[..],
            _ => &[],
        };
        let args = names.iter().enumerate().map(|(index, name)| {
            let name = ast::QualifiedType { path: vec![name.clone()], type_args: Vec::new() };
            let value = (ast::Expr::QualifiedIdent(name), span.clone());
            match params.get(index) {
                Some(Ty::Held(Hold::MutParam, _)) => (None, (ast::Expr::Access(Box::new(value), ast::AccessOp::Mut), span.clone())),
                _ => (None, value),
            }
        });
        let body = ast::Expr::Call(Box::new(function.clone()), args.collect());
        let closure = ast::Closure {
            params: names.iter().map(|name| (ast::Pattern::Name(name.clone(), None), None)).collect(),
            result: None,
            body: ast::AssignExpr::Expr(Box::new((body, span.clone()))),
        };
        let value = (ast::Expr::Closure(Box::new(closure)), span.clone());
        // Somebody has written `f.dyn`, or this is for a parameter that is any function.
        self.is_on_heap = matches!(self.infer.shallow(expected), Ty::Func(..));
        self.check(&value, expected)
    }

    /// How many parameters a function value has here, if this is one that takes any number of arguments, or has defaults. Then it stands for `fn(x) => print(x)`.
    fn needed_params(&mut self, expr: &Spanned<ast::Expr>, expected: &Ty) -> Option<usize> {
        let ast::Expr::QualifiedIdent(name) = &expr.0 else { return None };
        let ([(text, _)], true) = (&name.path[..], name.type_args.is_empty()) else { return None };
        let Some(Symbol::Func(id)) = self.env.lookup(self.module, text) else { return None };
        let def = self.env.func(id);
        if (def.rest.is_none() && def.defaults.is_empty()) || self.local(text, &expr.1).is_some() {
            return None;
        }
        let expected = match self.infer.shallow(expected) {
            Ty::Held(Hold::Mut, inner) => self.infer.shallow(&inner),
            expected => expected,
        };
        let Ty::Func(params, _) = self.asked_by_param(&expected).unwrap_or(expected) else { return None };
        // Without the ones that have a default, if that is what is needed.
        let fits = def.rest.is_some() || (def.params.len() - def.defaults.len()..def.params.len()).contains(&params.len());
        fits.then_some(params.len())
    }

    /// Fresh type arguments for a definition, or the ones that were written.
    fn type_args(
        &mut self,
        name: &str,
        generics: &[GenericParam],
        written: &[Spanned<ast::Type>],
        span: &Span,
    ) -> Vec<Ty> {
        let explicit = generics.iter().filter(|param| !param.is_implicit).count();
        let needed = generics.iter().take(explicit).take_while(|param| param.default.is_none()).count();
        if !written.is_empty() && !(needed..=explicit).contains(&written.len()) {
            let message = format!(
                "`{}` takes {}, but {} given",
                name,
                how_many(needed, explicit),
                was(written.len())
            );
            self.error(message, span);
            return generics.iter().map(|_| Ty::Error).collect();
        }
        // The implicit ones come last.
        let mut args = Vec::new();
        for (ty, param) in written.iter().zip(generics) {
            args.push(if param.is_size { self.resolved(ty, true).0 } else { self.annotation(ty) });
        }
        if !written.is_empty() {
            for param in &generics[args.len()..explicit] {
                let default = param.default.as_ref().map_or(Ty::Error, |ty| ty.subst(&args));
                args.push(default);
            }
        }
        args.resize_with(generics.len(), || self.infer.fresh_any());
        self.require(name, generics, &args, span);
        args
    }

    /// Adds arguments for the type parameters that a method of a trait has for itself.
    fn with_own_args(&mut self, mut args: Vec<Ty>, name: &str, own: &[GenericParam], span: &Span) -> Vec<Ty> {
        args.extend(own.iter().map(|_| self.infer.fresh_any()));
        self.require(name, own, &args, span);
        args
    }

    fn require(&mut self, name: &str, generics: &[GenericParam], args: &[Ty], span: &Span) {
        // Those of a method come after all others.
        for (param, arg) in generics.iter().zip(&args[args.len() - generics.len()..]) {
            let bound = param.bound.subst(args);
            if bound.traits.iter().any(|trait_| !trait_.args.is_empty()) {
                self.deciding.push(self.obligations.len());
            }
            if bound.ty.is_some() || !bound.traits.is_empty() {
                self.obligations.push(Obligation { ty: arg.clone(), bound, span: span.clone(), asked_by: (name.to_string(), param.written.clone()), of_parts: None });
            }
            if let (Some(each), Ty::Tuple(items)) = (param.tuple().map(|bound| bound.subst(args)), self.infer.shallow(arg).unheld().clone()) {
                for item in items {
                    if each.traits.iter().any(|trait_| !trait_.args.is_empty()) {
                        self.deciding.push(self.obligations.len());
                    }
                    self.obligations.push(Obligation { ty: item, bound: each.clone(), span: span.clone(), asked_by: (name.to_string(), param.written.clone()), of_parts: None });
                }
            } else if let Some((kind, each)) = &param.parts {
                // Only the arguments say what it is.
                let of_parts = Some((*kind, each.subst(args)));
                self.obligations.push(Obligation { ty: arg.clone(), bound: Bound::default(), span: span.clone(), asked_by: (name.to_string(), param.written.clone()), of_parts });
            }
            if self.infer.open_kind(arg).is_some() {
                let what = format!("`{}` of `{}`", param.name, name);
                self.unknowns.push((arg.clone(), what, span.clone()));
            }
        }
    }

    /// With `for I: Iterate[T], T: type`, the type of an iterator decides what `T` is.
    fn decide_bounds(&mut self) {
        loop {
            let mut decided = false;
            for index in std::mem::take(&mut self.deciding) {
                let Obligation { ty, bound, .. } = &self.obligations[index];
                let (ty, traits) = (ty.clone(), bound.traits.clone());
                let is_known = self.infer.open_kind(&ty).is_none()
                    && traits.iter().all(|trait_| self.infer.implementation(&ty, trait_).is_ok());
                match is_known {
                    true => decided = true,
                    false => self.deciding.push(index),
                }
            }
            if !decided || self.deciding.is_empty() {
                return;
            }
        }
    }

    /// The expected type can decide type arguments of a result, as in `Some({x = 1})` for an
    /// `Option[Point]`. Type arguments never convert, so this rules nothing out.
    fn use_hint(&mut self, result: &Ty, hint: Option<&Ty>) {
        let (Ty::Named(id, args), Some(hint)) = (self.infer.shallow(result), hint) else { return };
        let mut hint = self.infer.shallow(hint);
        if let Ty::Union(types) = &hint {
            let found = types.iter().find(|ty| ty.head() == Some(Head::Named(id)));
            hint = found.cloned().unwrap_or(Ty::Error);
        }
        let facts = self.infer.facts(&hint);
        if let Some((_, hinted, _)) = facts.named.iter().find(|(other, ..)| *other == id) {
            for (arg, hinted) in args.iter().zip(hinted) {
                // With `E | Timeout`, an expected `A | Timeout` does not say if `E` can be a `Timeout` too.
                let arg = self.infer.resolve(arg);
                let is_open = |ty: &Ty| matches!(ty, Ty::Union(types) if types.iter().any(|ty| matches!(ty, Ty::Meta(_))));
                if !arg.any(&mut |ty| is_open(ty)) {
                    self.infer.unify(&arg, hinted);
                }
            }
        }
    }

    /// The built-in type that a value can be used as in an operator.
    fn operand_type(&self, ty: &Ty) -> Option<Ty> {
        match self.infer.shallow(ty) {
            ty @ Ty::Prim(_) => Some(ty),
            ty @ Ty::Meta(_) if self.infer.open_kind(&ty) != Some(Kind::Any) => Some(ty),
            ty @ (Ty::Named(..) | Ty::Held(..)) => match self.infer.facts(&ty).base {
                Some(base @ Ty::Prim(_)) => Some(base),
                _ => None,
            },
            _ => None,
        }
    }

    // Expressions

    fn expr(&mut self, expr: &Spanned<ast::Expr>, hint: Option<&Ty>) -> Expr {
        let found = self.expr_of_any_type(expr, hint);
        // Such as a function whose signature has the mistake
        self.has_hidden_error |= self.errors.is_empty() && found.ty.has_error();
        found
    }

    fn expr_of_any_type(&mut self, expr: &Spanned<ast::Expr>, hint: Option<&Ty>) -> Expr {
        if let Some(value) = self.checked.remove(&(expr as *const _)) {
            return value;
        }
        let (expr, span) = expr;
        let span = span.clone();
        self.infer.place = span.clone();
        let types = match hint.map(|hint| self.infer.shallow(hint)) {
            Some(Ty::Union(types)) => types,
            _ => Vec::new(),
        };
        let meant = self.meant(expr, &types);
        let hint = meant.as_ref().or(hint);
        match expr {
            ast::Expr::Each(each) => self.failed("a `const for` like this is only possible in brackets", each.pattern.span()),
            ast::Expr::Literal(literal) => self.literal(literal, false, &span, hint),
            ast::Expr::Call(..) | ast::Expr::Object(_) | ast::Expr::Tuple(_) | ast::Expr::List(_) if has_several(expr) => {
                let outer = std::mem::take(&mut self.hoisted);
                let value = self.scoped(|checker| match expr {
                    ast::Expr::Call(callee, args) => checker.call(callee, args, &span, hint),
                    ast::Expr::Object(args) => checker.object(args, &span, hint),
                    ast::Expr::Tuple(items) => checker.with_elements(items, &span, |checker, items| checker.tuple(items, &span, hint)),
                    ast::Expr::List(items) => checker.list_of_several(items, &span, hint),
                    _ => unreachable!("nothing else has brackets"),
                });
                let mut items = std::mem::replace(&mut self.hoisted, outer);
                if items.is_empty() {
                    return value;
                }
                let ty = value.ty.clone();
                items.push(value);
                Expr { kind: ExprKind::Block(items), ty, span }
            }
            ast::Expr::Text(parts) => self.text(parts, &span),
            ast::Expr::Tuple(items) => self.tuple(items, &span, hint),
            ast::Expr::List(items) => self.list(items, &span, hint),
            ast::Expr::Object(fields) => self.object(fields, &span, hint),
            // Whoever expects something else says so. This is for errors in the value.
            ast::Expr::Spread(value) => {
                self.expr(value, None);
                error_expr(&span)
            }
            ast::Expr::Unpack(value) => {
                let value = self.expr(value, None);
                if self.any_parts(&value.ty).is_some() {
                    return self.failed("nobody knows how many values this has. Go through them with `const for`, or pass all of them to a function that takes any number", &value.span);
                }
                error_expr(&span)
            }
            ast::Expr::Closure(closure) => self.guarded_here(|checker| checker.closure(closure, &span, hint)),
            ast::Expr::QualifiedIdent(name) => self.name(name, &span, hint),
            ast::Expr::Try(value) => self.try_(value, &span, hint),
            ast::Expr::Control(control) => self.block_expr(control, &span, Want::Value),
            ast::Expr::Const(value) => self.fixed(value, &span, hint),
            ast::Expr::Unary(op, operand) => self.unary(*op, operand, &span, hint),
            ast::Expr::Binary(left, op, right) => self.binary(left, *op, right, &span),
            ast::Expr::Call(callee, args) => self.call(callee, args, &span, hint),
            ast::Expr::Member(object, name) => self.field(object, name, &span),
            ast::Expr::Range(..) => unreachable!("only an index"),
            ast::Expr::Dyn(value) => self.dyn_(value, &span, hint),
            ast::Expr::Index(object, index) => {
                if let Some((_, shown)) = self.type_receiver(object) {
                    return self.failed(format!("`{}` is a type, not a value", shown), &object.1);
                }
                if let ast::Expr::Range(start, end) = &index.0 {
                    let object = self.expr(object, None);
                    return self.slice(object, start.as_deref(), end.as_deref(), &span);
                }
                let object = self.expr(object, None);
                self.index(object, index, &span)
            }
            ast::Expr::Access(object, op) => {
                if let (ast::AccessOp::Mut, ast::Expr::QualifiedIdent(name)) = (op, &object.0) {
                    let text = &name.path[0].0;
                    if self.compiler_variable(text).is_some() {
                        return self.failed(format!("only the compiler has `{0}`, so the program cannot change it. Give it another value with `const {0} = ...`, or take a copy with `let {0} = {0}.share`", text), &object.1);
                    }
                }
                if *op == ast::AccessOp::Mut && is_in_part(object) {
                    let place = self.place(object);
                    return self.changed_place(place, &span);
                }
                if let ast::Expr::Index(list, index) = &object.0 {
                    if let (ast::Expr::Range(start, end), ast::AccessOp::Give) = (&index.0, op) {
                        let list = self.expr(list, None);
                        let is_list = self.infer.as_vec(&list.ty).is_some() || self.infer.as_slice(&list.ty).is_some();
                        // The list moves, and the slice owns it.
                        let (ty, place) = (list.ty.clone(), list.span.clone());
                        let list = match is_list {
                            true => Expr { kind: ExprKind::Access(*op, Box::new(list)), ty, span: place },
                            false => list,
                        };
                        return self.slice(list, start.as_deref(), end.as_deref(), &span);
                    }
                }
                let inner = match *op == ast::AccessOp::Mut && has_index(object) {
                    true => self.place(object),
                    false => self.expr(object, hint),
                };
                let expects_function = *op == ast::AccessOp::Mut && hint.map_or(false, Ty::is_changing);
                if inner.ty.is_changing() || expects_function {
                    let op = match op {
                        ast::AccessOp::Mut => "mut",
                        ast::AccessOp::Give => "give",
                        ast::AccessOp::Share => "share",
                        ast::AccessOp::Ref => "ref",
                    };
                    let message = format!("a function that can change something is used without `.{}`", op);
                    return self.failed(message, &span);
                }
                // What such a call gives can be changed anyway, as in `map.mut.at(key, []).mut.push(1)`.
                if *op == ast::AccessOp::Mut && self.gives_mut(&inner) {
                    return inner;
                }
                let ty = match op {
                    ast::AccessOp::Ref => Ty::held(Hold::Ref, self.infer.shallow(&inner.ty).unheld().clone()),
                    ast::AccessOp::Share => self.infer.shallow(&inner.ty).unheld().clone(),
                    ast::AccessOp::Give | ast::AccessOp::Mut => inner.ty.clone(),
                };
                Expr { kind: ExprKind::Access(*op, Box::new(inner)), ty, span }
            }
        }
    }

    /// Whether this is a call whose result is a `mut`.
    fn gives_mut(&self, expr: &Expr) -> bool {
        expr.gives_mut(self.env)
    }

    fn literal(&mut self, literal: &Literal, negative: bool, span: &Span, hint: Option<&Ty>) -> Expr {
        let ty = match literal {
            Literal::Bool(_) => Ty::Prim(Prim::Bool),
            Literal::Char(_) => Ty::Prim(Prim::Char),
            Literal::Str(_) => Ty::Prim(Prim::String),
            Literal::Real(_) => self.infer.fresh(Kind::Float),
            Literal::Nat(value) => {
                let ty = self.infer.fresh(Kind::Int);
                self.integers.push((ty.clone(), *value, negative, span.clone()));
                ty
            }
        };
        let kind = ExprKind::Literal(literal.clone());
        self.name_literal(Expr { kind, ty, span: span.clone() }, hint)
    }

    /// `f"{count} files"` is `joined([shownText(count), " files"], "")`. Each value becomes a text before the next one is looked at, so it is only borrowed for that long.
    fn text(&mut self, parts: &[(Spanned<ast::Expr>, Option<Spanned<ast::Format>>)], span: &Span) -> Expr {
        let text = Ty::Prim(Prim::String);
        let literal = |text: &str| Expr { kind: ExprKind::Literal(Literal::Str(text.to_string())), ty: Ty::Prim(Prim::String), span: span.clone() };
        let (Some(Symbol::Func(shown_text)), Some(Symbol::Func(joined)), Some(vec)) = (self.env.lookup(PRELUDE, "shownText"), self.env.lookup(PRELUDE, "joined"), self.env.vec) else {
            return error_expr(span);
        };
        let mut found = Vec::new();
        for (part, format) in parts {
            let digits = format.as_ref().map_or(ast::Digits::AsTheyAre, |(format, _)| format.digits);
            let value = match (&part.0, format) {
                (ast::Expr::Literal(Literal::Str(_)), None) => self.expr(part, None),
                (_, Some((_, place))) if digits != ast::Digits::AsTheyAre => self.with_digits(part, digits, place),
                _ => {
                    let type_args = self.type_args("shownText", &self.env.func(shown_text).generics, &[], &part.1);
                    self.call_func(shown_text, type_args, None, &[(None, part.clone())], &part.1, None)
                }
            };
            found.push(match format {
                Some((ast::Format { column: Some((side, width)), .. }, place)) => {
                    let name = if *side == ast::Side::Left { "padEnd" } else { "padStart" };
                    self.formatted(value, &text, name, *width, place)
                }
                _ => value,
            });
        }
        match found.len() {
            0 => literal(""),
            // With so few, copying the first ones again costs less than a list.
            1..=3 => {
                let first = found.remove(0);
                found.into_iter().fold(first, |all, part| Expr { kind: ExprKind::Binary(Box::new(all), BinaryOp::Add, Box::new(part)), ty: text.clone(), span: span.clone() })
            }
            _ => {
                let list = Expr { kind: ExprKind::List(found), ty: Ty::Named(vec, vec![text.clone()]), span: span.clone() };
                Expr { kind: ExprKind::Call(Callee::Func(joined, Vec::new()), vec![(0, list), (1, literal(""))]), ty: text, span: span.clone() }
            }
        }
    }

    /// `{x:.2}` is `x.toFixed(2)`, and `{x:02}` is `x.toDigits(2)`.
    fn with_digits(&mut self, value: &Spanned<ast::Expr>, digits: ast::Digits, place: &Span) -> Expr {
        let value = self.expr(value, None);
        if value.ty.has_error() {
            return error_expr(place);
        }
        let ty = self.operand_type(&value.ty);
        let kind = ty.as_ref().and_then(|ty| self.infer.open_kind(ty));
        let is_whole = kind == Some(Kind::Int) || matches!(ty, Some(Ty::Prim(Prim::Int(..))));
        let is_float = kind == Some(Kind::Float) || matches!(ty, Some(Ty::Prim(Prim::Float(_))));
        let (name, count, is_right) = match digits {
            ast::Digits::After(count) => ("toFixed", count, is_float),
            ast::Digits::Whole(count) => ("toDigits", count, is_whole),
            ast::Digits::AsTheyAre => return value,
        };
        // If nothing is known, it is the error that a type is missing.
        let is_open = self.infer.open_kind(&value.ty) == Some(Kind::Any);
        if !is_right && !is_open {
            let shown = self.show(&value.ty);
            let message = match digits {
                // It could be an amount in cents, which would be wrong by a factor of 100.
                ast::Digits::After(count) if is_whole => format!("`.{}` is for numbers with a decimal point, and this is a whole one. Write `f64(...)` around it, and for an amount in cents, divide that by 100.0", count),
                ast::Digits::After(count) => format!("`.{}` is for an `f64` or `f32`, and not for a `{}`", count, shown),
                _ if is_float => format!("`0{}` is for whole numbers. For digits after the point, write `.{0}`", count),
                _ => format!("`0{}` is for whole numbers, and not for a `{}`", count, shown),
            };
            return self.failed(message, place);
        }
        self.formatted(value, &ty.unwrap_or(Ty::Error), name, count, place)
    }

    /// `value.name(count)`, with the method of the library for this built-in type.
    fn formatted(&mut self, value: Expr, ty: &Ty, name: &str, count: u32, place: &Span) -> Expr {
        let args = [(None, (ast::Expr::Literal(Literal::Nat(count as u64)), place.clone()))];
        let span = value.span.start..place.end;
        let method = match ty {
            Ty::Prim(prim) => self.env.methods.get(&(Head::Prim(*prim), name.to_string())).copied(),
            _ => None,
        };
        match method {
            Some(method) => self.call_func(method, Vec::new(), Some(value), &args, &span, None),
            // A number whose type is not known yet
            None => self.method_call(value, &(name.to_string(), place.clone()), &args, &span, None),
        }
    }

    /// With `def type Metres = f64`, a literal can be used directly where `Metres` is expected.
    fn name_literal(&mut self, value: Expr, hint: Option<&Ty>) -> Expr {
        let Some(hint @ Ty::Named(..)) = hint.map(|hint| self.infer.shallow(hint).unheld().clone()) else {
            return value;
        };
        match self.infer.underlying(&hint) {
            Some(base) if self.infer.coerce(&value.ty, &base) => self.named_value(value, &hint),
            _ => value,
        }
    }

    fn named_value(&mut self, value: Expr, ty: &Ty) -> Expr {
        self.require_traits(ty, &value.span);
        let span = value.span.clone();
        Expr { kind: ExprKind::Name(Box::new(value)), ty: ty.clone(), span }
    }

    /// A type defined with traits needs their implementations before it can have values.
    fn require_traits(&mut self, ty: &Ty, span: &Span) {
        for (id, ..) in self.infer.facts(ty).named {
            let def = self.env.type_(id);
            let traits = def.required_traits.clone();
            if !traits.is_empty() {
                let asked_by = (def.name.clone(), Written { module: id.module, span: def.span.clone() });
                let bound = Bound { ty: None, traits };
                self.obligations.push(Obligation { ty: ty.clone(), bound, span: span.clone(), asked_by, of_parts: None });
            }
        }
    }

    fn tuple(&mut self, items: &[Spanned<ast::Expr>], span: &Span, hint: Option<&Ty>) -> Expr {
        let base = hint.and_then(|hint| match self.infer.shallow(hint).unheld().clone() {
            ty @ Ty::Named(..) => self.infer.facts(&ty).base,
            ty => Some(ty),
        });
        let expected = match base {
            Some(Ty::Tuple(expected)) if expected.len() == items.len() => Some(expected),
            _ => None,
        };
        let items: Vec<Expr> = match &expected {
            Some(expected) => {
                items.iter().zip(expected).map(|(item, ty)| self.check(item, ty)).collect()
            }
            None => {
                let values = items.iter().map(|item| self.expr(item, None)).collect::<Vec<_>>();
                values.into_iter().map(|value| self.stored(value)).collect()
            }
        };
        let ty = Ty::Tuple(expected.unwrap_or_else(|| items.iter().map(|i| i.ty.clone()).collect()));
        let value = Expr { kind: ExprKind::Tuple(items), ty, span: span.clone() };
        self.name_literal(value, hint)
    }

    /// A tuple or list in which something stands for several values.
    fn with_elements(&mut self, items: &[Spanned<ast::Expr>], span: &Span, then: impl FnOnce(&mut Self, &[Spanned<ast::Expr>]) -> Expr) -> Expr {
        let args: Vec<_> = items.iter().map(|item| (None, item.clone())).collect();
        let value = self.with_several(&args, Needed::Later, Vec::new(), |checker, args| {
            // They are at other addresses then.
            let moved: Vec<_> = args.iter().map(|(_, arg)| checker.checked.remove(&(arg as *const _))).collect();
            let items: Vec<Spanned<ast::Expr>> = args.iter().map(|(_, arg)| arg.clone()).collect();
            for (item, value) in items.iter().zip(moved) {
                value.into_iter().for_each(|value| drop(checker.checked.insert(item, value)));
            }
            let value = then(checker, &items);
            items.iter().for_each(|item| drop(checker.checked.remove(&(item as *const _))));
            value
        });
        value.unwrap_or_else(|| error_expr(span))
    }

    /// `[*pair, 3]` or `[const for x in values: x.toString()]`. The number of elements of an `Array` has to be known, but all kinds of them can be put into a `Vec` one after another:
    ///
    ///     let all = []
    ///     const for x in values: all.mut.push(x.toString())
    ///     all
    fn list_of_several(&mut self, items: &[Spanned<ast::Expr>], span: &Span, hint: Option<&Ty>) -> Expr {
        // No other name has a space.
        const ALL: &str = "all elements";
        const ONE: &str = "one element";
        let is_array = hint.map_or(false, |hint| self.infer.as_array(hint).is_some());
        let is_loop = |item: &Spanned<ast::Expr>| matches!(item.0, ast::Expr::Each(_)) || is_optional(item);
        let is_any = !is_array && items.iter().any(|(item, _)| match item {
            ast::Expr::Unpack(value) => {
                let tuple = self.expr(value, None);
                let is_any = self.any_parts(&tuple.ty).is_some();
                self.checked.insert(&**value, tuple);
                is_any
            }
            _ => false,
        });
        if let Some((ast::Expr::Unpack(tuple), _)) = items.iter().find(|_| is_any) {
            let message = "these values can have different types, so they cannot be in one list. Make the same of all, as in `[const for x in values: x.toString()]`";
            return self.failed(message, &tuple.1);
        }
        if is_array || !items.iter().any(is_loop) {
            return self.with_elements(items, span, |checker, items| checker.list(items, span, hint));
        }
        let place = |expr: ast::Expr| (expr, span.start..span.start);
        let name = |name: &str| place(ast::Expr::QualifiedIdent(ast::QualifiedType { path: vec![(name.to_string(), span.start..span.start)], type_args: Vec::new() }));
        fn pushed(value: &Spanned<ast::Expr>, push: &dyn Fn(&Spanned<ast::Expr>) -> Spanned<ast::Expr>) -> Spanned<ast::Expr> {
            let (true, ast::Expr::Control(control)) = (is_optional(value), &value.0) else { return push(value) };
            let BlockExpr::If(if_) = &**control else { return push(value) };
            let body = |body: &ControlExpr| match body {
                ControlExpr::Expr(value) => ControlExpr::Expr(Box::new(pushed(value, push))),
                body => ControlExpr::Expr(Box::new(push(&(ast::Expr::Control(Box::new(match body {
                    ControlExpr::Block(block) => BlockExpr::Block(block.clone()),
                    _ => unreachable!("it was just looked at"),
                })), value.1.clone())))),
            };
            let branches = if_.branches.iter().map(|(conditions, inner)| (conditions.clone(), body(inner))).collect();
            let if_ = ast::IfExpr { branches, else_body: Box::new(None), is_const: true };
            (ast::Expr::Control(Box::new(BlockExpr::If(if_))), value.1.clone())
        }
        let push = |value: &Spanned<ast::Expr>| {
            let all = place(ast::Expr::Access(Box::new(name(ALL)), ast::AccessOp::Mut));
            let push = place(ast::Expr::Member(Box::new(all), ("push".to_string(), span.start..span.start)));
            (ast::Expr::Call(Box::new(push), vec![(None, value.clone())]), value.1.clone())
        };
        let nothing = self.list(&[], span, hint);
        self.scoped(|checker| {
            let ty = nothing.ty.clone();
            let all = checker.declare(ALL.to_string(), ty.clone());
            let mut found = vec![unit_expr(ExprKind::Let(all, Box::new(nothing)), span)];
            for item in items {
                let (pattern, type_name, items, value) = match &item.0 {
                    ast::Expr::Each(each) => {
                        let is_all = match (&each.pattern, &each.value.0) {
                            (ast::Pattern::Name((name, _), None), ast::Expr::QualifiedIdent(value)) => value.type_args.is_empty() && matches!(&value.path[..], [(value, _)] if value == name),
                            _ => false,
                        };
                        let (items, value) = if is_all { each_whole(&each.items, &each.value) } else { (each.items.clone(), each.value.clone()) };
                        (each.pattern.clone(), each.type_name.clone(), items, value)
                    }
                    ast::Expr::Unpack(tuple) => {
                        checker.checked.remove(&(&**tuple as *const _));
                        let (items, value) = each_whole(tuple, &(name(ONE).0, item.1.clone()));
                        (ast::Pattern::Name((ONE.to_string(), item.1.clone()), None), None, items, value)
                    }
                    _ => {
                        let value = checker.wanted_expr(&pushed(item, &push), &Want::Nothing);
                        found.push(value);
                        continue;
                    }
                };
                let for_ = ast::ForExpr {
                    pattern,
                    expr: Box::new(items),
                    body: Box::new(ControlExpr::Expr(Box::new(pushed(&value, &push)))),
                    otherwise: None,
                    is_const: true,
                    type_name,
                };
                // There can be nothing in it.
                checker.in_variants += 1;
                let loop_ = checker.loop_(Want::Nothing, None, false, span, |checker| checker.const_for(&for_, span));
                checker.in_variants -= 1;
                found.push(loop_);
            }
            let value = Expr { kind: ExprKind::Local(all), ty: ty.clone(), span: span.clone() };
            found.push(Expr { kind: ExprKind::Access(ast::AccessOp::Give, Box::new(value)), ty: ty.clone(), span: span.clone() });
            Expr { kind: ExprKind::Block(found), ty, span: span.clone() }
        })
    }

    /// `[a, b]`
    fn list(&mut self, items: &[Spanned<ast::Expr>], span: &Span, hint: Option<&Ty>) -> Expr {
        if let Some((element, size)) = hint.and_then(|hint| self.infer.as_array(hint)) {
            let items: Vec<Expr> = items.iter().map(|item| self.check(item, &element)).collect();
            if !self.infer.unify(&size, &Ty::Size(items.len() as u64)) {
                let expected = match self.infer.shallow(&size) {
                    Ty::Size(size) => count(size as usize, "element"),
                    size => format!("`{}` elements", self.show(&size)),
                };
                let message = format!("expected {}, found {}", expected, items.len());
                return self.failed(message, span);
            }
            let array = self.env.array.expect("the prelude has an `Array`");
            let ty = Ty::Named(array, vec![element, size]);
            return self.name_literal(Expr { kind: ExprKind::List(items), ty, span: span.clone() }, hint);
        }
        let expected = hint.and_then(|hint| self.infer.as_vec(hint));
        let expected_element = expected.is_some();
        let element = expected.unwrap_or_else(|| {
            if hint.map_or(false, |hint| hint.has_error()) {
                return Ty::Error;
            }
            let element = self.infer.fresh_any();
            let what = "the type of the elements".to_string();
            self.unknowns.push((element.clone(), what, span.clone()));
            element
        });
        let is_decided = expected_element;
        // Before the first one decides what it is
        let element_hint = self.infer.shallow(&element);
        let mut found = Vec::new();
        for item in items {
            let before = self.errors.len();
            found.push(self.check(item, &element));
            if let (true, Some(written)) = (is_decided && self.errors.len() > before, self.some_type(&element_hint)) {
                for error in self.errors[before..].iter_mut().filter(|error| error.span == item.1 && error.message.starts_with("expected ")) {
                    error.message += &format!(". A `Vec[{0}]` has values of a single type. For different ones, it has to be a `Vec[dyn {0}]`, with `.dyn` after each", written);
                }
            }
            if !is_decided {
                let note = "all elements have the type of the first one";
                self.explain_since(before, &values_of(item), None, Some(Note::new(note, items[0].1.clone())));
            }
        }
        let items = found;
        let vec = self.env.vec.expect("the prelude has a `Vec`");
        let kind = ExprKind::List(items);
        self.name_literal(Expr { kind, ty: Ty::Named(vec, vec![element]), span: span.clone() }, hint)
    }

    /// If this stands for some type of which a parameter only says the trait: that.
    fn some_type(&self, ty: &Ty) -> Option<String> {
        let Ty::Meta(index) = ty else { return None };
        // It can be known by now, so only the same unknown counts.
        let found = self.obligations.iter().rev().find(|obligation| matches!(&obligation.ty, Ty::Meta(other) if other == index))?;
        let (true, [trait_]) = (found.bound.ty.is_none(), &found.bound.traits[..]) else { return None };
        Some(self.env.show_trait(&self.infer.resolve_trait(trait_)))
    }

    /// What a function gives of which others only know this.
    fn hides(&mut self, ty: Ty, bound: &Bound, part: &HiddenPart, whole: &Span, value: &Expr, results: &[Span]) {
        let written = &part.written;
        // Something like a `return` in the middle has the same problem, with a note that leads to the result.
        let can_choose = bound.traits.iter().all(|trait_| self.infer.can_choose(trait_.id));
        // A part of the result is somewhere in what the function gives.
        let expected = format!("expected {}, ", self.described(&self.infer.resolve(&ty)));
        let is_part = part.span != *whole;
        let is_about = |error: &Diagnostic| match is_part {
            true => error.message.starts_with(&expected) && results.iter().any(|result| result.start <= error.span.start && error.span.end <= result.end),
            false => error.message.starts_with("expected ") && error.notes.iter().any(|note| note.span == *whole),
        };
        for error in self.errors.iter_mut().filter(|error| is_about(error)) {
            let headline = error.message.split(". ").next().unwrap_or_default().to_string();
            // "expected `A`, found `B`"
            let types: Vec<&str> = headline.split('`').skip(1).step_by(2).take(2).collect();
            let name = |ty: &str| ty.split('[').next().unwrap_or_default().to_string();
            let has_own = |ty: &&str| ty.match_indices('(').any(|(at, _)| !ty[..at].ends_with("dyn ") && ty[at..].contains(") -> "));
            let advice = match types[..] {
                _ if matches!(bound.ty, Some(Ty::Func(..))) => format!("To give any of several, make the result a `dyn {}`, and write `.dyn` after each", written),
                _ if types.iter().any(has_own) => format!("There are functions in them, which have types that nobody can write. Use `dyn {}`, or write `.dyn` after the functions, and the result can be an `A | B`", written),
                // Nobody can write this one.
                _ if types.iter().any(|ty| ty.contains(" of ")) => format!("If the other function says which type it gives, the result can be an `A | B`. Or use `dyn {}`", written),
                _ if types.len() < 2 || types.iter().any(|ty| ty.starts_with("dyn ")) => format!("Use an enum with the trait, or `dyn {}` if others can add more", written),
                [one, other] if can_choose && name(one) != name(other) => format!("{} can be `{} | {}`, or `dyn {}` if others can add more", if is_part { "This part" } else { "The result" }, one, other, written),
                [one, other] => format!("Write an enum such as `def type Either = | First({}) | Second({})`, which has the trait by a `match` in each method, or use `dyn {}` if others can add more", one, other, written),
                _ => unreachable!("there are two"),
            };
            error.message = format!("{}. All values that this function gives need the same type, since others cannot know which one it is. {}", headline, advice);
        }
        if self.infer.open_kind(&ty) == Some(Kind::Any) {
            if self.errors.is_empty() {
                self.error(format!("nothing here says which type with `{}` this is, as it never gives one", written), &part.span);
            }
            return;
        }
        if bound.traits.iter().any(|trait_| !trait_.args.is_empty()) {
            self.deciding.push(self.obligations.len());
        }
        let span = results.first().unwrap_or(&value.span).clone();
        let asked_by = (written.clone(), Written { module: self.module, span: part.span.clone() });
        self.obligations.push(Obligation { ty, bound: bound.clone(), span, asked_by, of_parts: None });
    }

    /// A function with a `yield`. Its body has no value, and nobody can write the type of its result.
    fn generator(&mut self, def: &FuncDef, written: &Spanned<ast::Type>) {
        self.frame.result = Ty::unit();
        let iterate = self.env.prelude_trait("Iterate");
        let whole = def.hides.first().filter(|_| matches!(def.result, Ty::Hidden(..))).map(|part| &part.bound);
        let item = match whole {
            Some(Bound { ty: None, traits }) => match &traits[..] {
                [trait_] if Some(trait_.id) == iterate => trait_.args.first().cloned(),
                _ => None,
            },
            _ => None,
        };
        if item.is_none() && !def.result.has_error() {
            let message = match whole {
                Some(bound) if bound.traits.iter().any(|trait_| Some(trait_.id) == iterate) => "a function with a `yield` gives an `Iterate`, and nothing else is known about that",
                None if matches!(&def.result, Ty::Dyn(trait_) if Some(trait_.id) == iterate) => "a function with a `yield` makes an iterator of its own, which needs no `dyn`. Leave that out, and write it where the function is called, as in `f().dyn`",
                _ => "a function with a `yield` gives one value after another, so its result has to be an iterator, such as `Iterate[i32]`",
            };
            self.error(message, &written.1);
        }
        self.yields = Some(item.unwrap_or(Ty::Error));
        for param in &def.params {
            let name = param.name.as_deref().unwrap_or_default();
            if permissions::is_mut(&param.permission) || param.ty.is_changing() {
                let message = format!("a function with a `yield` goes on after the call is over, so `{}` cannot be `mut`. Take it over with `given`, or write a type with a `next`", name);
                self.error(message, &param.span);
            }
        }
    }

    /// What a `yield` or `?` in the function itself gives, if it is a generator.
    fn yielded(&self) -> Option<Ty> {
        self.yields.clone().filter(|_| self.outer.is_empty() && !self.frame.is_const)
    }

    /// `x.dyn`, where something says which trait.
    fn dyn_(&mut self, value: &Spanned<ast::Expr>, span: &Span, hint: Option<&Ty>) -> Expr {
        let wanted = hint.map(|ty| self.infer.resolve(ty).unheld().clone());
        // It can have a name, as with `def type Action = dyn () -> ()`.
        let wanted_function = match &wanted {
            Some(ty @ Ty::Func(..)) => Some(ty.clone()),
            Some(ty @ Ty::Named(..)) => self.infer.function_shape(ty),
            _ => None,
        };
        if let ast::Expr::Closure(closure) = &value.0 {
            let any = || Ty::Func(closure.params.iter().map(|_| self.infer.fresh_any()).collect(), Box::new(self.infer.fresh_any()));
            let hint = wanted_function.unwrap_or_else(any);
            self.is_on_heap = true;
            let made = self.expr(value, Some(&hint));
            let made = self.stored(made);
            return self.name_literal(made, wanted.as_ref());
        }
        let source = value;
        let value = self.expr(value, None);
        let value = self.stored(value);
        if value.ty.has_error() {
            return error_expr(span);
        }
        if let (Some(shape), false) = (self.infer.function_shape(&value.ty), matches!(wanted, Some(Ty::Dyn(_)))) {
            let made = self.function_on_heap(source, value, &wanted_function.unwrap_or(shape), span);
            return self.name_literal(made, wanted.as_ref());
        }
        let Some(ty @ Ty::Dyn(_)) = wanted else {
            let message = match wanted {
                Some(ty) if !matches!(ty, Ty::Meta(_)) => format!("expected {}, and not a `dyn`. Leave out the `.dyn`", self.described(&ty)),
                _ => "nothing says which trait this `.dyn` is for. Give the variable a type, as in `let x: dyn Show = value.dyn`".to_string(),
            };
            return self.failed(message, span);
        };
        let Ty::Dyn(trait_) = &ty else { unreachable!("it was just looked at") };
        if let Ty::Dyn(_) = self.infer.shallow(&value.ty).unheld() {
            return self.failed(format!("this is a `{}` already. Leave out the `.dyn`", self.show(&value.ty)), span);
        }
        if let Some(message) = self.env.no_dyn(trait_) {
            return self.failed(message, span);
        }
        let bound = Bound { ty: None, traits: vec![(**trait_).clone()] };
        let written = Written { module: self.module, span: span.clone() };
        if !trait_.args.is_empty() {
            self.deciding.push(self.obligations.len());
        }
        let name = self.show(&ty);
        self.obligations.push(Obligation { ty: value.ty.clone(), bound, span: value.span.clone(), asked_by: (name, written), of_parts: None });
        Expr { kind: ExprKind::Dyn(Box::new(value)), ty, span: span.clone() }
    }

    /// `f.dyn`, which is `fn(x) => f(x)` on the heap.
    fn function_on_heap(&mut self, source: &Spanned<ast::Expr>, value: Expr, shape: &Ty, span: &Span) -> Expr {
        let Ty::Func(params, _) = shape else { unreachable!("{:?} is no function", shape) };
        if let Ty::Func(..) = self.infer.shallow(&value.ty).unheld() {
            // A function with a name is one already, without anything on the heap.
            if let ExprKind::Func(..) = value.kind {
                return value;
            }
            return self.failed(format!("this is a `{}` already. Leave out the `.dyn`", self.show(&value.ty)), span);
        }
        if let ExprKind::Local(_) = value.kind {
            return self.calling(source, params.len(), shape);
        }
        // Nobody can write this name.
        let name = "the function".to_string();
        self.scoped(|checker| {
            let (ty, at) = (value.ty.clone(), value.span.clone());
            let id = checker.declare(name.clone(), ty);
            let variable = unit_expr(ExprKind::Let(id, Box::new(value)), &at);
            let function = ast::QualifiedType { path: vec![(name.clone(), at.clone())], type_args: Vec::new() };
            let made = checker.calling(&(ast::Expr::QualifiedIdent(function), at), params.len(), shape);
            Expr { ty: made.ty.clone(), kind: ExprKind::Block(vec![variable, made]), span: span.clone() }
        })
    }

    /// `v[a..b]` borrows `v`. If that is a new value, the slice owns it.
    fn slice(&mut self, object: Expr, start: Option<&Spanned<ast::Expr>>, end: Option<&Spanned<ast::Expr>>, span: &Span) -> Expr {
        let all: Vec<_> = start.into_iter().chain(end).cloned().map(|value| (None, value)).collect();
        if object.ty.has_error() {
            self.infer_args(&all);
            return error_expr(span);
        }
        let zero = || (None, (ast::Expr::Literal(Literal::Nat(0)), span.start..span.start));
        let (name, args) = match (start, end) {
            (None, None) => ("wholeOf", all),
            (Some(_), None) => ("restOf", all),
            (None, Some(_)) => ("partOf", std::iter::once(zero()).chain(all).collect()),
            (Some(_), Some(_)) => ("partOf", all),
        };
        if self.operand_type(&object.ty) == Some(Ty::Prim(Prim::String)) {
            let method = self.env.methods[&(Head::Prim(Prim::String), name.to_string())];
            return self.call_func(method, Vec::new(), Some(object), &args, span, None);
        }
        if self.prelude_type(&object.ty, "Vec").is_none() && self.infer.as_slice(&object.ty).is_none() {
            self.infer_args(&args);
            let mut message = format!("this is {}, and only a `Vec` or `String` has parts", self.described(&object.ty));
            if self.infer.as_array(&object.ty).is_some() {
                message += ". Write `.toVec()[a..b]`";
            }
            return self.failed(message, &object.span);
        }
        self.slice_with(object, name, &args, span)
    }

    fn slice_with(&mut self, object: Expr, name: &str, args: &Args, span: &Span) -> Expr {
        let (id, type_args) = self.prelude_type(&object.ty, "Vec").or_else(|| self.prelude_type(&object.ty, "Slice")).expect("it is a list");
        let is_lent = matches!(object.ty, Ty::Held(..)) || matches!(object.kind, ExprKind::Const(_) | ExprKind::Fixed(..)) || self.gives_mut(&object);
        // `partOf` borrows the list, and `givenPartOf` owns it.
        let name = match permissions::Path::of(&object).is_some() || is_lent || may_borrow(&object) {
            true => name.to_string(),
            false => format!("given{}{}", name[..1].to_uppercase(), &name[1..]),
        };
        let method = self.env.methods[&(Head::Named(id), name)];
        self.call_func(method, type_args, Some(object), args, span, None)
    }

    /// `place.mut`, unless this already is what a call gives as a `mut`.
    fn changed_place(&mut self, place: Expr, span: &Span) -> Expr {
        match place.ty.has_error() || self.gives_mut(&place) {
            true => place,
            false => Expr { ty: place.ty.clone(), span: span.clone(), kind: ExprKind::Access(ast::AccessOp::Mut, Box::new(place)) },
        }
    }

    /// A place such as `grid[i].name`, that something is assigned to, or that is passed as a `mut`. So an index calls a method that gives a `mut`, if it is not
    /// that of a list. For `list[a..b]` itself, it is a call that is only possible as an argument: `lower.rs` moves the list into a slice, and back afterwards.
    fn place(&mut self, place: &Spanned<ast::Expr>) -> Expr {
        let span = &place.1;
        if let Some(value) = self.checked.remove(&(place as *const _)) {
            return value;
        }
        match &place.0 {
            // In `grid[i]`, the parser took the `i` for a type argument.
            ast::Expr::QualifiedIdent(name) if has_index(place) => {
                let (text, at) = &name.path[0];
                let (Some(id), Some(index)) = (self.local(text, span), type_as_expr(&name.type_args[0])) else { return self.expr(place, None) };
                let ty = self.frame.locals[id].ty.clone();
                self.index_with(Expr { kind: ExprKind::Local(id), ty, span: at.clone() }, &index, span, true)
            }
            ast::Expr::Member(object, name) if has_index(object) => {
                let stand_in = (ast::Expr::Tuple(Vec::new()), object.1.clone());
                let object = self.place(object);
                self.checked.insert(&stand_in, object);
                self.field(&stand_in, name, span)
            }
            ast::Expr::Index(list, index) if self.type_receiver(list).is_none() => {
                if let ast::Expr::Range(start, end) = &index.0 {
                    let list = self.place(list);
                    let list = self.changed_place(list, span);
                    return self.mut_slice(list, "mut", start.as_deref(), end.as_deref(), Vec::new(), span);
                }
                let ast::Expr::Index(inner, range) = &list.0 else {
                    let list = self.place(list);
                    return self.index_with(list, index, span, true);
                };
                let ast::Expr::Range(start, end) = &range.0 else {
                    let list = self.place(list);
                    return self.index_with(list, index, span, true);
                };
                if matches!(&inner.0, ast::Expr::Index(_, index) if matches!(index.0, ast::Expr::Range(..))) {
                    return self.failed("only one part can come before an element that changes. Write a single `a..b`", &inner.1);
                }
                let list = self.place(inner);
                let list = self.changed_place(list, &inner.1);
                self.mut_slice(list, "element", start.as_deref(), end.as_deref(), vec![(None, (**index).clone())], span)
            }
            _ => self.expr(place, None),
        }
    }

    /// Calls `mutPartOf`, `elementOfPart` or one of the others, for a list that is a `x.mut`.
    fn mut_slice(&mut self, list: Expr, what: &str, start: Option<&Spanned<ast::Expr>>, end: Option<&Spanned<ast::Expr>>, more: Vec<(Option<Spanned<String>>, Spanned<ast::Expr>)>, span: &Span) -> Expr {
        let zero = (ast::Expr::Literal(Literal::Nat(0)), span.start..span.start);
        let first = start.cloned().unwrap_or(zero);
        let args: Vec<_> = std::iter::once(first).chain(end.cloned()).map(|value| (None, value)).chain(more).collect();
        if list.ty.has_error() {
            self.infer_args(&args);
            return error_expr(span);
        }
        let Some((id, type_args)) = self.prelude_type(&list.ty, "Vec").or_else(|| self.prelude_type(&list.ty, "Slice")) else {
            self.infer_args(&args);
            return self.failed(format!("this is {}, and only parts of a `Vec` can be changed", self.described(&list.ty)), &list.span);
        };
        let name = match (what, end.is_some()) {
            ("mut", true) => "mutPartOf",
            ("mut", false) => "mutRestOf",
            ("places", true) => "placesOfPart",
            ("places", false) => "placesOfRest",
            (_, true) => "elementOfPart",
            (_, false) => "elementOfRest",
        };
        let method = self.env.methods[&(Head::Named(id), name.to_string())];
        self.call_func(method, type_args, Some(list), &args, span, None)
    }

    /// A `Vec` where a `Slice` is expected
    fn as_slice(&mut self, list: Expr) -> Expr {
        let span = list.span.clone();
        self.slice_with(list, "wholeOf", &[], &span)
    }

    /// `slice[i]` is an element of the whole list.
    fn slice_index(&mut self, object: Expr, index: &Spanned<ast::Expr>, element: Ty, span: &Span) -> Expr {
        let mut items = Vec::new();
        let object = match permissions::Path::of(&object) {
            Some(_) => object,
            None => self.kept(object, &mut items),
        };
        let (id, type_args) = self.prelude_type(&object.ty, "Slice").expect("it is a slice");
        let method = self.env.methods[&(Head::Named(id), "placeOf".to_string())];
        let place = self.call_func(method, type_args, Some(object.clone()), &[(None, index.clone())], &index.1, None);
        let all = Box::new(self.part(object, "whole"));
        let value = Expr { kind: ExprKind::Index(all, Box::new(place)), ty: element.clone(), span: span.clone() };
        if items.is_empty() {
            return value;
        }
        items.push(value);
        Expr { kind: ExprKind::Block(items), ty: element, span: span.clone() }
    }

    /// `v[i]`
    fn index(&mut self, object: Expr, index: &Spanned<ast::Expr>, span: &Span) -> Expr {
        self.index_with(object, index, span, false)
    }

    /// `v[i]`, which `is_changed` if it is a place that gets another value, or is passed as a `mut`.
    fn index_with(&mut self, object: Expr, index: &Spanned<ast::Expr>, span: &Span, is_changed: bool) -> Expr {
        if let Some(element) = self.infer.as_slice(&object.ty) {
            return self.slice_index(object, index, element, span);
        }
        if let Some((ty, args)) = self.prelude_type(&object.ty, "Map") {
            return self.map_index(object, ty, args, index, span);
        }
        let is_known = !object.ty.has_error() && self.infer.open_kind(&object.ty).is_none();
        if is_known && self.infer.element(&object.ty).is_none() && self.implements_index(&object.ty) {
            return self.index_call(object, index.clone(), span, is_changed);
        }
        let key = index;
        let index = self.expr(key, None);
        if object.ty.has_error() || index.ty.has_error() {
            return error_expr(span);
        }
        let Some(ty) = self.infer.element(&object.ty) else {
            let mut message = format!("this is {}, which has no elements to index", self.described(&object.ty));
            if self.operand_type(&object.ty) == Some(Ty::Prim(Prim::String)) {
                message += ". Use `.chars()` for its characters, or `text[start..end]` with positions in bytes";
            } else {
                message += &self.how_to_index(&object.ty, &index.ty);
            }
            return self.failed(message, &object.span);
        };
        let integer = self.operand_type(&index.ty).filter(|ty| {
            self.infer.open_kind(ty) == Some(Kind::Int) || matches!(ty, Ty::Prim(Prim::Int(..)))
        });
        let Some(integer) = integer else {
            // A type that is based on a list can have others, such as a pair.
            let trait_ = self.env.prelude_trait("Index").expect("the prelude has it");
            if self.has_trait_for(&object.ty, trait_, &index.ty) {
                return self.index_call(object, key.clone(), span, is_changed);
            }
            let message = format!("an index must be an integer, not `{}`", self.show(&index.ty));
            return self.failed(message, &index.span);
        };
        if let (ExprKind::Literal(Literal::Nat(value)), Some((_, size))) = (&index.kind, self.infer.as_array(&object.ty)) {
            if let Ty::Size(size) = self.infer.shallow(&size) {
                if *value >= size {
                    let message = format!("index {} is outside of an `Array` with {}", value, count(size as usize, "element"));
                    self.error(message, &index.span);
                }
            }
        }
        let index = Box::new(self.fit(index, &integer));
        Expr { kind: ExprKind::Index(Box::new(object), index), ty, span: span.clone() }
    }

    fn implements_index(&mut self, ty: &Ty) -> bool {
        [("Index", "elementAt"), ("IndexMut", "changeElementAt")].iter().any(|(name, method)| {
            let trait_ = self.env.prelude_trait(name).expect("the prelude has it");
            self.has_trait(ty, trait_, method)
        })
    }

    /// `grid[key]` is `grid.elementAt(key)` of the trait `Index`, or `grid.mut.changeElementAt(key)` of `IndexMut`.
    fn index_call(&mut self, object: Expr, key: Spanned<ast::Expr>, span: &Span, is_changed: bool) -> Expr {
        let (name, method) = if is_changed { ("IndexMut", "changeElementAt") } else { ("Index", "elementAt") };
        let trait_ = self.env.prelude_trait(name).expect("the prelude has it");
        let args = [(None, key)];
        if !self.has_trait(&object.ty, trait_, method) {
            self.infer_args(&args);
            let ty = self.show(&object.ty);
            return self.failed(format!("the elements of `{0}` can only be read with `[...]`. To change them, `{0}` needs the trait `IndexMut`", ty), span);
        }
        let object = match is_changed {
            true => {
                let place = object.span.clone();
                self.changed_place(object, &place)
            }
            false => object,
        };
        self.operator_call(object, trait_, method, &args, span)
    }

    /// Advice for a type without the trait `Index`
    fn how_to_index(&mut self, ty: &Ty, key: &Ty) -> String {
        self.infer.default_literals(key);
        let (ty, key) = (self.infer.resolve(ty).unheld().clone(), self.infer.resolve(key).unheld().clone());
        let (Ty::Named(id, args), true) = (&ty, self.infer.open_kind(&key).is_none()) else { return String::new() };
        if id.module == PRELUDE || !args.is_empty() {
            return String::new();
        }
        let shown = self.show(&ty);
        if let Some((trait_, _)) = self.implements("Collection", &ty) {
            let (item, place) = (self.show(&trait_.args[0]), self.show(&trait_.args[1]));
            return format!(". Write `def Index[{}, {}] & {}` to use the places of a loop", place, item, shown);
        }
        format!(". It needs the trait `Index`, as in `def (Index[{0}, T] & {1}).elementAt(self: {1}, key: {0}) -> ref[self] T = ...`, where `T` is the type of an element", self.show(&key), shown)
    }

    /// The type arguments of a type of the prelude, also if the type is based on it.
    fn prelude_type(&self, ty: &Ty, name: &str) -> Option<(TypeId, Vec<Ty>)> {
        let id = self.env.prelude_type(name)?;
        let named = self.infer.facts(ty).named;
        named.into_iter().find(|(other, ..)| *other == id).map(|(id, args, _)| (id, args))
    }

    /// `map[key]` is an element of `map.values`, so everything that works for a `Vec` works for it.
    fn map_index(
        &mut self,
        object: Expr,
        map: TypeId,
        args: Vec<Ty>,
        key: &Spanned<ast::Expr>,
        span: &Span,
    ) -> Expr {
        // The map is needed twice, so a new one has to be in a variable first.
        if permissions::Path::of(&object).is_none() {
            // A part of what a call lends, which can be changed through the variable too
            let object = match object.whole().is_some() && self.gives_mut(object.start()) {
                true => {
                    let place = object.span.clone();
                    self.changed_place(object, &place)
                }
                false => object,
            };
            let id = self.declare(String::new(), object.ty.clone());
            self.frame.locals[id].name = "this map".to_string();
            let local = Expr { kind: ExprKind::Local(id), ty: object.ty.clone(), span: object.span.clone() };
            let let_ = unit_expr(ExprKind::Let(id, Box::new(object)), &local.span);
            let value = self.map_index(local, map, args, key, span);
            let ty = value.ty.clone();
            return Expr { kind: ExprKind::Block(vec![let_, value]), ty, span: span.clone() };
        }
        let position = self.map_method(object.clone(), map, &args, "positionOf", &[(None, key.clone())], &key.1);
        let values = self.part(object, "kept");
        let values = self.part(values, "allValues");
        let ty = args.into_iter().nth(1).unwrap_or(Ty::Error);
        Expr { kind: ExprKind::Index(Box::new(values), Box::new(position)), ty, span: span.clone() }
    }

    /// `map[key] = value` also works for a key that is not there yet.
    fn map_assign(&mut self, assign: &ast::Assign, span: &Span) -> Option<Expr> {
        let (object, key) = match &assign.target.0 {
            ast::Expr::Index(object, key) => {
                let found = if has_index(object) { self.place(object) } else { self.expr(object, None) };
                if self.prelude_type(&found.ty, "Map").is_none() {
                    // If it is something else, what was found out about it is used again.
                    self.checked.insert(&**object, found);
                    return None;
                }
                (found, (**key).clone())
            }
            // The parser cannot tell this from type arguments.
            ast::Expr::QualifiedIdent(name) => {
                let [index] = &name.type_args[..] else { return None };
                let id = self.local(&name.path[0].0, &assign.target.1)?;
                let ty = self.frame.locals[id].ty.clone();
                self.prelude_type(&ty, "Map")?;
                (Expr { kind: ExprKind::Local(id), ty, span: name.path[0].1.clone() }, type_as_expr(index)?)
            }
            _ => return None,
        };
        let (map, type_args) = self.prelude_type(&object.ty, "Map")?;
        let value = self.assigned(&assign.value, Want::Type(type_args[1].clone()));
        // Stands for the value, which was checked already.
        let stand_in = (ast::Expr::Tuple(Vec::new()), value.span.clone());
        let args = [(None, key), (None, stand_in)];
        self.checked.insert(&args[1].1, value);
        if let Some(message) = self.not_lent(&object) {
            return Some(self.failed(message, &assign.target.1));
        }
        let (ty, place) = (object.ty.clone(), object.span.clone());
        let object = match self.gives_mut(&object) {
            true => object,
            false => Expr { kind: ExprKind::Access(ast::AccessOp::Mut, Box::new(object)), ty, span: place },
        };
        Some(self.map_method(object, map, &type_args, "set", &args, span))
    }

    /// `for (key, value) in map` loops over positions, and looks at the map again for each:
    ///
    ///     let map = values
    ///     for i in map.positions():
    ///         let key = map.keys[i]
    ///         let value = map.values[i]
    ///
    /// With `map.mut`, the values can be changed. A `Set` only has keys.
    fn for_map(&mut self, for_: &ast::ForExpr, values: Expr, span: &Span) -> Expr {
        let set = self.prelude_type(&values.ty, "Set");
        let (pattern, is_set) = match (&set, &for_.pattern) {
            (Some(_), pattern) => ([pattern, pattern], true),
            (None, ast::Pattern::Tuple(items, _)) if items.len() == 2 => ([&items[0], &items[1]], false),
            _ => {
                let message = "a `Map` has keys and values, so write `for (key, value) in ...`";
                return self.failed(message, for_.pattern.span());
            }
        };
        let is_mut = matches!(values.kind, ExprKind::Access(ast::AccessOp::Mut, _));
        if is_set && is_mut {
            return self.failed("what is in a `Set` cannot be changed", &values.span);
        }
        let is_mut = is_mut || !is_set && self.gives_mut(&values);
        let start = values.span.clone();
        self.scoped(|checker| {
            let ty = values.ty.clone();
            let whole = checker.declare(String::new(), ty.clone());
            checker.frame.locals[whole].name = "what this loop goes through".to_string();
            let i32_ = Ty::Prim(Prim::Int(32, true));
            let index = checker.declare(String::new(), i32_.clone());
            let map = |checker: &mut Self| {
                let whole = Expr { kind: ExprKind::Local(whole), ty: ty.clone(), span: start.clone() };
                if is_set { checker.part(whole, "map") } else { whole }
            };
            let place = map(checker);
            let Some((id, type_args)) = checker.prelude_type(&place.ty, "Map") else { return error_expr(span) };
            let positions = checker.map_method(place, id, &type_args, "positions", &[], &start);

            let mut items = Vec::new();
            checker.frame.scopes.push(HashMap::new());
            let before = checker.frame.locals.len();
            let parts = if is_set { &["allKeys"][..] } else { &["allKeys", "allValues"] };
            for ((name, pattern), ty) in parts.iter().zip(pattern).zip(&type_args) {
                let first = checker.frame.locals.len();
                let mut place = map(checker);
                if *name == "allValues" {
                    place = checker.part(place, "kept");
                }
                let place = Box::new(checker.part(place, name));
                let at = Expr { kind: ExprKind::Local(index), ty: i32_.clone(), span: start.clone() };
                let span = pattern.span().clone();
                let mut value = Expr { kind: ExprKind::Index(place, Box::new(at)), ty: ty.clone(), span: span.clone() };
                if is_mut && *name == "allValues" {
                    let kind = ExprKind::Access(ast::AccessOp::Mut, Box::new(value));
                    value = Expr { kind, ty: ty.clone(), span: span.clone() };
                }
                items.push(match pattern {
                    ast::Pattern::Name((name, _), None) => {
                        let id = checker.declare(name.clone(), ty.clone());
                        checker.declared(id, &span);
                        unit_expr(ExprKind::Let(id, Box::new(value)), &span)
                    }
                    pattern => checker.destructure(pattern, value, None, &span),
                });
                // Keys cannot be changed.
                let item = if *name == "allValues" { checker.item.clone() } else { ". The keys of a `Map` cannot change".to_string() };
                checker.mark_items(first, &item);
            }
            let variables = before..checker.frame.locals.len();
            let round = checker.round(&for_.body, span);
            checker.belong_to(variables, &round);
            items.push(round);
            checker.frame.scopes.pop();
            let body = unit_expr(ExprKind::Block(items), span);
            let loop_ = unit_expr(ExprKind::For(index, Box::new(positions), Box::new(body)), span);
            let whole = unit_expr(ExprKind::Let(whole, Box::new(values)), &start);
            unit_expr(ExprKind::Block(vec![whole, loop_]), span)
        })
    }

    /// The same for the places of a slice.
    fn for_slice(&mut self, for_: &ast::ForExpr, values: Expr, element: Ty, span: &Span) -> Expr {
        self.for_part(for_, values, element, None, false, span)
    }

    /// Goes through a part of `list`, which is a `x.mut`, and can change the elements.
    fn for_mut_slice(&mut self, for_: &ast::ForExpr, list: Expr, part: Option<Bounds>, span: &Span) -> Expr {
        let Some(element) = self.infer.as_vec(&list.ty).or_else(|| self.infer.as_slice(&list.ty)) else {
            return match list.ty.has_error() {
                true => error_expr(span),
                false => self.failed(format!("this is {}, and only parts of a `Vec` can be changed", self.described(&list.ty)), &list.span),
            };
        };
        self.item = String::new();
        self.for_part(for_, list, element, part, true, span)
    }

    fn for_part(&mut self, for_: &ast::ForExpr, values: Expr, element: Ty, part: Option<Bounds>, is_mut: bool, span: &Span) -> Expr {
        let start = values.span.clone();
        self.scoped(|checker| {
            let ty = values.ty.clone();
            let whole = checker.declare(String::new(), ty.clone());
            checker.frame.locals[whole].name = "what this loop goes through".to_string();
            let i32_ = Ty::Prim(Prim::Int(32, true));
            let index = checker.declare(String::new(), i32_.clone());
            let slice = Expr { kind: ExprKind::Local(whole), ty, span: start.clone() };
            let is_slice = checker.infer.as_slice(&slice.ty).is_some();
            let places = match part {
                Some((from, to)) => checker.mut_slice(slice.clone(), "places", from, to, Vec::new(), &start),
                None => {
                    let (id, type_args) = checker.prelude_type(&slice.ty, "Slice").expect("it is a slice");
                    let method = checker.env.methods[&(Head::Named(id), "places".to_string())];
                    checker.call_func(method, type_args, Some(slice.clone()), &[], &start, None)
                }
            };
            checker.frame.scopes.push(HashMap::new());
            let first = checker.frame.locals.len();
            let all = Box::new(if is_slice { checker.part(slice, "whole") } else { slice });
            let at = Expr { kind: ExprKind::Local(index), ty: i32_, span: start.clone() };
            let place = for_.pattern.span().clone();
            let mut value = Expr { kind: ExprKind::Index(all, Box::new(at)), ty: element.clone(), span: place.clone() };
            if is_mut {
                value = Expr { kind: ExprKind::Access(ast::AccessOp::Mut, Box::new(value)), ty: element.clone(), span: place.clone() };
            }
            let item = match &for_.pattern {
                ast::Pattern::Name((name, _), None) => {
                    let id = checker.declare(name.clone(), element);
                    checker.declared(id, &place);
                    unit_expr(ExprKind::Let(id, Box::new(value)), &place)
                }
                pattern => checker.destructure(pattern, value, None, &place),
            };
            let advice = checker.item.clone();
            checker.mark_items(first, &advice);
            let variables = first..checker.frame.locals.len();
            let round = checker.round(&for_.body, span);
            checker.belong_to(variables, &round);
            checker.frame.scopes.pop();
            let body = unit_expr(ExprKind::Block(vec![item, round]), span);
            let loop_ = unit_expr(ExprKind::For(index, Box::new(places), Box::new(body)), span);
            let whole = unit_expr(ExprKind::Let(whole, Box::new(values)), &start);
            unit_expr(ExprKind::Block(vec![whole, loop_]), span)
        })
    }

    /// Call a method of `Map`, also a private one.
    fn map_method(&mut self, map: Expr, id: TypeId, type_args: &[Ty], name: &str, args: &Args, span: &Span) -> Expr {
        let method = self.env.methods[&(Head::Named(id), name.to_string())];
        self.require("Map", &self.env.func(method).generics, type_args, span);
        self.call_func(method, type_args.to_vec(), Some(map), args, span, None)
    }

    fn part(&mut self, object: Expr, name: &str) -> Expr {
        let fields = self.infer.unhidden(|infer| infer.facts(&object.ty).fields);
        let ty = fields.get(name).cloned().unwrap_or(Ty::Error);
        let span = object.span.clone();
        Expr { kind: ExprKind::Field(Box::new(object), name.to_string()), ty, span }
    }

    /// `i32(x)`
    fn conversion(&mut self, prim: Prim, args: &Args, span: &Span) -> Expr {
        let target = Ty::Prim(prim);
        let ([(None, value)], false) = (args, has_spread(args)) else {
            self.infer_args(args);
            return self.failed(format!("`{}` converts exactly one value", self.show(&target)), span);
        };
        let value = self.expr(value, None);
        if value.ty.has_error() {
            return error_expr(span);
        }
        // A literal can have the type right away. A variable keeps its own.
        let is_literal = match &value.kind {
            ExprKind::Unary(_, inner) => matches!(inner.kind, ExprKind::Literal(_) | ExprKind::Coerce(_)),
            kind => matches!(kind, ExprKind::Literal(_)),
        };
        if is_literal && self.infer.open_kind(&value.ty).is_some() && self.infer.unify(&value.ty, &target) {
            return value;
        }
        self.infer.default_literals(&value.ty);
        let from = self.operand_type(&value.ty);
        let is_allowed = match from {
            Some(Ty::Prim(from)) => match (from, prim) {
                (from, to) if from == to => true,
                (from, to) if from.is_number() => to.is_number() || matches!((from, to), (Prim::Int(..), Prim::Char)),
                (Prim::Char, Prim::Int(..)) => true,
                _ => false,
            },
            _ => false,
        };
        let Some(from) = from.filter(|_| is_allowed) else {
            let mut message = format!("`{}` cannot be converted to `{}`", self.show(&value.ty), self.show(&target));
            if self.operand_type(&value.ty) == Some(Ty::Prim(Prim::String)) {
                message += ". For the number in a text, use `.toInt()` or `.toFloat()`";
            } else if prim == Prim::String {
                message += ". Use `.toString()`";
            }
            return self.failed(message, span);
        };
        let value = Box::new(self.fit(value, &from));
        Expr { kind: ExprKind::Convert(value), ty: target, span: span.clone() }
    }

    /// `fn(x) => x + 1`. What is not written comes from the expected type, or from the body.
    fn closure(&mut self, closure: &ast::Closure, span: &Span, hint: Option<&Ty>) -> Expr {
        let expected = hint.and_then(|hint| match self.infer.shallow(hint).unheld().clone() {
            ty @ Ty::Named(..) => self.infer.underlying(&ty),
            ty => Some(ty),
        });
        // Either somebody has written `.dyn`, or it is for a `mut dyn (A) -> B`, where it is only there for the call.
        let is_lent = hint.map_or(false, |hint| self.infer.shallow(hint).is_changing()) && matches!(expected, Some(Ty::Func(..)));
        let is_dyn = std::mem::take(&mut self.is_on_heap) || is_lent || self.in_default && self.outer.is_empty();
        // A parameter for any function says with its bound what it asks for.
        let expected = match expected {
            Some(ty @ Ty::Meta(_)) => self.asked_function(&ty).or(Some(ty)),
            expected => expected,
        };
        let (expected, expected_result) = match expected {
            Some(Ty::Func(params, result)) if params.len() == closure.params.len() => {
                (params.into_iter().map(Some).collect(), Some(*result))
            }
            Some(Ty::Func(params, _)) => {
                let message = format!(
                    "this function has {}, but it is called with {}",
                    count(closure.params.len(), "parameter"),
                    count(params.len(), "value")
                );
                return self.failed(message, span);
            }
            _ => (vec![None; closure.params.len()], None),
        };
        let mut params: Vec<Ty> = Vec::new();
        for ((pattern, written), expected) in closure.params.iter().zip(expected) {
            let expected: Option<Ty> = expected.map(|ty| self.infer.shallow(&ty));
            let ty = match (written, expected) {
                (Some(ty), _) => match self.permitted_annotation(ty) {
                    (ty, Some(permission)) if permission.kind == ast::PermissionKind::Mut => {
                        Ty::held(Hold::MutParam, ty)
                    }
                    (_, Some(_)) => self.annotation(ty),
                    (ty, None) => ty,
                },
                (None, Some(ty)) => ty,
                (None, None) => self.infer.fresh_any(),
            };
            if self.infer.open_kind(&ty) == Some(Kind::Any) {
                let name = match pattern {
                    ast::Pattern::Name((name, _), None) => format!("the type of `{}`", name),
                    _ => "the type of this parameter".to_string(),
                };
                self.unknowns.push((ty.clone(), name, pattern.span().clone()));
            }
            params.push(ty);
        }
        let result = match &closure.result {
            Some(ty) => self.annotation(ty),
            None => expected_result.unwrap_or_else(|| self.infer.fresh_any()),
        };

        let around = std::mem::replace(&mut self.frame, Frame::new(result.clone()));
        self.outer.push(around);
        let mut taken_apart = Vec::new();
        for ((pattern, _), ty) in closure.params.iter().zip(&params) {
            let name = match pattern {
                ast::Pattern::Name((name, _), None) if name != "_" => name.clone(),
                _ => String::new(),
            };
            if !name.is_empty() && self.frame.find(&name).is_some() {
                self.error(format!("parameter `{}` is repeated", name), pattern.span());
            }
            let (ty, is_mut) = ty.as_param();
            let id = self.declare(name.clone(), ty.clone());
            if !name.is_empty() {
                self.declared(id, pattern.span());
            }
            self.frame.locals[id].is_param = true;
            if is_mut {
                let kind = ast::PermissionKind::Mut;
                self.frame.locals[id].permission = Some(Permission { kind, origins: Vec::new() });
            }
            if name.is_empty() {
                taken_apart.push((id, pattern, ty, is_mut));
            }
        }
        let mut items = Vec::new();
        for (id, pattern, ty, is_mut) in taken_apart {
            let span = pattern.span();
            let mut value = Expr { kind: ExprKind::Local(id), ty: ty.clone(), span: span.clone() };
            if is_mut {
                let kind = ExprKind::Access(ast::AccessOp::Mut, Box::new(value));
                value = Expr { kind, ty: ty.clone(), span: span.clone() };
            }
            items.push(self.destructure(pattern, value, None, span));
        }
        let mut value = self.assigned(&closure.body, Want::Type(result.clone()));
        if !items.is_empty() {
            let (ty, span) = (value.ty.clone(), value.span.clone());
            items.push(value);
            value = Expr { kind: ExprKind::Block(items), ty, span };
        }

        if value.ty == Ty::Never {
            self.endless.push(result.clone());
        }
        let around = self.outer.pop().expect("it was just added");
        let frame = std::mem::replace(&mut self.frame, around);
        // The program does not have a `const let`, so something has only looked for its name.
        let is_in_const = self.is_in_const();
        let is_there = |(outer, ..): &(LocalId, LocalId, Span)| is_in_const || self.frame.locals[*outer].known.as_ref().map_or(true, |known| known.variable.is_none());
        let capture = |(outer, inner, span): (LocalId, LocalId, Span)| {
            let ty = self.frame.locals[outer].ty.clone();
            let place = Expr { kind: ExprKind::Local(outer), ty, span };
            typed::Capture { place, id: inner, changes: false }
        };
        let mut closure = typed::Closure {
            number: None,
            captures: frame.captures.into_iter().filter(is_there).map(capture).collect(),
            params: closure.params.len(),
            result,
            body: typed::Body { locals: frame.locals, value, gives: Default::default(), hidden: Vec::new(), yields: None, fixed: Vec::new(), spreads: Vec::new(), index: None },
        };
        closure.find_changes();
        let changes = closure.captures.iter().any(|capture| capture.changes);
        let ty = match self.home {
            _ if changes => Ty::held(Hold::Mut, Ty::Func(params, Box::new(closure.result.clone()))),
            // What a `const for` goes through can become a constant of its own.
            Some((home, args)) if !is_dyn && !is_in_const && !self.frame.is_head && !self.outer.iter().any(|frame| frame.is_head) => {
                let number = self.numbers;
                self.numbers += 1;
                closure.number = Some(number);
                let args = args.iter().enumerate().map(|(index, param)| Ty::Param(param.param(index))).collect();
                let result = closure.result.clone();
                Ty::Own(Box::new(OwnFunc { home, number, args, params, result }))
            }
            _ => Ty::Func(params, Box::new(closure.result.clone())),
        };
        let kind = ExprKind::Closure(Box::new(closure));
        self.name_literal(Expr { kind, ty, span: span.clone() }, hint)
    }

    /// The function that a type has to be, which is not known yet.
    fn asked_function(&self, ty: &Ty) -> Option<Ty> {
        let mut hidden = self.hidden.iter().zip(&self.hides).filter(|(hidden, _)| self.infer.shallow(hidden) == *ty);
        if let Some(asked) = hidden.find_map(|(_, asked)| asked.clone()) {
            return Some(asked);
        }
        // Most bounds are about something else, and there can be hundreds.
        let asked = self.obligations.iter().rev().filter(|obligation| matches!(obligation.bound.ty, Some(Ty::Func(..))));
        asked.filter(|obligation| self.infer.shallow(&obligation.ty) == *ty).map(|obligation| obligation.bound.ty.clone().expect("it was just looked at")).next()
    }

    /// The same for a parameter, which can be `mut`.
    fn asked_by_param(&self, ty: &Ty) -> Option<Ty> {
        match self.infer.shallow(ty) {
            Ty::Held(Hold::Mut, inner) if matches!(self.infer.shallow(&inner), Ty::Meta(_)) => self.asked_function(&self.infer.shallow(&inner)),
            ty @ Ty::Meta(_) => self.asked_function(&ty),
            _ => None,
        }
    }

    /// An argument for a parameter of any type that can be called like `asked`. It decides which type that is.
    fn function_arg(&mut self, expr: &Spanned<ast::Expr>, expected: &Ty, asked: &Ty) -> Expr {
        let Ty::Func(asked_params, _) = asked else { unreachable!("{:?} is no function", asked) };
        let is_mut = self.infer.shallow(expected).is_changing();
        let obligations = (self.obligations.len(), self.deciding.len(), self.unknowns.len());
        let value = self.expr(expr, Some(expected));
        if value.ty.has_error() {
            self.infer.unify(self.infer.shallow(expected).unheld(), &Ty::Error);
            return error_expr(&expr.1);
        }
        // A function with a name can be called without looking it up, and one in a variable can ask for less.
        if matches!(value.kind, ExprKind::Func(..) | ExprKind::Local(_)) && !value.ty.is_changing() {
            let is_named = matches!(value.kind, ExprKind::Func(..));
            let fits = match self.infer.function_shape(&value.ty) {
                Some(shape) if !is_named => self.infer.attempt(|infer| infer.coerce_functions(&shape, asked)),
                _ => false,
            };
            let can_wrap = !fits && !asked_params.iter().any(|param| param.as_param().1);
            if let Some(value) = Some(()).filter(|_| can_wrap).and_then(|_| self.wrapped_function(&value, expr, expected, obligations)) {
                return value;
            }
        }
        let problem = match self.infer.function_shape(&value.ty) {
            _ if value.ty.is_changing() && !is_mut => None,
            Some(shape) => Some(self.infer.coerce_functions(&shape, asked)),
            None => Some(false),
        };
        let shown = |checker: &Self| {
            let text = checker.show(asked);
            let text = text.strip_prefix("dyn ").map(str::to_string).unwrap_or(text);
            if is_mut { format!("mut {}", text) } else { text }
        };
        match problem {
            None => self.only_called(&value),
            Some(false) => {
                let found = match value.kind {
                    ExprKind::Func(..) => format!("`{}`", self.env.show_signature(&self.infer.resolve(&value.ty))),
                    _ => self.described(&value.ty),
                };
                let mut message = format!("expected `{}`, found {}", shown(self), found);
                let result = match asked {
                    Ty::Func(params, result) if params.is_empty() => Some(result),
                    _ => None,
                };
                if result.map_or(false, |result| self.infer.attempt(|infer| infer.coerce(&value.ty, result))) {
                    message += ". Write `fn() => ...` around it";
                }
                self.error(message, &value.span);
            }
            Some(true) => {
                let ty = match self.infer.shallow(&value.ty) {
                    Ty::Held(_, inner) => *inner,
                    ty @ Ty::Named(..) => self.infer.function_shape(&ty).expect("it was just found"),
                    ty => ty,
                };
                let place = self.infer.shallow(expected);
                let place = if let Ty::Held(Hold::Mut, inner) = place { *inner } else { place };
                self.infer.unify(&place, &ty);
                return self.fit(value, expected);
            }
        }
        self.infer.unify(self.infer.shallow(expected).unheld(), &Ty::Error);
        error_expr(&expr.1)
    }

    /// `const f(x)`, which is like a function that uses nothing around it.
    fn fixed(&mut self, value: &ControlExpr, span: &Span, hint: Option<&Ty>) -> Expr {
        let is_in_const = self.is_in_const();
        match self.fixed_parts(value, span, hint, None) {
            // The compiler is here already.
            Some((closure, known)) if is_in_const => self.called_with_variables(closure, known, span),
            Some((closure, known)) => self.computed(What::Call(closure, known), span),
            None => error_expr(span),
        }
    }

    /// In a `const`, all variables are ordinary ones, so another `const` in it is only a part of it.
    fn called_with_variables(&mut self, mut closure: typed::Closure, known: Vec<(LocalId, Box<Known>)>, span: &Span) -> Expr {
        for (inner, known) in known {
            let KnownValue::Outside(id) = known.value else { unreachable!("nothing is known in a `const`") };
            let place = Expr { kind: ExprKind::Local(id), ty: self.frame.locals[id].ty.clone(), span: span.clone() };
            closure.captures.push(typed::Capture { place, id: inner, changes: false });
        }
        called_here(closure, span)
    }

    /// The compiler computes this, and it gets a number. Everything that needs it can refer to that.
    fn number(&mut self, what: What, span: &Span) -> Option<typed::FixedValue> {
        // Something that cannot stop can be computed in any case.
        let is_safe = matches!(&what, What::Call(closure, known) if never_stops(&closure.body.value) && !known.iter().any(|(_, known)| matches!(known.value, KnownValue::Of(..) | KnownValue::Fixed(..))));
        let guards = if is_safe { Vec::new() } else { self.guards.clone() };
        let mut needed = Items::new();
        what.each_known(&mut |known| needed_items(known, &mut needed));
        guards.iter().for_each(|(guard, _)| needed_items(guard, &mut needed));
        let loops: Vec<usize> = self.loops_for(needed.clone()).into_iter().collect();
        for index in &loops {
            let ConstList { known, states, guards, .. } = &self.lists[*index];
            let all = known.iter().map(|(_, known)| &**known).chain(states.iter().map(|(known, _)| known));
            all.chain(guards.iter().map(|(guard, _)| guard)).for_each(|known| needed_items(known, &mut needed));
        }
        // The function gets a variant from the one around it, until that is written out.
        let variants: Vec<usize> = needed.keys().filter(|(index, _)| *index == VARIANT).filter_map(|(_, part)| *part).collect();
        let mut around = Items::new();
        for part in &variants {
            around.insert((VARIANT, Some(*part)), self.this_variant_of(*part, span)?);
        }
        let (is_guarded, ty) = (!guards.is_empty(), what.ty());
        let part = Computed { what, guards };
        let mut closure = typed::Closure { number: None, captures: Vec::new(), params: 0, result: Ty::unit(), body: nothing() };
        let mut items = capture_items(&mut closure, &around, &around, span);
        let mut locals = std::mem::take(&mut closure.body.locals);
        closure.body.value = self.table(&part, &loops, &mut items, &mut locals, span);
        closure.body.locals = locals;
        let mut wrong = None;
        closure.body.visit(&mut |_| {}, &mut |expr| wrong = wrong.take().or_else(|| matches!(expr.kind, ExprKind::Default(_)).then(|| expr.span.clone())));
        if let Some(place) = wrong {
            self.error("a `const` cannot use `field.default`, since it is computed once for all fields, and each has a type of its own. `field.hasDefault` is possible", &place);
            return None;
        }
        let whole = closure.body.value.ty.clone();
        closure.result = whole.clone();
        self.fixed.push(closure);
        Some(typed::FixedValue { number: self.fixed.len() - 1, loops, variants, is_guarded, ty, whole })
    }

    /// The variable for the variant with this type parameter.
    fn this_variant_of(&mut self, part: usize, span: &Span) -> Option<(LocalId, Ty)> {
        let is_this = |local: &Local| local.part.as_ref().map_or(false, |param| param.index == part);
        let name = std::iter::once(&self.frame).chain(self.outer.iter().rev()).find_map(|frame| frame.locals.iter().find(|local| is_this(local))).map(|local| local.name.clone());
        let found = name.and_then(|name| self.local(&name, span)).filter(|id| is_this(&self.frame.locals[*id]));
        if found.is_none() {
            self.error("another variable has the name of the variant now, so a `const` cannot use it here", span);
        }
        found.map(|id| (id, self.frame.locals[id].ty.clone()))
    }

    /// How the program gets it.
    fn read(&mut self, value: &typed::FixedValue, span: &Span) -> Option<Expr> {
        let expr = |kind, ty: &Ty| Expr { kind, ty: ty.clone(), span: span.clone() };
        let mut variants = Vec::new();
        for part in &value.variants {
            let (id, ty) = self.this_variant_of(*part, span)?;
            variants.push(expr(ExprKind::Local(id), &ty));
        }
        let mut found = expr(ExprKind::Fixed(value.number, variants), &value.whole);
        for index in &value.loops {
            self.lists[*index].is_counted = true;
            let position = self.local(&position_name(*index), span)?;
            let position = expr(ExprKind::Local(position), &Ty::Prim(Prim::Int(32, true)));
            let ty = self.infer.element(&found.ty).unwrap_or(Ty::Error);
            found = expr(ExprKind::Index(Box::new(found), Box::new(position)), &ty);
        }
        if !value.is_guarded {
            return Some(found);
        }
        let id = self.frame.locals.len();
        self.frame.locals.push(plain_local(value.ty.clone()));
        Some(self.without_guards(found, id, &value.ty, span))
    }

    fn computed(&mut self, what: What, span: &Span) -> Expr {
        let value = self.number(what, span);
        value.and_then(|value| self.read(&value, span)).unwrap_or_else(|| error_expr(span))
    }

    /// Which of two values it is depends on a condition.
    fn choose(&mut self, guard: &Guard, yes: Known, no: Known, ty: &Ty, span: &Span) -> KnownValue {
        let (yes, no) = if guard.1 { (yes, no) } else { (no, yes) };
        match self.number(What::Choice(Box::new([guard.0.clone(), yes, no]), ty.clone()), span) {
            Some(value) => KnownValue::Fixed(Box::new(value)),
            None => KnownValue::Is(error_expr(span)),
        }
    }

    /// The function, and the values that it needs.
    #[allow(clippy::type_complexity)]
    fn fixed_parts(&mut self, value: &ControlExpr, span: &Span, hint: Option<&Ty>, expected: Option<&Ty>) -> Option<(typed::Closure, Vec<(LocalId, Box<Known>)>)> {
        let around = std::mem::replace(&mut self.frame, Frame { is_const: true, ..Frame::new(Ty::Error) });
        self.outer.push(around);
        // Everything in it runs in the compiler.
        let guards = std::mem::take(&mut self.guards);
        let runtime = std::mem::take(&mut self.runtime);
        let left = std::mem::take(&mut self.left);
        let value = match (value, expected) {
            (ControlExpr::Expr(value), Some(ty)) => self.check(value, ty),
            (ControlExpr::Expr(value), None) => self.expr(value, hint),
            (block, Some(ty)) => self.control(block, span, Want::Type(ty.clone())),
            (block, None) => self.control(block, span, Want::Value),
        };
        (self.guards, self.runtime, self.left) = (guards, runtime, left);
        let around = self.outer.pop().expect("it was just added");
        let frame = std::mem::replace(&mut self.frame, around);
        let mut known = Vec::new();
        for (outer, inner, place) in frame.captures {
            let local = &self.frame.locals[outer];
            if self.frame.is_const {
                known.push((inner, Box::new(condition(KnownValue::Outside(outer)))));
                continue;
            }
            if let (None, Some(part), true) = (&local.known, &local.part, self.variant_owner(&local.ty).is_some()) {
                let value = KnownValue::Variant(part.clone());
                known.push((inner, Box::new(Known { value, pattern: Pattern::Bind(inner), id: inner, variable: None })));
                continue;
            }
            let Some(value) = &local.known else {
                let message = format!("a `const` is computed by the compiler, which does not know the value of `{}`", local.name);
                self.error(message, &place);
                return None;
            };
            known.push((inner, value.clone()));
        }
        if value.ty.is_changing() {
            self.error("a function that can change something cannot be a constant", span);
            return None;
        }
        // One that always stops has no value, which is fine if that is what somebody wants to say.
        let ty = if value.ty == Ty::Never { Ty::unit() } else { value.ty.clone() };
        let body = typed::Body { locals: frame.locals, value, gives: Default::default(), hidden: Vec::new(), yields: None, fixed: Vec::new(), spreads: Vec::new(), index: None };
        Some((typed::Closure { number: None, captures: Vec::new(), params: 0, result: ty, body }, known))
    }

    /// Whether everything here runs in the compiler already.
    fn is_in_const(&self) -> bool {
        self.frame.is_const || self.outer.iter().any(|frame| frame.is_const)
    }

    /// Something that may or may not run, or several times, and only the program knows that.
    fn at_runtime<T>(&mut self, check: impl FnOnce(&mut Self) -> T) -> T {
        self.runtime += 1;
        let result = self.guarded_here(check);
        self.runtime -= 1;
        result
    }

    /// What is left in here does not count for what comes after it.
    fn guarded_here<T>(&mut self, check: impl FnOnce(&mut Self) -> T) -> T {
        let (guards, left) = (self.guards.len(), std::mem::take(&mut self.left));
        let result = check(self);
        self.guards.truncate(guards);
        self.left = left;
        result
    }

    /// A branch of a `const if`, and what it leaves on the way, with the conditions.
    fn in_branch(&mut self, check: impl FnOnce(&mut Self) -> Expr) -> (Expr, Vec<(Left, Guard)>) {
        let outside = std::mem::take(&mut self.left);
        let depth = self.guards.len();
        let result = check(self);
        let left = std::mem::replace(&mut self.left, outside);
        let left = left.into_iter().map(|left| (self.guards[left.guard].clone(), left)).map(|(guard, left)| (left, guard)).collect();
        self.guards.truncate(depth);
        (result, left)
    }

    /// At the end of a round or loop, those that only left that come together with the others again. Each `const let` is what it was there then.
    fn come_together(&mut self, what: Leaves, guards: usize) {
        while let Some(index) = self.left.iter().rposition(|left| left.what == what && left.guard >= guards) {
            let Left { guard, scopes, .. } = self.left.remove(index);
            let place = 0..0;
            // Conditions after this one were only asked if it was not so. Now they stand alone.
            let later = self.guards.split_off(guard + 1);
            let this = self.guards.pop().expect("it was there");
            for (condition_, expected) in later {
                let value = self.choose(&this, condition_, is(expected), &Ty::Prim(Prim::Bool), &place);
                self.guards.push((condition(value), expected));
            }
            self.left.iter_mut().filter(|left| left.guard > guard).for_each(|left| left.guard -= 1);
            // This still depends on the others.
            let now = self.frame.scopes.clone();
            self.depends_on(&this, &now, &scopes, &place);
        }
    }

    /// Whatever is different in these scopes depends on the condition from now on.
    fn depends_on(&mut self, guard: &Guard, yes: &[HashMap<String, LocalId>], no: &[HashMap<String, LocalId>], span: &Span) {
        let mut changed = Vec::new();
        for (yes, no) in yes.iter().zip(no) {
            let is_variable = |id: &LocalId| self.frame.locals[*id].known.as_ref().map_or(false, |known| known.variable.is_some());
            let mut names: Vec<_> = yes.iter().filter_map(|(name, id)| Some((name.clone(), *id, *no.get(name)?))).collect();
            names.retain(|(_, yes, no)| yes != no && is_variable(yes) && is_variable(no));
            names.sort();
            changed.extend(names);
        }
        for (name, yes, no) in changed {
            let value = |id: LocalId| *self.frame.locals[id].known.clone().expect("it is a `const let`");
            let ty = self.frame.locals[yes].ty.clone();
            let value = self.choose(guard, value(yes), value(no), &ty, span);
            self.new_version(&name, value);
        }
    }

    /// A `const let` that is used in a part of the program, which only gets its value. In a `const`, it is a variable like others.
    fn compiler_variable(&self, name: &str) -> Option<Local> {
        if self.frame.is_head {
            return None;
        }
        for frame in std::iter::once(&self.frame).chain(self.outer.iter().rev()) {
            if frame.is_const {
                return None;
            }
            if let Some(id) = frame.find(name) {
                let local = &frame.locals[id];
                return local.known.as_ref()?.variable.is_some().then(|| local.clone());
            }
        }
        None
    }

    /// The value of a `const let`, as the program gets it.
    fn value_of_variable(&mut self, local: Local, span: &Span) -> Expr {
        if let Some(origin) = &local.origin {
            self.refers(span, Target::Local(self.module, origin.start), Some(local.ty.clone()), false);
        }
        let known = local.known.expect("it is a `const let`");
        if let (KnownValue::Fixed(value), Pattern::Bind(_)) = (&known.value, &known.pattern) {
            return self.read(value, span).unwrap_or_else(|| error_expr(span));
        }
        let ty = local.ty.clone();
        let value = Expr { kind: ExprKind::Local(0), ty: ty.clone(), span: span.clone() };
        let value = Expr { kind: ExprKind::Access(ast::AccessOp::Share, Box::new(value)), ty: ty.clone(), span: span.clone() };
        let body = typed::Body { locals: vec![plain_local(ty.clone())], value, ..nothing() };
        self.computed(What::Call(typed::Closure { number: None, captures: Vec::new(), params: 0, result: ty, body }, vec![(0, known)]), span)
    }

    /// `const let n = 0`
    fn const_let(&mut self, let_: &ast::Let, span: &Span) -> Expr {
        let expected = let_.ty.as_ref().map(|ty| self.annotation(ty));
        let known = self.errors.len();
        let found = self.fixed_parts(&as_control(&let_.value), span, None, expected.as_ref());
        if let (Some(ty), Some(_)) = (&let_.ty, &expected) {
            self.explain_since(known, &results(&let_.value), None, Some(Note::new(BECAUSE, ty.1.clone())));
        }
        let ty = expected.unwrap_or_else(|| found.as_ref().map_or(Ty::Error, |(closure, _)| closure.result.clone()));
        let first = self.frame.locals.len();
        let pattern = match &let_.pattern {
            ast::Pattern::Name((name, place), None) if name != "_" && !name.starts_with(char::is_uppercase) => {
                let id = self.declare(name.clone(), ty.clone());
                self.declared(id, place);
                Pattern::Bind(id)
            }
            pattern => {
                let known = self.errors.len();
                let found = self.pattern(pattern, &ty);
                self.nothing_gathered();
                if self.errors.len() == known && !patterns::missing(self.env, std::slice::from_ref(&found)).is_empty() {
                    self.error("this only fits some values. Use a `match` in the value, as in `const let x = match ...`", pattern.span());
                }
                found
            }
        };
        let Some((closure, needed)) = found else { return error_expr(span) };
        let Some(value) = self.number(What::Call(closure, needed), span) else { return error_expr(span) };
        self.know(first, KnownValue::Fixed(Box::new(value.clone())), &pattern);
        let variable = Some(self.runtime);
        self.frame.locals[first..].iter_mut().filter_map(|local| local.known.as_mut()).for_each(|known| known.variable = variable);
        // The program has nothing to do.
        unit_expr(ExprKind::Block(Vec::new()), span)
    }

    /// `const n = n + 1`. From here on in the text, the name stands for this value.
    fn const_assign(&mut self, (name, place): &Spanned<String>, value: &AssignExpr, span: &Span) -> Expr {
        let local = self.compiler_variable(name);
        let message = match &local {
            None if self.frame.find(name).is_some() || self.outer.iter().any(|frame| frame.find(name).is_some()) => {
                Some(format!("`{0}` is a variable of the program. Write `{0} = ...`, or `const let {0} = ...` where it is made", name))
            }
            None => Some(format!("`{0}` is not defined, use `const let {0} = ...`", name)),
            Some(_) if self.frame.find(name).is_none() => {
                Some(format!("nobody knows when or how often this function runs, so it cannot change `{}`, which only the compiler has", name))
            }
            Some(local) if local.known.as_ref().and_then(|known| known.variable).map_or(false, |depth| depth != self.runtime) => Some(format!(
                "the compiler goes through the text once, and does not know if this runs, or how often. So `{}` cannot change here. Use `const if` or `const for` around it, or a variable of the program",
                name
            )),
            Some(_) => None,
        };
        if let Some(message) = message {
            self.fixed_parts(&as_control(value), span, None, None);
            return self.failed(message, place);
        }
        let local = local.expect("there is a message otherwise");
        if let Some(origin) = &local.origin {
            self.refers(place, Target::Local(self.module, origin.start), Some(local.ty.clone()), false);
        }
        let known = self.errors.len();
        let found = self.fixed_parts(&as_control(value), span, None, Some(&local.ty));
        if let Some(origin) = local.origin.clone() {
            self.explain_since(known, &results(value), None, Some(Note::new(format!("`{}` got its type here", name), origin)));
        }
        let Some((closure, needed)) = found else { return error_expr(span) };
        let Some(value) = self.number(What::Call(closure, needed), span) else { return error_expr(span) };
        self.new_version(name, KnownValue::Fixed(Box::new(value)));
        unit_expr(ExprKind::Block(Vec::new()), span)
    }

    /// The name of a `const let` stands for another value from now on.
    fn new_version(&mut self, name: &str, value: KnownValue) {
        let scope = self.frame.scopes.iter().rposition(|scope| scope.contains_key(name)).expect("it is there");
        let old = self.frame.locals[self.frame.scopes[scope][name]].clone();
        let variable = old.known.as_ref().and_then(|known| known.variable);
        let id = self.frame.locals.len();
        let known = Some(Box::new(Known { value, pattern: Pattern::Bind(id), id, variable }));
        self.frame.locals.push(Local { known, ..old });
        self.frame.scopes[scope].insert(name.to_string(), id);
    }

    /// `const if c: a else: b`. The program has an `if` with a constant, and what is computed in a branch is only computed if the compiler gets there.
    fn const_if(&mut self, if_: &ast::IfExpr, span: &Span, want: Want) -> Expr {
        let otherwise = (*if_.else_body).as_ref();
        let mut branches = Branches::new(if otherwise.is_some() { want.clone() } else { Want::Nothing });
        let value = self.const_branches(&if_.branches, otherwise, &mut branches, span);
        let ty = if otherwise.is_some() { branches.ty() } else { Ty::unit() };
        fn typed(value: Expr, ty: &Ty) -> Expr {
            match value.kind {
                ExprKind::If(condition, then, Some(rest)) if value.ty == Ty::Error => {
                    Expr { kind: ExprKind::If(condition, then, Some(Box::new(typed(*rest, ty)))), ty: ty.clone(), span: value.span }
                }
                _ => value,
            }
        }
        let value = typed(value, &ty);
        match &want {
            Want::Type(ty) if otherwise.is_none() && !self.infer.coerce(&Ty::unit(), ty) => {
                let message = format!("expected a value of type `{}`, but there is no `else`", self.show(ty));
                self.failed(message, span)
            }
            _ => value,
        }
    }

    /// The first branch, and all others as its `else`. The type is not known before all of them are checked.
    fn const_branches(&mut self, all: &[(Vec<ast::Condition>, ControlExpr)], otherwise: Option<&ControlExpr>, branches: &mut Branches, span: &Span) -> Expr {
        let Some(((conditions, body), rest)) = all.split_first() else {
            return match otherwise {
                Some(body) => branches.check(self, |checker, want| checker.control(body, span, want)),
                None => unit_expr(ExprKind::Block(Vec::new()), span),
            };
        };
        let bool_ = Ty::Prim(Prim::Bool);
        let found = match &conditions[..] {
            [ast::Condition { pattern: None, value }] => self.fixed_parts(&ControlExpr::Expr(Box::new(value.clone())), &value.1, None, Some(&bool_)).map(|found| (found, value.1.clone())),
            _ => {
                let place = conditions[0].value.1.clone();
                self.error("a `const if` has a single condition and no patterns. Use a `match` in it, or a `const let` before it", &place);
                None
            }
        };
        let Some(((closure, needed), place)) = found else {
            // What is in the branches can have mistakes too.
            self.scoped(|checker| branches.check(checker, |checker, want| checker.control(body, span, want)));
            self.const_branches(rest, otherwise, branches, span);
            return error_expr(span);
        };
        let Some(value) = self.number(What::Call(closure, needed), &place) else { return error_expr(span) };
        let asked = self.read(&value, &place).unwrap_or_else(|| error_expr(&place));
        let known = condition(KnownValue::Fixed(Box::new(value)));
        let before = self.frame.scopes.clone();
        self.guards.push((known.clone(), true));
        let (then, left_there) = self.in_branch(|checker| checker.scoped(|checker| branches.check(checker, |checker, want| checker.control(body, span, want))));
        self.guards.last_mut().expect("it was just added").1 = false;
        let after = std::mem::replace(&mut self.frame.scopes, before);
        let (rest, left_here) = self.in_branch(|checker| checker.const_branches(rest, otherwise, branches, span));
        let other = self.frame.scopes.clone();
        self.guards.pop();
        let (is_there, is_here) = (what_leaves(&then), what_leaves(&rest));
        let mut left = Vec::new();
        for (expected, inner, what, scopes) in [(true, left_there, is_there, &after), (false, left_here, is_here, &other)] {
            // The compiler gets to the end of the branch if it does not leave something before that.
            let mut to_the_end: Guard = (known.clone(), expected);
            for (Left { what, scopes, .. }, guard) in inner {
                let has_left = self.choose(&to_the_end, guard.0.clone(), is(guard.1), &bool_, &place);
                left.push((what, scopes, (condition(has_left), guard.1)));
                let goes_on = self.choose(&to_the_end, guard.0, is(!guard.1), &bool_, &place);
                to_the_end = (condition(goes_on), guard.1);
            }
            if let Some(what) = what {
                left.push((what, scopes.clone(), (to_the_end.0, !to_the_end.1)));
            }
        }
        for (what, scopes, guard) in left {
            self.left.push(Left { what, guard: self.guards.len(), scopes });
            self.guards.push(guard);
        }
        match (is_there, is_here) {
            (Some(_), None) => {}
            (None, Some(_)) => self.frame.scopes = after,
            _ => self.depends_on(&(known, true), &after, &other, &place),
        }
        // `Ty::Error` stands for the type of all.
        Expr { kind: ExprKind::If(Box::new(asked), Box::new(then), Some(Box::new(rest))), ty: Ty::Error, span: place.start..span.end }
    }

    fn object(
        &mut self,
        fields: &Args,
        span: &Span,
        hint: Option<&Ty>,
    ) -> Expr {
        let expected = hint.map(|hint| self.infer.shallow(hint).unheld().clone());
        if let Some(ty) = &expected {
            if let Some(error) = self.cannot_make(ty, span) {
                fields.iter().for_each(|(_, value)| drop(self.expr(value, None)));
                return error;
            }
        }
        let expected = match expected {
            Some(ty @ (Ty::Named(..) | Ty::Meet(_))) if !self.infer.facts(&ty).fields.is_empty() => ty,
            _ if fields.iter().any(|(_, value)| is_several(value)) => {
                return self.with_several(fields, Needed::All, Vec::new(), |checker, fields| checker.object(fields, span, hint))
                    .unwrap_or_else(|| error_expr(span));
            }
            _ => {
                let mut types = Meet::default();
                let mut values = Vec::new();
                for (name, value) in fields {
                    let Some((name, name_span)) = name else { continue };
                    let value = self.expr(value, None);
                    let value = self.stored(value);
                    if types.fields.insert(name.clone(), value.ty.clone()).is_some() {
                        self.error(format!("field `{}` is repeated", name), name_span);
                    }
                    values.push((name.clone(), value));
                }
                if values.is_empty() {
                    return self.failed("an object needs at least one field", span);
                }
                return Expr {
                    kind: ExprKind::Record(values),
                    ty: Ty::Meet(types),
                    span: span.clone(),
                };
            }
        };
        self.record(&expected, fields, span)
    }

    /// Replaces what stands for several values by those: `*pair`, `const for x in pair: x + 1`, and `**order`, if the caller knows what it is `needed` for. `then` gets
    /// arguments that are checked already. `None` if something was not possible, which was reported. What has no name is in `given`.
    fn with_several<T>(&mut self, args: &Args, needed: Needed, mut given: Vec<String>, then: impl FnOnce(&mut Self, &Args) -> T) -> Option<T> {
        given.extend(args.iter().filter_map(|(name, _)| Some(name.as_ref()?.0.clone())));
        let mut found: Vec<(Option<Spanned<String>>, Spanned<ast::Expr>)> = Vec::new();
        let mut values = Vec::new();
        let mut is_fine = true;
        for (name, arg) in args {
            let several = match &arg.0 {
                ast::Expr::Spread(value) if !matches!(needed, Needed::Later) => self.values_after_stars(value, &arg.1, &needed, &mut given),
                ast::Expr::Each(each) => self.values_of_rounds(each, &mut given),
                ast::Expr::Unpack(value) => {
                    let tuple = match self.checked.remove(&(&**value as *const _)) {
                        Some(tuple) => tuple,
                        None => self.expr(value, None),
                    };
                    // Any tuple can only be passed on as a whole.
                    if self.any_parts(&tuple.ty) == Some(PartsKind::Tuple) {
                        let inner = value.clone();
                        self.checked.insert(&*inner, tuple);
                        found.push((None, (ast::Expr::Unpack(inner), arg.1.clone())));
                        continue;
                    }
                    self.values_after_star(tuple, &arg.1).map(|items| items.into_iter().map(|item| (None, item)).collect())
                }
                _ => {
                    // It can have been checked already, to find out which method is called.
                    values.extend(self.checked.remove(&(arg as *const _)).map(|value| (found.len(), value)));
                    found.push((name.clone(), arg.clone()));
                    continue;
                }
            };
            let Some(several) = several else {
                is_fine = false;
                continue;
            };
            for (name, value) in several {
                values.push((found.len(), value));
                // Nobody wrote this name, so there is nothing to rename.
                found.push((name.map(|name| (name, arg.1.end..arg.1.end)), (ast::Expr::Tuple(Vec::new()), arg.1.clone())));
            }
        }
        for (index, value) in values {
            self.checked.insert(&found[index].1, value);
        }
        let result = match is_fine {
            true => Some(then(self, &found)),
            false => {
                self.infer_args(&found);
                None
            }
        };
        // Another value could be at the same address later.
        for (_, arg) in &found {
            self.checked.remove(&(arg as *const _));
            if let ast::Expr::Unpack(inner) = &arg.0 {
                self.checked.remove(&(&**inner as *const _));
            }
        }
        result
    }

    /// The fields after `**` that are needed.
    fn values_after_stars(&mut self, value: &Spanned<ast::Expr>, span: &Span, needed: &Needed, given: &mut Vec<String>) -> Option<Vec<(Option<String>, Expr)>> {
        let (fields, shown) = self.fields_after_spread(value, span)?;
        let mut found = Vec::new();
        let (mut is_used, mut is_fine) = (false, true);
        for (name, value) in fields {
            let is_needed = match needed {
                Needed::These(names) => names.contains(&name),
                _ => true,
            };
            if given.contains(&name) {
                let message = format!("`{}` is given twice, because `**{}` has it too. To change a field, change a copy", name, shown);
                self.error(message, span);
                (is_used, is_fine) = (true, false);
            } else if is_needed {
                is_used = true;
                given.push(name.clone());
                found.push((Some(name), value));
            } else if let Some(whole) = self.part_of_new(&value).filter(|_| self.env.is_cleaning(&self.infer.resolve(&value.ty))) {
                self.error(permissions::released(self.env, &whole), span);
                is_fine = false;
            }
        }
        if !is_used {
            self.error(format!("`**{}` has no field that is needed here", shown), span);
            is_fine = false;
        }
        is_fine.then_some(found)
    }

    /// What a `const for` in brackets stands for: a value for each round, with a name if there is one before the `=`.
    fn values_of_rounds(&mut self, each: &ast::EachArg, given: &mut Vec<String>) -> Option<Vec<(Option<String>, Expr)>> {
        let known = self.errors.len();
        let (part, tuples, rounds) = match self.head(&each.items).0 {
            Source::Tuples(_, _, ANY_LENGTH) => {
                let message = "nobody knows how many values this has, so it cannot be an argument or a part of a tuple. To pass all of them on, write `*values`. In a list, as in `[const for x in values: ...]`, it is possible";
                self.error(message, &each.items.1);
                return None;
            }
            Source::Tuples(part, tuples, rounds) => (part, tuples, rounds),
            Source::Other(value) => {
                let message = match &value.kind {
                    _ if value.ty.has_error() => return None,
                    ExprKind::Fields(_) | ExprKind::Variants(_) => {
                        "nobody knows here how many this has. Only a value with these parts can be made from them, as in `T(const for field in T.fields: field = ...)`, or a list, as in `[const for field in T.fields: field.name]`".to_string()
                    }
                    _ => format!("this has to be a tuple, or the parts of a type such as `Person.fields`, so that it is known how many there are, and not {}. In a list, use `map`", self.described(&value.ty)),
                };
                self.error(message, &each.items.1);
                return None;
            }
        };
        // Another loop in the value has others.
        let written = std::mem::take(&mut self.written);
        let types = self.types_of(&tuples);
        // The values of a variable are read where they are needed. Everything else is taken apart before.
        let places = match (&part, &tuples[..], &each.pattern) {
            (Part::Of(0), [tuple], ast::Pattern::Name((name, _), None)) if name != "_" && !name.starts_with(char::is_uppercase) => {
                let (place, op) = match &tuple.kind {
                    ExprKind::Access(op, place) => (&**place, Some(*op)),
                    _ => (tuple, None),
                };
                is_plain(place).then(|| (place.clone(), op))
            }
            _ => None,
        };
        let advice = self.how_to_change_parts(&tuples);
        let mut patterns: Vec<Vec<Pattern>> = tuples.iter().map(|_| Vec::new()).collect();
        let mut found = Vec::new();
        for round in 0..rounds {
            self.frame.scopes.push(HashMap::new());
            let first = self.frame.locals.len();
            let mut start = Vec::new();
            match &places {
                Some((place, op)) => {
                    let value = self.part_after_star(place, *op, round.to_string(), types[0][round].clone(), each.pattern.span());
                    let ast::Pattern::Name(name, _) = &each.pattern else { unreachable!("it was just looked at") };
                    let id = self.declare(name.0.clone(), value.ty.clone());
                    self.declared(id, &name.1);
                    start.push(unit_expr(ExprKind::Let(id, Box::new(value)), &name.1));
                }
                None => {
                    self.written = written.clone();
                    self.bind_part(&each.pattern, &part, round, &types, &tuples, &mut patterns, &mut start);
                }
            }
            self.mark_items(first, &advice);
            let name = each.field.as_ref().map(|field| self.name_of_field(field));
            let is_wrong = self.errors.len() > known;
            let value = match is_wrong {
                true => None,
                false => {
                    let note = Note::new(format!("this is {} in round {}", part.shown(round, &types, self), round + 1), each.pattern.span().clone());
                    let named = part.type_in(round, &types);
                    let value = self.with_type_name(&each.type_name, named, |checker| checker.noted(note, |checker| checker.expr(&each.value, None)));
                    Some(self.stored(value))
                }
            };
            self.frame.scopes.pop();
            let value = value.filter(|_| self.errors.len() == known)?;
            let name = name.flatten();
            if let Some(name) = &name {
                if given.contains(name) {
                    self.error(format!("`{}` is given twice", name), &each.value.1);
                    return None;
                }
                given.push(name.clone());
            }
            found.push((name, with_places(start, value)));
        }
        if places.is_none() {
            let items = taken_apart_first(&self.infer, tuples, patterns, each.pattern.span());
            self.hoisted.extend(items);
        }
        Some(found)
    }

    /// The name of the field that a variable stands for in this round.
    fn name_of_field(&mut self, (name, place): &Spanned<String>) -> Option<String> {
        let field = self.local(name, place).map(|id| Expr { kind: ExprKind::Local(id), ty: self.frame.locals[id].ty.clone(), span: place.clone() });
        let found = field.filter(|field| self.field_owner(&field.ty).map_or(false, |owner| !matches!(owner, Ty::Tuple(_)))).and_then(|field| self.known_field(&field));
        if found.is_none() {
            self.error("what is before the `=` has to be the variable for a field, as in `const for field in Person.fields: field = ...`. It stands for the name of each. Other values have no names", place);
        }
        found.map(|(_, name)| name)
    }

    fn types_of(&self, tuples: &[Expr]) -> Vec<Vec<Ty>> {
        let types = tuples.iter().map(|value| match self.infer.shallow(&value.ty).unheld() {
            Ty::Tuple(items) => items.clone(),
            other => unreachable!("{:?} is no tuple", other),
        });
        types.collect()
    }

    /// Advice about the variables for the values of tuples.
    fn how_to_change_parts(&self, tuples: &[Expr]) -> String {
        match tuples {
            [value] if permissions::Path::of(value).is_some() => format!(". To change what is in `{0}`, loop over `{0}.mut`", self.shown_place(value)),
            _ => String::new(),
        }
    }

    /// `variant(...)`, for the variable of a `const for`
    fn make_variant(&mut self, id: LocalId, name: &str, args: &Args, span: &Span) -> Expr {
        let ty = self.frame.locals[id].ty.clone();
        let owner = self.variant_owner(&ty).expect("it is a variant");
        let known = self.known_field(&Expr { kind: ExprKind::Local(id), ty, span: span.clone() });
        if let Some(part) = self.frame.locals[id].part.clone() {
            return self.build(&own_values(&part), owner, Some(id), name, args, span);
        }
        if args.iter().any(|(_, value)| matches!(value.0, ast::Expr::Each(_))) {
            return self.with_several(args, Needed::Later, Vec::new(), |checker, args| checker.make_variant(id, name, args, span)).unwrap_or_else(|| error_expr(span));
        }
        let Some((index, shown)) = known.filter(|_| !owner.has_error()) else {
            self.infer_args(args);
            return if owner.has_error() { error_expr(span) } else { self.failed(NOT_THIS_VARIANT, span) };
        };
        let types = offers::variants_of(&self.infer, &owner).swap_remove(index).1;
        let params: Vec<_> = types.into_iter().map(|ty| (None, ty)).collect();
        let args = self.args(&format!("`{}`", shown), &params, args, span, &Places::default());
        let args = args.into_iter().map(|(_, arg)| arg).collect();
        let (enum_, enum_args) = self.infer.as_enum(&owner).expect("it has variants");
        let value = Expr { kind: ExprKind::Variant(index, args), ty: Ty::Named(enum_, enum_args), span: span.clone() };
        if value.ty == owner { value } else { self.named_value(value, &owner) }
    }

    /// `T(const for field in T.fields: field = ...)`, where nobody knows these fields yet. `whole` is the type parameter with these parts.
    fn build(&mut self, whole: &Ty, ty: Ty, variant: Option<LocalId>, name: &str, args: &Args, span: &Span) -> Expr {
        let Ty::Param(param) = whole else { return error_expr(span) };
        let parts = self.infer.generics[param.index].parts.clone().filter(|(kind, _)| variant.is_some() || *kind != PartsKind::Variants);
        let is_record = matches!(parts, Some((PartsKind::Fields, _)));
        let (items, one) = match (variant, is_record) {
            (Some(_), _) => (format!("{}.values", name), "value"),
            (None, true) => (format!("{}.fields", name), "field"),
            (None, false) => (format!("{}.values", name), "value"),
        };
        let example = format!("{}(const for {} in {}: {})", name, one, items, if is_record { "field = ..." } else { "..." });
        let Some((_, bound)) = parts else {
            self.infer_args(args);
            let message = match self.infer.generics[param.index].variants() {
                Some(_) => format!("`{0}` is an enum here, and only one of its variants can be made. Write `const for variant in {0}.variants: ...`, and `variant(...)` in there", name),
                None => format!("nothing is known about `{0}`, so nothing can make one. That needs `for {0}: fields type` in something that a trait offers", name),
            };
            return self.failed(message, span);
        };
        let [(None, (ast::Expr::Each(each), place))] = args else {
            self.infer_args(args);
            return self.failed(format!("nobody knows here what `{}` has, so its only argument is `{}`", name, &example[name.len() + 1..example.len() - 1]), span);
        };
        let found = self.expr(&each.items, None);
        if found.ty.has_error() {
            return error_expr(span);
        }
        if !matches!(&found.kind, ExprKind::Fields(ty) if ty == whole) {
            return self.failed(format!("this has to go through `{}`, so that nothing is missing", items), &each.items.1);
        }
        let ast::Pattern::Name(variable, None) = &each.pattern else {
            return self.failed("this needs a single variable", each.pattern.span());
        };
        if !self.is_named_right(each, &variable.0, is_record) {
            return error_expr(span);
        }
        self.scoped(|checker| {
            let field = checker.declare(variable.0.clone(), offers::field_type(checker.env, whole));
            checker.declared(field, &variable.1);
            if let Some((name, place)) = &each.field {
                checker.local(name, place);
            }
            let part = Ty::Param(checker.add_part(field, bound, param.index));
            let value = checker.with_type_name(&each.type_name, Some(part.clone()), |checker| checker.check(&each.value, &part));
            let value = checker.stored(value);
            let value = Expr { kind: ExprKind::PerField { field, part: part.clone(), body: Box::new(value) }, ty: part, span: place.clone() };
            Expr { kind: ExprKind::Build { field, variant, value: Box::new(value) }, ty, span: span.clone() }
        })
    }

    /// Whether there is a `field = ` where one has to be.
    fn is_named_right(&mut self, each: &ast::EachArg, variable: &str, is_record: bool) -> bool {
        let message = match &each.field {
            Some((name, _)) if is_record && name == variable => return true,
            None if !is_record => return true,
            Some(_) if is_record => format!("this has to be the variable of the loop, so write `{} = ...`", variable),
            Some(_) => "these values have no names, so leave out what is before the `=`".to_string(),
            None => format!("a field needs its name. Write `{} = ...`, which stands for the name of each", variable),
        };
        let place = each.field.as_ref().map_or(&each.value.1, |(_, place)| place).clone();
        self.error(message, &place);
        false
    }

    /// The values of a tuple after `*`.
    fn values_after_star(&mut self, value: Expr, span: &Span) -> Option<Vec<Expr>> {
        if value.ty.has_error() {
            return None;
        }
        let is_tuple = matches!(self.infer.shallow(&value.ty).unheld(), Ty::Tuple(_));
        let value = if is_tuple { value } else { self.matched(value) };
        let message = match self.infer.shallow(&value.ty).unheld() {
            Ty::Tuple(_) => None,
            _ if self.infer.open_kind(&value.ty) == Some(Kind::Any) => Some("the type must be known before its values are. Add a type annotation".to_string()),
            _ if !self.infer.facts(&value.ty).fields.is_empty() => {
                Some(format!("`*` is for the values of a tuple, and this is {}. For its fields, write `**`", self.described(&value.ty)))
            }
            _ if self.infer.as_vec(&value.ty).is_some() => {
                Some(format!("`*` is for the values of a tuple, and this is {}. To put lists together, write `[a.share, b.share].flatten()`", self.described(&value.ty)))
            }
            _ => Some(format!("`*` is for the values of a tuple, and this is {}", self.described(&value.ty))),
        };
        if let Some(message) = message {
            self.error(message, &value.span);
            return None;
        }
        let Ty::Tuple(types) = self.infer.shallow(&value.ty).unheld().clone() else { unreachable!("it was just looked at") };
        let shown = self.shown_place(&value);
        let (place, op) = self.taken_apart(value, "`*` cannot be used with `.mut`. Take the tuple apart, as in `let (a, b) = pair.mut`")?;
        self.spreads.push((span.clone(), format!("*{}", shown)));
        let part = |(position, ty): (usize, Ty)| self.part_after_star(&place, op, position.to_string(), ty, span);
        Some(types.into_iter().enumerate().map(part).collect())
    }

    /// What comes after a `*` or `**` as a place, and what happens to each part of it.
    fn taken_apart(&mut self, value: Expr, not_mut: &str) -> Option<(Expr, Option<ast::AccessOp>)> {
        Some(match value.kind {
            ExprKind::Access(ast::AccessOp::Mut, _) => {
                self.error(not_mut, &value.span);
                return None;
            }
            ExprKind::Access(op, place) if is_plain(&place) => (*place, Some(op)),
            _ if is_plain(&value) => (value, None),
            // It is only computed once.
            _ => {
                let is_lent = matches!(value.ty, Ty::Held(..))
                    || matches!(value.kind, ExprKind::Index(..) | ExprKind::Const(_) | ExprKind::Fixed(..))
                    || self.gives_ref(&value);
                let id = self.declare(String::new(), value.ty.clone());
                let place = Expr { kind: ExprKind::Local(id), ty: value.ty.clone(), span: value.span.clone() };
                let start = value.span.clone();
                self.hoisted.push(unit_expr(ExprKind::Let(id, Box::new(value)), &start));
                (place, if is_lent { None } else { Some(ast::AccessOp::Give) })
            }
        })
    }

    /// One value of a tuple, or a field.
    fn part_after_star(&self, place: &Expr, op: Option<ast::AccessOp>, name: String, ty: Ty, span: &Span) -> Expr {
        let part = Expr { kind: ExprKind::Field(Box::new(place.clone()), name), ty: ty.clone(), span: span.clone() };
        let Some(op) = op else { return part };
        let ty = match op {
            ast::AccessOp::Ref => Ty::held(Hold::Ref, self.infer.shallow(&ty).unheld().clone()),
            ast::AccessOp::Share => self.infer.shallow(&ty).unheld().clone(),
            ast::AccessOp::Give | ast::AccessOp::Mut => ty,
        };
        Expr { kind: ExprKind::Access(op, Box::new(part)), ty, span: span.clone() }
    }

    /// For a field of what `fields_after_spread` has put into a variable, the type of that.
    fn part_of_new(&self, field: &Expr) -> Option<Ty> {
        let ExprKind::Access(ast::AccessOp::Give, place) = &field.kind else { return None };
        let whole = &self.frame.locals[permissions::Path::of(place)?.root];
        whole.name.is_empty().then(|| self.infer.resolve(&whole.ty))
    }

    /// The fields of a value after `**`, and how to write that value.
    fn fields_after_spread(&mut self, value: &Spanned<ast::Expr>, span: &Span) -> Option<(Vec<(String, Expr)>, String)> {
        let value = self.expr(value, None);
        if value.ty.has_error() {
            return None;
        }
        if self.infer.open_kind(&value.ty) == Some(Kind::Any) {
            self.error("the type must be known before its fields are. Add a type annotation", &value.span);
            return None;
        }
        let fields = self.infer.facts(&value.ty).fields;
        if fields.is_empty() && !self.infer.resolve(&value.ty).unheld().is_empty_record() {
            self.error(format!("`**` is for a value with fields, and this is {}", self.described(&value.ty)), &value.span);
            return None;
        }
        let shown = self.shown_place(&value);
        let (place, op) = self.taken_apart(value, "`**` cannot be used with `.mut`. Write the arguments by their names, as in `x = value.x.mut`")?;
        self.spreads.push((span.clone(), format!("**{}", shown)));
        // Also in `x.inner`, where `x` is a `T`.
        let mut whole = &place;
        let open = loop {
            match (self.infer.facts(&whole.ty).base, &whole.kind) {
                (Some(Ty::Param(param)), _) => break Some(param),
                (_, ExprKind::Field(object, _)) => whole = object,
                _ => break None,
            }
        };
        if let Some(param) = open {
            self.open_spreads.push((span.clone(), shown.clone(), param.name.to_string()));
        }
        let fields = fields.into_iter().map(|(name, ty)| (name.clone(), self.part_after_star(&place, op, name, ty, span)));
        Some((fields.collect(), shown))
    }

    /// `order.lines` as it was written.
    fn shown_place(&self, place: &Expr) -> String {
        match &place.kind {
            ExprKind::Field(object, name) => format!("{}.{}", self.shown_place(object), name),
            // `map[key]` is an element of `kept.allValues`, which are private fields.
            ExprKind::Index(object, _) => match &object.kind {
                ExprKind::Field(values, name) if name == "allValues" => match &values.kind {
                    ExprKind::Field(map, _) => format!("{}[...]", self.shown_place(map)),
                    _ => format!("{}[...]", self.shown_place(values)),
                },
                _ => format!("{}[...]", self.shown_place(object)),
            },
            ExprKind::Access(_, inner) => self.shown_place(inner),
            ExprKind::Local(id) if !self.frame.locals[*id].name.is_empty() => self.frame.locals[*id].name.clone(),
            _ => "value".to_string(),
        }
    }

    /// Whether this is a call whose result is borrowed.
    fn gives_ref(&self, expr: &Expr) -> bool {
        let ExprKind::Call(callee, _) = &expr.kind else { return false };
        let permission = match callee {
            Callee::Func(id, _) => &self.env.func(*id).result_permission,
            Callee::TraitMember { trait_, member, .. } => &self.env.trait_(trait_.id).members[*member].result_permission,
            Callee::Value(..) => return false,
        };
        permission.as_ref().map_or(false, |found| matches!(found.kind, ast::PermissionKind::Ref | ast::PermissionKind::Mut))
    }

    /// A value of a type parameter can have more fields than anybody knows here. A default instead of one of those would be a silent mistake.
    fn hidden_defaults(&mut self, ty: &Ty, fields: &Args, span: &Span, shown: &str, param: &str) {
        for (name, field) in self.infer.facts(ty).fields {
            let is_given = fields.iter().any(|(given, _)| given.as_ref().map_or(false, |(given, _)| *given == name));
            if !is_given && self.infer.default(ty, &name).is_some() {
                return self.hidden_default(span, shown, param, &name, &field, &self.show(ty));
            }
        }
    }

    fn hidden_default(&mut self, span: &Span, shown: &str, param: &str, name: &str, ty: &Ty, of: &str) {
        let message = format!(
            "`{0}` can have a `{1}` that nobody knows about here, and `{2}` has a default for it. Add `{1}: {3}` to the bound of `{4}`, or write `{1} = ...`",
            shown, name, of, self.show(ty), param
        );
        self.error(message, span);
    }

    /// Build a value of a type from its fields. Those with a default can be left out.
    fn record(
        &mut self,
        ty: &Ty,
        fields: &Args,
        span: &Span,
    ) -> Expr {
        if fields.iter().any(|(_, value)| is_several(value)) {
            let needed: Vec<_> = self.infer.facts(ty).fields.into_keys().collect();
            let known = self.open_spreads.len();
            let found = self.with_several(fields, Needed::These(&needed), Vec::new(), |checker, fields| {
                for (place, shown, param) in checker.open_spreads.split_off(known) {
                    checker.hidden_defaults(ty, fields, &place, &shown, &param);
                }
                checker.record(ty, fields, span)
            });
            self.open_spreads.truncate(known);
            return found.unwrap_or_else(|| error_expr(span));
        }
        let mut missing = self.infer.facts(ty).fields;
        let expected = missing.clone();
        let mut values = Vec::new();
        for (name, value) in fields {
            let Some((name, name_span)) = name else { continue };
            match missing.remove(name) {
                Some(field) => {
                    if !name_span.is_empty() {
                        self.refers_to_field(ty, &(name.clone(), name_span.clone()), &field);
                    }
                    let before = self.errors.len();
                    values.push((name.clone(), self.check(value, &field)));
                    let label = format!("this is the field `{}` of `{}`", name, self.show(ty));
                    let place = self.defined(ty, Some(name));
                    self.explain_since(before, &values_of(value), Some(label), place);
                }
                None => {
                    let place = self.defined(ty, None).filter(|_| !expected.contains_key(name));
                    let message = match expected.contains_key(name) {
                        true => format!("field `{}` is repeated", name),
                        false => {
                            let near = hints::closest(name, missing.keys().map(|name| &name[..])).map(str::to_string);
                            // It is not missing as well then.
                            missing.retain(|name, _| Some(name) != near.as_ref());
                            let advice = near.map_or_else(|| self.fields_of(ty), |name| format!(". Did you mean `{}`?", name));
                            format!("`{}` has no field `{}`{}", self.show(ty), name, advice)
                        }
                    };
                    // In `{nmae}`, only the variable is reported, if there is none either.
                    let is_wrong = self.expr(value, None).ty.has_error();
                    if !is_wrong || value.1.start != name_span.start {
                        self.error(message, name_span);
                        self.add_note(place);
                    }
                }
            }
        }
        for (name, field) in &expected {
            if missing.contains_key(name) {
                if let Some(value) = offers::default_of(&self.infer, ty, name, field, span) {
                    missing.remove(name);
                    values.push((name.clone(), value));
                }
            }
        }
        if !missing.is_empty() {
            let names: Vec<_> = missing.keys().map(|name| format!("`{}`", name)).collect();
            let plural = if names.len() == 1 { "" } else { "s" };
            let place = self.defined(ty, missing.keys().next().map(|name| &name[..]));
            let ty = self.show(ty);
            self.error(format!("missing field{} {} of `{}`", plural, names.join(", "), ty), span);
            self.add_note(place);
        }
        self.require_traits(ty, span);
        Expr { kind: ExprKind::Record(values), ty: ty.clone(), span: span.clone() }
    }

    fn unary(
        &mut self,
        op: UnaryOp,
        operand: &Spanned<ast::Expr>,
        span: &Span,
        hint: Option<&Ty>,
    ) -> Expr {
        if op == UnaryOp::Not {
            let bool_ = Ty::Prim(Prim::Bool);
            let operand = Box::new(self.check(operand, &bool_));
            return Expr { kind: ExprKind::Unary(op, operand), ty: bool_, span: span.clone() };
        }
        let is_literal = matches!(operand.0, ast::Expr::Literal(Literal::Nat(_) | Literal::Real(_)));
        let inner = match &operand.0 {
            ast::Expr::Literal(literal) if is_literal => self.literal(literal, true, &operand.1, None),
            _ => self.expr(operand, None),
        };
        if inner.ty.has_error() {
            return error_expr(span);
        }
        let ty = match self.operand_type(&inner.ty) {
            Some(Ty::Prim(prim)) if !prim.is_number() => None,
            ty => ty,
        };
        let Some(ty) = ty else {
            let trait_ = self.env.prelude_trait("Negate").expect("the prelude has it");
            let is_known = self.infer.open_kind(&inner.ty).is_none();
            if is_known && self.has_trait(&inner.ty, trait_, "negate") {
                return self.operator_call(inner, trait_, "negate", &[], span);
            }
            let mut message = format!("`-` needs a number, found `{}`", self.show(&inner.ty));
            if is_known {
                let ty = self.infer.resolve(&inner.ty).unheld().clone();
                let trait_ = TraitRef { id: trait_, args: vec![ty.clone()] };
                let advice = self.infer.how_to_implement(&ty, &trait_);
                if !advice.is_empty() {
                    message += &format!(". Other types need the trait `Negate`{}", advice);
                }
            }
            return self.failed(message, span);
        };
        let inner = Box::new(self.fit(inner, &ty));
        // Unsigned types have no negative numbers, and negative literals are range checked.
        if let (false, Ty::Prim(Prim::Int(_, false))) = (is_literal, &ty) {
            let message = format!("`{}` cannot be negative", self.show(&ty));
            return self.failed(message, span);
        }
        let value = Expr { kind: ExprKind::Unary(op, inner), ty, span: span.clone() };
        if is_literal { self.name_literal(value, hint) } else { value }
    }

    fn binary(
        &mut self,
        left: &Spanned<ast::Expr>,
        op: BinaryOp,
        right: &Spanned<ast::Expr>,
        span: &Span,
    ) -> Expr {
        let bool_ = Ty::Prim(Prim::Bool);
        if let BinaryOp::And | BinaryOp::Or = op {
            let left = Box::new(self.check(left, &bool_));
            let right = Box::new(self.check(right, &bool_));
            return Expr { kind: ExprKind::Binary(left, op, right), ty: bool_, span: span.clone() };
        }
        // For everything that is not built in, `a + b` is `a.add(b)` of the trait `Add`.
        let (symbol, trait_name, method) = match op {
            BinaryOp::Add => ("+", "Add", "add"),
            BinaryOp::Sub => ("-", "Subtract", "subtract"),
            BinaryOp::Mul => ("*", "Multiply", "multiply"),
            BinaryOp::Div => ("/", "Divide", "divide"),
            BinaryOp::Rem => ("%", "Remainder", "remainder"),
            BinaryOp::Eq => ("==", "Equal", "equals"),
            BinaryOp::NotEq => ("!=", "Equal", "equals"),
            BinaryOp::Less => ("<", "Order", "compare"),
            BinaryOp::LessEq => ("<=", "Order", "compare"),
            BinaryOp::Greater => (">", "Order", "compare"),
            BinaryOp::GreaterEq => (">=", "Order", "compare"),
            BinaryOp::And | BinaryOp::Or => unreachable!("handled above"),
            BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor | BinaryOp::ShiftLeft | BinaryOp::ShiftRight => unreachable!("they are methods"),
            BinaryOp::WrappingAdd | BinaryOp::WrappingSub | BinaryOp::WrappingMul => unreachable!("they are methods"),
            BinaryOp::AddOverflows | BinaryOp::SubOverflows | BinaryOp::MulOverflows => unreachable!("only the prelude has them"),
        };
        let trait_ = self.env.prelude_trait(trait_name).expect("the prelude has it");
        let left = self.expr(left, None);
        if left.ty.has_error() {
            self.expr(right, None);
            return error_expr(span);
        }
        // Both sides of a `==` can be all of a list, or a part.
        let left = match matches!(op, BinaryOp::Eq | BinaryOp::NotEq) && self.infer.as_vec(&left.ty).is_some() {
            true => {
                let other = self.type_of(right);
                if self.infer.as_slice(&other).is_some() { self.as_slice(left) } else { left }
            }
            false => left,
        };
        let left_type = self.operand_type(&left.ty);
        if left_type.is_none() && self.infer.open_kind(&left.ty).is_none() && self.has_trait(&left.ty, trait_, method) {
            let value = self.operator_call(left, trait_, method, &[(None, right.clone())], span);
            return self.compared(value, op, span);
        }
        let is_arithmetic = matches!(
            op,
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem
        );
        let right_type = self.type_of(right);
        // `2.0 * v`, when it is implemented for `f64`.
        if let (None, None) = (self.operand_type(&right_type), self.infer.open_kind(&right_type)) {
            let is_possible = left_type.is_some() && self.has_trait_for(&left.ty, trait_, &right_type);
            if !right_type.has_error() && is_possible {
                let args = [(None, right.clone())];
                if let Some(value) = self.checked.remove(&(right as *const _)) {
                    self.checked.insert(&args[0].1, value);
                }
                let value = self.operator_call(left, trait_, method, &args, span);
                return self.compared(value, op, span);
            }
        }
        let right = self.expr(right, None);
        if right.ty.has_error() {
            return error_expr(span);
        }
        // An operand that could still be anything gets the type of the other one.
        let right_type = self.operand_type(&right.ty);
        let is_open = |ty: &Ty| self.infer.open_kind(ty) == Some(Kind::Any);
        let types = match (left_type, right_type) {
            (Some(ty), None) if is_open(&right.ty) => Some((ty, right.ty.clone())),
            (None, Some(ty)) if is_open(&left.ty) => Some((ty, left.ty.clone())),
            (left, right) => left.zip(right),
        };
        let same = types.filter(|(left, right)| self.infer.unify(left, right)).map(|(ty, _)| ty);
        let allowed = same.filter(|ty| match self.infer.shallow(ty) {
            Ty::Prim(prim) => match op {
                BinaryOp::Eq | BinaryOp::NotEq => true,
                BinaryOp::Add => prim.is_number() || prim == Prim::String,
                _ if is_arithmetic => prim.is_number(),
                _ => true,
            },
            _ => true,
        });
        let Some(ty) = allowed else {
            let a = self.show(&left.ty);
            let (left_, right_) = (self.described(&left.ty), self.described(&right.ty));
            let mut message = format!("`{}` cannot be applied to {} and {}", symbol, left_, right_);
            message += &self.infer.advice_for_wrapped(&left.ty, &right.ty);
            let is_path = self.infer.facts(&left.ty).named.iter().any(|(id, ..)| Some(*id) == self.env.prelude_type("Path"));
            if is_path && op == BinaryOp::Add {
                message += ". Write `/` to put a path together, as in `directory / \"a.txt\"`";
            }
            let is_explained = message.contains(". ");
            let is_known = self.infer.open_kind(&left.ty) != Some(Kind::Any);
            if let (None, false, true) = (self.operand_type(&left.ty), is_explained, is_known) {
                message += &format!(". It needs the trait `{}`, which `{}` does not implement", trait_name, a);
                self.infer.default_literals(&right.ty);
                let sides = [&right.ty, &left.ty];
                let args = self.env.trait_(trait_).generics[1..].iter().zip(sides).map(|(_, ty)| self.infer.resolve(ty).unheld().clone()).collect();
                let trait_ = TraitRef { id: trait_, args };
                message += &self.infer.missing_in_tuple(&left.ty, &trait_);
                message += &self.infer.how_to_implement(&left.ty, &trait_);
                let own = self.env.lookup(self.module, trait_name);
                if own.is_some() && own != Some(Symbol::Trait(trait_.id)) {
                    message += &format!(". Only the `{0}` of the library counts for that, and this module has another `{0}`", trait_name);
                }
            }
            if !message.contains(". ") {
                message += &self.infer.advice_for_operator(&left.ty, &right.ty, op == BinaryOp::Add);
            }
            return self.failed(message, span);
        };
        let left = Box::new(self.fit(left, &ty));
        let right = Box::new(self.fit(right, &ty));
        let result = if is_arithmetic { ty } else { bool_ };
        Expr { kind: ExprKind::Binary(left, op, right), ty: result, span: span.clone() }
    }

    /// `a == b` is `a.equals(b)`, and `a < b` is `a.compare(b) < 0`.
    fn compared(&mut self, value: Expr, op: BinaryOp, span: &Span) -> Expr {
        let bool_ = Ty::Prim(Prim::Bool);
        let kind = match op {
            BinaryOp::Eq => return self.fit(value, &bool_),
            BinaryOp::NotEq => ExprKind::Unary(UnaryOp::Not, Box::new(self.fit(value, &bool_))),
            BinaryOp::Less | BinaryOp::LessEq | BinaryOp::Greater | BinaryOp::GreaterEq => {
                let i32_ = Ty::Prim(Prim::Int(32, true));
                let value = Box::new(self.fit(value, &i32_));
                let zero = ExprKind::Literal(Literal::Nat(0));
                let zero = Expr { kind: zero, ty: i32_, span: span.clone() };
                ExprKind::Binary(value, op, Box::new(zero))
            }
            _ => return value,
        };
        Expr { kind, ty: bool_, span: span.clone() }
    }

    fn field(&mut self, object: &Spanned<ast::Expr>, name: &Spanned<String>, span: &Span) -> Expr {
        if let Some((ty, shown)) = self.type_receiver(object) {
            if name.0 == MARKER {
                self.suggest_members(&ty, true);
            }
            if let (false, "fields" | "variants" | "values" | "name") = (ty.has_error(), &name.0[..]) {
                return self.about_type(ty, &shown, name, span);
            }
            if ty != Ty::Error {
                let message = format!("`{}` is a type. Call its functions like `{0}.{1}()`", shown, name.0);
                self.error(message, span);
            }
            return error_expr(span);
        }
        let object = self.expr(object, None);
        if name.0 == MARKER {
            self.suggest_members(&object.ty, false);
        }
        if object.ty.has_error() {
            return error_expr(span);
        }
        if let (Some(owner), "values") = (self.variant_owner(&object.ty), &name.0[..]) {
            return self.values_of(&object, &owner, span);
        }
        if let (Some(owner), "default") = (self.field_owner(&object.ty), &name.0[..]) {
            return self.default_field(&object, &owner, name, span);
        }
        if let Ty::Union(types) = self.infer.shallow(&object.ty).unheld().clone() {
            return self.common_field(object, &types, name, span);
        }
        match self.infer.facts(&object.ty).fields.remove(&name.0) {
            Some(ty) => {
                self.refers_to_field(&object.ty, name, &ty);
                if let (Some((position, shown)), true) = (self.known_field(&object), self.field_owner(&object.ty).or_else(|| self.variant_owner(&object.ty)).is_some()) {
                    if let Some(kind) = offers::about_field(&name.0, position, &shown) {
                        return Expr { kind, ty, span: span.clone() };
                    }
                }
                let kind = ExprKind::Field(Box::new(object), name.0.clone());
                Expr { kind, ty, span: span.clone() }
            }
            None => self.has_no_field(&object.ty, name),
        }
    }

    /// `T.fields` and `T.name`
    fn about_type(&mut self, ty: Ty, shown: &str, name: &Spanned<String>, span: &Span) -> Expr {
        let param = match &ty {
            Ty::Param(param) => Some(&self.infer.generics[param.index]),
            _ => None,
        };
        let is_offered = self.infer.generics.iter().any(|param| param.name.as_ref() == shown) && self.offered_to.as_ref() == Some(&ty);
        if name.0 == "name" {
            if param.is_some() && !is_offered {
                return self.failed(format!("only something that a trait offers knows the name of `{0}`, as in `def Show.show(self: {0}) -> String for {0}: type`", shown), span);
            }
            return Expr { kind: ExprKind::TypeName(ty), ty: Ty::Prim(Prim::String), span: span.clone() };
        }
        if name.0 == "variants" {
            let message = match param {
                Some(param) if param.variants().is_some() => None,
                Some(_) if is_offered => Some(format!("nothing says that `{0}` has variants. Write `for {0}: variants type`, or with what all values in them have, as in `for {0}: variants ToString`", shown)),
                Some(_) => Some(format!("only something that a trait offers can go through the variants of `{0}`, as in `def Show.show(self: {0}) -> String for {0}: variants Show`", shown)),
                None if self.infer.as_enum(&ty).is_some() => None,
                None => Some(format!("`{}` has no variants", shown)),
            };
            if let Some(message) = message {
                return self.failed(message, span);
            }
            let Some(vec) = self.env.vec else { return error_expr(span) };
            let all = Ty::Named(vec, vec![offers::variant_type(self.env, &ty)]);
            return Expr { kind: ExprKind::Variants(ty), ty: all, span: span.clone() };
        }
        if name.0 == "values" {
            return match param {
                Some(param) if param.tuple().is_some() => self.all_parts(ty, span),
                _ => self.failed(format!("only a tuple has `values`, as in `for {0}: tuple ToString`", shown), span),
            };
        }
        let message = match param {
            Some(param) if param.fields().is_some() => None,
            Some(param) if param.variants().is_some() => Some(format!("`{0}` has variants and no fields. Write `const for variant in {0}.variants` in a `match`", shown)),
            Some(param) if param.tuple().is_some() => Some(format!("the values of a tuple have no names, so `{0}` has no `fields`. Write `const for x in value` for one of the type `{0}`, or `{0}.values`", shown)),
            Some(_) if is_offered => Some(format!("nothing says that `{0}` has fields. Write `for {0}: fields type`, or with what all fields have, as in `for {0}: fields ToString`", shown)),
            Some(_) => Some(format!("only something that a trait offers can go through the fields of `{0}`, as in `def Show.show(self: {0}) -> String for {0}: fields Show`", shown)),
            None if self.infer.as_enum(&ty).is_some() => Some(format!("`{}` has variants and no fields", shown)),
            None if offers::fields_of(&self.infer, &ty).is_empty() => Some(format!("`{}` has no fields", shown)),
            None => None,
        };
        if let Some(message) = message {
            return self.failed(message, span);
        }
        self.all_parts(ty, span)
    }

    fn all_parts(&self, ty: Ty, span: &Span) -> Expr {
        let Some(vec) = self.env.vec else { return error_expr(span) };
        let all = Ty::Named(vec, vec![offers::field_type(self.env, &ty)]);
        Expr { kind: ExprKind::Fields(ty), ty: all, span: span.clone() }
    }

    /// `variant.values`: what the compiler knows about its values, like the fields of a tuple with them.
    fn values_of(&mut self, variant: &Expr, owner: &Ty, span: &Span) -> Expr {
        if let Some((position, _)) = self.known_field(variant) {
            let types = offers::variants_of(&self.infer, owner).swap_remove(position).1;
            return self.all_parts(Ty::Tuple(types), span);
        }
        let part = match variant.kind {
            ExprKind::Local(id) => self.frame.locals[id].part.clone(),
            _ => None,
        };
        match part {
            Some(part) => self.all_parts(own_values(&part), span),
            None => self.failed(NOT_THIS_VARIANT, span),
        }
    }

    /// The type that a `Field` belongs to.
    fn field_owner(&self, ty: &Ty) -> Option<Ty> {
        self.owner(ty, "Field")
    }

    fn variant_owner(&self, ty: &Ty) -> Option<Ty> {
        self.owner(ty, "Variant")
    }

    fn owner(&self, ty: &Ty, name: &str) -> Option<Ty> {
        match self.infer.shallow(ty).unheld() {
            Ty::Named(id, args) if self.env.prelude_type(name) == Some(*id) => Some(self.infer.shallow(&args[0])),
            _ => None,
        }
    }

    /// The position and name of a field, if this is a variable for it in a `const for`.
    fn known_field(&self, field: &Expr) -> Option<(usize, String)> {
        let ExprKind::Local(id) = field.kind else { return None };
        match &self.frame.locals[id].known.as_ref()?.value {
            KnownValue::Is(value) => position_of(value),
            _ => None,
        }
    }

    /// `field.default`, the same as an `Option`.
    fn default_field(&mut self, field: &Expr, owner: &Ty, name: &Spanned<String>, span: &Span) -> Expr {
        let part = match field.kind {
            ExprKind::Local(id) => self.frame.locals[id].part.clone(),
            _ => None,
        };
        if let Some((position, _)) = self.known_field(field) {
            let (name, ty) = offers::parts_of(&self.infer, owner)[position].clone();
            return offers::default_option(&self.infer, owner, &name, &ty, span).unwrap_or_else(|| error_expr(span));
        }
        let (Some(part), Some(option)) = (part, self.env.prelude_type("Option")) else {
            return self.failed(NOT_THIS_FIELD, &name.1);
        };
        Expr { kind: ExprKind::Default(Box::new(field.clone())), ty: Ty::Named(option, vec![Ty::Param(part)]), span: span.clone() }
    }

    /// `field.of(x)`, if the compiler knows which field that is.
    fn field_of(&mut self, field: &Expr, owner: &Ty, name: &Spanned<String>, args: &Args, span: &Span) -> Expr {
        let (known, part, shown) = match field.kind {
            ExprKind::Local(id) => {
                let local = &self.frame.locals[id];
                (self.known_field(field).map(|(position, _)| position), local.part.clone(), local.name.clone())
            }
            _ => (None, None, "field".to_string()),
        };
        if known.is_none() && part.is_none() {
            self.infer_args(args);
            return self.failed(NOT_THIS_FIELD, &name.1);
        }
        let [(None, arg)] = args else {
            self.infer_args(args);
            return self.failed(format!("`{0}.of` needs one value of the type `{1}`, as in `{0}.of(x)`", shown, self.show(owner)), span);
        };
        let value = self.expr(arg, None);
        if value.ty.has_error() {
            return error_expr(span);
        }
        if let ExprKind::Access(op @ (ast::AccessOp::Mut | ast::AccessOp::Give), _) = &value.kind {
            let word = if *op == ast::AccessOp::Mut { "mut" } else { "give" };
            return self.failed(format!("write `.{}` after the field, as in `{}.of(x).{0}`", word, shown), &arg.1);
        }
        let is_same = self.infer.unify(self.infer.shallow(&value.ty).unheld(), owner);
        if !is_same {
            let message = format!("this is a field of `{}`, and not of {}", self.show(owner), self.described(&value.ty));
            return self.failed(message, &arg.1);
        }
        if let Some(part) = part {
            let kind = ExprKind::Index(Box::new(value), Box::new(field.clone()));
            return Expr { kind, ty: Ty::Param(part), span: span.clone() };
        }
        let fields = offers::fields_of(&self.infer, owner);
        let (name, ty) = fields[known.expect("one of them is there")].clone();
        Expr { kind: ExprKind::Field(Box::new(value), name), ty, span: span.clone() }
    }

    /// The rest of a loop, whose variables since `first` are there. If one of them is a field, there is a body for each.
    fn loop_rest(&mut self, for_: &ast::ForExpr, first: LocalId, span: &Span) -> Expr {
        let found = (first..self.frame.locals.len()).find_map(|id| {
            let ty = &self.frame.locals[id].ty;
            Some((id, self.field_owner(ty).or_else(|| self.variant_owner(ty))?))
        });
        let (true, Some((field, owner))) = (for_.is_const, found) else {
            if let Some((name, place)) = &for_.type_name {
                self.error(format!("all items have the same type here, so `{}` is not needed", name), place);
            }
            return self.round(&for_.body, span);
        };
        let is_variant = self.variant_owner(&self.frame.locals[field].ty).is_some();
        if let Ty::Param(param) = &owner {
            let Some((_, bound)) = self.infer.generics[param.index].parts.clone() else { return self.round(&for_.body, span) };
            let part = match is_variant {
                true => self.add_values(field, param.index),
                false => self.add_part(field, bound, param.index),
            };
            let named = if is_variant { None } else { Some(Ty::Param(part.clone())) };
            let body = self.with_type_name(&for_.type_name, named, |checker| checker.round(&for_.body, span));
            return unit_expr(ExprKind::PerField { field, part: Ty::Param(part), body: Box::new(body) }, span);
        }
        // The compiler has computed which ones these are, so this finds out which one it is now.
        let parts: Vec<(String, Option<Ty>)> = match is_variant {
            true => offers::variants_of(&self.infer, &owner).into_iter().map(|(name, _)| (name, None)).collect(),
            false => offers::parts_of(&self.infer, &owner).into_iter().map(|(name, ty)| (name, Some(ty))).collect(),
        };
        let place = for_.pattern.span().clone();
        let mut bodies = Vec::new();
        for (position, (name, ty)) in parts.iter().enumerate() {
            let value = match ty {
                Some(_) => offers::field_value(self.env, &owner, position, name, &place),
                None => offers::variant_value(self.env, &owner, position, name, &place),
            };
            self.frame.locals[field].known = Some(Box::new(Known { value: KnownValue::Is(value), pattern: Pattern::Bind(field), id: field, variable: None }));
            let note = Note::new(self.shown_part(name, ty.as_ref()), place.clone());
            let is_wrong = self.errors.len();
            // Only one of these bodies runs in each round.
            let versions = self.frame.scopes.clone();
            self.in_variants += is_variant as usize;
            let body = self.guarded_here(|checker| checker.scoped(|checker| {
                checker.with_type_name(&for_.type_name, ty.clone(), |checker| checker.noted(note, |checker| checker.round(&for_.body, span)))
            }));
            self.in_variants -= is_variant as usize;
            self.frame.scopes = versions;
            if self.errors.len() > is_wrong {
                return error_expr(span);
            }
            bodies.push(body);
        }
        let expr = |kind, ty| Expr { kind, ty, span: place.clone() };
        let i32_ = Ty::Prim(Prim::Int(32, true));
        let mut chosen: Option<Expr> = None;
        for (position, body) in bodies.into_iter().enumerate().rev() {
            chosen = Some(match chosen {
                None => body,
                Some(others) => {
                    let local = expr(ExprKind::Local(field), self.frame.locals[field].ty.clone());
                    let found = expr(ExprKind::Field(Box::new(local), "position".to_string()), i32_.clone());
                    let number = expr(ExprKind::Literal(Literal::Nat(position as u64)), i32_.clone());
                    let is_this = expr(ExprKind::Binary(Box::new(found), BinaryOp::Eq, Box::new(number)), Ty::Prim(Prim::Bool));
                    unit_expr(ExprKind::If(Box::new(is_this), Box::new(body), Some(Box::new(others))), span)
                }
            });
        }
        chosen.unwrap_or_else(|| unit_expr(ExprKind::Block(Vec::new()), span))
    }

    fn shown_part(&self, name: &str, ty: Option<&Ty>) -> String {
        match ty {
            Some(ty) if name.starts_with(|c: char| c.is_ascii_digit()) => format!("this is value {}, which is {}", name.parse::<usize>().unwrap_or_default() + 1, self.described(ty)),
            Some(ty) => format!("this is `{}`, which is {}", name, self.described(ty)),
            None => format!("this is `{}`", name),
        }
    }

    /// A type parameter for the type of a field, whose variable this is.
    fn add_part(&mut self, field: LocalId, bound: Bound, whole: usize) -> Param {
        let name: std::sync::Arc<str> = offers::part_name(&self.frame.locals[field].name).into();
        let part = Param { index: self.infer.generics.len(), name: name.clone(), is_function: false, can_borrow: false };
        let written = self.infer.generics[whole].written.clone();
        self.infer.generics.to_mut().push(GenericParam { name, bound, parts: None, is_size: false, is_implicit: false, can_borrow: false, written, default: None });
        self.frame.locals[field].part = Some(part.clone());
        part
    }

    /// Two type parameters for a tuple with the values of a variant, whose variable this is: first with references to them, and then the values themselves.
    fn add_values(&mut self, variant: LocalId, whole: usize) -> Param {
        let whole = self.infer.generics[whole].clone();
        let name: std::sync::Arc<str> = offers::values_name(&self.frame.locals[variant].name).into();
        let part = Param { index: self.infer.generics.len(), name: name.clone(), is_function: false, can_borrow: false };
        let each = whole.variants().cloned().unwrap_or_default();
        for _ in 0..2 {
            let parts = Some((PartsKind::Tuple, each.clone()));
            self.infer.generics.to_mut().push(GenericParam { name: name.clone(), bound: Bound::default(), parts, ..whole.clone() });
        }
        self.frame.locals[variant].part = Some(part.clone());
        part
    }

    /// Something in which `F` stands for this type, for a `const for field: F in ...`.
    fn with_type_name<T>(&mut self, name: &Option<Spanned<String>>, ty: Option<Ty>, check: impl FnOnce(&mut Self) -> T) -> T {
        let Some((name, place)) = name else { return check(self) };
        if ty.is_none() {
            self.error(format!("a variant has no type of its own, so `{}` means nothing. Its values have types, as in `const for value: V in variant.values`", name), place);
        }
        if self.infer.generics.iter().any(|param| *param.name == **name) {
            self.error(format!("there is a type parameter `{}` already", name), place);
        }
        self.type_names.push((name.clone(), ty.unwrap_or(Ty::Error)));
        let result = check(self);
        self.type_names.pop();
        result
    }

    /// Say with each error in this what it is about.
    fn noted<T>(&mut self, note: Note, check: impl FnOnce(&mut Self) -> T) -> T {
        let (first, before) = (self.obligations.len(), self.errors.len());
        let body = check(self);
        let is_wrong = self.errors.len() > before;
        self.rounds.push((first..self.obligations.len(), note.clone(), is_wrong));
        if is_wrong {
            self.errors[before].notes.push(note);
        }
        body
    }

    fn has_no_field(&mut self, ty: &Ty, name: &Spanned<String>) -> Expr {
        let private = self.private_field(ty, &name.0);
        let message = match (private, self.has_method(ty, &name.0)) {
            (Some(message), true) => format!("{}. There is also a method `{}(...)`", message, name.0),
            (Some(message), false) => message,
            (None, true) => format!("`{0}` is a method, call it with `{0}(...)`", name.0),
            (None, false) => self.no_member("field", ty, &name.0),
        };
        let place = self.defined(ty, Some(&name.0)).or_else(|| self.defined(ty, None));
        let value = self.failed(message, &name.1);
        self.add_note(place);
        value
    }

    /// A field of an `A | B`, which all of the types have.
    fn common_field(&mut self, object: Expr, types: &[Ty], name: &Spanned<String>, span: &Span) -> Expr {
        let Some(ty) = self.type_of_common(types, name) else { return error_expr(&name.1) };
        self.refers_to_field(&object.ty, name, &ty);
        let fields = [(name.0.clone(), ty.clone())].into();
        let object = self.fit(object, &Ty::Meet(Meet { named: Default::default(), fields }));
        Expr { kind: ExprKind::Field(Box::new(object), name.0.clone()), ty, span: span.clone() }
    }

    /// The type of such a field, or an error.
    fn type_of_common(&mut self, types: &[Ty], name: &Spanned<String>) -> Option<Ty> {
        let mut common: Option<(Ty, Ty)> = None;
        for ty in types {
            let Some(found) = self.infer.facts(ty).fields.remove(&name.0) else {
                let message = match self.has_method(ty, &name.0) {
                    true => format!("`{}` is a method of `{}`", name.0, self.show(ty)),
                    false => self.private_field(ty, &name.0).unwrap_or_else(|| self.no_member("field", ty, &name.0)),
                };
                let message = format!("{}, and this can be one. Use `match` to find out", message);
                self.error(message, &name.1);
                return None;
            };
            match &common {
                Some((other, first)) if !self.infer.unify(other, &found) => {
                    let message = format!(
                        "field `{}` is `{}` in `{}`, but `{}` in `{}`. Use `match` to find out which one it is",
                        name.0,
                        self.show(other),
                        self.show(first),
                        self.show(&found),
                        self.show(ty)
                    );
                    self.error(message, &name.1);
                    return None;
                }
                Some(_) => {}
                None => common = Some((found, ty.clone())),
            }
        }
        common.map(|(ty, _)| ty)
    }

    /// The error for a field that another module cannot see.
    fn private_field(&mut self, ty: &Ty, name: &str) -> Option<String> {
        let named = self.infer.facts(ty).named;
        let id = named.iter().map(|(id, ..)| *id).find(|id| {
            id.module != self.module && self.env.type_(*id).private.contains(name)
        })?;
        Some(format!("field `{}` of `{}` is private to {}", name, self.env.type_(id).name, self.home(id)))
    }

    fn home(&self, id: TypeId) -> String {
        match self.env.modules[id.module].path.as_str() {
            _ if id.module == PRELUDE => "the library".to_string(),
            "" => "the main module".to_string(),
            path => format!("the module `{}`", shown_module(path)),
        }
    }

    /// The error for making a value whose private fields could not be filled in.
    fn cannot_make(&mut self, ty: &Ty, span: &Span) -> Option<Expr> {
        let id = self.infer.hidden_part(ty)?;
        let name = &self.env.type_(id).name;
        let mut message = format!("`{}` has private fields, so only {} can make one", name, self.home(id));
        // Functions of the type that give one.
        let makes = |func: &FuncDef| {
            let gives = func.result.any(&mut |ty| matches!(ty, Ty::Named(other, _) if *other == id));
            let is_method = func.params.first().map_or(false, |param| param.name.as_deref() == Some("self"));
            func.exported && gives && !is_method
        };
        let methods = self.env.methods.iter().filter(|((head, _), _)| *head == Head::Named(id));
        let makers = methods.filter(|(_, func)| makes(self.env.func(**func)));
        let makers: Vec<_> = makers.map(|((_, func), _)| format!("`{}.{}`", name, func)).collect();
        if !makers.is_empty() {
            message += &format!(". Use {}", makers.join(" or "));
        }
        Some(self.failed(message, span))
    }

    fn fields_of(&self, ty: &Ty) -> String {
        let fields = self.infer.facts(ty).fields;
        let fields: Vec<_> = fields.keys().map(|field| format!("`{}`", field)).collect();
        match fields.len() {
            0 => String::new(),
            1 => format!(". Its only field is {}", fields[0]),
            _ => format!(". Its fields are {}", fields.join(", ")),
        }
    }

    /// A trait that this module can use, with a method of that name.
    fn trait_with(&self, member: &str) -> Option<String> {
        let own = &self.env.modules[self.module].scope;
        let prelude = &self.env.modules[PRELUDE];
        let shared = prelude.scope.iter().filter(|(name, _)| prelude.exported.contains(*name));
        own.iter().chain(shared).find_map(|(name, symbol)| match symbol {
            Symbol::Trait(id) => {
                self.env.trait_(*id).members.iter().any(|other| other.name == member).then(|| name.clone())
            }
            _ => None,
        })
    }

    /// For a file that was opened to do the opposite.
    fn other_mode(&self, ty: &Ty, name: &str) -> Option<&'static str> {
        let is = |wanted: &str| self.infer.facts(ty).named.iter().any(|(id, ..)| Some(*id) == self.env.prelude_type(wanted));
        match name {
            "write" if is("Reader") => Some(". It was opened to read it. `File.create(path)` and `File.append(path)` give a `Writer`"),
            "readLine" if is("Writer") => Some(". It was opened to write it. `File.open(path)` gives a `Reader`"),
            _ => None,
        }
    }

    fn no_member(&mut self, what: &str, ty: &Ty, name: &str) -> String {
        if self.infer.open_kind(ty) == Some(Kind::Any) {
            return format!("the type must be known before `.{}`. Add a type annotation", name);
        }
        let mut message = format!("`{}` has no {} `{}`", self.show(ty), what, name);
        if name == "slice" && (self.infer.as_vec(ty).is_some() || self.infer.as_slice(ty).is_some()) {
            return message + ". Write `list[start..end]`, `list[start..]` or `list[..end]`";
        }
        if let (Some(_), Some(vec)) = (self.infer.as_slice(ty), self.env.vec) {
            if self.env.methods.contains_key(&(Head::Named(vec), name.to_string())) {
                return message + ", as it is only a part of a list. With `.toVec()`, it becomes a list of its own";
            }
        }
        if let Ty::Union(_) = self.infer.shallow(ty).unheld() {
            return message + ". Find out which one it is with `match`";
        }
        // Every iterator has these, so what to implement does not matter.
        let of_iterators = |env: &Env, id: TraitId| ["Iterator", "HasFilter", "HasTest", "HasMap", "HasZip", "HasFold", "HasOrder", "HasJoin"].iter().any(|name| env.prelude_trait(name) == Some(id));
        let env = self.env;
        let is_method = |id: &TraitId| env.trait_(*id).members.iter().any(|member| member.name == name);
        let mut shared = env.modules[PRELUDE].scope.values().filter_map(|symbol| match symbol {
            Symbol::Trait(id) => Some(*id),
            _ => None,
        });
        let own = env.modules[self.module].scope.values().any(|symbol| matches!(symbol, Symbol::Trait(id) if id.module != PRELUDE && is_method(id)));
        if !own && shared.any(|id| of_iterators(env, id) && is_method(&id)) {
            if self.implements("Iterate", ty).is_some() {
                return message + if name == "join" { ". Only iterators over texts have it" } else { ". Only iterators whose items have `Order` have it" };
            }
            message += &match self.implements("HasItems", ty) {
                Some(_) => format!(". Iterators have it, so write `.items().{}(...)`", name),
                None if matches!(self.infer.shallow(ty).unheld(), Ty::Param(_)) => ". Iterators have it, which are types with `Iterate`".to_string(),
                None => ". Iterators have it, such as the `items()` of a collection".to_string(),
            };
            return message;
        }
        let mut members = self.members(ty, false);
        members.retain(|member| member.kind != Suggested::Keyword);
        let others = || members.iter().map(|member| &member.name[..]);
        let known = hints::member(name).iter().find(|other| **other == "share" || others().any(|member| member == **other));
        let near = known.copied().or_else(|| hints::closest(name, others()));
        if let Some(near) = near {
            message += &match members.iter().find(|member| member.name == near) {
                Some(Suggestion { kind: Suggested::Field, .. }) => format!(". Did you mean the field `{}`?", near),
                _ if near == "share" => ". Use `.share` for another owner, without `()`".to_string(),
                _ => format!(". Did you mean `{}(...)`?", near),
            };
        } else if let Some(advice) = self.other_mode(ty, name) {
            return message + advice;
        } else if let Some(trait_) = self.trait_with(name) {
            message += &match self.infer.shallow(ty).unheld() {
                Ty::Param(param) => format!(". `{}` has it, so {}", trait_, self.infer.with_bound(param, &trait_)),
                _ if trait_ == "HasShared" => ". That is only for iterators whose items are borrowed".to_string(),
                own => {
                    let found = self.env.lookup(self.module, &trait_).and_then(|symbol| match symbol {
                        Symbol::Trait(id) if self.env.trait_(id).generics.len() == 1 => Some(TraitRef { id, args: Vec::new() }),
                        _ => None,
                    });
                    let can_take = found.map_or(false, |found| offers::could_take(self.env, &self.infer.generics, &found, own));
                    match can_take {
                        true => format!(". `{0}` has it, so write `def {0} & {1}`", trait_, self.show(ty)),
                        false => format!(". `{}` has it, which `{}` does not implement", trait_, self.show(ty)),
                    }
                }
            };
        }
        if near.is_none() {
            message += &self.fields_of(ty);
        }
        if let (true, Some(Symbol::Func(_))) = (what == "method", self.env.lookup(self.module, name)) {
            message += &format!(". `{0}` is a function, call it with `{0}(...)`", name);
        }
        message
    }

    // Names

    /// Everything that a name can build a value with: variants, and types with fields.
    fn constructors(&mut self, name: &ast::QualifiedType, hint: Option<&Ty>) -> Vec<Constructor> {
        let find = |env: &Env, id: TypeId, name: &str| {
            env.variants(id)?.iter().position(|variant| variant.name == name)
        };
        if let [ty, variant] = &name.path[..] {
            return match self.env.lookup(self.module, &ty.0) {
                Some(Symbol::Type(id)) => find(self.env, id, &variant.0)
                    .map(|index| Constructor::Variant(id, index))
                    .into_iter()
                    .collect(),
                _ => Vec::new(),
            };
        }
        let name = &name.path[0].0;
        let mut found: Vec<Constructor> = Vec::new();
        if let Some(Symbol::Type(id)) = self.env.lookup(self.module, name) {
            if let TypeBody::Is(_) = self.env.type_(id).body {
                found.push(Constructor::Type(id));
            }
        }
        for (id, index) in self.env.variants_named(self.module, name) {
            found.push(Constructor::Variant(*id, *index));
        }
        // The expected type decides between variants with the same name. The enum does not have
        // to be imported for that.
        if let Some(hint) = hint {
            if let Some((id, _)) = self.infer.as_enum(hint) {
                if let Some(index) = find(self.env, id, name) {
                    return vec![Constructor::Variant(id, index)];
                }
            }
            let named = self.infer.facts(hint).named;
            let is_expected = |constructor: &Constructor| match constructor {
                Constructor::Type(id) => named.first().map_or(false, |(other, ..)| other == id),
                Constructor::Variant(..) => false,
            };
            if let Some(expected) = found.iter().find(|constructor| is_expected(constructor)) {
                return vec![*expected];
            }
        }
        found
    }

    fn ambiguous(&mut self, name: &str, found: &[Constructor], span: &Span) -> Expr {
        let describe = |constructor: &Constructor| match constructor {
            Constructor::Type(_) => format!("type `{}`", name),
            Constructor::Variant(id, _) => format!("`{}::{}`", self.env.type_(*id).name, name),
        };
        let options: Vec<_> = found.iter().map(describe).collect();
        let advice = found.iter().find_map(|constructor| match constructor {
            Constructor::Variant(id, _) => Some(format!(". Write which one, as in `{}::{}`", self.env.type_(*id).name, name)),
            _ => None,
        });
        self.failed(format!("`{}` can mean {}{}", name, options.join(" or "), advice.unwrap_or_default()), span)
    }

    fn name(&mut self, name: &ast::QualifiedType, span: &Span, hint: Option<&Ty>) -> Expr {
        let text = &name.path[0].0;
        if name.path.len() == 1 {
            if let Some(local) = self.compiler_variable(text) {
                let place = span.start..span.start + text.chars().count();
                let value = self.value_of_variable(local, &place);
                return self.indexed(value, name);
            }
            if let Some(id) = self.local(text, span) {
                let ty = self.frame.locals[id].ty.clone();
                return self.indexed(Expr { kind: ExprKind::Local(id), ty, span: span.clone() }, name);
            }
            if let Some(size) = self.size_param(text) {
                let kind = ExprKind::Size(size);
                let ty = Ty::Prim(Prim::Int(32, true));
                return self.indexed(Expr { kind, ty, span: span.clone() }, name);
            }
            match self.env.lookup(self.module, text) {
                Some(Symbol::Const(id)) => {
                    self.refers_at(text, span, Symbol::Const(id));
                    let ty = self.env.const_(id).ty.clone();
                    return self.indexed(Expr { kind: ExprKind::Const(id), ty, span: span.clone() }, name);
                }
                Some(Symbol::Func(id)) => {
                    self.refers_at(text, span, Symbol::Func(id));
                    let def = self.env.func(id);
                    if def.rest.is_some() {
                        let message = format!("`{0}` takes any number of arguments, and nothing says how many it gets here. Write a function that calls it, as in `fn(x) => {0}(x)`", text);
                        return self.failed(message, span);
                    }
                    if def.params.iter().any(|param| param.ty.is_changing()) {
                        let message = format!(
                            "`{}` takes a function that can change something, so it cannot be used as a value yet",
                            text
                        );
                        return self.failed(message, span);
                    }
                    let args = self.type_args(text, &def.generics, &name.type_args, span);
                    let params = def.params.iter().map(|param| match permissions::passing(param) {
                        permissions::Passing::Mut => Ty::held(Hold::MutParam, param.ty.subst(&args)),
                        _ => param.ty.subst(&args),
                    });
                    let params = params.collect();
                    let ty = Ty::Func(params, Box::new(def.given().subst(&args)));
                    return Expr { kind: ExprKind::Func(id, args), ty, span: span.clone() };
                }
                _ => {}
            }
        }
        let found = self.constructors(name, hint);
        match found[..] {
            [Constructor::Variant(..)] => self.construct(name, found[0], &[], span, hint),
            [_] => self.failed(format!("`{}` is a type, not a value", name), span),
            [] => {
                if text == MARKER {
                    self.suggest_names();
                }
                self.not_found(name, span)
            }
            _ => self.ambiguous(text, &found, span),
        }
    }

    /// In `v[i]`, the parser took the `i` for a type argument.
    fn indexed(&mut self, value: Expr, name: &ast::QualifiedType) -> Expr {
        let span = value.span.clone();
        match &name.type_args[..] {
            [] => value,
            [index] => match type_as_expr(index) {
                Some(index) => {
                    let object = Expr { span: name.path[0].1.clone(), ..value };
                    self.index(object, &index, &span)
                }
                None => self.failed("an index must be an integer, not a type", &index.1),
            },
            _ => self.failed("there can only be one index. For a pair, write `[(a, b)]`", &span),
        }
    }

    /// For a name that means nothing.
    fn not_found(&mut self, name: &ast::QualifiedType, span: &Span) -> Expr {
        // The import has the mistake then.
        if self.names[self.module].imports.iter().any(|import| import.items.contains(&&name.path[0].0[..]))
            && self.env.lookup(self.module, &name.path[0].0).is_none()
        {
            self.has_hidden_error = true;
            return error_expr(span);
        }
        let mut message = self.undefined(name);
        if self.in_default && message.ends_with("is not defined") {
            message += ". A default is computed once, so it cannot use other fields or parameters";
        }
        self.failed(message, span)
    }

    /// What names of variables, functions and variants there are.
    fn known_names(&self) -> Vec<String> {
        let frames = self.outer.iter().chain([&self.frame]);
        let locals = frames.flat_map(|frame| frame.scopes.iter().flatten().map(|(name, _)| name.clone()));
        // Something always comes after a `const`, so it is not what somebody has misspelled, but looks like `count`.
        let others = index::in_scope(self.env, self.module, false).into_iter().filter(|other| other.name != "const");
        locals.chain(others.map(|other| other.name)).collect()
    }

    fn undefined(&self, name: &ast::QualifiedType) -> String {
        let text = &name.path[0].0;
        if let [ty, variant] = &name.path[..] {
            if let Some(Symbol::Type(id)) = self.env.lookup(self.module, &ty.0) {
                if self.env.variants(id).is_some() {
                    return format!("`{}` has no variant `{}`{}", ty.0, variant.0, self.other_variants(id, &variant.0));
                }
            }
            return format!("`{}` is not an enum", ty.0);
        }
        if name.path.len() > 2 {
            return format!("`{}` is not defined", name);
        }
        let is_param = self.infer.generics.iter().any(|param| *param.name == **text);
        match self.env.lookup(self.module, text) {
            Some(Symbol::Trait(_)) => format!("`{}` is a trait, not a value", text),
            Some(Symbol::Type(_)) => format!("`{}` is a type, not a value", text),
            _ if is_param || Prim::from_name(text).is_some() => {
                format!("`{}` is a type, not a value", text)
            }
            _ => format!("`{}` is not defined{}", text, self.instead_of(text)),
        }
    }

    fn instead_of(&self, name: &str) -> String {
        if name == foreign::WORD && !self.env.modules[self.module].has_c {
            return foreign::NO_FILE.to_string();
        }
        let names = self.known_names();
        match hints::value(name) {
            Some(advice) => format!(". {}", advice),
            None => hints::did_you_mean(name, names.iter().map(|name| &name[..])),
        }
    }

    fn other_variants(&self, id: TypeId, name: &str) -> String {
        let variants = self.env.variants(id).unwrap_or_default();
        let names = || variants.iter().map(|variant| &variant.name[..]);
        match hints::closest(name, names()) {
            Some(meant) => format!(". Did you mean `{}`?", meant),
            None if variants.len() <= 8 => format!(". It has `{}`", names().collect::<Vec<_>>().join("`, `")),
            None => String::new(),
        }
    }

    /// Say why a type was expected, for new errors about these values.
    fn explain_since(&mut self, before: usize, values: &[Span], label: Option<String>, place: Option<Note>) {
        for error in &mut self.errors[before..] {
            if values.contains(&error.span) && error.label.is_none() && error.message.starts_with("expected ") {
                error.label = label.clone();
                error.notes.extend(place.clone());
            }
        }
    }

    /// For the last error.
    fn add_note(&mut self, note: Option<Note>) {
        if let (Some(error), Some(note)) = (self.errors.last_mut(), note) {
            error.notes.push(note);
        }
    }

    /// Where a type is defined, or this field or variant of it.
    fn defined(&self, ty: &Ty, member: Option<&str>) -> Option<Note> {
        let named = self.infer.facts(ty).named;
        let mut types = named.iter().map(|(id, ..)| (*id, self.env.type_(*id)));
        match member {
            Some(name) => types.find_map(|(id, def)| {
                Some(Note::within("it is defined here", def.places.get(name)?.clone(), id.module))
            }),
            None => types.next().map(|(id, def)| Note::within(format!("`{}` is defined here", def.name), def.span.clone(), id.module)),
        }
    }

    /// `N` of `for N: size`, which can be used like a constant.
    fn size_param(&self, name: &str) -> Option<Ty> {
        let index = self.infer.generics.iter().position(|param| param.is_size && *param.name == *name)?;
        Some(Ty::Param(self.infer.generics[index].param(index)))
    }

    /// When a type is used like a value, as in `Vec[T].new()`, the type and how it was written.
    fn type_receiver(&mut self, (expr, span): &Spanned<ast::Expr>) -> Option<(Ty, String)> {
        let ast::Expr::QualifiedIdent(name) = expr else { return None };
        let [(text, _)] = &name.path[..] else { return None };
        if self.local(text, span).is_some() || self.size_param(text).is_some() {
            return None;
        }
        let is_param = self.infer.generics.iter().any(|param| *param.name == **text) || self.type_names.iter().any(|(name, _)| name == text);
        let ty = match self.env.lookup(self.module, text) {
            _ if is_param => self.annotation(&(ast::Type::Ident(name.clone()), span.clone())),
            Some(Symbol::Type(id)) => {
                self.refers_at(text, span, Symbol::Type(id));
                let def = self.env.type_(id);
                let args = self.type_args(text, &def.generics, &name.type_args, span);
                Ty::Named(id, args)
            }
            Some(_) => return None,
            None => Ty::Prim(Prim::from_name(text)?),
        };
        Some((ty, name.to_string()))
    }

    // Calls

    fn call(
        &mut self,
        callee: &Spanned<ast::Expr>,
        args: &Args,
        span: &Span,
        hint: Option<&Ty>,
    ) -> Expr {
        if let ast::Expr::QualifiedIdent(name) = &callee.0 {
            if let ([(text, place)], true) = (&name.path[..], name.type_args.is_empty()) {
                if self.is_variant(text) {
                    let id = self.local(text, place).expect("it was just found");
                    return self.make_variant(id, text, args, span);
                }
                let is_param = self.infer.generics.iter().any(|param| *param.name == **text && !param.is_size);
                if is_param && self.local(text, place).is_none() {
                    let ty = self.annotation(&(ast::Type::Ident(name.clone()), place.clone()));
                    return self.build(&ty, ty.clone(), None, text, args, span);
                }
            }
        }
        // A tuple that can only be passed on as a whole is checked already.
        let is_open = |value: &Spanned<ast::Expr>| match &value.0 {
            ast::Expr::Unpack(inner) => !self.checked.contains_key(&(&**inner as *const _)),
            value => matches!(value, ast::Expr::Each(_)),
        };
        if args.iter().any(|(_, value)| is_open(value)) {
            return self.with_several(args, Needed::Later, Vec::new(), |checker, args| checker.call(callee, args, span, hint)).unwrap_or_else(|| error_expr(span));
        }
        match &callee.0 {
            ast::Expr::Member(object, name) => {
                if let Some((ty, shown)) = self.type_receiver(object) {
                    return self.associated_call(&ty, &shown, name, args, span, hint);
                }
                let object = self.expr(object, None);
                return self.method_call(object, name, args, span, hint);
            }
            ast::Expr::QualifiedIdent(name) => {
                let text = &name.path[0].0;
                let is_local = name.path.len() == 1 && self.local(text, &callee.1).is_some();
                let symbol = self.env.lookup(self.module, text);
                match symbol {
                    Some(Symbol::Func(id)) if !is_local && name.path.len() == 1 => {
                        self.refers_at(text, &callee.1, Symbol::Func(id));
                        let def = self.env.func(id);
                        let type_args = self.type_args(text, &def.generics, &name.type_args, &callee.1);
                        return self.call_func(id, type_args, None, args, span, hint);
                    }
                    Some(Symbol::Const(_)) => {}
                    _ if is_local => {}
                    None if name.path.len() == 1 && name.type_args.is_empty() && Prim::from_name(text).is_some() => {
                        let prim = Prim::from_name(text).expect("it was just checked");
                        return self.conversion(prim, args, span);
                    }
                    _ => {
                        let found = self.constructors(name, hint);
                        return match found[..] {
                            [one] => self.construct(name, one, args, span, hint),
                            [] => {
                                if text == MARKER {
                                    self.suggest_names();
                                }
                                self.infer_args(args);
                                self.not_found(name, &callee.1)
                            }
                            _ => self.ambiguous(text, &found, &callee.1),
                        };
                    }
                }
            }
            _ => {}
        }
        let function = self.expr(callee, None);
        self.call_value(function, args, span)
    }

    /// Check arguments whose expected types are unknown, for the errors in them.
    fn infer_args(&mut self, args: &Args) {
        for (_, arg) in args.iter().filter(|(_, arg)| !matches!(arg.0, ast::Expr::Each(_))) {
            self.expr(arg, None);
        }
    }

    fn call_value(&mut self, function: Expr, args: &Args, span: &Span) -> Expr {
        let ty = match self.infer.shallow(&function.ty) {
            ty @ (Ty::Named(..) | Ty::Held(..)) => {
                self.infer.facts(&ty).base.unwrap_or(ty)
            }
            ty => ty,
        };
        let is_own = matches!(ty, Ty::Own(_) | Ty::Param(_) | Ty::Hidden(..));
        let ty = self.infer.function_shape(&ty).unwrap_or(ty);
        let Ty::Func(params, result) = ty else {
            self.infer_args(args);
            if function.ty.has_error() {
                return error_expr(span);
            }
            let mut message = format!("this is {}, and not a function", self.described(&function.ty));
            if let ExprKind::Local(id) = function.kind {
                let name = &self.frame.locals[id].name;
                if let Some(Symbol::Func(_)) = self.env.lookup(self.module, name) {
                    message += &format!(". The variable `{0}` hides the function `{0}`, so give it another name", name);
                }
            }
            return self.failed(message, &function.span);
        };
        let ty = Ty::Func(params.clone(), result.clone());
        let function = if function.ty.is_changing() || is_own { function } else { self.fit(function, &ty) };
        let function = Box::new(function);
        let params: Vec<_> = params.iter().map(|ty| (None, ty.as_param().0.clone())).collect();
        let args = self.args("this function", &params, args, span, &Places::default());
        Expr { kind: ExprKind::Call(Callee::Value(function, ty), args), ty: *result, span: span.clone() }
    }

    /// Match arguments with parameters. Named arguments can come in any order.
    fn args(
        &mut self,
        callee: &str,
        params: &[(Option<&str>, Ty)],
        args: &Args,
        span: &Span,
        places: &Places,
    ) -> Vec<(usize, Expr)> {
        let whole = || places.whole.clone().map(|span| Note::within(format!("{} is defined here", callee), span, places.module));
        if has_spread(args) {
            let names: Vec<_> = params.iter().filter_map(|(name, _)| name.map(str::to_string)).collect();
            if names.len() != params.len() {
                self.infer_args(args);
                self.error(format!("{} has no names for its arguments, so write them in order, without `**`", callee), span);
                self.add_note(whole());
                return Vec::new();
            }
            let is_value = |(name, value): &&(Option<_>, Spanned<ast::Expr>)| name.is_none() && !matches!(value.0, ast::Expr::Spread(_));
            let given = names.iter().take(args.iter().filter(is_value).count()).cloned().collect();
            let found = self.with_several(args, Needed::These(&names), given, |checker, args| {
                let count = args.iter().filter(|(name, _)| name.is_none()).count();
                let is_given = |name: &str| args.iter().any(|(given, _)| given.as_ref().map_or(false, |(given, _)| given == name));
                let missing: Vec<_> = params.iter().skip(count).filter(|(name, _)| !is_given(name.unwrap_or_default())).collect();
                if missing.is_empty() || count > params.len() {
                    return checker.args(callee, params, args, span, places);
                }
                let shown: Vec<_> = missing.iter().map(|(name, ty)| format!("`{}: {}`", name.unwrap_or_default(), checker.show(ty))).collect();
                checker.error(format!("{} also needs {}", callee, shown.join(", ")), span);
                checker.add_note(whole());
                checker.infer_args(args);
                Vec::new()
            });
            return found.unwrap_or_default();
        }
        if args.len() != params.len() {
            let mut message = format!(
                "{} takes {}, but {} given",
                callee,
                count(params.len(), "argument"),
                was(args.len())
            );
            let named: Vec<_> = params.iter().filter_map(|(name, ty)| Some(format!("`{}: {}`", (*name)?, self.show(ty)))).collect();
            if !named.is_empty() && named.len() == params.len() {
                message += &format!(". {} {}", if named.len() == 1 { "It is" } else { "They are" }, named.join(", "));
            }
            self.error(message, span);
            self.add_note(whole());
            self.infer_args(args);
            return Vec::new();
        }
        let mut used = vec![false; params.len()];
        let mut passed = Vec::new();
        for (position, (name, value)) in args.iter().enumerate() {
            let index = match name {
                None => position,
                Some((name, name_span)) => {
                    match params.iter().position(|(param, _)| *param == Some(name)) {
                        Some(index) => index,
                        None => {
                            let near = hints::did_you_mean(name, params.iter().filter_map(|(name, _)| *name));
                            self.error(format!("{} has no parameter `{}`{}", callee, name, near), name_span);
                            self.add_note(whole());
                            self.expr(value, None);
                            continue;
                        }
                    }
                }
            };
            if std::mem::replace(&mut used[index], true) {
                let message = match params[index].0 {
                    Some(name) => format!("argument `{}` is given twice", name),
                    None => "this argument is given twice".to_string(),
                };
                self.error(message, &value.1);
            }
            passed.push((position, index, value));
        }
        // The other arguments can tell what the parameters of a function without a name are.
        let is_open = |value: &Spanned<ast::Expr>| match &value.0 {
            ast::Expr::Closure(closure) => closure.params.iter().any(|(_, ty)| ty.is_none()),
            _ => false,
        };
        passed.sort_by_key(|(_, _, value)| is_open(value));
        let mut checked = Vec::new();
        for (position, index, value) in passed {
            if is_open(value) {
                self.decide_bounds();
            }
            let before = self.errors.len();
            checked.push((position, index, self.check(value, &params[index].1)));
            let label = match params[index].0 {
                Some(name) => Some(format!("this is `{}` of {}", name, callee)),
                None if params.len() > 1 => Some(format!("this is argument {} of {}", index + 1, callee)),
                None => None,
            };
            let place = places.params.get(index).map(|span| Note::within("it is defined here", span.clone(), places.module));
            self.explain_since(before, &values_of(value), label, place.or_else(whole));
        }
        self.decide_bounds();
        // They are still evaluated in the order they are written.
        checked.sort_by_key(|(position, ..)| *position);
        checked.into_iter().map(|(_, index, value)| (index, value)).collect()
    }

    /// Call a known function. For a method, `receiver` is the first argument.
    /// The type of the error, if the function gives a `Result` and its arguments say more about that than what is expected. Another
    /// `Result` can be expected, which it becomes then. An error that is passed, or made by a function without a name, still needs to
    /// know what is expected.
    fn error_of_arguments(&mut self, def: &FuncDef, result: &Ty) -> Option<Ty> {
        let Ty::Named(id, args) = result else { return None };
        let error = args.get(1).filter(|_| Some(*id) == self.env.prelude_type("Result"))?;
        let Ty::Named(_, declared) = &def.result else { return None };
        let is_param = matches!(declared[1], Ty::Param(_)) && self.infer.open_kind(error) == Some(Kind::Any);
        let mut is_made = |ty: &Ty| matches!(ty, Ty::Func(_, result) if result.any(&mut |ty| *ty == declared[1]));
        // The error itself can convert too, and `{message = ...}` has to know what to become.
        let is_made = def.params.iter().any(|param| param.ty == declared[1] || param.ty.any(&mut is_made)) || def.generics.iter().any(|param| param.bound.ty.as_ref().map_or(false, &mut is_made));
        (is_param && !is_made).then(|| error.clone())
    }

    fn call_func(
        &mut self,
        id: FuncId,
        type_args: Vec<Ty>,
        receiver: Option<Expr>,
        args: &Args,
        span: &Span,
        hint: Option<&Ty>,
    ) -> Expr {
        let env = self.env;
        let def = env.func(id);
        if !def.defaults.is_empty() {
            let Some(found) = self.with_defaults(def, id.module, &type_args, receiver.is_some(), args, span) else { return error_expr(span) };
            let call = self.call_given(id, type_args, receiver, &found, span, hint);
            found.iter().for_each(|(_, arg)| drop(self.checked.remove(&(arg as *const _))));
            return call;
        }
        self.call_given(id, type_args, receiver, args, span, hint)
    }

    /// These arguments, and the defaults of parameters that are left out. All of them have to be removed from `checked` later.
    fn with_defaults(&mut self, def: &FuncDef, module: usize, type_args: &[Ty], has_receiver: bool, args: &Args, span: &Span) -> Option<Vec<(Option<Spanned<String>>, Spanned<ast::Expr>)>> {
        let params = &def.params[(has_receiver as usize).min(def.params.len())..];
        let params = &params[..params.len() - def.rest.is_some() as usize];
        let name = |param: &ParamDef| param.name.clone().unwrap_or_default();
        let is_named = |args: &Args, name: &str| args.iter().any(|(given, _)| given.as_ref().map_or(false, |(given, _)| given == name));
        // With `**fields`, a record only gives something to that.
        if def.rest.is_none() && has_spread(args) {
            let names: Vec<String> = params.iter().map(name).collect();
            let is_value = |(name, value): &&(Option<_>, Spanned<ast::Expr>)| name.is_none() && !matches!(value.0, ast::Expr::Spread(_));
            let count = args.iter().filter(is_value).count();
            let given = names.iter().take(count).cloned().collect();
            let known = self.open_spreads.len();
            let found = self.with_several(args, Needed::These(&names), given, |checker, args| {
                for (place, shown, open) in checker.open_spreads.split_off(known) {
                    let hidden = params.iter().skip(count).find(|param| def.defaults.contains_key(&name(param)) && !is_named(args, &name(param)));
                    if let Some(param) = hidden {
                        checker.hidden_default(&place, &shown, &open, &name(param), &param.ty.subst(type_args), &def.name);
                    }
                }
                checker.with_defaults(def, module, type_args, has_receiver, args, span)
            });
            self.open_spreads.truncate(known);
            return found.flatten();
        }
        // Whoever comes next knows what to say about any number of arguments.
        if def.rest.is_none() && !args.iter().any(|(_, value)| is_several(value)) {
            let mut problem = None;
            let mut given = vec![false; params.len()];
            for (position, (arg_name, value)) in args.iter().enumerate() {
                let index = match arg_name {
                    None => position,
                    Some((other, place)) => match params.iter().position(|param| param.name.as_ref() == Some(other)) {
                        Some(index) => index,
                        None => {
                            let near = hints::did_you_mean(other, params.iter().filter_map(|param| param.name.as_deref()));
                            problem = problem.or(Some((format!("`{}` has no parameter `{}`{}", def.name, other, near), place.clone())));
                            continue;
                        }
                    },
                };
                let message = match given.get_mut(index) {
                    None => format!("`{}` takes at most {}, but {} given", def.name, count(params.len(), "argument"), was(args.len())),
                    Some(given @ false) => {
                        *given = true;
                        continue;
                    }
                    Some(true) => format!("argument `{}` is given twice", name(&params[index])),
                };
                problem = problem.or(Some((message, value.1.clone())));
            }
            let missing = params.iter().zip(&given).filter(|(param, given)| !**given && !def.defaults.contains_key(&name(param)));
            let missing: Vec<_> = missing.map(|(param, _)| format!("`{}: {}`", name(param), self.show(&param.ty.subst(type_args)))).collect();
            if problem.is_none() && !missing.is_empty() {
                problem = Some((format!("`{}` also needs {}", def.name, missing.join(", ")), span.clone()));
            }
            if let Some((message, place)) = problem {
                self.error(message, &place);
                self.add_note(Some(Note::within(format!("`{}` is defined here", def.name), def.span.clone(), module)));
                self.infer_args(args);
                return None;
            }
        }
        let mut found = args.to_vec();
        let mut values = Vec::new();
        let count = if def.rest.is_some() { 0 } else { args.iter().filter(|(name, _)| name.is_none()).count() };
        for param in params.iter().skip(count) {
            let Some(default) = def.defaults.get(&name(param)).filter(|_| !is_named(args, &name(param))) else { continue };
            let (kind, ty) = match default {
                Symbol::Const(id) => (ExprKind::Const(*id), self.env.const_(*id).ty.clone()),
                Symbol::Func(id) => {
                    let func = self.env.func(*id);
                    // Those that were not written come last.
                    let args = type_args[..func.generics.len()].to_vec();
                    (ExprKind::Call(Callee::Func(*id, args.clone()), Vec::new()), func.result.subst(&args))
                }
                _ => continue,
            };
            values.push((found.len(), Expr { kind, ty, span: span.clone() }));
            // Nobody wrote this name.
            found.push((Some((name(param), span.end..span.end)), (ast::Expr::Tuple(Vec::new()), span.clone())));
        }
        // What was checked already is known by its address.
        for ((_, before), (_, after)) in args.iter().zip(&found) {
            if let Some(value) = self.checked.remove(&(before as *const _)) {
                self.checked.insert(after, value);
            }
            if let (ast::Expr::Unpack(before), ast::Expr::Unpack(after)) = (&before.0, &after.0) {
                if let Some(value) = self.checked.remove(&(&**before as *const _)) {
                    self.checked.insert(&**after, value);
                }
            }
        }
        for (index, value) in values {
            self.checked.insert(&found[index].1, value);
        }
        Some(found)
    }

    /// The same with an argument for each parameter, also for those with a default.
    fn call_given(&mut self, id: FuncId, type_args: Vec<Ty>, receiver: Option<Expr>, args: &Args, span: &Span, hint: Option<&Ty>) -> Expr {
        let env = self.env;
        let def = env.func(id);
        let Some(kind) = def.rest else { return self.call_plain(id, type_args, receiver, args, span, hint) };
        let Some((found, value)) = self.with_rest(def, kind, receiver.is_some(), args, span) else { return error_expr(span) };
        let index = found.len() - 1;
        self.checked.insert(&found[index].1, value);
        let call = self.call_plain(id, type_args, receiver, &found, span, hint);
        // Another value could be at the same address later.
        found.iter().for_each(|(_, arg)| drop(self.checked.remove(&(arg as *const _))));
        call
    }

    /// Whether this type parameter stands for any tuple or record.
    fn any_parts(&self, ty: &Ty) -> Option<PartsKind> {
        let ty = self.infer.shallow(ty);
        let Ty::Param(param) = ty.unheld() else { return None };
        self.infer.generics[param.index].parts.as_ref().map(|(kind, _)| *kind)
    }

    /// For a function with `*values` or `**values`: the arguments for the other parameters, one for that, and its value.
    #[allow(clippy::type_complexity)]
    fn with_rest(&mut self, def: &FuncDef, kind: PartsKind, has_receiver: bool, args: &Args, span: &Span) -> Option<(Vec<(Option<Spanned<String>>, Spanned<ast::Expr>)>, Expr)> {
        let (last, params) = def.params.split_last().expect("there is one for these");
        let params = &params[(has_receiver as usize).min(params.len())..];
        let names: Vec<&str> = params.iter().map(|param| param.name.as_deref().unwrap_or_default()).collect();
        let name = last.name.clone().unwrap_or_default();
        let is_given = permissions::passing(last) == permissions::Passing::Own;
        let is_spread = |value: &Spanned<ast::Expr>| matches!(value.0, ast::Expr::Spread(_));
        let mut wrong = None;
        // Positions come first, and names are for what is left.
        let named = args.iter().filter(|(name, _)| name.as_ref().map_or(false, |(name, _)| names.contains(&&name[..]))).count();
        let mut left = params.len().saturating_sub(named);
        let (mut found, mut rest) = (Vec::new(), Vec::new());
        for (arg_name, value) in args {
            let is_own = match arg_name {
                Some((other, _)) => names.contains(&&other[..]),
                None => left > 0 && !is_spread(value),
            };
            left -= (is_own && arg_name.is_none()) as usize;
            let problem = match (arg_name, kind) {
                _ if is_own => None,
                (Some((other, _)), PartsKind::Tuple) if *other == name => Some(format!("`*{0}` takes the arguments one after another. For the values of a tuple, write `*pair`", name)),
                (Some((other, _)), PartsKind::Tuple) => Some(format!("`{}` has no parameter `{}`", def.name, other)),
                (None, PartsKind::Tuple) if is_spread(value) => Some(format!("`**` is for names, and `*{}` takes the arguments by their positions", name)),
                (None, PartsKind::Fields) if !is_spread(value) => Some(format!("`**{}` takes arguments with names, as in `name = ...`", name)),
                _ => None,
            };
            wrong = wrong.or(problem.map(|problem| (problem, value.1.clone())));
            if is_own { found.push((arg_name.clone(), value)) } else { rest.push((arg_name.clone(), value)) }
        }
        if let (Some((message, place)), _) = (&wrong, ()) {
            self.infer_args(args);
            self.error(message.clone(), place);
            return None;
        }
        if left > 0 {
            let is_missing = |param: &&ParamDef| !found.iter().any(|(other, _)| other.as_ref().map(|(name, _)| name) == param.name.as_ref());
            let unnamed = found.iter().filter(|(name, _)| name.is_none()).count();
            let missing: Vec<_> = params.iter().skip(unnamed).filter(is_missing).map(|param| format!("`{}: {}`", param.name.as_deref().unwrap_or_default(), self.env.show(&param.ty))).collect();
            self.infer_args(args);
            self.error(format!("`{}` also needs {}", def.name, missing.join(", ")), span);
            return None;
        }
        let value = match kind {
            PartsKind::Tuple => self.rest_values(&rest, is_given, span),
            PartsKind::Fields => self.rest_fields(&rest, is_given, span)?,
            PartsKind::Variants => unreachable!("there are no stars for that"),
        };
        let mut moved = Vec::new();
        let mut all: Vec<(Option<Spanned<String>>, Spanned<ast::Expr>)> = Vec::new();
        for (name, value) in found {
            // It can have been checked already.
            moved.extend(self.checked.remove(&(value as *const _)).map(|checked| (all.len(), checked)));
            all.push((name, value.clone()));
        }
        // Nobody wrote this name.
        all.push((Some((name, span.end..span.end)), (ast::Expr::Tuple(Vec::new()), span.clone())));
        for (index, value) in moved {
            self.checked.insert(&all[index].1, value);
        }
        Some((all, value))
    }

    /// The function only borrows what is in a variable, unless the parameter is `given`.
    fn lent(&mut self, value: Expr, is_given: bool) -> Expr {
        let value = self.stored(value);
        if let ExprKind::Access(ast::AccessOp::Mut, _) = &value.kind {
            return self.failed("a function with any number of arguments can only read them, so leave out the `.mut`", &value.span);
        }
        // Also a part of what a call only lends, as in `people[name].tags`.
        let plain = permissions::unconverted(&value);
        let is_place = permissions::Path::of(plain).is_some() || plain.whole().is_some() && matches!(self.infer.shallow(&plain.start().ty), Ty::Held(Hold::Ref, _));
        if is_given || !is_place || matches!(value.kind, ExprKind::Access(..)) || value.ty.has_error() {
            return value;
        }
        let ty = self.infer.shallow(&value.ty);
        offers::lent(Expr { ty, ..value })
    }

    fn rest_values(&mut self, rest: &[(Option<Spanned<String>>, &Spanned<ast::Expr>)], is_given: bool, span: &Span) -> Expr {
        // Passed on as a whole
        if let [(None, (ast::Expr::Unpack(inner), _))] = rest {
            if let Some(value) = self.checked.remove(&(&**inner as *const _)) {
                return value;
            }
        }
        let mut items = Vec::new();
        for (_, value) in rest {
            let value = match &value.0 {
                ast::Expr::Unpack(inner) => {
                    self.checked.remove(&(&**inner as *const _));
                    self.failed("nobody knows how many values this has, so it can only be passed on alone, as in `f(*values)`", &inner.1)
                }
                _ => self.expr(value, None),
            };
            items.push(self.lent(value, is_given));
        }
        let ty = Ty::Tuple(items.iter().map(|item| item.ty.clone()).collect());
        Expr { kind: ExprKind::Tuple(items), ty, span: span.clone() }
    }

    fn rest_fields(&mut self, rest: &[(Option<Spanned<String>>, &Spanned<ast::Expr>)], is_given: bool, span: &Span) -> Option<Expr> {
        let mut fields: Vec<(String, Expr)> = Vec::new();
        for (arg_name, value) in rest {
            let found = match (arg_name, &value.0) {
                (Some((name, _)), _) => {
                    let checked = self.expr(value, None);
                    vec![(name.clone(), self.lent(checked, is_given))]
                }
                (None, ast::Expr::Spread(inner)) => {
                    let whole = self.expr(inner, None);
                    if self.any_parts(&whole.ty) == Some(PartsKind::Fields) {
                        if rest.len() == 1 {
                            return Some(whole);
                        }
                        self.error("nobody knows which fields this has, so it can only be passed on alone, as in `f(**values)`", &inner.1);
                        return None;
                    }
                    self.checked.insert(&**inner, whole);
                    let (found, _) = self.fields_after_spread(inner, &value.1)?;
                    found.into_iter().map(|(name, value)| (name, self.lent(value, is_given))).collect()
                }
                _ => unreachable!("that is an error"),
            };
            for (name, field) in found {
                if fields.iter().any(|(other, _)| *other == name) {
                    self.error(format!("`{}` is given twice", name), &value.1);
                    return None;
                }
                fields.push((name, field));
            }
        }
        let types = fields.iter().map(|(name, value)| (name.clone(), value.ty.clone())).collect();
        let ty = Ty::Meet(Meet { named: Default::default(), fields: types });
        Some(Expr { kind: ExprKind::Record(fields), ty, span: span.clone() })
    }

    fn call_plain(
        &mut self,
        id: FuncId,
        type_args: Vec<Ty>,
        receiver: Option<Expr>,
        args: &Args,
        span: &Span,
        hint: Option<&Ty>,
    ) -> Expr {
        let env = self.env;
        let def = env.func(id);
        let result = def.result.subst(&type_args);
        let error = self.error_of_arguments(def, &result);
        match (&error, hint.map(|hint| self.infer.shallow(hint))) {
            (Some(_), Some(Ty::Named(id, args))) if Some(id) == env.prelude_type("Result") => {
                let hint = Ty::Named(id, vec![args[0].clone(), self.infer.fresh_any()]);
                self.use_hint(&result, Some(&hint));
            }
            _ => self.use_hint(&result, hint),
        }
        let params: Vec<_> = def
            .params
            .iter()
            .map(|param| (param.name.as_deref(), param.ty.subst(&type_args)))
            .collect();
        let callee = Callee::Func(id, type_args);
        let places = Places::of(id.module, &def.span, &def.params);
        let call = self.call_with(&def.name, callee, &params, result, receiver, args, span, &places);
        if let Some(error) = error {
            self.decide_bounds();
            if self.infer.open_kind(&error) == Some(Kind::Any) {
                self.use_hint(&call.ty, hint);
            }
        }
        // These never come back.
        if env.is_prelude_func(id, "panic") || env.is_prelude_func(id, "exit") {
            return Expr { ty: Ty::Never, ..call };
        }
        call
    }

    #[allow(clippy::too_many_arguments)]
    fn call_with(
        &mut self,
        name: &str,
        callee: Callee,
        params: &[(Option<&str>, Ty)],
        result: Ty,
        receiver: Option<Expr>,
        args: &Args,
        span: &Span,
        places: &Places,
    ) -> Expr {
        let shown = format!("`{}`", name);
        let checked = match receiver {
            None => self.args(&shown, params, args, span, places),
            Some(receiver) => {
                let Some(((_, receiver_type), params)) = params.split_first() else {
                    self.infer_args(args);
                    let message = format!("{} takes no arguments, so it cannot be called on a value", shown);
                    return self.failed(message, span);
                };
                let receiver = self.fit(receiver, receiver_type);
                let places = Places { params: places.params[1..].to_vec(), ..places.clone() };
                let rest = self.args(&shown, params, args, span, &places);
                let rest = rest.into_iter().map(|(index, arg)| (index + 1, arg));
                std::iter::once((0, receiver)).chain(rest).collect()
            }
        };
        let mut call = Expr { kind: ExprKind::Call(callee, checked), ty: result, span: span.clone() };
        let permission = match &call.kind {
            ExprKind::Call(Callee::Func(id, _), _) => &self.env.func(*id).result_permission,
            ExprKind::Call(Callee::TraitMember { trait_, member, .. }, _) => &self.env.trait_(trait_.id).members[*member].result_permission,
            _ => &None,
        };
        call.ty = given(permission, call.ty);
        call
    }

    fn construct(
        &mut self,
        name: &ast::QualifiedType,
        constructor: Constructor,
        args: &Args,
        span: &Span,
        hint: Option<&Ty>,
    ) -> Expr {
        let env = self.env;
        let id = match constructor {
            Constructor::Type(id) | Constructor::Variant(id, _) => id,
        };
        let def = env.type_(id);
        let written = name.path.last().map(|(_, span)| span.clone()).unwrap_or_default();
        self.refers(&written, match constructor {
            Constructor::Type(id) => Target::Symbol(Symbol::Type(id)),
            Constructor::Variant(id, index) => Target::Variant(id, index),
        }, None, false);
        if let [(_, span), _] = &name.path[..] {
            self.refers(span, Target::Symbol(Symbol::Type(id)), None, false);
        }
        let type_args = self.type_args(&def.name, &def.generics, &name.type_args, span);
        let ty = Ty::Named(id, type_args.clone());
        self.use_hint(&ty, hint);
        if let Constructor::Variant(_, index) = constructor {
            let variant = &env.variants(id).unwrap_or_default()[index];
            let params: Vec<_> =
                variant.values.iter().map(|value| (None, value.subst(&type_args))).collect();
            let callee = format!("`{}`", variant.name);
            let whole = def.places.get(&variant.name).cloned();
            let args = self.args(&callee, &params, args, span, &Places { module: id.module, whole, params: Vec::new() });
            let args = args.into_iter().map(|(_, arg)| arg).collect();
            return Expr { kind: ExprKind::Variant(index, args), ty, span: span.clone() };
        }

        if let Some(error) = self.cannot_make(&ty, span) {
            self.infer_args(args);
            return error;
        }
        let facts = self.infer.facts(&ty);
        if !facts.fields.is_empty() {
            let is_unnamed = |(name, value): &&(Option<_>, Spanned<ast::Expr>)| name.is_none() && !matches!(value.0, ast::Expr::Spread(_));
            if let Some((_, value)) = args.iter().find(is_unnamed) {
                let field = facts.fields.keys().next().cloned().unwrap_or_default();
                self.infer_args(args);
                let message = format!("name the fields of `{}`, as in `{} = ...`", def.name, field);
                return self.failed(message, &value.1);
            }
            return self.record(&ty, args, span);
        }
        if has_spread(args) {
            self.infer_args(args);
            return self.failed(format!("`{}` has no fields, so `**` cannot be used", def.name), span);
        }
        match (self.infer.underlying(&ty), args) {
            (Some(base), [(None, value)]) => {
                let value = self.check(value, &base);
                let mut value = self.named_value(value, &ty);
                value.span = span.clone();
                value
            }
            (Some(_), _) => {
                self.infer_args(args);
                self.failed(format!("`{}` is built from exactly one value", def.name), span)
            }
            (None, _) => {
                self.infer_args(args);
                self.failed(format!("a `{}` cannot be built like this", def.name), span)
            }
        }
    }

    // Methods

    /// Find what `value.name(...)` calls: a method of the type itself, then of a trait. `Ok(None)`
    /// means there is no such method. The arguments can tell which implementation of a trait is
    /// meant, and so can the expected type. `skipped` is the number of parameters before them.
    fn find_method(
        &mut self,
        ty: &Ty,
        name: &str,
        args: &Args,
        skipped: usize,
        hint: Option<&Ty>,
    ) -> Result<Option<Method>, String> {
        self.infer.default_literals(ty);
        let ty = self.infer.resolve(ty);
        for (id, args, _) in self.infer.facts(&ty).named {
            if let Some(func) = self.env.methods.get(&(Head::Named(id), name.to_string())) {
                return Ok(Some(Method::Own(*func, Ty::Named(id, args))));
            }
        }
        // What slices can do, a `Vec` can do too.
        if let (Some(element), Some(slice)) = (self.infer.as_vec(&ty), self.env.prelude_type("Slice")) {
            if let Some(func) = self.env.methods.get(&(Head::Named(slice), name.to_string())) {
                return Ok(Some(Method::Own(*func, Ty::Named(slice, vec![element]))));
            }
        }
        if let Some(Ty::Prim(prim)) = self.infer.facts(&ty).base {
            if let Some(func) = self.env.methods.get(&(Head::Prim(prim), name.to_string())) {
                return Ok(Some(Method::Own(*func, Ty::Prim(prim))));
            }
        }
        let traits = self.env.traits_with.get(name).cloned().unwrap_or_default();
        self.find_trait_method(&ty, traits, name, args, skipped, hint)
    }

    /// The method with this name in one of these traits
    fn find_trait_method(
        &mut self,
        ty: &Ty,
        traits: Vec<TraitId>,
        name: &str,
        args: &Args,
        skipped: usize,
        hint: Option<&Ty>,
    ) -> Result<Option<Method>, String> {
        let mut found = Vec::new();
        for id in traits {
            let extra = self.env.trait_(id).generics.len().saturating_sub(1);
            let trait_ = TraitRef { id, args: (0..extra).map(|_| self.infer.fresh_any()).collect() };
            let ways = self.infer.implementations(ty, &trait_, 0);
            if !ways.is_empty() {
                found.push((trait_, ways));
            }
        }
        // Like other names, the traits of a program hide those of the prelude.
        if found.iter().any(|(trait_, _)| trait_.id.module != PRELUDE) {
            found.retain(|(trait_, _)| trait_.id.module != PRELUDE);
        }
        if found.len() > 1 {
            let names: Vec<_> =
                found.iter().map(|(trait_, _)| format!("`{}`", self.env.trait_(trait_.id).name)).collect();
            return Err(format!(
                "`{}` has several methods `{}`, from the traits {}",
                self.show(ty),
                name,
                names.join(" and ")
            ));
        }
        let Some((trait_, mut ways)) = found.pop() else { return Ok(None) };
        if ways.len() > 1 && args.iter().all(|(name, _)| name.is_none()) && !has_spread(args) {
            let types: Vec<Ty> = args.iter().map(|(_, arg)| self.type_of(arg)).collect();
            // First what the arguments say, then the expected type, and last the types that literals
            // have when nothing else decides.
            for (step, (hint, defaults)) in [(None, false), (hint, false), (hint, true)].into_iter().enumerate() {
                let fits = |way: &&Implementation| {
                    self.accepts(ty, &trait_, way, name, &types, skipped, hint, defaults)
                };
                let fitting: Vec<_> = ways.iter().filter(fits).cloned().collect();
                if !fitting.is_empty() {
                    ways = fitting;
                } else if step == 0 {
                    let message = self.infer.several_ways(ty, &trait_, &ways);
                    return Err(message + ". None of them takes these arguments");
                }
            }
        }
        if ways.len() > 1 {
            let mut message = self.infer.several_ways(ty, &trait_, &ways);
            if !trait_.args.is_empty() {
                message += ". Nothing here tells which one is meant";
            }
            return Err(message);
        }
        let way = self.infer.decide(ways.remove(0), &trait_, 0);
        Ok(Some(Method::Trait(trait_, way)))
    }

    /// The type of an argument before it is known what is expected. It is only checked once.
    fn type_of(&mut self, arg: &Spanned<ast::Expr>) -> Ty {
        let value = self.expr(arg, None);
        let ty = value.ty.clone();
        self.checked.insert(arg, value);
        ty
    }

    /// Whether a method of this implementation can be called with these arguments, for this result.
    #[allow(clippy::too_many_arguments)]
    fn accepts(
        &mut self,
        ty: &Ty,
        trait_: &TraitRef,
        way: &Implementation,
        name: &str,
        args: &[Ty],
        skipped: usize,
        hint: Option<&Ty>,
        defaults: bool,
    ) -> bool {
        let env = self.env;
        self.infer.attempt(|infer| {
            if defaults {
                args.iter().for_each(|ty| infer.default_literals(ty));
            }
            let method = match infer.decide(way.clone(), trait_, 0) {
                Implementation::Bound(_) | Implementation::Each(_) => {
                    let member = env.trait_(trait_.id).members.iter().find(|member| member.name == name);
                    member.map(|member| (&member.params, &member.result, &member.generics[..], trait_.with(ty)))
                }
                Implementation::Impl { id, args, .. } => {
                    let func = env.impl_(id).methods.get(name).map(|id| env.func(*id));
                    func.map(|func| (&func.params, &func.result, func.generics.get(args.len()..).unwrap_or_default(), args))
                }
            };
            // A missing method is reported where the trait is implemented.
            let Some((params, result, own, mut all)) = method else { return true };
            all.extend(own.iter().map(|_| infer.fresh_any()));
            let mut params = params.iter().skip(skipped);
            params.len() == args.len()
                && args.iter().all(|arg| params.next().map_or(false, |param| infer.coerce(arg, &param.ty.subst(&all))))
                && hint.map_or(true, |hint| infer.coerce(&result.subst(&all), hint))
        })
    }

    fn has_trait(&mut self, ty: &Ty, trait_: TraitId, method: &str) -> bool {
        self.infer.default_literals(ty);
        let ty = self.infer.resolve(ty);
        !matches!(self.find_trait_method(&ty, vec![trait_], method, &[], 0, None), Ok(None))
    }

    /// Whether a built-in type has an operator with this on the other side, as in `2.0 * v`.
    fn has_trait_for(&mut self, ty: &Ty, trait_: TraitId, other: &Ty) -> bool {
        let others = self.env.trait_(trait_).generics.len().saturating_sub(2);
        let args = std::iter::once(other.clone()).chain((0..others).map(|_| self.infer.fresh_any())).collect();
        let (ty, trait_) = (self.infer.resolve(ty), TraitRef { id: trait_, args });
        if self.env.trait_(trait_.id).generics.len() == 1 {
            return false;
        }
        let Some(kind) = self.infer.open_kind(&ty) else { return !self.infer.implementations(&ty, &trait_, 0).is_empty() };
        // A literal becomes the type that it usually has, or else the only one that works, as in `2 * v`.
        let ints = [32, 64, 8, 16].into_iter().flat_map(|bits| [Prim::Int(bits, true), Prim::Int(bits, false)]);
        let usual = if kind == Kind::Int { Prim::Int(32, true) } else { Prim::Float(64) };
        let all = [Prim::Float(64), Prim::Float(32)].into_iter().chain(ints.filter(|_| kind == Kind::Int));
        let fitting: Vec<Ty> = all.map(Ty::Prim).filter(|ty| !self.infer.implementations(ty, &trait_, 0).is_empty()).collect();
        let usual = Ty::Prim(usual);
        match &fitting[..] {
            _ if fitting.contains(&usual) => self.infer.unify(&ty, &usual),
            [only] => self.infer.unify(&ty, only),
            _ => false,
        }
    }

    /// `a + b`, where `a` has the trait `Add`
    fn operator_call(&mut self, left: Expr, trait_: TraitId, method: &str, args: &Args, span: &Span) -> Expr {
        let ty = left.ty.clone();
        self.infer.default_literals(&ty);
        let resolved = self.infer.resolve(&ty);
        let name = (method.to_string(), span.clone());
        match self.find_trait_method(&resolved, vec![trait_], method, args, 1, None) {
            Ok(Some(method)) => self.call_method(method, &ty, Some(left), &name, args, span, None),
            Ok(None) => unreachable!("it was found before"),
            Err(message) => {
                self.infer_args(args);
                self.failed(message, span)
            }
        }
    }

    fn has_method(&mut self, ty: &Ty, name: &str) -> bool {
        !matches!(self.find_method(ty, name, &[], 0, None), Ok(None))
    }

    fn method_call(
        &mut self,
        object: Expr,
        name: &Spanned<String>,
        args: &Args,
        span: &Span,
        hint: Option<&Ty>,
    ) -> Expr {
        if name.0 == MARKER {
            self.suggest_members(&object.ty, false);
        }
        if object.ty.has_error() {
            self.infer_args(args);
            return error_expr(span);
        }
        if let (Some(owner), "of") = (self.field_owner(&object.ty), &name.0[..]) {
            return self.field_of(&object, &owner, name, args, span);
        }
        if let Some(ty) = self.infer.facts(&object.ty).fields.remove(&name.0) {
            self.refers_to_field(&object.ty, name, &ty);
            let field_span = object.span.start..name.1.end.max(object.span.start);
            let kind = ExprKind::Field(Box::new(object), name.0.clone());
            return self.call_value(Expr { kind, ty, span: field_span }, args, span);
        }
        match self.find_method(&object.ty, &name.0, args, 1, hint) {
            Err(message) => {
                self.infer_args(args);
                self.failed(message, &name.1)
            }
            Ok(None) => {
                self.infer_args(args);
                let message = self.no_member("method", &object.ty, &name.0);
                self.failed(message, &name.1)
            }
            Ok(Some(method)) => {
                // A method of all slices, for a `Vec`.
                let is_of_slices = matches!(&method, Method::Own(_, ty) if self.infer.as_slice(ty).is_some()) && self.infer.as_vec(&object.ty).is_some();
                let is_mut = matches!(object.kind, ExprKind::Access(ast::AccessOp::Mut, _)) || self.gives_mut(&object);
                let changes = matches!(&method, Method::Own(id, _) if self.env.func(*id).params.first().map_or(false, |param| permissions::passing(param) == permissions::Passing::Mut));
                let object = match is_of_slices {
                    true if is_mut && changes => {
                        let place = object.span.clone();
                        self.mut_slice(object, "mut", None, None, Vec::new(), &place)
                    }
                    true if changes => object,
                    true if matches!(object.kind, ExprKind::Access(ast::AccessOp::Mut, _)) => {
                        self.infer_args(args);
                        return self.failed("the function does not change this, so it is passed without `.mut`", &object.span);
                    }
                    true => self.as_slice(object),
                    false => object,
                };
                let ty = object.ty.clone();
                self.call_method(method, &ty, Some(object), name, args, span, hint)
            }
        }
    }

    /// `Type.name(...)`
    fn associated_call(
        &mut self,
        ty: &Ty,
        shown: &str,
        name: &Spanned<String>,
        args: &Args,
        span: &Span,
        hint: Option<&Ty>,
    ) -> Expr {
        if name.0 == MARKER {
            self.suggest_members(ty, true);
        }
        if *ty == Ty::Error {
            self.infer_args(args);
            return error_expr(span);
        }
        match self.find_method(ty, &name.0, args, 0, hint) {
            Err(message) => {
                self.infer_args(args);
                self.failed(message, &name.1)
            }
            Ok(None) => {
                self.infer_args(args);
                self.failed(format!("`{}` has no function `{}`", shown, name.0), &name.1)
            }
            Ok(Some(method)) => self.call_method(method, ty, None, name, args, span, hint),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn call_method(
        &mut self,
        method: Method,
        ty: &Ty,
        receiver: Option<Expr>,
        name: &Spanned<String>,
        args: &Args,
        span: &Span,
        hint: Option<&Ty>,
    ) -> Expr {
        let env = self.env;
        let target = match &method {
            Method::Own(id, _) => Some(Target::Symbol(Symbol::Func(*id))),
            Method::Trait(_, Implementation::Impl { id, .. }) if env.impl_(*id).methods.contains_key(&name.0) => {
                Some(Target::Symbol(Symbol::Func(env.written(env.impl_(*id).methods[&name.0]))))
            }
            Method::Trait(trait_, _) => {
                let members = &env.trait_(trait_.id).members;
                members.iter().position(|member| member.name == name.0).map(|index| Target::Member(trait_.id, index))
            }
        };
        if let Some(target) = target {
            self.refers(&name.1, target, None, false);
        }
        match method {
            Method::Own(id, target) => {
                let def = env.func(id);
                if !def.exported && id.module != self.module {
                    let message = format!("method `{}` is private to its module. Write `export def` there, if others should use it", name.0);
                    self.error(message, &name.1);
                    self.add_note(Some(Note::within("it is defined here", def.span.clone(), id.module)));
                }
                let type_args = self.type_args(&def.name, &def.generics, &[], &name.1);
                if let Owner::Type(owner) = &def.owner {
                    if !self.infer.unify(&owner.subst(&type_args), &target) {
                        let message = format!(
                            "`{}` is a method of `{}`, not of `{}`",
                            name.0,
                            env.show(owner),
                            self.show(&target)
                        ) + if name.0 == "shared" && id.module == PRELUDE { ". It is your own already" } else { "" };
                        self.infer_args(args);
                        return self.failed(message, &name.1);
                    }
                }
                self.call_func(id, type_args, receiver, args, span, hint)
            }
            Method::Trait(trait_, Implementation::Impl { id, args: type_args, .. }) => {
                let def = env.impl_(id);
                match def.methods.get(&name.0) {
                    Some(func) => {
                        self.require(&env.trait_(trait_.id).name, &def.generics, &type_args, &name.1);
                        let own = env.func(*func).generics.get(type_args.len()..).unwrap_or_default();
                        let type_args = self.with_own_args(type_args, &name.0, own, &name.1);
                        self.call_func(*func, type_args, receiver, args, span, hint)
                    }
                    // The missing method is reported where the trait is implemented.
                    None => {
                        self.infer_args(args);
                        error_expr(span)
                    }
                }
            }
            Method::Trait(trait_, Implementation::Bound(trait_args) | Implementation::Each(trait_args)) => {
                let ty = self.infer.resolve(ty).unheld().clone();
                let members = &env.trait_(trait_.id).members;
                let Some(index) = members.iter().position(|member| member.name == name.0) else {
                    unreachable!("the trait was found by the name of its member");
                };
                let member = &members[index];
                let trait_id = trait_.id;
                let trait_ = TraitRef { id: trait_id, args: trait_args };
                let self_type = trait_.with(&ty);
                // The others are known already. What a function has to be says what an argument without a name is.
                for (param, arg) in env.trait_(trait_id).generics.iter().zip(&self_type).filter(|(param, _)| param.is_function()) {
                    let asked_by = (env.trait_(trait_id).name.clone(), param.written.clone());
                    self.obligations.push(Obligation { ty: arg.clone(), bound: param.bound.subst(&self_type), span: name.1.clone(), asked_by, of_parts: None });
                }
                let known = self_type.len();
                let self_type = self.with_own_args(self_type, &name.0, &member.generics, &name.1);
                let params: Vec<_> =
                    member.params.iter().map(|param| (None, param.ty.subst(&self_type))).collect();
                let result = member.result.subst(&self_type);
                let callee = Callee::TraitMember { trait_, member: index, ty, args: self_type[known..].to_vec() };
                let places = Places::of(trait_id.module, &member.span, &member.params);
                self.call_with(&member.name, callee, &params, result, receiver, args, span, &places)
            }
        }
    }

    // Blocks and control flow

    fn wanted(&mut self, value: Expr, want: &Want) -> Expr {
        match want {
            Want::Type(ty) => self.fit(value, ty),
            Want::Nothing | Want::Value => value,
        }
    }

    fn assigned(&mut self, expr: &AssignExpr, want: Want) -> Expr {
        match expr {
            AssignExpr::Expr(expr) => self.wanted_expr(expr, &want),
            AssignExpr::BlockExpr(block, span) => self.block_expr(block, span, want),
        }
    }

    fn block_expr(&mut self, block: &BlockExpr, span: &Span, want: Want) -> Expr {
        match block {
            BlockExpr::Block(block) => self.block(block, span, want),
            BlockExpr::If(if_) => self.if_(if_, span, want),
            BlockExpr::Match(match_) => self.match_(match_, span, want),
            BlockExpr::While(while_) => {
                let is_endless = match &while_.conditions[..] {
                    [ast::Condition { pattern: None, value }] => matches!(value.0, ast::Expr::Literal(ast::Literal::Bool(true))),
                    _ => false,
                };
                self.loop_(want, while_.otherwise.as_ref(), is_endless, span, |checker| {
                    let [ast::Condition { pattern: None, value: condition }] = &while_.conditions[..] else {
                        return checker.at_runtime(|checker| checker.while_let(while_, span));
                    };
                    let condition = Box::new(checker.check(condition, &Ty::Prim(Prim::Bool)));
                    let body = Box::new(checker.at_runtime(|checker| checker.round(&while_.body, span)));
                    unit_expr(ExprKind::While(condition, body), span)
                })
            }
            BlockExpr::For(for_) => self.loop_(want, for_.otherwise.as_ref(), false, span, |checker| checker.for_(for_, span)),
        }
    }

    /// A loop has a value if each `break` gives one, and the `else`, or if it never ends without a `break`.
    fn loop_(
        &mut self,
        want: Want,
        otherwise: Option<&ControlExpr>,
        is_endless: bool,
        span: &Span,
        check: impl FnOnce(&mut Self) -> Expr,
    ) -> Expr {
        self.frame.loops.push(Loop {
            branches: Branches::new(want.clone()),
            is_covered: is_endless || otherwise.is_some(),
            is_in_body: false,
            is_in_break: false,
            has_break: false,
            has_continue: false,
            given: None,
            plain: None,
        });
        let mut value = check(self);
        let Loop { mut branches, is_covered, has_break, given, plain, .. } = self.frame.loops.pop().expect("it was just added");
        if value.ty.has_error() {
            return value;
        }
        if let (Some(otherwise), true) = (otherwise, is_endless || !has_break) {
            let message = match is_endless {
                true => "this loop never ends without a `break`, so the `else` would never be used. Leave it out",
                false => "there is no `break` in this loop, so the `else` would always be used. Write what is in it after the loop",
            };
            let place = control_span(otherwise).unwrap_or(span.clone());
            return self.failed(message, &place);
        }
        if !has_break {
            // This only ends together with the function, so it does not need a value.
            if let (true, Want::Type(ty)) = (is_endless, &want) {
                if !self.infer.coerce(&Ty::unit(), ty) {
                    value.ty = Ty::Never;
                }
            }
            return self.wanted(value, &want);
        }
        if is_endless {
            value.ty = Ty::Never;
        }
        // A `break` in there belongs to the loop around this one.
        let otherwise = otherwise.map(|body| Box::new(branches.check(self, |checker, want| checker.at_runtime(|checker| checker.control(body, span, want)))));
        if let (Some(given), false) = (given, is_covered) {
            // Otherwise, there is an error about the `break` without a value.
            if plain.is_none() {
                let message = "this loop can also end without a `break`, and there is no value then. Add an `else` to the loop, in the same column";
                self.error(message, &given);
            }
            return error_expr(span);
        }
        let ty = if is_covered { branches.ty() } else { Ty::unit() };
        let value = Expr { kind: ExprKind::Loop(Box::new(value), otherwise), ty, span: span.clone() };
        self.wanted(value, &want)
    }

    /// The body of a loop, in which there can be `break` and `continue`.
    fn round(&mut self, body: &ControlExpr, span: &Span) -> Expr {
        let set = |checker: &mut Self, is_in_body: bool| {
            checker.frame.loops.last_mut().expect("this is a loop").is_in_body = is_in_body
        };
        set(self, true);
        let body = self.control(body, span, Want::Nothing);
        set(self, false);
        match self.frame.loops.last().map_or(false, |loop_| loop_.has_continue) {
            true => unit_expr(ExprKind::Round(Box::new(body)), span),
            false => body,
        }
    }

    /// The loop that a `break` or `continue` is for.
    fn this_loop(&mut self, word: &str, span: &Span) -> Option<&mut Loop> {
        let message = match self.frame.loops.last() {
            Some(loop_) if loop_.is_in_break => format!("a `{}` cannot be in the value of a `break`", word),
            Some(loop_) if loop_.is_in_body => return self.frame.loops.last_mut(),
            Some(_) => format!("this is before the body of the loop, where a `{}` is not possible. Put it into the body, or find out the value before the loop", word),
            None if self.outer.iter().any(|frame| !frame.loops.is_empty()) => {
                format!("a function without a name cannot leave the loop around it, so `{}` is not possible here", word)
            }
            None => format!("there is no loop around this `{}`. To leave the function, write `return`", word),
        };
        self.error(message, span);
        None
    }

    fn break_(&mut self, value: Option<&AssignExpr>, span: &Span) -> Expr {
        const NOT_ALL: &str = "every `break` of this loop has to give a value, or none of them";
        let Some(loop_) = self.this_loop("break", span) else { return error_expr(span) };
        loop_.has_break = true;
        let (is_covered, given, plain) = (loop_.is_covered, loop_.given.clone(), loop_.plain.clone());
        let never = |value: Option<Expr>| Expr { kind: ExprKind::Break(value.map(Box::new)), ty: Ty::Never, span: span.clone() };
        let Some(value) = value else {
            loop_.plain.get_or_insert(span.clone());
            if let Some(given) = given {
                self.error(NOT_ALL, span);
                self.add_note(Some(Note::new("this one has a value", given)));
                return error_expr(span);
            }
            if !is_covered {
                return never(None);
            }
            return self.in_break(|checker, branches| {
                let ty = match &branches.want {
                    Want::Type(ty) if !checker.infer.coerce(&Ty::unit(), ty) => Some(ty.clone()),
                    _ => None,
                };
                if let Some(ty) = ty {
                    let message = format!("this loop has a value of type `{}`, so its `break` needs one too, as in `break x`", checker.show(&ty));
                    return checker.failed(message, span);
                }
                branches.check(checker, |_, _| unit_expr(ExprKind::Block(Vec::new()), span));
                never(None)
            });
        };
        let place = match value {
            AssignExpr::Expr(value) => value.1.clone(),
            AssignExpr::BlockExpr(_, place) => place.clone(),
        };
        self.in_break(|checker, branches| {
            let before = checker.errors.len();
            let found = match is_covered && plain.is_none() {
                true => branches.check(checker, |checker, want| checker.assigned(value, want)),
                false => checker.assigned(value, Want::Value),
            };
            // `break f()` is fine if that gives nothing.
            if checker.infer.shallow(&found.ty).is_unit() || matches!(found.ty, Ty::Never) {
                return never(Some(found));
            }
            let is_fine = checker.errors.len() == before;
            if let Some(plain) = plain.filter(|_| is_fine) {
                checker.error(NOT_ALL, &place);
                checker.add_note(Some(Note::new("this one has none", plain)));
                return error_expr(span);
            }
            checker.frame.loops.last_mut().expect("this is in a loop").given.get_or_insert(place.clone());
            never(Some(found))
        })
    }

    /// The loop needs all of its types while the value of a `break` is checked, which can use everything else.
    fn in_break(&mut self, check: impl FnOnce(&mut Self, &mut Branches) -> Expr) -> Expr {
        let loop_ = self.frame.loops.last_mut().expect("this is in a loop");
        let mut branches = std::mem::replace(&mut loop_.branches, Branches::new(Want::Nothing));
        loop_.is_in_break = true;
        let value = check(self, &mut branches);
        let loop_ = self.frame.loops.last_mut().expect("this is in a loop");
        loop_.branches = branches;
        loop_.is_in_break = false;
        value
    }

    /// This is a loop that ends where a condition is not met:
    ///
    ///     while true:
    ///         match value:
    ///         | Some(x) => body
    ///         | _ => leave
    fn while_let(&mut self, while_: &ast::WhileExpr, span: &Span) -> Expr {
        let steps = self.scoped(|checker| checker.steps(&while_.conditions, Some("Use a `match` in the loop"), &mut |checker| checker.round(&while_.body, span)));
        let never = |kind| Expr { kind, ty: Ty::Never, span: span.clone() };
        let body = steps.write(&never(ExprKind::Leave), &Ty::unit());
        let always = Expr { kind: ExprKind::Literal(Literal::Bool(true)), ty: Ty::Prim(Prim::Bool), span: span.clone() };
        let loop_ = never(ExprKind::While(Box::new(always), Box::new(body)));
        let nothing = unit_expr(ExprKind::Block(Vec::new()), span);
        unit_expr(ExprKind::Otherwise(Box::new(loop_), Box::new(nothing)), span)
    }

    fn wanted_expr(&mut self, expr: &Spanned<ast::Expr>, want: &Want) -> Expr {
        // At the end of a function without a result, a call can have one, as anywhere else.
        let is_call = matches!(&expr.0, ast::Expr::Call(..) | ast::Expr::Try(_));
        match want {
            Want::Type(ty) if is_call && self.infer.shallow(ty).is_unit() => {
                let value = self.expr(expr, None);
                let is_open = self.infer.open_kind(&value.ty) == Some(Kind::Any);
                if is_open || value.ty.is_changing() || self.infer.coerce(&value.ty, ty) {
                    return self.fit(value, ty);
                }
                self.ignored.push((value.ty.clone(), called(&value), value.span.clone()));
                let span = value.span.clone();
                unit_expr(ExprKind::Block(vec![value]), &span)
            }
            Want::Type(ty) => self.check(expr, ty),
            Want::Value => self.expr(expr, None),
            Want::Nothing => {
                let value = self.expr(expr, None);
                self.ignored.push((value.ty.clone(), called(&value), value.span.clone()));
                value
            }
        }
    }

    fn control(&mut self, body: &ControlExpr, span: &Span, want: Want) -> Expr {
        match body {
            ControlExpr::Expr(expr) => self.wanted_expr(expr, &want),
            ControlExpr::Block(block) => {
                let first = block.body.first().map_or(span.start, |(_, first)| first.start);
                let last = block.body.last().map_or(span.end, |(_, last)| last.end);
                self.block(block, &(first..last), want)
            }
        }
    }

    fn block(&mut self, block: &ast::Block, span: &Span, want: Want) -> Expr {
        self.scoped(|checker| {
            let mut values = Vec::new();
            let mut never = false;
            let mut ty = Ty::unit();
            for (index, (statement, statement_span)) in block.body.iter().enumerate() {
                let is_last = index + 1 == block.body.len();
                let want = if is_last { want.clone() } else { Want::Nothing };
                let value = checker.statement(statement, statement_span, &want);
                never |= value.ty == Ty::Never;
                if is_last && !matches!(want, Want::Nothing) {
                    ty = value.ty.clone();
                }
                values.push(value);
            }
            if never {
                ty = Ty::Never;
            }
            Expr { kind: ExprKind::Block(values), ty, span: span.clone() }
        })
    }

    fn statement(&mut self, statement: &Statement, span: &Span, want: &Want) -> Expr {
        let value = match statement {
            Statement::Expr(expr) => return self.assigned(expr, want.clone()),
            Statement::Let(let_) => 'found: {
                let (ty, permission, value) = match &let_.ty {
                    Some(ty) => {
                        let place = &ty.1;
                        let (ty, permission) = self.permitted_annotation(ty);
                        let before = self.errors.len();
                        let value = self.assigned(&let_.value, Want::Type(ty.clone()));
                        self.explain_since(before, &results(&let_.value), None, Some(Note::new(BECAUSE, place.clone())));
                        (ty, permission, value)
                    }
                    None => {
                        let value = self.assigned(&let_.value, Want::Value);
                        (value.ty.clone(), None, value)
                    }
                };
                let copy_of = self.original(&value);
                // The variables of the pattern are not there yet.
                let otherwise = let_.otherwise.as_ref().map(|otherwise| {
                    let otherwise = self.at_runtime(|checker| checker.control(otherwise, span, Want::Nothing));
                    if otherwise.ty != Ty::Never && !otherwise.ty.has_error() {
                        let place = last(&otherwise).span.clone();
                        let ways = if self.frame.loops.is_empty() { "a `return`" } else { "a `return`, `break`, `continue`" };
                        self.error(format!("without the value, this cannot go on. End the `else` with {} or `panic(...)`", ways), &place);
                    }
                    otherwise
                });
                // `let _ = x.give` releases it now, like every other `_`, and not at the end of the block.
                let named = match &let_.pattern {
                    ast::Pattern::Name((name, span), None) if name != "_" && !name.starts_with(char::is_uppercase) => Some((name, span)),
                    _ => None,
                };
                let Some((name, name_span)) = named else {
                    let first = self.frame.locals.len();
                    let value = self.destructure(&let_.pattern, value, otherwise, span);
                    self.frame.locals[first..].iter_mut().for_each(|local| local.copy_of = copy_of.clone());
                    if value.ty.has_error() {
                        return value;
                    }
                    break 'found value;
                };
                if otherwise.is_some() {
                    self.error(ALWAYS_FITS, name_span);
                }
                let id = self.declare(name.clone(), ty);
                self.declared(id, name_span);
                self.frame.locals[id].permission = permission;
                self.frame.locals[id].copy_of = copy_of;
                unit_expr(ExprKind::Let(id, Box::new(value)), span)
            }
            Statement::Assign(assign) => self.assign(assign, span),
            Statement::ConstLet(let_) if self.is_in_const() => return self.statement(&Statement::Let(let_.clone()), span, want),
            Statement::ConstLet(let_) => self.const_let(let_, span),
            Statement::ConstAssign(name, value) if self.is_in_const() => {
                let target = ast::Expr::QualifiedIdent(ast::QualifiedType { path: vec![name.clone()], type_args: Vec::new() });
                self.assign(&ast::Assign { target: (target, name.1.clone()), op: None, value: value.clone() }, span)
            }
            Statement::ConstAssign(name, value) => self.const_assign(name, value, span),
            Statement::Break(value) => return self.break_(value.as_deref(), span),
            Statement::Continue => {
                let Some(loop_) = self.this_loop("continue", span) else { return error_expr(span) };
                loop_.has_continue = true;
                return Expr { kind: ExprKind::Continue, ty: Ty::Never, span: span.clone() };
            }
            Statement::Yield(value) => {
                let problem = if self.frame.is_const || self.is_constant {
                    Some("a `yield` is for functions, and not for what the compiler computes")
                } else if !self.outer.is_empty() {
                    Some("a function without a name cannot give a value of the one around it, so `yield` is not possible here. Use a `for`")
                } else {
                    None
                };
                if let Some(problem) = problem {
                    return self.failed(problem, span);
                }
                // Without one, somebody has said that already.
                let Some(item) = self.yielded() else { return error_expr(span) };
                let before = self.errors.len();
                let found = self.assigned(value, Want::Type(item));
                if let Some(place) = self.result_span.clone() {
                    self.explain_since(before, &results(value), None, Some(Note::new(BECAUSE, place)));
                }
                if found.ty == Ty::Never {
                    return found;
                }
                unit_expr(ExprKind::Yield(Box::new(found)), span)
            }
            Statement::Return(Some(value)) if self.yielded().is_some() => {
                let message = "a function with a `yield` gives all of its values like that. Write `yield` for the last one too, and then `return`";
                self.assigned(value, Want::Nothing);
                return self.failed(message, span);
            }
            Statement::Return(_) if self.frame.is_const => {
                return self.failed("a `return` cannot leave a `const`, which the compiler computes before the function runs", span);
            }
            Statement::Return(value) => {
                let result = self.frame.result.clone();
                let before = self.errors.len();
                let returned = value.as_ref().map(|value| results(value)).unwrap_or_default();
                let value = match value {
                    // `return f()` asks for a value, so it is not ignored.
                    Some(value) => Some(Box::new(match &**value {
                        AssignExpr::Expr(value) => self.check(value, &result),
                        value => self.assigned(value, Want::Type(result)),
                    })),
                    None => {
                        if !self.infer.coerce(&Ty::unit(), &result) {
                            let result = self.show(&result);
                            self.error(format!("expected a value of type `{}` to return", result), span);
                        }
                        None
                    }
                };
                if let (true, Some(place)) = (self.outer.is_empty(), self.result_span.clone()) {
                    self.explain_since(before, &returned, None, Some(Note::new(BECAUSE, place)));
                }
                return Expr { kind: ExprKind::Return(value), ty: Ty::Never, span: span.clone() };
            }
        };
        match want {
            Want::Type(ty) if !self.infer.coerce(&Ty::unit(), ty) => {
                let mut message = format!("expected a value of type `{}` at the end of this block", self.show(ty));
                if let (Statement::Assign(_), Ty::Prim(Prim::Bool)) = (statement, self.infer.shallow(ty)) {
                    message += ". To compare, write `==`";
                }
                self.failed(message, span)
            }
            _ => value,
        }
    }

    /// `let (a, b) = value`
    fn destructure(&mut self, pattern: &ast::Pattern, value: Expr, otherwise: Option<Expr>, span: &Span) -> Expr {
        let before = self.errors.len();
        let place = pattern.span();
        let value = self.matched(value);
        // The variables of the pattern may hide others, but not each other.
        self.frame.scopes.push(HashMap::new());
        let pattern = self.pattern(pattern, &value.ty);
        self.nothing_gathered();
        let names = self.frame.scopes.pop().expect("it was just added");
        self.frame.scopes.last_mut().expect("there is always a scope").extend(names);
        let missing = patterns::missing(self.env, std::slice::from_ref(&pattern));
        if otherwise.is_some() {
            if missing.is_empty() && self.errors.len() == before && !value.ty.has_error() {
                self.error(ALWAYS_FITS, place);
            }
        } else if let Some(missing) = missing.first() {
            let message = match missing.as_str() {
                "_" => "this only fits some values. Use `match` for them, with another arm for the others, or `let ... else: return`".to_string(),
                _ => format!("this does not cover `{}`. Use `match`, or `let ... else: return`", missing),
            };
            self.error(message, span);
        }
        unit_expr(ExprKind::Destructure(pattern, Box::new(value), otherwise.map(Box::new)), span)
    }

    /// `value?` is the value in an `Option` or `Result`. If there is none, the function returns:
    ///
    ///     let tried: given Result[A, E] = value
    ///     match tried:
    ///     | Ok(x) => x.give
    ///     | Err(e) => return Err(e.give)
    ///
    /// The error becomes the type that the function fails with, which can have fewer fields.
    fn try_(&mut self, value: &Spanned<ast::Expr>, span: &Span, hint: Option<&Ty>) -> Expr {
        // What is tried usually has the same enum as the result of the function.
        let generator = self.yielded();
        let returned = generator.clone().unwrap_or_else(|| self.frame.result.clone());
        let hint = match (hint, self.infer.as_enum(&returned)) {
            (Some(hint), Some((id, _))) if Some(id) == self.env.prelude_type("Option") => {
                Some(Ty::Named(id, vec![hint.clone()]))
            }
            // The error becomes the one of the function, so `{message = ...}` can be made as that.
            (hint, Some((id, args))) if Some(id) == self.env.prelude_type("Result") => {
                let value = hint.cloned().unwrap_or_else(|| self.infer.fresh_any());
                Some(Ty::Named(id, vec![value, args[1].clone()]))
            }
            _ => None,
        };
        let value = self.expr(value, hint.as_ref());
        if value.ty.has_error() {
            return error_expr(span);
        }
        let (result, option) = (self.env.prelude_type("Result"), self.env.prelude_type("Option"));
        let found = self.infer.as_enum(&value.ty).filter(|(id, _)| Some(*id) == result || Some(*id) == option);
        let Some((id, args)) = found else {
            if self.infer.open_kind(&value.ty) == Some(Kind::Any) {
                return self.failed("the type must be known before `?`. Add a type annotation", &value.span);
            }
            let message = format!("`?` is for an `Option` or a `Result`, not for `{}`", self.show(&value.ty));
            return self.failed(message, &value.span);
        };
        if self.is_constant && self.outer.is_empty() || self.frame.is_const {
            return self.failed("`?` returns from a function, and this is a constant. Use `orPanic()`, which is an error of the compiler here", span);
        }
        let is_result = Some(id) == result;
        // Nothing may have said yet what a function without a name gives.
        if self.infer.open_kind(&returned) == Some(Kind::Any) {
            let unknown = args.iter().map(|_| self.infer.fresh_any()).collect();
            self.infer.unify(&returned, &Ty::Named(id, unknown));
        }
        let target = match generator {
            // Without a value, it is done, whatever it gives.
            Some(_) if !is_result => Some((id, Vec::new())),
            _ => self.infer.as_enum(&returned).filter(|(other, _)| *other == id),
        };
        let Some((_, target)) = target else {
            if returned.has_error() {
                return error_expr(span);
            }
            if generator.is_some() {
                let message = format!(
                    "`?` gives the error as the last value of this iterator, but its values are {}. Use `.ok()?` to end without the error, or give a `Result`",
                    self.described(&returned)
                );
                return self.failed(message, span);
            }
            let other = self.infer.as_enum(&returned).map(|(other, _)| other);
            let mut message = match is_result {
                true => "`?` returns the error".to_string(),
                false => "`?` returns `None` if there is no value".to_string(),
            };
            message += &format!(", but this function gives `{}`", self.show(&returned));
            if is_result && other == option {
                message += ". Use `.ok()?` to leave out the error";
            } else if !is_result && other == result {
                message += ". Use `.okOr(...)?` to say what the error is";
            }
            return self.failed(message, span);
        };
        if is_result && !self.infer.attempt(|infer| infer.coerce(&args[1], &target[1])) {
            let message = format!(
                "this fails with `{}`, but the function with `{}`. Convert it with `.mapErr(fn(e) => ...)?`",
                self.show(&args[1]),
                self.show(&target[1])
            );
            return self.failed(message, span);
        }

        self.take_apart(value, id, &args, args[0].clone(), &mut |checker, value| match value {
            Ok(value) => value,
            Err(None) if generator.is_some() => Expr { kind: ExprKind::Return(None), ty: Ty::Never, span: span.clone() },
            Err(error) => {
                let (name, values) = match error {
                    Some(error) => ("Err", vec![checker.fit(error, &target[1])]),
                    None => ("None", Vec::new()),
                };
                let failure = checker.variant(id, name, values, &target, span);
                let failure = checker.name_literal(failure, Some(&returned));
                let failure = checker.fit(failure, &returned);
                if generator.is_some() {
                    let last = unit_expr(ExprKind::Yield(Box::new(failure)), span);
                    let done = Expr { kind: ExprKind::Return(None), ty: Ty::Never, span: span.clone() };
                    return Expr { kind: ExprKind::Block(vec![last, done]), ty: Ty::Never, span: span.clone() };
                }
                Expr { kind: ExprKind::Return(Some(Box::new(failure))), ty: Ty::Never, span: span.clone() }
            }
        })
    }

    fn variant(&self, id: TypeId, name: &str, values: Vec<Expr>, args: &[Ty], span: &Span) -> Expr {
        let mut variants = self.env.variants(id).unwrap_or_default().iter();
        let index = variants.position(|variant| variant.name == name).expect("a variant of the library");
        Expr { kind: ExprKind::Variant(index, values), ty: Ty::Named(id, args.to_vec()), span: span.clone() }
    }

    /// A `match` over an `Option` or `Result`, which owns what is in it. The arms get the value, or the
    /// error if there is one.
    fn take_apart(
        &mut self,
        value: Expr,
        id: TypeId,
        args: &[Ty],
        ty: Ty,
        arm: &mut dyn FnMut(&mut Self, Result<Expr, Option<Expr>>) -> Expr,
    ) -> Expr {
        let span = value.span.clone();
        let matched = Ty::Named(id, args.to_vec());
        let value = self.fit(value, &matched);
        self.scoped(|checker| {
            let local = |id: LocalId, ty: &Ty| Expr { kind: ExprKind::Local(id), ty: ty.clone(), span: span.clone() };
            let give = |id: LocalId, ty: &Ty| {
                let kind = ExprKind::Access(ast::AccessOp::Give, Box::new(local(id, ty)));
                Expr { kind, ty: ty.clone(), span: span.clone() }
            };
            let tried = checker.declare(String::new(), matched.clone());
            let kind = ast::PermissionKind::Given;
            checker.frame.locals[tried].permission = Some(Permission { kind, origins: Vec::new() });
            let found = checker.declare(String::new(), args[0].clone());
            let error = args.get(1).map(|ty| (checker.declare(String::new(), ty.clone()), ty));
            let good = arm(checker, Ok(give(found, &args[0])));
            let bad = arm(checker, Err(error.map(|(id, ty)| give(id, ty))));

            let variants = checker.env.variants(id).unwrap_or_default();
            let pattern = |names: [&str; 2], values: Vec<Pattern>| {
                let index = variants.iter().position(|variant| names.contains(&variant.name.as_str()));
                Pattern::Variant { of: Cases::Enum(id), index: index.expect("a variant of the library"), values }
            };
            let arms = vec![
                (pattern(["Ok", "Some"], vec![Pattern::Bind(found)]), good),
                (pattern(["Err", "None"], error.iter().map(|(id, _)| Pattern::Bind(*id)).collect()), bad),
            ];
            let match_ = ExprKind::Match(Box::new(local(tried, &matched)), arms);
            let match_ = Expr { kind: match_, ty: ty.clone(), span: span.clone() };
            let start = unit_expr(ExprKind::Let(tried, Box::new(value)), &span);
            Expr { kind: ExprKind::Block(vec![start, match_]), ty, span: span.clone() }
        })
    }

    /// Type arguments do not convert, but a `Result` is so often passed on that it does, if its value
    /// and its error would.
    fn fit_result(&mut self, value: &Expr, expected: &Ty) -> Option<Expr> {
        let result = self.env.prelude_type("Result")?;
        let (Ty::Named(id, args), Ty::Named(other, target)) =
            (self.infer.shallow(&value.ty), self.infer.shallow(expected))
        else {
            return None;
        };
        let is_changed = matches!(value.kind, ExprKind::Access(ast::AccessOp::Mut, _));
        if id != result || other != result || is_changed {
            return None;
        }
        if !self.infer.attempt(|infer| args.iter().zip(&target).all(|(from, to)| infer.coerce(from, to))) {
            return None;
        }
        // Then the error is about the types, and says `.shared()`.
        let (from, to) = (self.infer.resolve(&args[0]), self.infer.resolve(&target[0]));
        if matches!(from, Ty::Held(Hold::Ref, _)) && !matches!(to, Ty::Held(..)) && !permissions::copyable(self.env, &to) {
            return None;
        }
        let span = value.span.clone();
        Some(self.take_apart(value.clone(), id, &args, expected.clone(), &mut |checker, value| {
            let (name, value, ty) = match value {
                Ok(value) => ("Ok", value, &target[0]),
                Err(error) => ("Err", error.expect("a `Result` has errors"), &target[1]),
            };
            let value = checker.fit(value, ty);
            checker.variant(id, name, vec![value], &target, &span)
        }))
    }

    /// A value with the enum or tuple type that patterns can take apart. For
    /// `def type MaybeInt = Option[i32]`, that is `Option[i32]`.
    fn matched(&mut self, value: Expr) -> Expr {
        let value = self.stored(value);
        if let Some((id, args)) = self.infer.as_enum(&value.ty) {
            return self.fit(value, &Ty::Named(id, args));
        }
        match self.infer.facts(&value.ty).base {
            Some(ty @ (Ty::Tuple(_) | Ty::Union(_))) => self.fit(value, &ty),
            _ => value,
        }
    }

    fn assign(&mut self, assign: &ast::Assign, span: &Span) -> Expr {
        if matches!(&assign.target.0, ast::Expr::Index(_, index) if matches!(index.0, ast::Expr::Range(..))) {
            self.assigned(&assign.value, Want::Value);
            return self.failed("a part of a list cannot be replaced, since the list has the same length afterwards. Change its elements, as in `for x in list[a..b].mut: x = ...`", &assign.target.1);
        }
        let mut root = &assign.target.0;
        while let ast::Expr::Member(object, _) | ast::Expr::Index(object, _) = root {
            root = &object.0;
        }
        if let ast::Expr::QualifiedIdent(name) = root {
            let text = &name.path[0].0;
            if self.compiler_variable(text).is_some() {
                self.assigned(&assign.value, Want::Value);
                return self.failed(format!("only the compiler has `{0}`, so the program cannot change it. Write `const {0} = ...`", text), &assign.target.1);
            }
            if self.local(text, &assign.target.1).is_none() {
                let message = match self.env.lookup(self.module, text) {
                    _ if self.size_param(text).is_some() => format!("`{}` is a size, so it cannot be changed", text),
                    Some(_) => format!("`{}` is not a variable, so it cannot be changed", text),
                    None => {
                        let near = hints::did_you_mean(text, self.known_names().iter().map(|name| &name[..]));
                        format!("`{0}` is not defined, use `let {0} = ...`{1}", text, near)
                    }
                };
                self.assigned(&assign.value, Want::Value);
                return self.failed(message, &assign.target.1);
            }
        }
        if let Some(op) = assign.op {
            return self.assign_with(assign, op, span);
        }
        let target = if is_in_part(&assign.target) {
            self.place(&assign.target)
        } else if let Some(value) = self.map_assign(assign, span) {
            return value;
        } else if has_index(&assign.target) {
            self.place(&assign.target)
        } else {
            self.expr(&assign.target, None)
        };
        if target.ty.is_changing() {
            let message = "this function can change something, so the variable cannot get another one";
            self.error(message, &assign.target.1);
        }
        if let Some(message) = self.not_lent(&target) {
            self.assigned(&assign.value, Want::Value);
            return self.failed(message, &assign.target.1);
        }
        self.assign_to(target, &assign.value, span)
    }

    fn assign_to(&mut self, target: Expr, new: &AssignExpr, span: &Span) -> Expr {
        let before = self.errors.len();
        let value = self.assigned(new, Want::Type(target.ty.clone()));
        if let ExprKind::Local(id) = target.kind {
            if let Some(origin) = self.frame.locals[id].origin.clone() {
                let note = format!("`{}` got its type here", self.frame.locals[id].name);
                self.explain_since(before, &results(new), None, Some(Note::new(note, origin)));
            }
        }
        unit_expr(ExprKind::Assign(Box::new(target), Box::new(value)), span)
    }

    /// `target += value`. For numbers that is an instruction, and for everything else a method that changes the target.
    fn assign_with(&mut self, assign: &ast::Assign, op: BinaryOp, span: &Span) -> Expr {
        let mut target = match has_index(&assign.target) {
            true => self.place(&assign.target),
            false => self.expr(&assign.target, None),
        };
        if target.ty.has_error() {
            self.assigned(&assign.value, Want::Value);
            return error_expr(span);
        }
        // A map that comes from a call is in a variable first.
        let mut items = Vec::new();
        if let ExprKind::Block(mut all) = target.kind {
            target = all.pop().expect("a block with a value has one");
            items = all;
        }
        if let Some(message) = self.not_lent(&target) {
            self.assigned(&assign.value, Want::Value);
            return self.failed(message, &assign.target.1);
        }
        let value = match &*assign.value {
            AssignExpr::Expr(value) => (**value).clone(),
            AssignExpr::BlockExpr(block, place) => (ast::Expr::Control(block.clone()), place.clone()),
        };
        let is_built_in = match self.infer.shallow(&target.ty) {
            Ty::Prim(Prim::String) => false,
            _ => self.operand_type(&target.ty).is_some(),
        };
        if is_built_in {
            return self.change_number(target, op, value, items, span);
        }
        let (trait_name, method) = match op {
            BinaryOp::Add => ("AddInPlace", "addInPlace"),
            BinaryOp::Sub => ("SubtractInPlace", "subtractInPlace"),
            BinaryOp::Mul => ("MultiplyInPlace", "multiplyInPlace"),
            BinaryOp::Div => ("DivideInPlace", "divideInPlace"),
            _ => ("RemainderInPlace", "remainderInPlace"),
        };
        let trait_ = self.env.prelude_trait(trait_name).expect("the prelude has it");
        let args = [(None, value)];
        if !self.has_trait(&target.ty, trait_, method) {
            return self.no_operator(&target, op, trait_, &args[0].1, span);
        }
        if let (ExprKind::Local(id), Ty::Prim(_)) = (&target.kind, self.infer.shallow(&target.ty)) {
            let local = &self.frame.locals[*id];
            if local.is_param && local.permission.is_none() {
                // A parameter that is always copied gets a value of its own when something is assigned to it, as with `n += 1`.
                // Nobody wrote this, so it has no place for errors.
                let own = Expr { span: target.span.start..target.span.start, ..target.clone() };
                items.push(unit_expr(ExprKind::Assign(Box::new(own.clone()), Box::new(own.clone())), &own.span));
            }
        }
        let receiver = match self.gives_mut(&target) {
            true => target,
            false => Expr { ty: target.ty.clone(), span: target.span.clone(), kind: ExprKind::Access(ast::AccessOp::Mut, Box::new(target)) },
        };
        items.push(self.operator_call(receiver, trait_, method, &args, span));
        unit_expr(ExprKind::Block(items), span)
    }

    /// The error for `a += b`, if the type of `a` has no such trait.
    fn no_operator(&mut self, target: &Expr, op: BinaryOp, trait_: TraitId, value: &Spanned<ast::Expr>, span: &Span) -> Expr {
        let right = self.expr(value, None);
        if right.ty.has_error() {
            return error_expr(span);
        }
        self.infer.default_literals(&right.ty);
        let (ty, other) = (self.infer.resolve(&target.ty).unheld().clone(), self.infer.resolve(&right.ty).unheld().clone());
        let name = self.env.trait_(trait_).name.clone();
        let (left, right) = (self.described(&ty), self.described(&other));
        // The trait for the operator without the `=`, and its sign
        let plain = self.env.prelude_trait(name.trim_end_matches("InPlace")).expect("the prelude has it");
        let sign = match op {
            BinaryOp::Add => "+",
            BinaryOp::Sub => "-",
            BinaryOp::Mul => "*",
            BinaryOp::Div => "/",
            _ => "%",
        };
        let mut message = format!("`{}=` cannot be applied to {} and {}", sign, left, right);
        message += &self.infer.advice_for_wrapped(&ty, &other);
        if !message.contains(". ") {
            message += &format!(". It needs the trait `{}`, which `{}` does not implement", name, self.show(&ty));
            let wanted = TraitRef { id: trait_, args: vec![other.clone()] };
            let has_plain = self.infer.implementation(&ty, &TraitRef { id: plain, args: vec![other, ty.clone()] }).is_ok();
            message += &match &ty {
                Ty::Named(id, _) if Some(*id) == self.env.prelude_type("Vec") && op == BinaryOp::Add => ". A list has `.mut.push(x)` and `.mut.extend(others)`".to_string(),
                Ty::Named(id, args) if has_plain && id.module != PRELUDE && args.is_empty() => {
                    let shown = self.env.show_trait_of(&ty, &wanted);
let method = &self.env.trait_(trait_).members[0].name;
                    format!(". Write `def {} & {}`, which makes it `self = self {} other`, or the method `{}` yourself", shown, self.show(&ty), sign, method)
                }
                _ => self.infer.how_to_implement(&ty, &wanted),
            };
        }
        self.failed(message, span)
    }

    /// `n += 1`, where the new value is computed first, as for every other assignment, and then added to what is there.
    fn change_number(&mut self, target: Expr, op: BinaryOp, value: Spanned<ast::Expr>, mut items: Vec<Expr>, span: &Span) -> Expr {
        // Stands for the number, which was checked already.
        let old = (ast::Expr::Tuple(Vec::new()), target.span.clone());
        self.checked.insert(&old, target.clone());
        let sum = self.binary(&old, op, &value, span);
        if sum.ty.has_error() {
            return error_expr(span);
        }
        let before = self.errors.len();
        let sum = match self.infer.coerce(&sum.ty, &target.ty) {
            // It is the same type, also if that is not known yet.
            true => Expr { ty: target.ty.clone(), ..sum },
            false => self.fit(sum, &target.ty),
        };
        if let (ExprKind::Local(id), true) = (&target.kind, self.errors.len() > before) {
            if let Some(origin) = self.frame.locals[*id].origin.clone() {
                let note = format!("`{}` got its type here", self.frame.locals[*id].name);
                self.add_note(Some(Note::new(note, origin)));
            }
        }
        let ExprKind::Binary(left, op, right) = sum.kind else {
            // Something was wrong, or it is not the built-in operator.
            return if sum.ty.has_error() { error_expr(span) } else { self.failed("this operator gives another type", span) };
        };
        // What is computed comes before the place, as it could change what is there.
        let right = match permissions::unconverted(&right).kind {
            ExprKind::Literal(_) | ExprKind::Const(_) => right,
            _ => {
                let mut first = Vec::new();
                let right = Box::new(self.kept(*right, &mut first));
                items.splice(0..0, first);
                right
            }
        };
        let (target, left) = match permissions::Path::of(&target) {
            Some(_) => {
                let place = self.same_place(target, &mut items);
                (place.clone(), Box::new(Expr { kind: place.kind, ..*left }))
            }
            // What a call gives is only asked for once.
            None => {
                let (ty, place) = (target.ty.clone(), target.span.clone());
                let lent = match self.gives_mut(&target) {
                    true => target,
                    false => Expr { kind: ExprKind::Access(ast::AccessOp::Mut, Box::new(target)), ty: ty.clone(), span: place },
                };
                let place = self.kept(lent, &mut items);
                (place.clone(), Box::new(Expr { kind: place.kind, ..*left }))
            }
        };
        let sum = Expr { kind: ExprKind::Binary(left, op, right), ..sum };
        items.push(unit_expr(ExprKind::Assign(Box::new(target), Box::new(sum)), span));
        unit_expr(ExprKind::Block(items), span)
    }

    /// Why nothing can be assigned to this, if it starts with a call or another value instead of a variable.
    fn not_lent(&self, target: &Expr) -> Option<&'static str> {
        let start = target.start();
        if start.ty.has_error() || self.gives_mut(start) {
            return None;
        }
        permissions::not_a_place(start)
    }

    /// What has to be true, and what the patterns have to fit. Their variables are added to the scope. Without an `else`, nothing is
    /// done with a value that does not fit, and `instead` says how to do something.
    fn tests(&mut self, conditions: &[ast::Condition], instead: Option<&'static str>) -> Vec<Test> {
        let mut tests = Vec::new();
        for ast::Condition { pattern, value } in conditions {
            let Some(pattern) = pattern else {
                tests.push(Test { pattern: None, value: self.check(value, &Ty::Prim(Prim::Bool)), start: Vec::new() });
                continue;
            };
            let known = self.errors.len();
            let (value, place) = self.matched_place(value);
            // The variables of a pattern can hide those before, but not each other.
            self.frame.scopes.push(HashMap::new());
            let found = self.arm_pattern(pattern, &value, &place, &[]);
            let names = self.frame.scopes.pop().expect("it was just added");
            self.frame.scopes.last_mut().expect("there is always a scope").extend(names);
            if self.errors.len() == known && !value.ty.has_error() {
                if patterns::missing(self.env, std::slice::from_ref(&found)).is_empty() {
                    self.error("this pattern fits every value, so it is no condition. Write the `let` in a line of its own", pattern.span());
                } else if let Some(instead) = instead {
                    let name = match pattern {
                        ast::Pattern::Name((name, _), _) => name.clone(),
                        _ => String::new(),
                    };
                    self.left_out.push((value.ty.clone(), name, instead, pattern.span().start..value.span.end));
                }
            }
            tests.push(Test { pattern: Some(found), value, start: std::mem::take(&mut self.gathered) });
        }
        tests
    }

    fn if_(&mut self, if_: &ast::IfExpr, span: &Span, want: Want) -> Expr {
        if if_.is_const && !self.is_in_const() {
            return self.const_if(if_, span, want);
        }
        let otherwise = (*if_.else_body).as_ref();
        let mut branches = Branches::new(match otherwise {
            Some(_) => want.clone(),
            // Without `else` there is not always a value.
            None => Want::Nothing,
        });
        let instead = if otherwise.is_some() { None } else { Some("Add an `else`") };
        let mut checked = Vec::new();
        for (conditions, body) in &if_.branches {
            // The variables of the patterns are only there in this branch.
            let steps = self.scoped(|checker| {
                checker.steps(conditions, instead, &mut |checker| {
                    branches.check(checker, |checker, want| checker.at_runtime(|checker| checker.control(body, span, want)))
                })
            });
            checked.push((conditions, steps));
        }
        let otherwise = otherwise.map(|body| {
            branches.check(self, |checker, want| checker.at_runtime(|checker| checker.control(body, span, want)))
        });
        let has_else = otherwise.is_some();
        let ty = if has_else { branches.ty() } else { Ty::unit() };
        let mut rest = otherwise;
        for (conditions, steps) in checked.into_iter().rev() {
            let span = conditions[0].value.1.start..span.end;
            let expr = |kind| Expr { kind, ty: ty.clone(), span: span.clone() };
            rest = Some(match steps {
                Steps::If(value, then) if conditions.len() == 1 => {
                    let Steps::Then(body) = *then else { unreachable!("there is only one condition") };
                    expr(ExprKind::If(Box::new(value), Box::new(body), rest.map(Box::new)))
                }
                steps => {
                    let rest = rest.unwrap_or_else(|| unit_expr(ExprKind::Block(Vec::new()), &span));
                    match conditions.len() {
                        1 => steps.write(&rest, &ty),
                        _ => {
                            let leave = Expr { kind: ExprKind::Leave, ty: Ty::Never, span: span.clone() };
                            expr(ExprKind::Otherwise(Box::new(steps.write(&leave, &ty)), Box::new(rest)))
                        }
                    }
                }
            });
        }
        let value = Expr { span: span.clone(), ..rest.expect("an `if` has at least one branch") };
        match &want {
            Want::Type(ty) if !has_else && !self.infer.coerce(&Ty::unit(), ty) => {
                let message = format!("expected a value of type `{}`, but there is no `else`", self.show(ty));
                self.failed(message, span)
            }
            _ => value,
        }
    }

    fn for_(&mut self, for_: &ast::ForExpr, span: &Span) -> Expr {
        if for_.is_const {
            return self.const_for(for_, span);
        }
        // `for x in list[a..b].mut`
        if let ast::Expr::Access(part, ast::AccessOp::Mut) = &for_.expr.0 {
            if let ast::Expr::Index(list, index) = &part.0 {
                if let ast::Expr::Range(start, end) = &index.0 {
                    if matches!(&list.0, ast::Expr::Index(_, index) if matches!(index.0, ast::Expr::Range(..))) {
                        return self.failed("only one part can come before a loop that changes its elements. Write a single `a..b`", &list.1);
                    }
                    let list = self.place(list);
                    let list = self.changed_place(list, &part.1);
                    return self.at_runtime(|checker| checker.for_mut_slice(for_, list, Some((start.as_deref(), end.as_deref())), span));
                }
            }
        }
        let values = self.expr(&for_.expr, None);
        self.at_runtime(|checker| checker.for_over(for_, values, span))
    }

    fn for_over(&mut self, for_: &ast::ForExpr, values: Expr, span: &Span) -> Expr {
        self.item = self.how_to_change(&values);
        if let ExprKind::Access(ast::AccessOp::Give, _) = values.kind {
            if let Some((trait_, way)) = self.implements("CollectionGive", &values.ty) {
                return self.for_taken(for_, values, trait_, way, span);
            }
        }
        if self.prelude_type(&values.ty, "Map").is_some() || self.prelude_type(&values.ty, "Set").is_some() {
            return self.for_map(for_, values, span);
        }
        if self.infer.as_slice(&values.ty).is_some() && (matches!(values.kind, ExprKind::Access(ast::AccessOp::Mut, _)) || self.gives_mut(&values)) {
            return self.for_mut_slice(for_, values, None, span);
        }
        if let (Some(element), false) = (self.infer.as_slice(&values.ty), matches!(values.kind, ExprKind::Access(ast::AccessOp::Give, _))) {
            return self.for_slice(for_, values, element, span);
        }
        if let Some((trait_, way)) = self.loops_with("Iterate", &values.ty) {
            return self.for_next(for_, values, trait_, way, span);
        }
        if let Some((trait_, way)) = self.loops_with("Collection", &values.ty) {
            return self.for_places(for_, values, trait_, way, span);
        }
        let range = self.env.prelude_type("Range").map(|id| Ty::Named(id, Vec::new()));
        let ty = match self.infer.element(&values.ty) {
            None if self.infer.open_kind(&values.ty) == Some(Kind::Any) => {
                self.error("the type must be known before a loop. Add a type annotation", &for_.expr.1);
                Ty::Error
            }
            _ if values.ty.has_error() => Ty::Error,
            Some(element) => element,
            None if range.map_or(false, |range| self.infer.coerce(&values.ty, &range)) => {
                Ty::Prim(Prim::Int(32, true))
            }
            None => {
                let ty = self.show(&values.ty);
                let message = format!(
                    "cannot loop over `{}`, only over a `Vec`, `range(...)`, or a type that implements `Collection` or `Iterate`",
                    ty
                );
                self.error(message, &for_.expr.1);
                Ty::Error
            }
        };
        let op = match &values.kind {
            ExprKind::Access(ast::AccessOp::Mut, _) => Some(ast::AccessOp::Mut),
            ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..) => None,
            _ => Some(ast::AccessOp::Give),
        };
        self.scoped(|checker| {
            let (id, body) = checker.loop_body(for_, ty, op, span);
            unit_expr(ExprKind::For(id, Box::new(values), Box::new(body)), span)
        })
    }

    /// `const for x in values: body`, where the compiler knows how many rounds there are.
    ///
    /// Each value of a tuple has a type of its own, so the body is checked and compiled once for each of them:
    ///
    ///     let (x, x', x'') = values
    ///     body with x
    ///     body with x'
    ///     body with x''
    ///
    /// All items of a list have the same type. So this is a loop over a constant, and what the body is compiled to does not depend on what is in
    /// the list. A `const` in the body that uses the item is a constant too, with a value for each round (`computed`).
    fn const_for(&mut self, for_: &ast::ForExpr, span: &Span) -> Expr {
        let place = for_.expr.1.clone();
        let (found, frame, returns) = self.head(&for_.expr);
        let mut value = match found {
            Source::Tuples(part, tuples, rounds) => {
                return match rounds == ANY_LENGTH {
                    true => self.guarded_here(|checker| checker.any_round(for_, part, tuples, span)),
                    false => self.const_rounds(for_, part, tuples, rounds, span),
                };
            }
            Source::Other(value) => value,
        };
        if value.ty.has_error() || self.frame.is_const {
            // In a `const`, everything is known.
            let to = self.moved_in(frame);
            constants::renumber(&mut value, &to);
            return self.for_over(for_, value, span);
        }
        if let Some(place) = returns {
            return self.failed("the compiler computes what a `const for` goes through, so this cannot leave the function. Use `orPanic()`, or do it before the loop", &place);
        }
        let mut known = Vec::new();
        for (outer, inner, place) in frame.captures {
            let local = &self.frame.locals[outer];
            if let (None, Some(part), true) = (&local.known, &local.part, self.variant_owner(&local.ty).is_some()) {
                let value = KnownValue::Variant(part.clone());
                known.push((inner, Box::new(Known { value, pattern: Pattern::Bind(inner), id: inner, variable: None })));
                continue;
            }
            let Some(value) = &local.known else {
                let message = format!(
                    "a `const for` goes through a tuple, or something that the compiler knows, but only the program knows `{}`. Leave out the `const`",
                    local.name
                );
                return self.failed(message, &place);
            };
            known.push((inner, value.clone()));
        }
        let Some(item) = self.infer.element(&value.ty) else {
            return self.failed("the type must be known before a loop. Add a type annotation", &place);
        };
        let ty = value.ty.clone();
        let body = typed::Body { locals: frame.locals, value, gives: Default::default(), hidden: Vec::new(), yields: None, fixed: Vec::new(), spreads: Vec::new(), index: None };
        let list = typed::Closure { number: None, captures: Vec::new(), params: 0, result: ty, body };
        let mut needed = Items::new();
        known.iter().for_each(|(_, known)| needed_items(known, &mut needed));
        self.guards.iter().for_each(|(guard, _)| needed_items(guard, &mut needed));
        let needs = self.loops_for(needed);
        let index = self.lists.len();
        self.lists.push(ConstList { list: list.clone(), known: known.clone(), needs, item, states: Vec::new(), guards: self.guards.clone(), is_counted: false });
        let Some(changed) = self.states_of(index, for_, span) else { return error_expr(span) };
        // Those are written out one after another, and need no constant.
        let is_all = matches!(list.body.value.kind, ExprKind::Fields(_) | ExprKind::Variants(_));
        let values = if is_all { list.body.value.clone() } else { self.computed(What::Call(list, known), &place) };
        let loop_ = self.guarded_here(|checker| checker.scoped(|checker| {
            for (state, (name, _)) in changed.iter().enumerate() {
                let local = checker.frame.locals[checker.frame.find(name).expect("it is there")].clone();
                checker.frame.scopes.last_mut().expect("it was just added").insert(name.clone(), checker.frame.locals.len());
                checker.frame.locals.push(local);
                checker.new_version(name, KnownValue::State(index, state));
            }
            let i32_ = Ty::Prim(Prim::Int(32, true));
            let position = checker.declare(position_name(index), i32_.clone());
            checker.known_loop = Some(index);
            let mut loop_ = checker.for_over(for_, values, span);
            if !checker.lists[index].is_counted {
                return loop_;
            }
            let expr = |kind| Expr { kind, ty: i32_.clone(), span: place.clone() };
            let one = || Box::new(expr(ExprKind::Literal(Literal::Nat(1))));
            let local = || Box::new(expr(ExprKind::Local(position)));
            let start = expr(ExprKind::Unary(ast::UnaryOp::Neg, one()));
            let next = expr(ExprKind::Binary(local(), ast::BinaryOp::Add, one()));
            let next = unit_expr(ExprKind::Assign(local(), Box::new(next)), &place);
            if let ExprKind::For(_, _, body) = &mut loop_.kind {
                let inner = std::mem::replace(&mut **body, error_expr(span));
                **body = unit_expr(ExprKind::Block(vec![next, inner]), span);
            }
            unit_expr(ExprKind::Block(vec![unit_expr(ExprKind::Let(position, Box::new(start)), &place), loop_]), span)
        }));
        for (name, last) in changed {
            self.new_version(&name, last);
        }
        loop_
    }

    /// What a loop over a list does to each `const let` outside of it: the names, and what they are after it. The list is not written out, so a `const` in it is a table
    /// with a value for each round. What such a variable is at the start of each round is computed by a program that only has the lines with a `const`:
    ///
    ///     let n = n
    ///     let all = []
    ///     for x in list:
    ///         all.mut.push(n.share)
    ///         n = n + x
    ///     all
    fn states_of(&mut self, index: usize, for_: &ast::ForExpr, span: &Span) -> Option<Vec<(String, KnownValue)>> {
        // No other name has a space.
        const ALL: &str = "all states";
        let lines = const_lines(&for_.body);
        let mut names = Vec::new();
        changed_names(&lines, &mut names);
        let depth = self.runtime;
        names.retain(|name| {
            let variable = self.compiler_variable(name).filter(|_| self.frame.find(name).is_some()).and_then(|local| local.known?.variable);
            variable.map_or(false, |found| found == depth)
        });
        // Without a variable, it only says how many rounds there are before a `break`.
        let is_only_count = names.is_empty() && has_break(&lines);
        let place = |expr: ast::Expr| (expr, for_.expr.1.clone());
        let ident = |name: &str| place(ast::Expr::QualifiedIdent(ast::QualifiedType { path: vec![(name.to_string(), for_.expr.1.clone())], type_args: Vec::new() }));
        let access = |expr, op| place(ast::Expr::Access(Box::new(expr), op));
        let value = |expr: Spanned<ast::Expr>| Box::new(AssignExpr::Expr(Box::new(expr)));
        let statement = |statement: Statement| (statement, for_.expr.1.clone());
        let let_ = |name: &str, given: Spanned<ast::Expr>| {
            let pattern = ast::Pattern::Name((name.to_string(), for_.expr.1.clone()), None);
            statement(Statement::Let(Box::new(ast::Let { pattern, ty: None, value: value(given), otherwise: None })))
        };
        let loop_ = |body: Vec<Spanned<Statement>>| {
            let for_ = ast::ForExpr { pattern: for_.pattern.clone(), expr: for_.expr.clone(), body: Box::new(ControlExpr::Block(ast::Block { body })), otherwise: None, is_const: false, type_name: None };
            statement(Statement::Expr(Box::new(AssignExpr::BlockExpr(Box::new(BlockExpr::For(for_)), span.clone()))))
        };
        let mut found = Vec::new();
        const COUNT: &str = "rounds";
        for name in names.iter().map(|name| &name[..]).chain(is_only_count.then_some(COUNT)) {
            let ty = if is_only_count { Ty::Prim(Prim::Int(32, true)) } else { self.compiler_variable(name).expect("it was just looked at").ty };
            let mut start: Vec<_> = names.iter().map(|name| let_(name, access(ident(name), ast::AccessOp::Share))).collect();
            if is_only_count {
                start.push(let_(COUNT, place(ast::Expr::Literal(Literal::Nat(0)))));
            }
            let push = place(ast::Expr::Member(Box::new(access(ident(ALL), ast::AccessOp::Mut)), ("push".to_string(), for_.expr.1.clone())));
            let push = place(ast::Expr::Call(Box::new(push), vec![(None, access(ident(name), ast::AccessOp::Share))]));
            let mut body = vec![statement(Statement::Expr(value(push)))];
            body.extend(lines.iter().cloned());
            let mut all = start.clone();
            all.extend([let_(ALL, place(ast::Expr::List(Vec::new()))), loop_(body), statement(Statement::Expr(value(ident(ALL))))]);
            let mut last = start;
            last.extend([loop_(lines.clone()), statement(Statement::Expr(value(ident(name))))]);
            // Whatever is wrong in these lines is found again where they are.
            let uses = self.index.take();
            let known = self.errors.len();
            let states = self.fixed_parts(&ControlExpr::Block(ast::Block { body: all }), span, None, None);
            let last = self.fixed_parts(&ControlExpr::Block(ast::Block { body: last }), span, None, Some(&ty));
            self.index = uses;
            let (Some((closure, needed)), Some((after, after_needs)), true) = (states, last, self.errors.len() == known) else { return None };
            let Some(states) = self.number(What::Call(closure, needed), span) else { return None };
            let needs = states.loops.clone();
            let states = condition(KnownValue::Fixed(Box::new(states)));
            self.lists[index].needs.extend(needs);
            self.lists[index].states.push((states, ty));
            if !is_only_count {
                let last = self.number(What::Call(after, after_needs), span)?;
                found.push((name.to_string(), KnownValue::Fixed(Box::new(last))));
            }
        }
        Some(found)
    }

    /// What is after the `in` of a `const for`. A tuple belongs to the function. Anything else is still like a function of its own, whose variables come with it, and
    /// where a `return` is.
    fn head(&mut self, items: &Spanned<ast::Expr>) -> (Source, Frame, Option<Span>) {
        // The variables that this uses say if the compiler can compute it.
        let result = self.frame.result.clone();
        let is_const = self.frame.is_const;
        let around = std::mem::replace(&mut self.frame, Frame { is_head: true, ..Frame::new(result) });
        self.outer.push(around);
        let mut found = self.source(items);
        let mut returns = None;
        if let Source::Other(value) = &mut found {
            returns = constants::returns(value);
            // Such as a `Map`, an iterator, or a type of the program
            let is_list = self.infer.element(&value.ty).is_some();
            if !value.ty.has_error() && !is_list && self.infer.open_kind(&value.ty) != Some(Kind::Any) {
                let values = std::mem::replace(value, error_expr(&items.1));
                *value = self.collected(values, &items.1);
            }
        }
        let around = self.outer.pop().expect("it was just added");
        let frame = std::mem::replace(&mut self.frame, around);
        let Source::Tuples(part, mut tuples, rounds) = found else { return (found, frame, returns) };
        let to = self.moved_in(frame);
        tuples.iter_mut().for_each(|value| constants::renumber(value, &to));
        let written = tuples.iter().map(|tuple| match &tuple.kind {
            ExprKind::Tuple(items) if !is_const => items.iter().map(|item| self.value_with(item)).collect(),
            _ => Vec::new(),
        });
        self.written = written.collect();
        tuples.iter_mut().for_each(|value| self.with_variables(value));
        (Source::Tuples(part, tuples, rounds), Frame::new(Ty::Error), None)
    }

    /// The program only gets the value of a `const let`.
    fn with_variables(&mut self, value: &mut Expr) {
        if let ExprKind::Local(id) = value.kind {
            let local = &self.frame.locals[id];
            if local.known.as_ref().map_or(false, |known| known.variable.is_some()) {
                let local = Local { origin: None, ..local.clone() };
                *value = self.value_of_variable(local, &value.span.clone());
            }
            return;
        }
        value.children_mut(&mut |child| self.with_variables(child));
    }

    /// How the compiler gets a value, if it knows all variables in it.
    fn value_with(&self, value: &Expr) -> Option<KnownValue> {
        fn variables_in(expr: &Expr, found: &mut Vec<LocalId>) -> bool {
            use ExprKind::*;
            if let Local(id) = expr.kind {
                if !found.contains(&id) {
                    found.push(id);
                }
                return true;
            }
            let mut is_simple = matches!(
                expr.kind,
                Literal(_) | Const(_) | Fixed(..) | Tuple(_) | Unary(..) | Binary(..) | Variant(..) | Record(_) | List(_) | Name(_) | OneOf(_) | Coerce(_) | Convert(_) | Func(..) | Field(..) | Access(ast::AccessOp::Share, _)
            );
            expr.children(&mut |child| is_simple &= variables_in(child, found));
            is_simple
        }
        let mut found = Vec::new();
        if !variables_in(value, &mut found) {
            return None;
        }
        if found.is_empty() {
            return Some(KnownValue::Is(value.clone()));
        }
        let known: Vec<_> = found.iter().enumerate().map(|(new, id)| Some((new, self.frame.locals[*id].known.clone()?))).collect::<Option<_>>()?;
        let locals = found.iter().map(|id| plain_local(self.frame.locals[*id].ty.clone())).collect();
        let mut to = vec![0; self.frame.locals.len()];
        found.iter().enumerate().for_each(|(new, id)| to[*id] = new);
        let mut value = value.clone();
        constants::renumber(&mut value, &to);
        let ty = value.ty.clone();
        let body = typed::Body { locals, value, ..nothing() };
        Some(KnownValue::Of(Box::new(typed::Closure { number: None, captures: Vec::new(), params: 0, result: ty, body }), known))
    }

    /// The variables of what was checked like a function of its own become those of this one. Gives their new numbers.
    fn moved_in(&mut self, frame: Frame) -> Vec<LocalId> {
        let captured: HashMap<LocalId, LocalId> = frame.captures.iter().map(|(outer, inner, _)| (*inner, *outer)).collect();
        let mut to = Vec::new();
        for (id, local) in frame.locals.into_iter().enumerate() {
            to.push(captured.get(&id).copied().unwrap_or(self.frame.locals.len()));
            if !captured.contains_key(&id) {
                self.frame.locals.push(local);
            }
        }
        to
    }

    /// What a `const for` goes through. For tuples, `zip` and `enumerate` only say what belongs together.
    fn source(&mut self, values: &Spanned<ast::Expr>) -> Source {
        if let ast::Expr::Call(callee, args) = &values.0 {
            if let ast::Expr::Member(object, (name, name_span)) = &callee.0 {
                if matches!(&name[..], "zip" | "enumerate") && self.type_receiver(object).is_none() {
                    match (self.source(object), &name[..], &args[..]) {
                        (Source::Tuples(part, tuples, rounds), "enumerate", []) => {
                            return Source::Tuples(Part::Both(Box::new(Part::Position), Box::new(part)), tuples, rounds);
                        }
                        (Source::Tuples(part, mut tuples, rounds), "zip", [(None, other)]) => match self.source(other) {
                            Source::Tuples(mut second, others, found) if found == rounds => {
                                second.shift(tuples.len());
                                tuples.extend(others);
                                return Source::Tuples(Part::Both(Box::new(part), Box::new(second)), tuples, rounds);
                            }
                            Source::Tuples(_, _, found) if found == ANY_LENGTH || rounds == ANY_LENGTH => {
                                let message = "both need the same number of values, but one of them can be any tuple";
                                return Source::Other(self.failed(message, &other.1));
                            }
                            Source::Tuples(_, _, found) => {
                                let message = format!("both need the same number of values, but the first has {}, and this one {}", rounds, found);
                                return Source::Other(self.failed(message, &other.1));
                            }
                            Source::Other(value) if value.ty.has_error() => return Source::Other(value),
                            // An ordinary list can also go with the fields.
                            Source::Other(value) if matches!(part, Part::Field(..)) => {
                                let Part::Field(ty, _) = part else { unreachable!("it was just looked at") };
                                let all = self.about_type(ty, "", &("fields".to_string(), name_span.clone()), &object.1);
                                self.checked.insert(&**object, all);
                                self.checked.insert(other, value);
                            }
                            Source::Other(value) => {
                                let message = format!("the first one is a tuple, so this has to be one too, and not {}", self.described(&value.ty));
                                return Source::Other(self.failed(message, &other.1));
                            }
                        },
                        (Source::Tuples(..), ..) => {
                            let message = format!("`{}` of a tuple needs {}", name, if name == "zip" { "another tuple, as in `a.zip(b)`" } else { "no arguments" });
                            return Source::Other(self.failed(message, name_span));
                        }
                        (Source::Other(value), ..) => drop(self.checked.insert(&**object, value)),
                    }
                }
            }
        }
        let value = self.expr(values, None);
        if let ExprKind::Variants(ty) = &value.kind {
            let variants: Vec<String> = offers::variants_of(&self.infer, ty).into_iter().map(|(name, _)| name).collect();
            return match ty {
                Ty::Param(_) => Source::Other(value),
                ty => {
                    let rounds = variants.len();
                    Source::Tuples(Part::Variant(ty.clone(), variants), Vec::new(), rounds)
                }
            };
        }
        if let ExprKind::Fields(ty) = &value.kind {
            let fields = offers::parts_of(&self.infer, ty);
            return match ty {
                Ty::Param(_) => Source::Other(value),
                ty => Source::Tuples(Part::Field(ty.clone(), fields.clone()), Vec::new(), fields.len()),
            };
        }
        let is_tuple = matches!(self.infer.shallow(&value.ty).unheld(), Ty::Tuple(_));
        let value = if value.ty.has_error() || is_tuple { value } else { self.matched(value) };
        match self.infer.shallow(&value.ty).unheld() {
            Ty::Tuple(items) => {
                let rounds = items.len();
                Source::Tuples(Part::Of(0), vec![value], rounds)
            }
            Ty::Param(param) if self.infer.generics[param.index].tuple().is_some() => Source::Tuples(Part::Of(0), vec![value], ANY_LENGTH),
            _ => Source::Other(value),
        }
    }

    /// All items of something as a `Vec`.
    fn collected(&mut self, values: Expr, span: &Span) -> Expr {
        // These names cannot be written in a program.
        const ALL: &str = "all items";
        const ITEM: &str = "this item";
        const PARTS: [&str; 2] = ["this key", "this value"];
        let place = |expr: ast::Expr| (expr, span.clone());
        let name = |name: &str| place(ast::Expr::QualifiedIdent(ast::QualifiedType { path: vec![(name.to_string(), span.clone())], type_args: Vec::new() }));
        let access = |expr, op| place(ast::Expr::Access(Box::new(expr), op));
        let pattern = |name: &str| ast::Pattern::Name((name.to_string(), span.clone()), None);
        let (pattern, item) = match self.prelude_type(&values.ty, "Map") {
            Some(_) => (
                ast::Pattern::Tuple(PARTS.map(pattern).to_vec(), span.clone()),
                place(ast::Expr::Tuple(PARTS.map(|part| access(name(part), ast::AccessOp::Share)).to_vec())),
            ),
            None => (pattern(ITEM), access(name(ITEM), ast::AccessOp::Share)),
        };
        let push = place(ast::Expr::Member(Box::new(access(name(ALL), ast::AccessOp::Mut)), ("push".to_string(), span.clone())));
        let push = place(ast::Expr::Call(Box::new(push), vec![(None, item)]));
        let for_ = ast::ForExpr {
            pattern,
            expr: Box::new(name(ITEM)),
            body: Box::new(ControlExpr::Expr(Box::new(push))),
            otherwise: None,
            is_const: false,
            type_name: None,
        };
        let Some(vec) = self.env.vec else { return error_expr(span) };
        let ty = Ty::Named(vec, vec![self.infer.fresh_any()]);
        // Nobody wrote this.
        let index = self.index.take();
        let before = self.errors.len();
        let value = self.scoped(|checker| {
            let all = checker.declare(ALL.to_string(), ty.clone());
            let loop_ = checker.loop_(Want::Nothing, None, false, span, |checker| checker.for_over(&for_, values, span));
            let nothing = Expr { kind: ExprKind::List(Vec::new()), ty: ty.clone(), span: span.clone() };
            let start = unit_expr(ExprKind::Let(all, Box::new(nothing)), span);
            let all = Expr { kind: ExprKind::Local(all), ty: ty.clone(), span: span.clone() };
            Expr { kind: ExprKind::Block(vec![start, loop_, all]), ty: ty.clone(), span: span.clone() }
        });
        self.index = index;
        if self.errors.len() > before { error_expr(span) } else { value }
    }

    /// A `const for` in something that is written once for all tuples. The body is checked once, with a type parameter for the type of the value.
    fn any_round(&mut self, for_: &ast::ForExpr, part: Part, tuples: Vec<Expr>, span: &Span) -> Expr {
        let place = for_.pattern.span().clone();
        let start = tuples[0].span.clone();
        let Ty::Param(whole) = self.infer.shallow(&tuples[0].ty).unheld().clone() else { unreachable!("it is any tuple") };
        let param = self.infer.generics[whole.index].clone();
        let mut changed = Vec::new();
        changed_names(&const_lines(&for_.body), &mut changed);
        if let Some(name) = changed.iter().find(|name| self.compiler_variable(name).is_some()) {
            let message = format!("this goes through any tuple, and the compiler does not know yet how many rounds there are. So `{}` cannot change in here. Use a variable of the program", name);
            return self.failed(message, for_.pattern.span());
        }
        let is_whole = |ty: &Ty| matches!(self.infer.shallow(ty).unheld(), Ty::Param(other) if other.index == whole.index);
        if let Some(other) = tuples.iter().find(|value| !is_whole(&value.ty)) {
            let place = other.span.clone();
            return self.failed("these are the values of two variants, which can be different ones", &place);
        }
        let advice = match &tuples[..] {
            [value] if permissions::Path::of(value).is_some() => format!(". To change what is in `{0}`, loop over `{0}.mut`", self.shown_place(value)),
            _ => String::new(),
        };
        let mut items = Vec::new();
        let mut values = Vec::new();
        for value in tuples {
            if let ExprKind::Access(ast::AccessOp::Give, _) = &value.kind {
                let message = "the values of any tuple cannot be moved out one after another yet. Leave out the `.give`, and write `.share` after a value that has to be your own";
                return self.failed(message, &value.span);
            }
            let is_mut = matches!(&value.kind, ExprKind::Access(ast::AccessOp::Mut, _));
            let is_place = is_mut || permissions::Path::of(&value).is_some();
            values.push(match value.kind {
                ExprKind::Access(ast::AccessOp::Mut, inner) => (*inner, true),
                _ if is_place => (value, false),
                _ => {
                    let id = self.declare(String::new(), value.ty.clone());
                    self.frame.locals[id].name = "what this loop goes through".to_string();
                    let local = Expr { kind: ExprKind::Local(id), ty: value.ty.clone(), span: value.span.clone() };
                    items.push(unit_expr(ExprKind::Let(id, Box::new(value)), &start));
                    (local, false)
                }
            });
        }
        let shown = match &for_.pattern {
            ast::Pattern::Name((name, _), None) => name.clone(),
            _ => "value".to_string(),
        };
        let name: std::sync::Arc<str> = offers::part_name(&shown).into();
        let part_param = Param { index: self.infer.generics.len(), name: name.clone(), is_function: false, can_borrow: false };
        let bound = param.tuple().cloned().unwrap_or_default();
        self.infer.generics.to_mut().push(GenericParam { name, bound, parts: None, ..param });
        let ty = Ty::Param(part_param.clone());
        let whole = Ty::Param(whole);
        let loop_ = self.scoped(|checker| {
            // It stands for the position, and nobody can name it.
            let field = checker.declare(String::new(), offers::field_type(checker.env, &whole));
            checker.frame.locals[field].part = Some(part_param);
            let mut body = Vec::new();
            let first = checker.frame.locals.len();
            checker.frame.scopes.push(HashMap::new());
            checker.bind_any(&for_.pattern, &part, &values, field, &ty, &mut body);
            checker.mark_items(first, &advice);
            body.push(checker.with_type_name(&for_.type_name, Some(ty.clone()), |checker| checker.round(&for_.body, span)));
            checker.frame.scopes.pop();
            let body = unit_expr(ExprKind::Block(body), span);
            let body = unit_expr(ExprKind::PerField { field, part: ty.clone(), body: Box::new(body) }, span);
            let Some(vec) = checker.env.vec else { return error_expr(span) };
            let all = Ty::Named(vec, vec![offers::field_type(checker.env, &whole)]);
            let all = Expr { kind: ExprKind::Fields(whole.clone()), ty: all, span: place.clone() };
            unit_expr(ExprKind::For(field, Box::new(all), Box::new(body)), span)
        });
        items.push(loop_);
        unit_expr(ExprKind::Block(items), span)
    }

    fn bind_any(&mut self, pattern: &ast::Pattern, part: &Part, values: &[(Expr, bool)], field: LocalId, ty: &Ty, start: &mut Vec<Expr>) {
        let span = pattern.span().clone();
        let expr = |kind, ty: &Ty| Expr { kind, ty: ty.clone(), span: span.clone() };
        let field_ty = self.frame.locals[field].ty.clone();
        let index = Box::new(expr(ExprKind::Local(field), &field_ty));
        let value = match part {
            Part::Both(a, b) => {
                let Some((first, second)) = self.both(pattern) else { return };
                self.bind_any(first, a, values, field, ty, start);
                return self.bind_any(second, b, values, field, ty, start);
            }
            Part::Of(tuple) => {
                let (tuple, is_mut) = &values[*tuple];
                let value = expr(ExprKind::Index(Box::new(tuple.clone()), index), ty);
                if *is_mut { expr(ExprKind::Access(ast::AccessOp::Mut, Box::new(value)), ty) } else { value }
            }
            Part::Position => expr(ExprKind::Field(index, "position".to_string()), &Ty::Prim(Prim::Int(32, true))),
            Part::Field(..) | Part::Variant(..) => unreachable!("those are of a type that is known"),
        };
        if let ast::Pattern::Name((name, name_span), None) = pattern {
            if name != "_" && !name.starts_with(char::is_uppercase) {
                if self.frame.scopes.last().map_or(false, |scope| scope.contains_key(name)) {
                    self.error(format!("`{}` is already used in this pattern", name), &span);
                }
                let id = self.declare(name.clone(), value.ty.clone());
                self.declared(id, name_span);
                return start.push(unit_expr(ExprKind::Let(id, Box::new(value)), &span));
            }
        }
        let found = self.irrefutable(pattern, &value.ty);
        start.push(unit_expr(ExprKind::Destructure(found, Box::new(value), None), &span));
    }

    /// The patterns for two things that a loop goes through at the same time.
    fn both<'p>(&mut self, pattern: &'p ast::Pattern) -> Option<(&'p ast::Pattern, &'p ast::Pattern)> {
        match pattern {
            ast::Pattern::Tuple(items, _) if items.len() == 2 => Some((&items[0], &items[1])),
            ast::Pattern::Name((name, _), None) if name == "_" => Some((pattern, pattern)),
            _ => {
                self.error("this goes through two things at the same time, so write `const for (a, b) in ...`", pattern.span());
                None
            }
        }
    }

    /// A `const for` over tuples, with the body for each value.
    fn const_rounds(&mut self, for_: &ast::ForExpr, part: Part, tuples: Vec<Expr>, rounds: usize, span: &Span) -> Expr {
        if rounds == 0 && self.in_variants > 0 {
            // That is so for some of the variants.
            return unit_expr(ExprKind::Block(Vec::new()), span);
        }
        if rounds == 0 {
            return self.failed("there is nothing in this tuple, so nothing would happen", &for_.expr.1);
        }
        let advice = self.how_to_change_parts(&tuples);
        let types = self.types_of(&tuples);
        let mut patterns: Vec<Vec<Pattern>> = tuples.iter().map(|_| Vec::new()).collect();
        // The variables of all rounds, and what comes before their bodies
        let mut starts = Vec::new();
        for round in 0..rounds {
            self.frame.scopes.push(HashMap::new());
            let (first, before) = (self.frame.locals.len(), self.errors.len());
            let mut start = Vec::new();
            self.bind_part(&for_.pattern, &part, round, &types, &tuples, &mut patterns, &mut start);
            self.mark_items(first, &advice);
            let scope = self.frame.scopes.pop().expect("it was just added");
            starts.push((scope, start, first..self.frame.locals.len()));
            // They all have the same mistake.
            if self.errors.len() > before {
                return error_expr(span);
            }
        }
        let mut items = taken_apart_first(&self.infer, tuples, patterns, for_.pattern.span());
        let guards = self.guards.len();
        for (round, (scope, mut start, variables)) in starts.into_iter().enumerate() {
            let note = Note::new(format!("this is {} in round {}", part.shown(round, &types, self), round + 1), for_.pattern.span().clone());
            let before = self.errors.len();
            self.frame.scopes.push(scope);
            let ty = part.type_in(round, &types);
            let is_variant = matches!(part, Part::Variant(..));
            let guards = self.guards.len();
            self.in_variants += is_variant as usize;
            let body = self.with_type_name(&for_.type_name, ty, |checker| checker.noted(note, |checker| checker.round(&for_.body, span)));
            self.in_variants -= is_variant as usize;
            self.frame.scopes.pop();
            self.belong_to(variables, &body);
            self.left.iter_mut().for_each(|left| left.scopes.truncate(self.frame.scopes.len()));
            self.come_together(Leaves::Round, guards);
            // Most of what is known about a field is written where it is needed.
            start.retain(|item| match &item.kind {
                ExprKind::Let(id, _) if self.frame.locals[*id].known.is_some() => offers::is_used(&body, *id),
                _ => true,
            });
            start.push(body);
            items.push(unit_expr(ExprKind::Block(start), span));
            if self.errors.len() > before {
                break;
            }
        }
        self.come_together(Leaves::Loop, guards);
        unit_expr(ExprKind::Block(items), span)
    }

    /// The variables of one round.
    #[allow(clippy::too_many_arguments)]
    fn bind_part(
        &mut self,
        pattern: &ast::Pattern,
        part: &Part,
        round: usize,
        types: &[Vec<Ty>],
        tuples: &[Expr],
        patterns: &mut [Vec<Pattern>],
        start: &mut Vec<Expr>,
    ) {
        let span = pattern.span().clone();
        match part {
            Part::Both(a, b) => {
                let Some((first, second)) = self.both(pattern) else { return };
                self.bind_part(first, a, round, types, tuples, patterns, start);
                self.bind_part(second, b, round, types, tuples, patterns, start);
            }
            Part::Position | Part::Field(..) | Part::Variant(..) => {
                let first = self.frame.locals.len();
                let value = match part {
                    Part::Field(ty, fields) => offers::field_value(self.env, ty, round, &fields[round].0, &span),
                    Part::Variant(ty, variants) => offers::variant_value(self.env, ty, round, &variants[round], &span),
                    _ => Expr { kind: ExprKind::Literal(Literal::Nat(round as u64)), ty: Ty::Prim(Prim::Int(32, true)), span: span.clone() },
                };
                let found = self.irrefutable(pattern, &value.ty);
                self.know(first, KnownValue::Is(value.clone()), &found);
                start.push(match found {
                    Pattern::Bind(id) => unit_expr(ExprKind::Let(id, Box::new(value)), &span),
                    found => unit_expr(ExprKind::Destructure(found, Box::new(value), None), &span),
                });
            }
            Part::Of(tuple) => {
                let first = self.frame.locals.len();
                let found = self.irrefutable(pattern, &types[*tuple][round]);
                let whole = &tuples[*tuple];
                match (&whole.kind, self.written.get(*tuple).and_then(|items| items.get(round)).cloned().flatten()) {
                    (ExprKind::Tuple(_), Some(value)) => self.know(first, value, &found),
                    (ExprKind::Const(_) | ExprKind::Fixed(..), _) => {
                        let mut all = vec![Pattern::Any; types[*tuple].len()];
                        all[round] = found.clone();
                        self.know(first, KnownValue::Is(whole.clone()), &Pattern::Tuple(all));
                    }
                    _ => {}
                }
                let value = if let ExprKind::Tuple(items) = &whole.kind { &items[round] } else { whole };
                if !self.is_new(value) {
                    return patterns[*tuple].push(found);
                }
                // The round owns it, so that a `Cleanup` happens when it ends.
                let ty = types[*tuple][round].clone();
                let id = self.frame.locals.len();
                self.frame.locals.push(Local { name: "this value".to_string(), ..plain_local(ty.clone()) });
                patterns[*tuple].push(Pattern::Bind(id));
                let value = Expr { kind: ExprKind::Local(id), ty: ty.clone(), span: span.clone() };
                let value = Expr { kind: ExprKind::Access(ast::AccessOp::Give, Box::new(value)), ty, span: span.clone() };
                start.push(unit_expr(ExprKind::Destructure(found, Box::new(value), None), &span));
            }
        }
    }

    /// Whether nothing else has this value.
    fn is_new(&self, value: &Expr) -> bool {
        let is_lent = matches!(value.kind, ExprKind::Access(ast::AccessOp::Mut | ast::AccessOp::Ref, _)) || self.gives_mut(value) || self.gives_ref(value);
        let is_known = matches!(value.kind, ExprKind::Const(_) | ExprKind::Fixed(..)) || constants::is_closed(value);
        !is_lent && !is_known && permissions::Path::of(value).is_none() && !matches!(self.infer.shallow(&value.ty), Ty::Held(..))
    }

    /// A pattern that has to fit every value.
    fn irrefutable(&mut self, pattern: &ast::Pattern, ty: &Ty) -> Pattern {
        let before = self.errors.len();
        let found = self.pattern(pattern, ty);
        self.nothing_gathered();
        if self.errors.len() == before && !patterns::missing(self.env, std::slice::from_ref(&found)).is_empty() {
            self.error("this only fits some values. Use a `match` in the loop", pattern.span());
        }
        found
    }

    /// The compiler knows the variables since `first`, which this pattern takes from the value.
    fn know(&mut self, first: LocalId, value: KnownValue, pattern: &Pattern) {
        for id in first..self.frame.locals.len() {
            if permissions::binds(pattern, id) {
                self.frame.locals[id].known = Some(Box::new(Known { value: value.clone(), pattern: pattern.clone(), id, variable: None }));
            }
        }
    }

    /// The loops whose items are needed, also for the lists of other loops.
    fn loops_for(&self, found: Items) -> BTreeSet<usize> {
        let loops: BTreeSet<usize> = found.into_keys().map(|(index, _)| index).filter(|index| *index != VARIANT).collect();
        let needs: Vec<usize> = loops.iter().flat_map(|index| self.lists[*index].needs.iter().copied()).collect();
        loops.into_iter().chain(needs).collect()
    }

    /// How the compiler gets a value that it knows, before a pattern takes it apart. `ty` is its type.
    fn value_of(&self, known: &Known, ty: &Ty, items: &Items, span: &Span) -> Expr {
        let local = |(id, ty): &(LocalId, Ty)| Expr { kind: ExprKind::Local(*id), ty: ty.clone(), span: span.clone() };
        let shared = |value: Expr| Expr { ty: value.ty.clone(), span: span.clone(), kind: ExprKind::Access(ast::AccessOp::Share, Box::new(value)) };
        match &known.value {
            KnownValue::Is(value) => value.clone(),
            KnownValue::Item(index) => shared(local(&items[&(*index, None)])),
            KnownValue::State(index, state) => shared(local(&items[&(*index, Some(*state))])),
            KnownValue::Variant(part) => shared(local(&items[&(VARIANT, Some(part.index))])),
            KnownValue::Outside(_) => unreachable!("this is only there in a `const`"),
            KnownValue::Of(closure, known) => called_here(self.with_known((**closure).clone(), known, items, span), span),
            KnownValue::Fixed(value) => {
                let variants = |items: &Items| value.variants.iter().map(|part| local(&items[&(VARIANT, Some(*part))])).collect();
                let whole = |items: &Items| Expr { kind: ExprKind::Fixed(value.number, variants(items)), ty: value.whole.clone(), span: span.clone() };
                if value.loops.is_empty() && !value.is_guarded {
                    return whole(items);
                }
                let mut closure = typed::Closure { number: None, captures: Vec::new(), params: 0, result: ty.clone(), body: nothing() };
                let mut needed = Items::new();
                needed_items(known, &mut needed);
                let inside = capture_items(&mut closure, &needed, items, span);
                let mut found = whole(&inside);
                for index in &value.loops {
                    let ty = self.infer.element(&found.ty).unwrap_or(Ty::Error);
                    let kind = ExprKind::Index(Box::new(found), Box::new(local(&inside[&(*index, Some(POSITION))])));
                    found = Expr { kind, ty, span: span.clone() };
                }
                closure.body.value = shared(found);
                if value.is_guarded {
                    let id = closure.body.locals.len();
                    closure.body.locals.push(plain_local(ty.clone()));
                    let value = std::mem::replace(&mut closure.body.value, error_expr(span));
                    closure.body.value = self.without_guards(value, id, ty, span);
                }
                called_here(closure, span)
            }
        }
    }

    /// The same after the pattern.
    fn part_of_value(&self, known: &Known, ty: &Ty, items: &Items, span: &Span) -> Expr {
        if let Pattern::Bind(_) = known.pattern {
            return self.value_of(known, ty, items, span);
        }
        let value = Expr { kind: ExprKind::Local(0), ty: ty.clone(), span: span.clone() };
        let value = Expr { kind: ExprKind::Access(ast::AccessOp::Share, Box::new(value)), ty: ty.clone(), span: span.clone() };
        let body = typed::Body { locals: vec![plain_local(ty.clone())], value, ..nothing() };
        let closure = typed::Closure { number: None, captures: Vec::new(), params: 0, result: ty.clone(), body };
        called_here(self.with_known(closure, &[(0, Box::new(known.clone()))], items, span), span)
    }

    /// `value` if the compiler gets there, and `otherwise` if not.
    fn guarded(&self, guards: &[Guard], items: &Items, value: Expr, otherwise: &Expr, span: &Span) -> Expr {
        guards.iter().rev().fold(value, |value, (condition, expected)| {
            let asked = self.value_of(condition, &Ty::Prim(Prim::Bool), items, span);
            let ty = value.ty.clone();
            let (yes, no) = if *expected { (value, otherwise.clone()) } else { (otherwise.clone(), value) };
            Expr { kind: ExprKind::If(Box::new(asked), Box::new(yes), Some(Box::new(no))), ty, span: span.clone() }
        })
    }

    /// A function without parameters that first makes the variables which it needs. `items` has those that are the item of a loop.
    fn with_known(&self, mut closure: typed::Closure, known: &[(LocalId, Box<Known>)], items: &Items, span: &Span) -> typed::Closure {
        let mut needed = Items::new();
        known.iter().for_each(|(_, known)| needed_items(known, &mut needed));
        let inside = capture_items(&mut closure, &needed, items, span);
        let mut start = Vec::new();
        for (inner, known) in known {
            let local = &mut closure.body.locals[*inner];
            (local.is_param, local.is_captured) = (false, false);
            let value = self.value_of(known, &type_before(known, &local.ty), &inside, span);
            let pattern = constants::rebind(&known.pattern, &|id| if id == known.id { Pattern::Bind(*inner) } else { Pattern::Any });
            start.push(match pattern {
                Pattern::Bind(id) => unit_expr(ExprKind::Let(id, Box::new(value)), span),
                pattern => unit_expr(ExprKind::Destructure(pattern, Box::new(value), None), span),
            });
        }
        if !start.is_empty() {
            let value = std::mem::replace(&mut closure.body.value, error_expr(span));
            let ty = value.ty.clone();
            start.push(value);
            closure.body.value = Expr { kind: ExprKind::Block(start), ty, span: span.clone() };
        }
        closure
    }

    /// What to compute, for these items of loops. In a `const if`, it is `Some(value)`, or `None` if the compiler does not get there. So a `const panic(...)` only stops
    /// it in the branch that counts.
    fn with_guards(&self, part: &Computed, items: &Items, span: &Span) -> typed::Closure {
        let mut whole = typed::Closure { number: None, captures: Vec::new(), params: 0, result: Ty::unit(), body: nothing() };
        let mut needed = Items::new();
        part.what.each_known(&mut |known| needed_items(known, &mut needed));
        part.guards.iter().for_each(|(guard, _)| needed_items(guard, &mut needed));
        let inside = capture_items(&mut whole, &needed, items, span);
        let value = match &part.what {
            What::Call(closure, known) => called_here(self.with_known(closure.clone(), known, &inside, span), span),
            What::Choice(all, ty) => {
                let [condition, yes, no] = &**all;
                let asked = self.value_of(condition, &Ty::Prim(Prim::Bool), &inside, span);
                let (yes, no) = (self.part_of_value(yes, ty, &inside, span), self.part_of_value(no, ty, &inside, span));
                Expr { kind: ExprKind::If(Box::new(asked), Box::new(yes), Some(Box::new(no))), ty: ty.clone(), span: span.clone() }
            }
        };
        if part.guards.is_empty() {
            (whole.body.value, whole.result) = (value, part.what.ty());
            return whole;
        }
        let Some(option) = self.env.prelude_type("Option") else { return whole };
        let ty = Ty::Named(option, vec![value.ty.clone()]);
        let variant = |name: &str, values: Vec<Expr>| Expr { kind: ExprKind::Variant(self.option_variant(name), values), ty: ty.clone(), span: span.clone() };
        let found = variant("Some", vec![value]);
        whole.body.value = self.guarded(&part.guards, &inside, found, &variant("None", Vec::new()), span);
        whole.result = ty;
        whole
    }

    fn option_variant(&self, name: &str) -> usize {
        let variants = self.env.prelude_type("Option").and_then(|id| self.env.variants(id)).unwrap_or_default();
        variants.iter().position(|variant| variant.name == name).unwrap_or_default()
    }

    /// Stops the program where it never gets.
    fn never(&self, message: &str, span: &Span) -> Expr {
        let Some(Symbol::Func(panic)) = self.env.lookup(PRELUDE, "panic") else { return error_expr(span) };
        let message = Expr { kind: ExprKind::Literal(Literal::Str(message.to_string())), ty: Ty::Prim(Prim::String), span: span.clone() };
        Expr { kind: ExprKind::Call(Callee::Func(panic, Vec::new()), vec![(0, message)]), ty: Ty::Never, span: span.clone() }
    }

    /// The value in the `Some`, which is there wherever the program uses it.
    fn without_guards(&self, value: Expr, id: LocalId, ty: &Ty, span: &Span) -> Expr {
        let Some(option) = self.env.prelude_type("Option") else { return error_expr(span) };
        let found = Expr { kind: ExprKind::Local(id), ty: ty.clone(), span: span.clone() };
        let never = self.never("this branch is never used", span);
        let some = Pattern::Variant { of: Cases::Enum(option), index: self.option_variant("Some"), values: vec![Pattern::Bind(id)] };
        Expr { kind: ExprKind::Match(Box::new(value), vec![(some, found), (Pattern::Any, never)]), ty: ty.clone(), span: span.clone() }
    }

    /// A value that the compiler computes with some variables that it knows. If one is an item of a list, there is a value for each item, in a constant
    /// that the program reads. For two loops in each other, it is this, read at `[position of x][position of y]`:
    ///
    ///     let all = []
    ///     let list = the first list
    ///     for x in list:
    ///         all.mut.push(the same for the next loop, whose list can use `x`)
    ///     all
    ///
    /// `items` has the variables for the loops that are around this.
    fn table(&self, part: &Computed, loops: &[usize], items: &mut Items, locals: &mut Vec<Local>, span: &Span) -> Expr {
        let Some((index, inner)) = loops.split_first() else { return called_here(self.with_guards(part, items, span), span) };
        let (Some(vec), Some(push)) = (self.env.vec, self.env.vec.and_then(|vec| self.env.methods.get(&(Head::Named(vec), "push".to_string())))) else {
            return error_expr(span);
        };
        let ConstList { list, known: needed, item, states, guards, .. } = &self.lists[*index];
        let mut declare = |ty: &Ty| {
            locals.push(plain_local(ty.clone()));
            locals.len() - 1
        };
        let local = |id: LocalId, ty: &Ty| Box::new(Expr { kind: ExprKind::Local(id), ty: ty.clone(), span: span.clone() });
        let nothing = |ty: &Ty| Expr { kind: ExprKind::List(Vec::new()), ty: ty.clone(), span: span.clone() };
        let i32_ = Ty::Prim(Prim::Int(32, true));
        let number = |value: u64| Box::new(Expr { kind: ExprKind::Literal(Literal::Nat(value)), ty: Ty::Prim(Prim::Int(32, true)), span: span.clone() });
        let (source, each) = (declare(&list.result), declare(item));
        // If the compiler does not get to the loop, there is nothing to go through.
        let value = called_here(self.with_known(list.clone(), needed, items, span), span);
        let is_list = self.env.vec.map_or(false, |vec| matches!(&list.result, Ty::Named(id, _) if *id == vec));
        let value = if is_list { self.guarded(guards, items, value, &nothing(&list.result), span) } else { value };
        let mut start = vec![unit_expr(ExprKind::Let(source, Box::new(value)), span)];
        let mut body = Vec::new();
        let mut counted = None;
        let at = declare(&i32_);
        start.push(unit_expr(ExprKind::Let(at, number(0)), span));
        items.insert((*index, Some(POSITION)), (at, i32_.clone()));
        if !states.is_empty() {
            for (state, (known, ty)) in states.iter().enumerate() {
                let all_ty = Ty::Named(vec, vec![ty.clone()]);
                let (all, one) = (declare(&all_ty), declare(ty));
                counted = Some((at, all, all_ty.clone()));
                let value = self.guarded(guards, items, self.value_of(known, &all_ty, items, span), &nothing(&all_ty), span);
                start.push(unit_expr(ExprKind::Let(all, Box::new(value)), span));
                let value = Expr { kind: ExprKind::Index(local(all, &all_ty), local(at, &i32_)), ty: ty.clone(), span: span.clone() };
                let value = Expr { kind: ExprKind::Access(ast::AccessOp::Share, Box::new(value)), ty: ty.clone(), span: span.clone() };
                body.push(unit_expr(ExprKind::Let(one, Box::new(value)), span));
                items.insert((*index, Some(state)), (one, ty.clone()));
            }
        }
        items.insert((*index, None), (each, item.clone()));
        let value = self.table(part, inner, items, locals, span);
        let ty = Ty::Named(vec, vec![value.ty.clone()]);
        locals.push(plain_local(ty.clone()));
        let all = locals.len() - 1;
        let changed = Expr { kind: ExprKind::Access(ast::AccessOp::Mut, local(all, &ty)), ty: ty.clone(), span: span.clone() };
        let push = ExprKind::Call(Callee::Func(*push, vec![value.ty.clone()]), vec![(0, changed), (1, value)]);
        body.push(unit_expr(push, span));
        let next = Expr { kind: ExprKind::Binary(local(at, &i32_), BinaryOp::Add, number(1)), ty: i32_.clone(), span: span.clone() };
        body.push(unit_expr(ExprKind::Assign(local(at, &i32_), Box::new(next)), span));
        let mut body = unit_expr(ExprKind::Block(body), span);
        // The compiler does not get to the rounds after a `break`.
        if let (Some((at, states, states_ty)), Some(len)) = (counted, self.env.methods.get(&(Head::Named(vec), "len".to_string()))) {
            let Ty::Named(_, args) = &states_ty else { unreachable!("it is a `Vec`") };
            let len = Expr { kind: ExprKind::Call(Callee::Func(*len, args.clone()), vec![(0, *local(states, &states_ty))]), ty: i32_.clone(), span: span.clone() };
            let is_there = Expr { kind: ExprKind::Binary(local(at, &i32_), BinaryOp::Less, Box::new(len)), ty: Ty::Prim(Prim::Bool), span: span.clone() };
            body = unit_expr(ExprKind::If(Box::new(is_there), Box::new(body), None), span);
        }
        let mut found = vec![unit_expr(ExprKind::Let(all, Box::new(nothing(&ty))), span)];
        found.extend(start);
        found.push(unit_expr(ExprKind::For(each, local(source, &list.result), Box::new(body)), span));
        found.push(Expr { kind: ExprKind::Access(ast::AccessOp::Give, local(all, &ty)), ty: ty.clone(), span: span.clone() });
        Expr { kind: ExprKind::Block(found), ty, span: span.clone() }
    }

    /// How to write a loop so that it changes what it goes through, or nothing if that is not possible.
    fn how_to_change(&mut self, values: &Expr) -> String {
        if let ExprKind::Call(Callee::Func(id, _), args) = &values.kind {
            let name = self.env.func(*id).name.rsplit('.').next().unwrap_or_default();
            if let ("values", [(_, map)]) = (name, &args[..]) {
                let map = permissions::unconverted(map);
                if self.prelude_type(&map.ty, "Map").is_some() && permissions::Path::of(map).is_some() {
                    return format!(". To change the values, loop over `{}.mut.valuesMut()`", self.shown_place(map));
                }
            }
        }
        if self.infer.facts(&values.ty).named.iter().any(|(id, ..)| self.env.prelude_type("Range") == Some(*id)) {
            return ". A loop over a `range` always goes on with the next number, but `while` does not".to_string();
        }
        let can_change = permissions::Path::of(values).is_some()
            && !values.ty.has_error()
            && (self.infer.element(&values.ty).is_some()
                || self.prelude_type(&values.ty, "Map").is_some()
                || self.implements("CollectionMut", &values.ty).is_some());
        match can_change {
            true => format!(". To change what is in `{0}`, loop over `{0}.mut`", self.shown_place(values)),
            false => String::new(),
        }
    }

    /// What to say if somebody changes a copy of this and nothing else happens. `None` if it is not a variable, or a part of one.
    fn original(&self, value: &Expr) -> Option<String> {
        let value = permissions::unconverted(value);
        permissions::Path::of(value)?;
        Some(format!(". This is a copy of `{}`. Write `.mut` after that to change the original", self.shown_place(value)))
    }

    /// Variables since `first` are items of a loop, or parts of what a `match` takes apart.
    fn mark_items(&mut self, first: LocalId, item: &str) {
        self.frame.locals[first..].iter_mut().filter(|local| !local.name.is_empty()).for_each(|local| local.item = Some(item.to_string()));
    }

    /// Declares what a loop gives a value to. A pattern takes it apart at the start of the body.
    fn loop_body(
        &mut self,
        for_: &ast::ForExpr,
        ty: Ty,
        op: Option<ast::AccessOp>,
        span: &Span,
    ) -> (LocalId, Expr) {
        let (first, item) = (self.frame.locals.len(), std::mem::take(&mut self.item));
        let round = self.known_loop.take();
        if let ast::Pattern::Name((name, name_span), None) = &for_.pattern {
            let id = self.declare(name.clone(), ty);
            self.declared(id, name_span);
            self.mark_items(first, &item);
            if let Some(round) = round {
                self.know(first, KnownValue::Item(round), &Pattern::Bind(id));
            }
            return (id, self.loop_rest_with(for_, first, span));
        }
        let id = self.declare(String::new(), ty.clone());
        let place = for_.pattern.span();
        let value = Expr { kind: ExprKind::Local(id), ty: ty.clone(), span: place.clone() };
        let value = match op {
            Some(op) => Expr { kind: ExprKind::Access(op, Box::new(value)), ty, span: place.clone() },
            None => value,
        };
        let take_apart = self.destructure(&for_.pattern, value, None, place);
        self.mark_items(first, &item);
        if let (Some(round), ExprKind::Destructure(pattern, ..)) = (round, &take_apart.kind) {
            self.know(first, KnownValue::Item(round), &pattern.clone());
        }
        let body = self.loop_rest_with(for_, first, span);
        (id, unit_expr(ExprKind::Block(vec![take_apart, body]), span))
    }

    /// The body, which the variables since `first` belong to.
    fn loop_rest_with(&mut self, for_: &ast::ForExpr, first: LocalId, span: &Span) -> Expr {
        let variables = first..self.frame.locals.len();
        let body = self.loop_rest(for_, first, span);
        self.belong_to(variables, &body);
        body
    }

    /// These variables of a loop can only be seen in its body, wherever they get their values.
    fn belong_to(&mut self, variables: std::ops::Range<LocalId>, body: &Expr) {
        self.frame.locals[variables].iter_mut().for_each(|local| local.body = Some(text_of(body)));
    }

    /// How a type implements `Iterate` or `Collection` of the prelude, if loops over it are not built in.
    fn loops_with(&mut self, name: &str, ty: &Ty) -> Option<(TraitRef, Implementation)> {
        let is_built_in = self.infer.element(ty).is_some()
            || self.infer.facts(ty).named.iter().any(|(id, ..)| self.env.prelude_type("Range") == Some(*id));
        if is_built_in { None } else { self.implements(name, ty) }
    }

    /// How a type implements a trait of the prelude, with any arguments.
    fn implements(&mut self, name: &str, ty: &Ty) -> Option<(TraitRef, Implementation)> {
        let id = self.env.prelude_trait(name)?;
        let args = self.env.trait_(id).generics.iter().skip(1).map(|_| self.infer.fresh_any()).collect();
        let trait_ = TraitRef { id, args };
        if ty.has_error() || self.infer.open_kind(ty).is_some() {
            return None;
        }
        let way = self.infer.implementation(ty, &trait_).ok()?;
        Some((trait_, way))
    }

    /// A loop over `values.give` is one over the iterator `values.give.taken()`.
    fn for_taken(
        &mut self,
        for_: &ast::ForExpr,
        values: Expr,
        trait_: TraitRef,
        way: Implementation,
        span: &Span,
    ) -> Expr {
        let (ty, start) = (values.ty.clone(), values.span.clone());
        let name = ("taken".to_string(), start.clone());
        let taken = self.call_method(Method::Trait(trait_, way), &ty, Some(values), &name, &[], &start, None);
        if taken.ty.has_error() {
            return error_expr(span);
        }
        match self.implements("Iterate", &taken.ty) {
            Some((trait_, way)) => self.for_next(for_, taken, trait_, way, span),
            None => {
                let message = format!(
                    "`taken` of `{}` gives a `{}`, which does not implement `Iterate`",
                    self.show(&ty),
                    self.show(&taken.ty)
                );
                self.failed(message, &start)
            }
        }
    }

    /// A loop over a collection of the program goes from place to place:
    ///
    ///     let collection = values
    ///     let place = None
    ///     let more = true
    ///     while more:
    ///         place = collection.nextPlace(place.give)
    ///         match place:
    ///         | Some(here) =>
    ///             let x = collection.itemAt(here)
    ///             body
    ///         | None => more = false
    ///
    /// With `values.mut`, it is `collection.mut.changeAt(here)`.
    fn for_places(
        &mut self,
        for_: &ast::ForExpr,
        values: Expr,
        trait_: TraitRef,
        way: Implementation,
        span: &Span,
    ) -> Expr {
        const WHOLE: &str = "what this loop goes through";
        const PLACE: &str = "the place of this loop";
        const HERE: &str = "the place of this element";
        let start = values.span.clone();
        let ty = values.ty.clone();
        let is_mut = matches!(values.kind, ExprKind::Access(ast::AccessOp::Mut, _));
        if let ExprKind::Access(ast::AccessOp::Give, _) = values.kind {
            let message = format!(
                "a loop cannot take what is in a `{}`, because it does not implement `CollectionGive`. \
                 Write it without `.give` to only borrow",
                self.show(&ty)
            );
            return self.failed(message, &start);
        }
        // Also `for x in map.mut.valuesMut()`, whose result can be changed
        let changing = if is_mut || self.gives_mut(&values) { self.loops_with("CollectionMut", &ty) } else { None };
        if is_mut && changing.is_none() {
            let message = format!(
                "a loop cannot change what is in a `{}`, because it does not implement `CollectionMut`",
                self.show(&ty)
            );
            return self.failed(message, &start);
        }
        let Some(option) = self.env.prelude_type("Option") else { return error_expr(span) };
        let bool_ = Ty::Prim(Prim::Bool);
        let place_ty = Ty::Named(option, vec![trait_.args[1].clone()]);
        let variants = self.env.variants(option).unwrap_or_default();
        let index = |name: &str| variants.iter().position(|variant| variant.name == name).unwrap_or_default();
        let (some, none) = (index("Some"), index("None"));
        let local = |id: LocalId, ty: &Ty| Expr { kind: ExprKind::Local(id), ty: ty.clone(), span: start.clone() };
        let literal =
            |value: bool| Expr { kind: ExprKind::Literal(Literal::Bool(value)), ty: bool_.clone(), span: start.clone() };
        // These names cannot be written in a program.
        let name = |name: &str| {
            let path = vec![(name.to_string(), start.clone())];
            (ast::Expr::QualifiedIdent(ast::QualifiedType { path, type_args: Vec::new() }), start.clone())
        };
        self.scoped(|checker| {
            let whole = checker.declare(WHOLE.to_string(), ty.clone());
            let place = checker.declare(PLACE.to_string(), place_ty.clone());
            let kind = ast::PermissionKind::Given;
            checker.frame.locals[place].permission = Some(Permission { kind, origins: Vec::new() });
            let more = checker.declare(String::new(), bool_.clone());

            let before = (ast::Expr::Access(Box::new(name(PLACE)), ast::AccessOp::Give), start.clone());
            let method = |name: &str| (name.to_string(), start.clone());
            let next = checker.call_method(
                Method::Trait(trait_.clone(), way.clone()),
                &ty,
                Some(local(whole, &ty)),
                &method("nextPlace"),
                &[(None, before)],
                &start,
                Some(&place_ty),
            );
            let (here, items) = checker.scoped(|checker| {
                let here = checker.declare(HERE.to_string(), trait_.args[1].clone());
                let args = [(None, name(HERE))];
                let item = match changing {
                    Some((trait_, way)) => {
                        let place = Box::new(local(whole, &ty));
                        let whole = Expr { kind: ExprKind::Access(ast::AccessOp::Mut, place), ty: ty.clone(), span: start.clone() };
                        checker.call_method(Method::Trait(trait_, way), &ty, Some(whole), &method("changeAt"), &args, &start, None)
                    }
                    None => {
                        let whole = local(whole, &ty);
                        checker.call_method(Method::Trait(trait_, way), &ty, Some(whole), &method("itemAt"), &args, &start, None)
                    }
                };
                let op = if is_mut { Some(ast::AccessOp::Mut) } else { None };
                let (id, body) = checker.loop_body(for_, item.ty.clone(), op, span);
                (here, vec![unit_expr(ExprKind::Let(id, Box::new(item)), &start), body])
            });
            let arm = |index: usize, values: Vec<Pattern>| Pattern::Variant { of: Cases::Enum(option), index, values };
            let stop = unit_expr(ExprKind::Assign(Box::new(local(more, &bool_)), Box::new(literal(false))), span);
            let arms = vec![
                (arm(some, vec![Pattern::Bind(here)]), unit_expr(ExprKind::Block(items), span)),
                (arm(none, Vec::new()), stop),
            ];
            let step = vec![
                unit_expr(ExprKind::Assign(Box::new(local(place, &place_ty)), Box::new(next)), &start),
                unit_expr(ExprKind::Match(Box::new(local(place, &place_ty)), arms), span),
            ];
            let step = unit_expr(ExprKind::Block(step), span);
            let nothing = Expr { kind: ExprKind::Variant(none, Vec::new()), ty: place_ty.clone(), span: start.clone() };
            let items = vec![
                unit_expr(ExprKind::Let(whole, Box::new(values)), &start),
                unit_expr(ExprKind::Let(place, Box::new(nothing)), &start),
                unit_expr(ExprKind::Let(more, Box::new(literal(true))), &start),
                unit_expr(ExprKind::While(Box::new(local(more, &bool_)), Box::new(step)), span),
            ];
            unit_expr(ExprKind::Block(items), span)
        })
    }

    /// A loop over an iterator asks for the next value until there is none:
    ///
    ///     let iterator = values
    ///     let more = true
    ///     while more:
    ///         match iterator.mut.next():
    ///         | Some(x) => body
    ///         | None => more = false
    fn for_next(
        &mut self,
        for_: &ast::ForExpr,
        values: Expr,
        trait_: TraitRef,
        way: Implementation,
        span: &Span,
    ) -> Expr {
        let bool_ = Ty::Prim(Prim::Bool);
        let start = values.span.clone();
        let local = |id: LocalId, ty: &Ty| Expr { kind: ExprKind::Local(id), ty: ty.clone(), span: start.clone() };
        let literal =
            |value: bool| Expr { kind: ExprKind::Literal(Literal::Bool(value)), ty: bool_.clone(), span: start.clone() };
        self.scoped(|checker| {
            let ty = values.ty.clone();
            let iterator = checker.declare(String::new(), ty.clone());
            checker.frame.locals[iterator].name = permissions::LOOP.to_string();
            // Such as a file, which knows itself how far the loop got.
            let only_reads = match &way {
                Implementation::Impl { id, .. } => checker.env.impl_(*id).methods.get("next").map_or(false, |id| {
                    let next = checker.env.func(*id);
                    next.params.first().map_or(false, |param| permissions::passing(param) != permissions::Passing::Mut)
                }),
                _ => false,
            };
            let is_mut = matches!(values.kind, ExprKind::Access(ast::AccessOp::Mut, _)) || checker.gives_mut(&values);
            if only_reads && is_mut {
                let message = format!("this loop does not change the `{}`. Write it without `.mut`", checker.show(&ty));
                return checker.failed(message, &start);
            }
            // With `it.mut`, the variable knows how far the loop got. Otherwise the loop has its own.
            if !only_reads && !is_mut {
                let kind = ast::PermissionKind::Given;
                checker.frame.locals[iterator].permission = Some(Permission { kind, origins: Vec::new() });
            }
            let more = checker.declare(String::new(), bool_.clone());
            let mut changed = local(iterator, &ty);
            if !only_reads {
                changed.kind = ExprKind::Access(ast::AccessOp::Mut, Box::new(local(iterator, &ty)));
            }
            let name = ("next".to_string(), start.clone());
            let next = checker.call_method(Method::Trait(trait_, way), &ty, Some(changed), &name, &[], &start, None);
            let next = checker.matched(next);
            let Ty::Named(option, args) = checker.infer.shallow(&next.ty) else { return error_expr(span) };
            let element = args.first().cloned().unwrap_or(Ty::Error);

            let (id, body) = checker.scoped(|checker| checker.loop_body(for_, element, Some(ast::AccessOp::Give), span));
            let variants = checker.env.variants(option).unwrap_or_default();
            let arm = |name: &str, values: Vec<Pattern>| {
                let index = variants.iter().position(|variant| variant.name == name).unwrap_or_default();
                Pattern::Variant { of: Cases::Enum(option), index, values }
            };
            let stop = unit_expr(ExprKind::Assign(Box::new(local(more, &bool_)), Box::new(literal(false))), span);
            let arms = vec![(arm("Some", vec![Pattern::Bind(id)]), body), (arm("None", Vec::new()), stop)];
            let match_ = unit_expr(ExprKind::Match(Box::new(next), arms), span);
            let while_ = ExprKind::While(Box::new(local(more, &bool_)), Box::new(match_));
            let items = vec![
                unit_expr(ExprKind::Let(iterator, Box::new(values)), &start),
                unit_expr(ExprKind::Let(more, Box::new(literal(true))), &start),
                unit_expr(while_, span),
            ];
            unit_expr(ExprKind::Block(items), span)
        })
    }

    /// A value that patterns take apart. If it is a variable or a part of one, also its name, and whether there is no `.mut` or the like.
    /// `1 | 2`. With variables, the arm is there for each of them, see `spread_out`. Everywhere else, there are none.
    fn alternatives(&mut self, patterns: &[ast::Pattern], ty: &Ty) -> Pattern {
        let first = self.frame.locals.len();
        let found = patterns.iter().map(|pattern| {
            // The same name in two of them is only one mistake.
            self.frame.scopes.push(HashMap::new());
            let found = self.pattern(pattern, ty);
            let names = self.frame.scopes.pop().expect("it was just added");
            self.frame.scopes.last_mut().expect("there is always a scope").extend(names);
            found
        });
        let found = found.collect();
        if let Some(local) = self.frame.locals.get(first) {
            let (name, span) = (local.name.clone(), local.origin.clone().unwrap_or_else(|| patterns[0].span().clone()));
            self.error(format!("here, patterns with a `|` between them cannot have variables such as `{}`. That is only possible in an arm of a `match`, an `if let` and a `while let`", name), &span);
            return Pattern::Any;
        }
        Pattern::Or(found)
    }

    fn matched_place(&mut self, value: &Spanned<ast::Expr>) -> (Expr, Option<(String, bool)>) {
        let value = self.expr(value, None);
        let is_plain = !matches!(value.kind, ExprKind::Access(..));
        let source = permissions::unconverted(&value);
        let place = permissions::Path::of(source).map(|_| (self.shown_place(source), is_plain));
        (self.matched(value), place)
    }

    /// A pattern for `value`, which none of the patterns in `covered` fit.
    fn arm_pattern(&mut self, pattern: &ast::Pattern, value: &Expr, place: &Option<(String, bool)>, covered: &[Pattern]) -> Pattern {
        let part_of = place.as_ref().filter(|(_, is_plain)| *is_plain).map(|(place, _)| place.clone());
        let item = place.as_ref().map_or(String::new(), |(place, _)| format!(". To change what is in `{0}`, take `{0}.mut` apart", place));
        let outside = std::mem::take(&mut self.unions);
        let first = self.frame.locals.len();
        self.taking = match &permissions::unconverted(value).kind {
            ExprKind::Access(ast::AccessOp::Mut, _) => Taking::Mut,
            ExprKind::Access(ast::AccessOp::Give, _) => Taking::Own,
            // It can be converted to the enum that it is based on.
            _ if self.is_new(permissions::unconverted(value)) => Taking::Own,
            _ => Taking::Ref,
        };
        let mut pattern = self.pattern(pattern, &value.ty);
        self.taking = Taking::Ref;
        self.mark_items(first, &item);
        self.frame.locals[first..].iter_mut().for_each(|local| local.part_of = part_of.clone());
        for (id, types) in std::mem::replace(&mut self.unions, outside) {
            self.narrow(&mut pattern, id, &types, covered);
        }
        pattern
    }

    fn match_(&mut self, match_: &ast::MatchExpr, span: &Span, want: Want) -> Expr {
        let (value, place) = self.matched_place(&match_.expr);
        let has_conditions = match_.branches.iter().any(|branch| !branch.conditions.is_empty());
        let mut start = Vec::new();
        let (value, looked_at) = if has_conditions { self.again(value, &mut start) } else { (value.clone(), value) };
        let mut branches = Branches::new(want);
        let mut covered: Vec<Pattern> = Vec::new();
        let mut arms = Vec::new();
        let before = self.errors.len();
        let last_condition = match_.branches.iter().rposition(|branch| !branch.conditions.is_empty()).unwrap_or(0);
        let is_given = matches!(permissions::unconverted(&value).kind, ExprKind::Access(ast::AccessOp::Give, _));
        for (index, branch) in match_.branches.iter().enumerate() {
            let mut is_needed = false;
            let mut mistakes = false;
            let is_conditional = !branch.conditions.is_empty();
            if let (Some(_), true) = (&branch.each, is_conditional || has_alternatives(&branch.pattern)) {
                self.error("an arm for each variant has a single pattern and no condition. Write an `if` into the arm", branch.pattern.span());
                continue;
            }
            // Looks if the arm fits before anything is taken from the value. Otherwise `x.give` would be gone for the arms after a condition.
            let is_looking = is_conditional || is_given && index < last_condition;
            let rounds = match is_joined(&branch.pattern) {
                true => match self.spread_out(&branch.pattern) {
                    Some(patterns) => patterns.into_iter().map(|(index, pattern)| Round::Joined(index, pattern)).collect(),
                    None => continue,
                },
                false => self.rounds_of(branch),
            };
            let is_for_one = matches!(rounds[..], [Round::Plain] | [Round::Joined(..), ..]);
            let copies = self.copies;
            if let [Round::Joined(..), ..] = rounds[..] {
                self.copies *= rounds.len();
            }
            // For `A(x) | B(x)`: what the first one has, and which of them are needed.
            let mut variables = None;
            let mut needed: Vec<bool> = Vec::new();
            for round in rounds {
                let known = self.errors.len();
                let mut is_valid = true;
                let mut pattern = Pattern::Any;
                let is_known = matches!(round, Round::One(..));
                let mut parts = Vec::new();
                let written = match &round {
                    Round::Joined(_, pattern) => pattern,
                    // Each variant can have other types.
                    _ => {
                        variables = None;
                        &branch.pattern
                    }
                };
                let mut check = |checker: &mut Self| {
                    checker.scoped(|checker| {
                        let variant = branch.each.as_ref().map(|(name, _)| checker.this_variant(name, &round));
                        checker.first_variant = variant.as_ref().map(|(id, _)| *id);
                        let taken = if is_looking { &looked_at } else { &value };
                        let place = place.as_ref().filter(|_| !is_looking).cloned();
                        pattern = checker.joined_pattern(written, taken, &place, &covered, &mut variables);
                        is_valid = checker.errors.len() == known && !value.ty.has_error();
                        let mut start = std::mem::take(&mut checker.gathered);
                        start.extend(variant.and_then(|(_, start)| start));
                        checker.in_variants += is_known as usize;
                        let mut tests = Vec::new();
                        checker.frame.scopes.push(HashMap::new());
                        if is_looking {
                            tests = checker.arm_conditions(&branch.conditions);
                            tests.insert(0, Test { pattern: Some(pattern.clone()), value: looked_at.clone(), start: std::mem::take(&mut start) });
                        }
                        // The variables are taken from the value once more for the arm, which can move or change what the condition only reads.
                        let is_twice = is_looking && is_valid && has_variables(&mut pattern.clone());
                        let own = is_twice.then(|| {
                            // Those of a `let` in the condition hide the ones of the pattern.
                            let named = std::mem::take(checker.frame.scopes.last_mut().expect("it was just added"));
                            let own = checker.joined_pattern(written, &value, &checker.place_of(&value), &covered, &mut variables);
                            checker.frame.scopes.push(named);
                            (own, std::mem::take(&mut checker.gathered))
                        });
                        let mut body = branches
                            .check(checker, |checker, want| checker.at_runtime(|checker| checker.control(&branch.body, span, want)));
                        body = starting(start, body);
                        if let Some((own, start)) = own {
                            checker.frame.scopes.pop();
                            // Nothing can have changed since it did.
                            let never = checker.never("this pattern has fitted before", &body.span);
                            let (ty, span) = (body.ty.clone(), body.span.clone());
                            let kind = ExprKind::Match(Box::new(value.clone()), vec![(own, starting(start, body)), (Pattern::Any, never)]);
                            body = Expr { kind, ty, span };
                        }
                        checker.frame.scopes.pop();
                        checker.in_variants -= is_known as usize;
                        parts = tests;
                        body
                    })
                };
                let body = match &round {
                    Round::One(_, _, name) => {
                        let ((_, place), _) = branch.each.as_ref().expect("it has a loop");
                        let note = Note::new(format!("this is `{}`", name), place.clone());
                        self.noted(note, check)
                    }
                    _ => check(self),
                };
                // A pattern with a mistake covers nothing, so that it does not lead to others.
                if is_valid {
                    let is_reached = patterns::reachable(self.env, &covered, &pattern);
                    is_needed |= is_reached;
                    if let Round::Joined(index, _) = round {
                        needed.resize(needed.len().max(index + 1), false);
                        needed[index] |= is_reached;
                    }
                    if let (Pattern::Or(patterns), ast::Pattern::Or(written, _), true) = (&pattern, &branch.pattern, is_reached) {
                        self.check_alternatives(patterns, written, &covered);
                    }
                    covered.extend(match round {
                        _ if is_conditional => None,
                        // All of them together fit every value, but not if there is another part that has to be the same variant.
                        Round::Any(_) if patterns::of_any_variant(&pattern) > 1 => None,
                        Round::Any(_) => Some(patterns::of_all_variants(&pattern)),
                        _ => Some(pattern.clone()),
                    });
                }
                mistakes |= self.errors.len() > known;
                arms.push(match is_looking {
                    true => Arm::If(parts, body),
                    false => Arm::Always(pattern, body),
                });
                // The other rounds have the same mistake.
                if mistakes {
                    break;
                }
            }
            self.copies = copies;
            if let (Some(index), true, ast::Pattern::Or(patterns, _)) = (needed.iter().position(|is_needed| !is_needed), is_needed && !mistakes, &branch.pattern) {
                self.error("this is covered already", patterns[index].span());
            }
            if !is_needed && !mistakes && !value.ty.has_error() {
                let message = if is_for_one { "the arms above already cover this" } else { "the arms above already cover all variants" };
                self.error(message, branch.pattern.span());
            }
        }
        let missing = patterns::missing(self.env, &covered);
        if !missing.is_empty() && !value.ty.has_error() && self.errors.len() == before {
            let shown: Vec<_> = missing.iter().take(3).map(|value| format!("`{}`", value)).collect();
            let more = if missing.len() > 3 { " and more" } else { "" };
            let is_open = missing.iter().any(|value| value == "_");
            let hint = if has_conditions { ". An arm with an `if` does not count, since the condition can be false" } else { "" };
            let message = match is_open {
                true => format!("this `match` only covers some values. Add an arm such as `| _ => ...` for the others{}", hint),
                false => format!("this `match` does not cover {}{}{}", shown.join(", "), more, hint),
            };
            let place = self.defined(&value.ty, None).filter(|_| !is_open);
            self.error(message, &match_.expr.1);
            self.add_note(place);
        }
        let ty = branches.ty();
        let whole = with_conditions(value, arms, &ty, span);
        if start.is_empty() {
            return whole;
        }
        start.push(whole);
        Expr { kind: ExprKind::Block(start), ty, span: span.clone() }
    }

    /// `A(x) | B(x)` as a pattern for each, and which of the outermost alternatives it is. The arm is there for each of them. So nothing has to know that a
    /// variable can come from several places.
    fn spread_out(&mut self, pattern: &ast::Pattern) -> Option<Vec<(usize, ast::Pattern)>> {
        if let Some((place, name)) = missing_name(pattern) {
            self.error(format!("this has no `{0}`, but another pattern next to it has. All patterns with a `|` between them need the same variables, so write an arm for each", name), &place);
            return None;
        }
        let count = alternatives(pattern).saturating_mul(self.copies);
        if count > MOST_COPIES {
            let message = format!("what this arm does would be there {} times in the program, once for each way to combine the patterns here and around it. The most is {}. Put it into a function", count, MOST_COPIES);
            self.error(message, pattern.span());
            return None;
        }
        Some(match pattern {
            ast::Pattern::Or(patterns, _) => patterns.iter().enumerate().flat_map(|(index, pattern)| spread(pattern).into_iter().map(move |pattern| (index, pattern))).collect(),
            pattern => spread(pattern).into_iter().map(|pattern| (0, pattern)).collect(),
        })
    }

    /// One of the patterns of `A(x) | B(x)`, or an ordinary one. The variables have the types of the `first` that was checked.
    fn joined_pattern(
        &mut self,
        pattern: &ast::Pattern,
        value: &Expr,
        place: &Option<(String, bool)>,
        covered: &[Pattern],
        first: &mut Option<Vec<(String, Ty, Span)>>,
    ) -> Pattern {
        let start = self.frame.locals.len();
        let known = self.errors.len();
        self.same_names = first.iter().flatten().map(|(name, _, span)| (name.clone(), span.clone())).collect();
        let found = self.arm_pattern(pattern, value, place, covered);
        self.same_names.clear();
        let named = self.frame.locals[start..].iter().filter_map(|local| Some((local.name.clone(), local.ty.clone(), local.origin.clone()?)));
        let named: Vec<_> = named.collect();
        let Some(first) = first else {
            *first = Some(named);
            return found;
        };
        for (name, ty, _) in named {
            let Some((_, expected, origin)) = first.iter().find(|(other, ..)| *other == name) else { continue };
            if self.errors.len() == known && !self.infer.unify(expected, &ty) {
                let mut names = Vec::new();
                variables(pattern, &mut names);
                let place = names.iter().find(|(other, _)| *other == name).map_or(pattern.span(), |(_, span)| span).clone();
                let (expected, origin) = (self.show(expected), origin.clone());
                self.error(format!("the type of `{}` is `{}` here, and `{}` in another pattern of this arm. Write an arm for each", name, self.show(&ty), expected), &place);
                self.add_note(Some(Note::new(format!("here, it is `{}`", expected), origin)));
            }
        }
        found
    }

    /// The conditions of an `if let` or `while let` with patterns such as `A(x) | B(x)`, and what comes after them, which is there for each of these.
    fn steps(&mut self, conditions: &[ast::Condition], instead: Option<&'static str>, body: &mut dyn FnMut(&mut Self) -> Expr) -> Steps {
        let Some((condition, rest)) = conditions.split_first() else { return Steps::Then(body(self)) };
        let Some(pattern) = condition.pattern.as_ref().filter(|pattern| is_joined(pattern)) else {
            let test = self.tests(std::slice::from_ref(condition), instead).remove(0);
            let rest = self.steps(rest, instead, body);
            return match test.pattern {
                Some(pattern) => Steps::Match(test.value, vec![(pattern, test.start, rest)]),
                None => Steps::If(test.value, Box::new(rest)),
            };
        };
        let known = self.errors.len();
        let (value, place) = self.matched_place(&condition.value);
        let Some(patterns) = self.spread_out(pattern) else { return Steps::Then(error_expr(pattern.span())) };
        let copies = self.copies;
        self.copies *= patterns.len();
        let mut covered = Vec::new();
        let mut variables = None;
        let mut arms = Vec::new();
        for (_, pattern) in &patterns {
            let before = self.errors.len();
            arms.push(self.scoped(|checker| {
                let found = checker.joined_pattern(pattern, &value, &place, &covered, &mut variables);
                let start = std::mem::take(&mut checker.gathered);
                if checker.errors.len() == before && !value.ty.has_error() {
                    if !patterns::reachable(checker.env, &covered, &found) {
                        checker.error("this is covered already", pattern.span());
                    }
                    covered.push(found.clone());
                }
                let rest = checker.scoped(|checker| checker.steps(rest, instead, body));
                (found, start, rest)
            }));
            // The others have the same mistake.
            if self.errors.len() > before {
                break;
            }
        }
        self.copies = copies;
        if self.errors.len() == known && !value.ty.has_error() {
            if patterns::missing(self.env, &covered).is_empty() {
                self.error("this pattern fits every value, so it is no condition. Use a `match`", pattern.span());
            } else if let Some(instead) = instead {
                self.left_out.push((value.ty.clone(), String::new(), instead, pattern.span().start..value.span.end));
            }
        }
        Steps::Match(value, arms)
    }

    /// The first of several alternatives that nothing needs.
    fn check_alternatives(&mut self, patterns: &[Pattern], written: &[ast::Pattern], covered: &[Pattern]) {
        let mut covered = covered.to_vec();
        for (pattern, written) in patterns.iter().zip(written) {
            if !patterns::reachable(self.env, &covered, pattern) {
                return self.error("this is covered already", written.span());
            }
            covered.push(pattern.clone());
        }
    }

    /// The place that messages about a variable of a pattern mention.
    fn place_of(&self, value: &Expr) -> Option<(String, bool)> {
        let source = permissions::unconverted(value);
        let path = permissions::Path::of(source)?;
        let is_nameless = self.frame.locals[path.root].name == MATCHED;
        (!is_nameless).then(|| (self.shown_place(source), !matches!(value.kind, ExprKind::Access(..))))
    }

    /// If arms have conditions, a value is looked at several times. So this puts what is new, and every computed index, into a variable. Gives the value for the arms,
    /// and how a condition reads it.
    fn again(&mut self, value: Expr, start: &mut Vec<Expr>) -> (Expr, Expr) {
        let Expr { kind, ty, span } = value;
        match kind {
            ExprKind::Coerce(inner) => {
                let (value, read) = self.again(*inner, start);
                let whole = |inner| Expr { kind: ExprKind::Coerce(Box::new(inner)), ty: ty.clone(), span: span.clone() };
                (whole(value), whole(read))
            }
            ExprKind::Name(inner) => {
                let (value, read) = self.again(*inner, start);
                let whole = |inner| Expr { kind: ExprKind::Name(Box::new(inner)), ty: ty.clone(), span: span.clone() };
                (whole(value), whole(read))
            }
            ExprKind::Access(op, inner) if permissions::Path::of(&inner).is_some() => {
                let place = self.same_place(*inner, start);
                (Expr { kind: ExprKind::Access(op, Box::new(place.clone())), ty, span }, place)
            }
            kind => {
                let value = Expr { kind, ty, span };
                if permissions::Path::of(&value).is_some() {
                    let place = self.same_place(value, start);
                    return (place.clone(), place);
                }
                let op = if self.gives_mut(&value) || matches!(value.kind, ExprKind::Access(ast::AccessOp::Mut, _)) {
                    Some(ast::AccessOp::Mut)
                } else {
                    self.is_new(&value).then_some(ast::AccessOp::Give)
                };
                let read = self.kept(value, start);
                let value = match op {
                    Some(op) => Expr { kind: ExprKind::Access(op, Box::new(read.clone())), ty: read.ty.clone(), span: read.span.clone() },
                    None => read.clone(),
                };
                (value, read)
            }
        }
    }

    fn kept(&mut self, value: Expr, start: &mut Vec<Expr>) -> Expr {
        let (ty, span) = (value.ty.clone(), value.span.clone());
        let id = self.declare(MATCHED.to_string(), ty.clone());
        // Nobody can write it, so it is not among the names.
        self.frame.scopes.last_mut().expect("there is always a scope").remove(MATCHED);
        start.push(unit_expr(ExprKind::Let(id, Box::new(value)), &span));
        Expr { kind: ExprKind::Local(id), ty, span }
    }

    /// `list[f()]` with the index in a variable.
    fn same_place(&mut self, place: Expr, start: &mut Vec<Expr>) -> Expr {
        let Expr { kind, ty, span } = place;
        let kind = match kind {
            ExprKind::Field(object, name) => ExprKind::Field(Box::new(self.same_place(*object, start)), name),
            ExprKind::Index(object, index) => {
                let object = self.same_place(*object, start);
                let is_plain = matches!(permissions::unconverted(&index).kind, ExprKind::Local(_) | ExprKind::Literal(_));
                ExprKind::Index(Box::new(object), if is_plain { index } else { Box::new(self.kept(*index, start)) })
            }
            kind => kind,
        };
        Expr { kind, ty, span }
    }

    /// The arms after a condition rely on what the ones before it have ruled out. So it cannot change the value, and no other variable either, which is easier to explain.
    fn arm_conditions(&mut self, conditions: &[ast::Condition]) -> Vec<Test> {
        let first = self.frame.locals.len();
        let tests = self.tests(conditions, None);
        let parts = tests.iter().flat_map(|test| [&test.value].into_iter().chain(&test.start));
        if let Some(span) = parts.filter_map(|part| changed_outside(part, first)).next() {
            self.error("the condition of an arm can only read variables, since the arms after it are for the same value. Change it in the arm, or in a line before the `match`", &span);
        }
        tests
    }

    /// What an arm is written for: once, or for each variant with `const for variant in T.variants` before it.
    fn rounds_of(&mut self, branch: &ast::MatchBranch) -> Vec<Round> {
        let Some((name, variants)) = &branch.each else { return vec![Round::Plain] };
        let found = self.expr(variants, None);
        if found.ty.has_error() {
            return vec![Round::Wrong];
        }
        let ExprKind::Variants(ty) = found.kind else {
            self.error("in a `match`, a `const for` goes through all variants of a type, as in `const for variant in T.variants`", &variants.1);
            return vec![Round::Wrong];
        };
        if !mentions(&branch.pattern, &name.0) {
            self.error(format!("this arm is there for each variant, so it needs a `{}(*values)`", name.0), branch.pattern.span());
            return vec![Round::Wrong];
        }
        if let Ty::Param(_) = ty {
            return vec![Round::Any(ty)];
        }
        let all = offers::variants_of(&self.infer, &ty);
        all.into_iter().enumerate().map(|(position, (name, _))| Round::One(ty.clone(), position, name)).collect()
    }

    /// The variable of such a `const for`, and what sets it if the program needs it.
    fn this_variant(&mut self, name: &Spanned<String>, round: &Round) -> (LocalId, Option<Expr>) {
        let ty = match round {
            Round::Any(ty) | Round::One(ty, ..) => offers::variant_type(self.env, ty),
            _ => offers::variant_type(self.env, &Ty::Error),
        };
        let id = self.declare(name.0.clone(), ty.clone());
        self.declared(id, &name.1);
        if let Round::Any(Ty::Param(whole)) = round {
            self.add_values(id, whole.index);
        }
        let Round::One(of, position, shown) = round else { return (id, None) };
        let value = offers::variant_value(self.env, of, *position, shown, &name.1);
        self.frame.locals[id].known = Some(Box::new(Known { value: KnownValue::Is(value.clone()), pattern: Pattern::Bind(id), id, variable: None }));
        (id, Some(unit_expr(ExprKind::Let(id, Box::new(value)), &name.1)))
    }

    /// Whether a name in a pattern is the variable of such a `const for`, and no new one. This does not capture it.
    fn is_variant(&self, name: &str) -> bool {
        let frames = std::iter::once(&self.frame).chain(self.outer.iter().rev());
        let found = frames.filter_map(|frame| frame.find(name).map(|id| &frame.locals[id])).next();
        found.map_or(false, |local| self.variant_owner(&local.ty).is_some())
    }

    /// `variant(*values)` in a pattern
    fn variant_pattern(&mut self, name: &Spanned<String>, members: Option<&[ast::Pattern]>, ty: &Ty) -> Pattern {
        let Some(id) = self.local(&name.0, &name.1) else { return Pattern::Any };
        let owner = self.variant_owner(&self.frame.locals[id].ty).expect("it is a variant");
        let values = match members {
            Some([ast::Pattern::Rest(values)]) => Some(values),
            _ => None,
        };
        let known = self.known_field(&Expr { kind: ExprKind::Local(id), ty: Ty::Error, span: name.1.clone() });
        let part = self.frame.locals[id].part.clone();
        let message = match values {
            None => Some(format!("`{0}` stands for a variant here, so write `{0}(*values)`, or `{0}(*_)` if they do not matter", name.0)),
            _ if ty.has_error() || owner.has_error() => Some(String::new()),
            _ if known.is_none() && part.is_none() => {
                Some(NOT_THIS_VARIANT.to_string())
            }
            _ if !self.infer.unify(ty, &owner) => Some(format!("`{}` is a variant of `{}`, but this is {}", name.0, self.show(&owner), self.described(ty))),
            _ if self.taking == Taking::Mut => Some(NO_MUT_VALUES.to_string()),
            _ => None,
        };
        let is_first = self.first_variant.take().map_or(false, |first| first == id);
        if let Some(message) = message {
            if !message.is_empty() {
                self.error(message, &name.1);
            }
            members.unwrap_or_default().iter().for_each(|member| drop(self.pattern(member, &Ty::Error)));
            return Pattern::Any;
        }
        let values = values.expect("there is a message otherwise");
        if let Some((index, _)) = known {
            let (enum_, _) = self.infer.as_enum(&owner).expect("it has variants");
            let types = offers::variants_of(&self.infer, &owner).swap_remove(index).1;
            return Pattern::Variant { of: Cases::Enum(enum_), index, values: self.all_values(values, &types) };
        }
        let part = Ty::Param(part.expect("one of them is there"));
        let values = (values.0 != "_").then(|| self.new_name(values, part.clone()));
        Pattern::Each { variant: id, part, is_first, values }
    }

    /// A variable in a pattern
    fn new_name(&mut self, (name, span): &Spanned<String>, ty: Ty) -> LocalId {
        if self.frame.scopes.last().map_or(false, |scope| scope.contains_key(name)) {
            self.error(format!("`{}` is already used in this pattern", name), span);
        }
        let id = self.declare(name.clone(), ty);
        self.declared(id, span);
        id
    }

    /// `*values` for these values. They become a tuple at the start of the arm.
    fn all_values(&mut self, name: &Spanned<String>, types: &[Ty]) -> Vec<Pattern> {
        if name.0 == "_" {
            return types.iter().map(|_| Pattern::Any).collect();
        }
        if self.taking == Taking::Mut {
            self.error(NO_MUT_VALUES, &name.1);
        }
        let mut values = Vec::new();
        let mut items = Vec::new();
        for (position, ty) in types.iter().enumerate() {
            let id = self.frame.locals.len();
            self.frame.locals.push(Local { name: format!("{}.{}", name.0, position), ..plain_local(ty.clone()) });
            values.push(Pattern::Bind(id));
            let value = Expr { kind: ExprKind::Local(id), ty: ty.clone(), span: name.1.clone() };
            items.push(match self.taking {
                Taking::Own => Expr { kind: ExprKind::Access(ast::AccessOp::Give, Box::new(value)), ty: ty.clone(), span: name.1.clone() },
                _ => offers::lent(value),
            });
        }
        let ty = Ty::Tuple(items.iter().map(|item| item.ty.clone()).collect());
        let id = self.new_name(name, ty.clone());
        let tuple = Expr { kind: ExprKind::Tuple(items), ty, span: name.1.clone() };
        self.gathered.push(unit_expr(ExprKind::Let(id, Box::new(tuple)), &name.1));
        values
    }

    /// Only an arm can start with something else.
    fn nothing_gathered(&mut self) {
        if let Some(first) = std::mem::take(&mut self.gathered).first() {
            self.error("`*` for the values of a variant is only possible in a `match` or an `if let`", &first.span);
        }
    }

    /// After an arm for `NotFound`, the variable in `| Err(rest)` can only be one of the other types.
    fn narrow(&mut self, pattern: &mut Pattern, id: LocalId, types: &[Ty], covered: &[Pattern]) {
        let env = self.env;
        let possible = |index: &usize| {
            let mut one = pattern.clone();
            let of = Cases::Union(types.to_vec());
            replace_bind(&mut one, id, &mut |_| Pattern::Variant { of: of.clone(), index: *index, values: vec![Pattern::Any] });
            patterns::reachable(env, covered, &one)
        };
        let left: Vec<usize> = (0..types.len()).filter(possible).collect();
        if left.is_empty() || left.len() == types.len() {
            return;
        }
        let ty = Ty::union(left.iter().map(|index| types[*index].clone()));
        let only = ty.clone();
        let local = &mut self.frame.locals[id];
        local.ty = match &local.ty {
            Ty::Held(hold, _) => Ty::held(*hold, ty),
            _ => ty,
        };
        replace_bind(pattern, id, &mut |bind| Pattern::Part(only.clone(), Box::new(bind)));
    }

    /// `NotFound(e)` for an `A | B`, or only `NotFound` if the value does not matter.
    fn type_pattern(
        &mut self,
        name: &str,
        members: Option<&[ast::Pattern]>,
        ty: &Ty,
        types: &[Ty],
        span: &Span,
    ) -> Pattern {
        let param = self.infer.generics.iter().position(|param| *param.name == *name);
        let head = match self.env.lookup(self.module, name) {
            _ if param.is_some() => param.map(Head::Param),
            Some(Symbol::Type(id)) => {
                self.refers(span, Target::Symbol(Symbol::Type(id)), None, false);
                Some(Head::Named(id))
            }
            Some(_) => None,
            None => Prim::from_name(name).map(Head::Prim),
        };
        if let Some(Head::Named(id)) = head {
            if let ast::Type::Union(_) = self.names[id.module].types[id.index].ty.0 {
                return self.several_pattern(name, members, ty, types, span);
            }
        }
        // The type does not have to be imported.
        let index = match head.and_then(|head| types.iter().position(|ty| ty.head() == Some(head))) {
            None if types.iter().filter(|ty| self.env.head_name(ty) == name).count() == 1 => {
                types.iter().position(|ty| self.env.head_name(ty) == name)
            }
            index => index,
        };
        let same = |index: usize| types.iter().filter(|ty| ty.head() == types[index].head()).count();
        let value = match (index, members) {
            (Some(index), _) if same(index) > 1 => {
                let message = format!("`{}` has several types `{}`, which a pattern cannot tell apart", self.show(ty), name);
                self.error(message, span);
                Pattern::Any
            }
            (Some(index), Some([member])) => self.pattern(member, &types[index]),
            (Some(_), None) => Pattern::Any,
            (Some(_), Some(_)) => {
                let message = format!("`{0}` is a type here, and has one value: `{0}(x)`", name);
                self.error(message, span);
                Pattern::Any
            }
            (None, _) => {
                let mut message = format!("`{}` is not one of the types in `{}`", name, self.show(ty));
                let path = ast::QualifiedType { path: vec![(name.to_string(), span.clone())], type_args: Vec::new() };
                if let Some(enum_) = types.iter().find(|ty| self.has_variant(ty, &path)) {
                    let values = if members.is_some() { "(...)" } else { "" };
                    message += &format!(". Write `{}({}{})`", self.env.head_name(enum_), name, values);
                }
                self.error(message, span);
                members.unwrap_or_default().iter().for_each(|member| drop(self.pattern(member, &Ty::Error)));
                return Pattern::Any;
            }
        };
        Pattern::Variant { of: Cases::Union(types.to_vec()), index: index.unwrap_or_default(), values: vec![value] }
    }

    /// `FileError(e)`, where that is a name for an `A | B`. Not all of its types have to be possible here.
    fn several_pattern(&mut self, name: &str, members: Option<&[ast::Pattern]>, ty: &Ty, types: &[Ty], span: &Span) -> Pattern {
        // The name was noted already.
        let index = self.index.take();
        let written = ast::QualifiedType { path: vec![(name.to_string(), span.clone())], type_args: Vec::new() };
        let meant = self.annotation(&(ast::Type::Ident(written), span.clone()));
        self.index = index;
        let found: Vec<Ty> = types.iter().filter(|ty| meant.members().contains(ty)).cloned().collect();
        let part = Ty::union(found.iter().cloned());
        let inner = match members {
            _ if meant.has_error() => Pattern::Any,
            None => Pattern::Any,
            Some([member]) => self.pattern(member, if found.is_empty() { &Ty::Error } else { &part }),
            Some(members) => {
                self.error(format!("`{0}` stands for types here, and has one value: `{0}(x)`", name), span);
                members.iter().for_each(|member| drop(self.pattern(member, &Ty::Error)));
                Pattern::Any
            }
        };
        match &found[..] {
            _ if meant.has_error() => Pattern::Any,
            [] => {
                self.error(format!("none of the types in `{}` is one of `{}`", name, self.show(ty)), span);
                Pattern::Any
            }
            [only] => {
                let index = types.iter().position(|ty| ty == only).unwrap_or_default();
                Pattern::Variant { of: Cases::Union(types.to_vec()), index, values: vec![inner] }
            }
            _ => Pattern::Several { of: types.to_vec(), part, inner: Box::new(inner) },
        }
    }

    /// `| 0 =>` or `| "yes" =>`
    fn literal_pattern(&mut self, literal: &Literal, negative: bool, ty: &Ty, span: &Span) -> Pattern {
        if let Literal::Real(_) = literal {
            self.error("a number with a decimal point is rarely exactly another one. Compare it with `<` or `>`", span);
            return Pattern::Any;
        }
        let value = self.literal(literal, negative, span, None);
        if let Ty::Union(types) = self.infer.shallow(ty) {
            if let Some(index) = self.infer.which(&value.ty, &types) {
                let value = self.literal_pattern(literal, negative, &types[index], span);
                return Pattern::Variant { of: Cases::Union(types), index, values: vec![value] };
            }
        }
        let base = match self.infer.shallow(ty) {
            Ty::Meta(_) if self.infer.open_kind(ty) != Some(Kind::Any) => Some(ty.clone()),
            _ => self.infer.facts(ty).base.filter(|base| matches!(base, Ty::Prim(_))),
        };
        if !base.map_or(false, |base| self.infer.coerce(&value.ty, &base)) {
            if !ty.has_error() {
                let message = match self.infer.open_kind(ty) {
                    Some(Kind::Any) => "the type of this value is not known here. Add a type annotation".to_string(),
                    _ => format!("this is a pattern for `{}`, but the value is `{}`", self.show(&value.ty), self.show(ty)),
                };
                self.error(message, span);
            }
            return Pattern::Any;
        }
        if !negative {
            return Pattern::Is(Box::new(value));
        }
        let ty = value.ty.clone();
        Pattern::Is(Box::new(Expr { kind: ExprKind::Unary(UnaryOp::Neg, Box::new(value)), ty, span: span.clone() }))
    }

    /// `{name, age = 3}`. It does not matter which other fields there are.
    fn fields_pattern(&mut self, fields: &[(Spanned<String>, ast::Pattern)], ty: &Ty, span: &Span) -> Pattern {
        if self.infer.open_kind(ty) == Some(Kind::Any) {
            self.error("the type of this value is not known here. Add a type annotation", span);
            fields.iter().for_each(|(_, pattern)| drop(self.pattern(pattern, &Ty::Error)));
            return Pattern::Any;
        }
        let mut found: Vec<(String, Pattern)> = Vec::new();
        for (name, pattern) in fields {
            if name.0 == MARKER {
                self.suggest_members(ty, false);
            }
            let part = if ty.has_error() {
                Ty::Error
            } else if found.iter().any(|(other, _)| *other == name.0) {
                self.error(format!("field `{}` is already used in this pattern", name.0), &name.1);
                Ty::Error
            } else if let Ty::Union(types) = self.infer.shallow(ty) {
                self.type_of_common(&types, name).unwrap_or(Ty::Error)
            } else {
                match self.infer.facts(ty).fields.remove(&name.0) {
                    Some(part) => part,
                    None => {
                        self.has_no_field(ty, name);
                        Ty::Error
                    }
                }
            };
            if !part.has_error() {
                self.refers_to_field(ty, name, &part);
            }
            let pattern = self.pattern(pattern, &part);
            found.push((name.0.clone(), pattern));
        }
        Pattern::Fields { of: ty.clone(), fields: found, span: span.clone() }
    }

    fn tuple_pattern(&mut self, items: &[ast::Pattern], ty: &Ty, span: &Span) -> Pattern {
        let types = match self.infer.facts(ty).base {
            Some(Ty::Tuple(types)) => types,
            _ => Vec::new(),
        };
        if types.len() == items.len() && !items.is_empty() {
            let items = items.iter().zip(&types);
            return Pattern::Tuple(items.map(|(item, ty)| self.pattern(item, ty)).collect());
        }
        if !ty.has_error() {
            let message = match types.len() {
                0 if self.infer.open_kind(ty) == Some(Kind::Any) => {
                    "the type of this value is not known here. Add a type annotation".to_string()
                }
                0 => format!("this value is {}, and not a tuple", self.described(ty)),
                values => format!("this tuple has {}, but {} given", count(values, "value"), was(items.len())),
            };
            self.error(message, span);
        }
        for item in items {
            self.pattern(item, &Ty::Error);
        }
        Pattern::Any
    }

    fn pattern(&mut self, pattern: &ast::Pattern, ty: &Ty) -> Pattern {
        // Anything but a variable looks behind a `ref`.
        if let Ty::Held(hold, inner) = self.infer.shallow(ty) {
            let outside = std::mem::replace(&mut self.taking, if hold == Hold::Ref { Taking::Ref } else { Taking::Mut });
            let found = self.pattern(pattern, &inner);
            self.taking = outside;
            return match found {
                Pattern::Any => Pattern::Any,
                Pattern::Bind(id) => {
                    self.frame.locals[id].ty = ty.clone();
                    Pattern::Bind(id)
                }
                // Built-in types are the same behind a `ref`.
                found @ Pattern::Is(_) => found,
                found => Pattern::Held(hold, Box::new(found)),
            };
        }
        let (name, span, members) = match pattern {
            ast::Pattern::Name((name, span), members) => (name, span, members.as_deref()),
            ast::Pattern::Tuple(items, span) => return self.tuple_pattern(items, ty, span),
            ast::Pattern::Or(patterns, _) => return self.alternatives(patterns, ty),
            ast::Pattern::Fields(fields, span) => return self.fields_pattern(fields, ty, span),
            ast::Pattern::Literal { value, negative, span } => return self.literal_pattern(value, *negative, ty, span),
            ast::Pattern::Rest(name) => {
                if !ty.has_error() {
                    self.error("`*` is only for all values of a variant", &name.1);
                }
                if name.0 != "_" {
                    self.new_name(name, Ty::Error);
                }
                return Pattern::Any;
            }
        };
        if name == "_" {
            return Pattern::Any;
        }
        if self.is_variant(name) {
            return self.variant_pattern(&(name.clone(), span.clone()), members, ty);
        }
        if let Ty::Union(types) = self.infer.shallow(ty) {
            if types.iter().any(|ty| matches!(ty, Ty::Meta(_))) {
                self.error("the type of this value is not known here. Add a type annotation", span);
                members.unwrap_or_default().iter().for_each(|member| drop(self.pattern(member, &Ty::Error)));
                return Pattern::Any;
            }
            let is_type = Prim::from_name(name).is_some() || name.starts_with(char::is_uppercase);
            if members.is_some() || is_type {
                return self.type_pattern(name, members, ty, &types, span);
            }
            self.unions.push((self.frame.locals.len(), types));
        }
        let enum_ = self.infer.as_enum(ty);
        let env = self.env;
        let variants = enum_.as_ref().and_then(|(id, _)| env.variants(*id)).unwrap_or_default();
        let Some(index) = variants.iter().position(|variant| variant.name == *name) else {
            // A capital letter marks a variant, so that a misspelled one is not taken for a
            // variable that matches everything.
            if members.is_none() && !name.starts_with(char::is_uppercase) {
                return Pattern::Bind(self.new_name(&(name.clone(), span.clone()), ty.clone()));
            }
            if !ty.has_error() {
                let message = match self.infer.open_kind(ty) {
                    Some(Kind::Any) => "the type of this value is not known here".to_string(),
                    _ => {
                        let id = self.infer.as_enum(ty).map(|(id, _)| id);
                        let others = id.map_or(String::new(), |id| self.other_variants(id, name));
                        format!("`{}` has no variant `{}`{}", self.show(ty), name, others)
                    }
                };
                self.error(message, span);
                self.add_note(self.infer.as_enum(ty).and_then(|_| self.defined(ty, None)));
            }
            for member in members.unwrap_or_default() {
                self.pattern(member, &Ty::Error);
            }
            return Pattern::Any;
        };
        let (enum_, args) = enum_.expect("there is a variant, so there is an enum");
        self.refers(span, Target::Variant(enum_, index), None, false);
        let values = &variants[index].values;
        let members = members.unwrap_or_default();
        if let [ast::Pattern::Rest(name)] = members {
            let types: Vec<Ty> = values.iter().map(|value| value.subst(&args)).collect();
            return Pattern::Variant { of: Cases::Enum(enum_), index, values: self.all_values(name, &types) };
        }
        if members.len() != values.len() {
            let message = format!("`{}` has {}, but {} given", name, count(values.len(), "value"), was(members.len()));
            self.error(message, span);
            for member in members {
                self.pattern(member, &Ty::Error);
            }
            return Pattern::Any;
        }
        let values = members
            .iter()
            .zip(values)
            .map(|(member, value)| self.pattern(member, &value.subst(&args)))
            .collect();
        Pattern::Variant { of: Cases::Enum(enum_), index, values }
    }
}

/// The function that gives this value.
fn called(value: &Expr) -> Option<FuncId> {
    match &value.kind {
        ExprKind::Call(Callee::Func(id, _), _) => Some(*id),
        ExprKind::Coerce(inner) => called(inner),
        _ => None,
    }
}

/// Replace the variable in a pattern by something else.
fn replace_bind(pattern: &mut Pattern, id: LocalId, by: &mut dyn FnMut(Pattern) -> Pattern) {
    match pattern {
        Pattern::Bind(other) if *other == id => *pattern = by(Pattern::Bind(id)),
        Pattern::Any | Pattern::Bind(_) | Pattern::Is(_) | Pattern::Each { .. } => {}
        Pattern::Held(_, inner) | Pattern::Part(_, inner) | Pattern::Several { inner, .. } => replace_bind(inner, id, by),
        Pattern::Tuple(values) | Pattern::Variant { values, .. } | Pattern::Or(values) => {
            values.iter_mut().for_each(|value| replace_bind(value, id, by))
        }
        Pattern::Fields { fields, .. } => fields.iter_mut().for_each(|(_, value)| replace_bind(value, id, by)),
    }
}

/// Where a part of a list starts and ends, if that is written.
type Bounds<'a> = (Option<&'a Spanned<ast::Expr>>, Option<&'a Spanned<ast::Expr>>);

/// Whether this can be a variable that is not moved, such as in a branch.
fn may_borrow(value: &Expr) -> bool {
    match &value.kind {
        ExprKind::If(..) | ExprKind::Match(..) | ExprKind::Otherwise(..) | ExprKind::Loop(..) | ExprKind::Block(_) => true,
        ExprKind::Coerce(inner) | ExprKind::Name(inner) => permissions::Path::of(inner).is_some() || may_borrow(inner),
        _ => false,
    }
}

/// Whether this place is in something like `list[a..b]`.
fn is_in_part(place: &Spanned<ast::Expr>) -> bool {
    match &place.0 {
        ast::Expr::Index(object, index) => matches!(index.0, ast::Expr::Range(..)) || is_in_part(object),
        ast::Expr::Member(object, _) => is_in_part(object),
        _ => false,
    }
}

/// Whether there is an index in this place, as in `grid[i].name`.
fn has_index(place: &Spanned<ast::Expr>) -> bool {
    match &place.0 {
        ast::Expr::Index(..) => true,
        ast::Expr::Member(object, _) => has_index(object),
        ast::Expr::QualifiedIdent(name) => name.path.len() == 1 && name.type_args.len() == 1,
        _ => false,
    }
}

/// The expression that looks like this type: names, and names with an index.
fn type_as_expr((ty, span): &Spanned<ast::Type>) -> Option<Spanned<ast::Expr>> {
    match ty {
        ast::Type::Ident(name) => Some((ast::Expr::QualifiedIdent(name.clone()), span.clone())),
        ast::Type::Size(size) => Some((ast::Expr::Literal(Literal::Nat(*size)), span.clone())),
        // `v[i + 1]`
        ast::Type::Arithmetic(left, operator, right) => {
            let operator = match operator {
                '+' => BinaryOp::Add,
                '-' => BinaryOp::Sub,
                _ => BinaryOp::Mul,
            };
            Some((ast::Expr::Binary(Box::new(type_as_expr(left)?), operator, Box::new(type_as_expr(right)?)), span.clone()))
        }
        ast::Type::Tuple(items) => {
            let items = items.iter().map(type_as_expr).collect::<Option<_>>()?;
            Some((ast::Expr::Tuple(items), span.clone()))
        }
        _ => None,
    }
}

#[derive(Copy, Clone, Debug)]
enum Constructor {
    Type(TypeId),
    Variant(TypeId, usize),
}

enum Method {
    /// The function, and the type that has the method: the receiver's, or a supertype.
    Own(FuncId, Ty),
    Trait(TraitRef, Implementation),
}

/// The branches of an `if` or `match`. When nothing outside says which type they have, the first
/// branch that has a value decides.
struct Branches {
    want: Want,
    found: Option<Ty>,
    /// The one that decided.
    first: Option<Span>,
}

impl Branches {
    fn new(want: Want) -> Self {
        Branches { want, found: None, first: None }
    }

    fn check(
        &mut self,
        checker: &mut BodyChecker,
        check: impl FnOnce(&mut BodyChecker, Want) -> Expr,
    ) -> Expr {
        let before = checker.errors.len();
        let mut value = check(checker, self.want.clone());
        if let Some(first) = &self.first {
            let note = "this branch comes first, and decides the type";
            checker.explain_since(before, &[last(&value).span.clone()], None, Some(Note::new(note, first.clone())));
        }
        if value.ty == Ty::Never {
            return value;
        }
        // A `ref` of something that can be copied would only be in the way of the other branches.
        if let (Want::Value, Ty::Held(Hold::Ref, inner)) = (&self.want, checker.infer.resolve(&value.ty)) {
            if permissions::copyable(checker.env, &inner) {
                value = checker.fit(value, &inner);
            }
        }
        if let Want::Value = self.want {
            self.want = Want::Type(value.ty.clone());
            self.first = Some(last(&value).span.clone());
        }
        self.found.get_or_insert(match &self.want {
            Want::Type(ty) => ty.clone(),
            _ => Ty::unit(),
        });
        value
    }

    fn ty(self) -> Ty {
        self.found.unwrap_or(Ty::Never)
    }
}

/// The value of a block is that of its last line.
pub fn last(value: &Expr) -> &Expr {
    match &value.kind {
        ExprKind::Block(values) => values.last().map_or(value, last),
        ExprKind::Coerce(inner) => last(inner),
        _ => value,
    }
}

/// Calls of methods such as `bitAnd` become operators, so that they are a single instruction.
fn write_bits(env: &Env, body: &mut typed::Body) {
    body.visit(&mut |_| {}, &mut |expr| {
        let ExprKind::Call(Callee::Func(id, _), args) = &mut expr.kind else { return };
        if id.module != PRELUDE {
            return;
        }
        let def = env.func(*id);
        let op = match &def.name[..] {
            "bitAnd" => BinaryOp::BitAnd,
            "bitOr" => BinaryOp::BitOr,
            "bitXor" | "bitNot" => BinaryOp::BitXor,
            "shiftLeft" => BinaryOp::ShiftLeft,
            "shiftRight" => BinaryOp::ShiftRight,
            "wrappingAdd" => BinaryOp::WrappingAdd,
            "wrappingSubtract" => BinaryOp::WrappingSub,
            "wrappingMultiply" => BinaryOp::WrappingMul,
            "addOverflows" => BinaryOp::AddOverflows,
            "subtractOverflows" => BinaryOp::SubOverflows,
            "multiplyOverflows" => BinaryOp::MulOverflows,
            _ => return,
        };
        // Some are written once for all numbers, so only the argument has the type.
        let ty = args[0].1.ty.clone();
        let Ty::Prim(Prim::Int(bits, signed)) = ty else { return };
        let span = expr.span.clone();
        let of_type = |kind| Expr { kind, ty: ty.clone(), span: span.clone() };
        let mut args = std::mem::take(args).into_iter().map(|(_, arg)| arg);
        let value = args.next().expect("it is a method");
        let other = match args.next() {
            Some(other) => other,
            // All bits
            None if signed => of_type(ExprKind::Unary(UnaryOp::Neg, Box::new(of_type(ExprKind::Literal(Literal::Nat(1)))))),
            None => of_type(ExprKind::Literal(Literal::Nat(u64::MAX >> (64 - bits)))),
        };
        expr.kind = ExprKind::Binary(Box::new(value), op, Box::new(other));
    });
}

/// The name of a variable that nobody has written.
const MATCHED: &str = "matched value";

/// An arm of a `match`.
enum Arm {
    Always(Pattern, Expr),
    /// The first test is that of the pattern.
    If(Vec<Test>, Expr),
}

/// A `match`. If arms have conditions, it becomes several, each in the `else` of the one before. The value has to be the same every time.
fn with_conditions(value: Expr, arms: Vec<Arm>, ty: &Ty, span: &Span) -> Expr {
    let expr = |kind| Expr { kind, ty: ty.clone(), span: span.clone() };
    let leave = Expr { kind: ExprKind::Leave, ty: Ty::Never, span: span.clone() };
    let mut rest: Option<Expr> = None;
    // Those without a condition, up to the next one with it. The last one comes first.
    let mut plain: Vec<(Pattern, Expr)> = Vec::new();
    let join = |mut plain: Vec<(Pattern, Expr)>, rest: Option<Expr>| {
        plain.reverse();
        match rest {
            Some(rest) if plain.is_empty() => rest,
            Some(rest) => {
                plain.push((Pattern::Any, leave.clone()));
                expr(ExprKind::Otherwise(Box::new(expr(ExprKind::Match(Box::new(value.clone()), plain))), Box::new(rest)))
            }
            None => expr(ExprKind::Match(Box::new(value.clone()), plain)),
        }
    };
    for arm in arms.into_iter().rev() {
        match arm {
            Arm::Always(pattern, body) => plain.push((pattern, body)),
            Arm::If(tests, body) => {
                let after = join(std::mem::take(&mut plain), rest);
                rest = Some(expr(ExprKind::Otherwise(Box::new(tested(tests, body, &leave, ty)), Box::new(after))));
            }
        }
    }
    join(plain, rest)
}

fn has_variables(pattern: &mut Pattern) -> bool {
    let mut found = false;
    pattern.variables(&mut |_| found = true);
    found
}

/// Where this changes or gives away a variable that was there before, or a part of one.
fn changed_outside(value: &Expr, first: LocalId) -> Option<Span> {
    let is_outside = |place: &Expr| permissions::Path::of(permissions::unconverted(place)).map_or(false, |path| path.root < first);
    let is_change = match &value.kind {
        ExprKind::Access(ast::AccessOp::Mut | ast::AccessOp::Give, place) | ExprKind::Assign(place, _) => is_outside(place),
        ExprKind::Closure(closure) => closure.captures.iter().any(|capture| capture.changes && is_outside(&capture.place)),
        _ => false,
    };
    if is_change {
        return Some(value.span.clone());
    }
    let mut found = None;
    value.children(&mut |child| found = found.take().or_else(|| changed_outside(child, first)));
    found
}

/// `then` if all tests are met, and `otherwise` for each that is not.
fn tested(tests: Vec<Test>, then: Expr, otherwise: &Expr, ty: &Ty) -> Expr {
    tests.into_iter().rev().fold(then, |then, Test { pattern, value, start }| {
        let span = value.span.start..otherwise.span.end;
        let then = starting(start, then);
        let kind = match pattern {
            Some(pattern) => ExprKind::Match(Box::new(value), vec![(pattern, then), (Pattern::Any, otherwise.clone())]),
            None => ExprKind::If(Box::new(value), Box::new(then), Some(Box::new(otherwise.clone()))),
        };
        Expr { kind, ty: ty.clone(), span }
    })
}

/// One of the conditions of an `if` or `while`. `start` is what comes after it if the pattern fits.
struct Test {
    pattern: Option<Pattern>,
    value: Expr,
    start: Vec<Expr>,
}

/// The type parameter for a tuple with the values of a variant, next to the one with references to them.
fn own_values(part: &Param) -> Ty {
    Ty::Param(Param { index: part.index + 1, name: part.name.clone(), is_function: part.is_function, can_borrow: part.can_borrow })
}

/// How a pattern gets the values that it takes apart.
#[derive(Clone, Copy, PartialEq)]
enum Taking {
    Own,
    Ref,
    Mut,
}

/// What an arm of a `match` is written for.
enum Round {
    Plain,
    /// Every variant of a type parameter.
    Any(Ty),
    /// One variant of this type.
    One(Ty, usize, String),
    /// One of the patterns of `A(x) | B(x)`, and which of the outermost alternatives it belongs to.
    Joined(usize, ast::Pattern),
    /// There was a mistake in the `const for`.
    Wrong,
}

/// How often the program can have what an arm does, because of patterns such as `A(x) | B(x)`.
const MOST_COPIES: usize = 64;

/// The conditions of an `if`, and what happens if all of them are met.
enum Steps {
    Then(Expr),
    If(Expr, Box<Steps>),
    /// What a pattern has to start with, and what comes after it. Those that fit none of them do not meet the condition.
    Match(Expr, Vec<(Pattern, Vec<Expr>, Steps)>),
}

impl Steps {
    fn write(self, otherwise: &Expr, ty: &Ty) -> Expr {
        let (kind, span) = match self {
            Steps::Then(value) => return value,
            Steps::If(value, then) => {
                let span = value.span.clone();
                (ExprKind::If(Box::new(value), Box::new(then.write(otherwise, ty)), Some(Box::new(otherwise.clone()))), span)
            }
            Steps::Match(value, arms) => {
                let span = value.span.clone();
                let mut arms: Vec<_> = arms.into_iter().map(|(pattern, start, then)| (pattern, starting(start, then.write(otherwise, ty)))).collect();
                arms.push((Pattern::Any, otherwise.clone()));
                (ExprKind::Match(Box::new(value), arms), span)
            }
        };
        Expr { kind, ty: ty.clone(), span: span.start..otherwise.span.end.max(span.end) }
    }
}

/// The patterns in it.
fn parts(pattern: &ast::Pattern) -> Vec<&ast::Pattern> {
    match pattern {
        ast::Pattern::Name(_, members) => members.iter().flatten().collect(),
        ast::Pattern::Tuple(items, _) | ast::Pattern::Or(items, _) => items.iter().collect(),
        ast::Pattern::Fields(fields, _) => fields.iter().map(|(_, value)| value).collect(),
        ast::Pattern::Literal { .. } | ast::Pattern::Rest(_) => Vec::new(),
    }
}

fn has_alternatives(pattern: &ast::Pattern) -> bool {
    matches!(pattern, ast::Pattern::Or(..)) || parts(pattern).into_iter().any(has_alternatives)
}

/// The names of its variables, which are those of the first one if there are alternatives.
fn variables(pattern: &ast::Pattern, found: &mut Vec<Spanned<String>>) {
    match pattern {
        ast::Pattern::Name(name, None) | ast::Pattern::Rest(name) if name.0 != "_" && !name.0.starts_with(char::is_uppercase) => found.push(name.clone()),
        ast::Pattern::Or(patterns, _) => variables(&patterns[0], found),
        _ => parts(pattern).into_iter().for_each(|part| variables(part, found)),
    }
}

fn names_of(pattern: &ast::Pattern) -> Vec<String> {
    let mut found = Vec::new();
    variables(pattern, &mut found);
    let mut names: Vec<String> = found.into_iter().map(|(name, _)| name).collect();
    names.sort();
    names
}

/// Whether there are variables in patterns with a `|` between them.
fn is_joined(pattern: &ast::Pattern) -> bool {
    match pattern {
        ast::Pattern::Or(patterns, _) if patterns.iter().any(|pattern| !names_of(pattern).is_empty()) => true,
        _ => parts(pattern).into_iter().any(is_joined),
    }
}

/// A pattern without a variable that another one next to it has.
fn missing_name(pattern: &ast::Pattern) -> Option<(Span, String)> {
    if let ast::Pattern::Or(patterns, _) = pattern {
        let names: Vec<_> = patterns.iter().map(names_of).collect();
        for name in names.iter().flatten() {
            if let Some(index) = names.iter().position(|names| !names.contains(name)) {
                return Some((patterns[index].span().clone(), name.clone()));
            }
        }
    }
    parts(pattern).into_iter().find_map(missing_name)
}

/// How many patterns `spread` makes of it.
fn alternatives(pattern: &ast::Pattern) -> usize {
    let counts = parts(pattern).into_iter().map(alternatives);
    match pattern {
        _ if !is_joined(pattern) => 1,
        ast::Pattern::Or(..) => counts.fold(0, usize::saturating_add),
        _ => counts.fold(1, usize::saturating_mul),
    }
}

/// Without a `|` that has variables around it.
fn spread(pattern: &ast::Pattern) -> Vec<ast::Pattern> {
    if !is_joined(pattern) {
        return vec![pattern.clone()];
    }
    // Every way to choose one for each part
    let all = |parts: Vec<&ast::Pattern>| {
        parts.into_iter().fold(vec![Vec::new()], |found: Vec<Vec<ast::Pattern>>, part| {
            let choices = spread(part);
            found.iter().flat_map(|before| choices.iter().map(move |choice| [&before[..], &[choice.clone()]].concat())).collect()
        })
    };
    match pattern {
        ast::Pattern::Or(patterns, _) => patterns.iter().flat_map(spread).collect(),
        ast::Pattern::Name(name, _) => all(parts(pattern)).into_iter().map(|members| ast::Pattern::Name(name.clone(), Some(members))).collect(),
        ast::Pattern::Tuple(_, span) => all(parts(pattern)).into_iter().map(|items| ast::Pattern::Tuple(items, span.clone())).collect(),
        ast::Pattern::Fields(fields, span) => {
            let names = || fields.iter().map(|(name, _)| name.clone());
            all(parts(pattern)).into_iter().map(|values| ast::Pattern::Fields(names().zip(values).collect(), span.clone())).collect()
        }
        ast::Pattern::Literal { .. } | ast::Pattern::Rest(_) => vec![pattern.clone()],
    }
}

const NO_MUT_VALUES: &str = "all values of a variant together can only be read. Leave out the `.mut`";
const NOT_THIS_FIELD: &str = "the compiler has to know which field this is, since each has a type of its own. That is only so for the variable of a `const for field in T.fields`";
const NOT_THIS_VARIANT: &str = "the compiler has to know which variant this is. That is only so for the variable of a `const for variant in T.variants`";

/// What `**order` is for.
enum Needed<'n> {
    /// Whoever comes next knows that.
    Later,
    All,
    These(&'n [String]),
}

/// Before the first round, each variable gets its value.
fn taken_apart_first(infer: &Infer, tuples: Vec<Expr>, patterns: Vec<Vec<Pattern>>, place: &Span) -> Vec<Expr> {
    let mut items = Vec::new();
    for (value, patterns) in tuples.into_iter().zip(patterns) {
        // Nobody has to put them together, so what is in a variable is only borrowed.
        if let ExprKind::Tuple(values) = value.kind {
            items.extend(patterns.into_iter().zip(values).map(|(pattern, value)| {
                let place = value.span.clone();
                unit_expr(ExprKind::Destructure(pattern, Box::new(value), None), &place)
            }));
            continue;
        }
        let pattern = match infer.shallow(&value.ty) {
            Ty::Held(hold, _) => Pattern::Held(hold, Box::new(Pattern::Tuple(patterns))),
            _ => Pattern::Tuple(patterns),
        };
        items.push(unit_expr(ExprKind::Destructure(pattern, Box::new(value), None), place));
    }
    items
}

/// Where the body of a loop is written. What is around it in the tree can have the place of the whole loop.
fn text_of(body: &Expr) -> Span {
    match &body.kind {
        ExprKind::Round(inner) | ExprKind::PerField { body: inner, .. } => text_of(inner),
        _ => body.span.clone(),
    }
}

/// The value for one round of a `const for` in brackets, after `start`. A variable that is only read is the same as what it stands for: in `const for x in pair: x`, that is
/// `pair.0`. So this is exactly like `*pair`.
fn with_places(mut start: Vec<Expr>, mut value: Expr) -> Expr {
    fn is_taken(expr: &Expr, id: LocalId) -> bool {
        let mut found = match &expr.kind {
            ExprKind::Access(ast::AccessOp::Mut | ast::AccessOp::Give, place) | ExprKind::Assign(place, _) => permissions::Path::of(place).map_or(false, |path| path.root == id),
            ExprKind::Closure(closure) => closure.captures.iter().any(|capture| permissions::Path::of(&capture.place).map_or(false, |path| path.root == id)),
            _ => false,
        };
        expr.children(&mut |child| found |= is_taken(child, id));
        found
    }
    fn replace(expr: &mut Expr, id: LocalId, place: &Expr) {
        if matches!(expr.kind, ExprKind::Local(other) if other == id) {
            *expr = Expr { span: expr.span.clone(), ..place.clone() };
            return;
        }
        expr.children_mut(&mut |child| replace(child, id, place));
    }
    start.retain(|item| {
        let ExprKind::Let(id, place) = &item.kind else { return true };
        let is_all = matches!(value.kind, ExprKind::Local(other) if other == *id);
        if is_all || is_plain(place) && !is_taken(&value, *id) {
            replace(&mut value, *id, place);
            return false;
        }
        true
    });
    starting(start, value)
}

/// An arm that first sets the variables which it uses.
fn starting(mut start: Vec<Expr>, body: Expr) -> Expr {
    start.retain(|item| !matches!(&item.kind, ExprKind::Let(id, _) if !offers::is_used(&body, *id)));
    if start.is_empty() {
        return body;
    }
    let (ty, span) = (body.ty.clone(), body.span.clone());
    start.push(body);
    Expr { kind: ExprKind::Block(start), ty, span }
}

/// Whether the pattern has a `variant(...)` in it.
fn mentions(pattern: &ast::Pattern, variant: &str) -> bool {
    match pattern {
        ast::Pattern::Name((name, _), members) => name == variant || members.iter().flatten().any(|member| mentions(member, variant)),
        ast::Pattern::Tuple(items, _) | ast::Pattern::Or(items, _) => items.iter().any(|item| mentions(item, variant)),
        ast::Pattern::Fields(fields, _) => fields.iter().any(|(_, value)| mentions(value, variant)),
        ast::Pattern::Literal { .. } | ast::Pattern::Rest(_) => false,
    }
}

/// The variable that counts the rounds of a `const for`. No other name has a space.
fn position_name(index: usize) -> String {
    format!("round {}", index)
}

/// What is in a `Field` that the compiler knows.
fn position_of(value: &Expr) -> Option<(usize, String)> {
    let ExprKind::Record(fields) = &value.kind else { return None };
    match (&fields.first()?.1.kind, &fields.get(1)?.1.kind) {
        (ExprKind::Literal(Literal::Str(name)), ExprKind::Literal(Literal::Nat(position))) => Some((*position as usize, name.clone())),
        _ => None,
    }
}

fn plain_local(ty: Ty) -> Local {
    Local {
        name: String::new(),
        origin: None,
        ty,
        permission: None,
        is_param: false,
        is_captured: false,
        holding: Holding::Own,
        item: None,
        copy_of: None,
        part_of: None,
        body: None,
        known: None,
        part: None,
    }
}

/// Something that the compiler computes, and each `const if` around it.
struct Computed {
    what: What,
    guards: Vec<Guard>,
}

enum What {
    /// What a function without parameters gives, with the values for its first variables.
    Call(typed::Closure, Vec<(LocalId, Box<Known>)>),
    /// A condition, and the value in both cases. Only that one is looked at.
    Choice(Box<[Known; 3]>, Ty),
}

impl What {
    fn each_known(&self, each: &mut dyn FnMut(&Known)) {
        match self {
            What::Call(_, known) => known.iter().for_each(|(_, known)| each(known)),
            What::Choice(all, _) => all.iter().for_each(each),
        }
    }

    fn ty(&self) -> Ty {
        match self {
            What::Call(closure, _) => closure.result.clone(),
            What::Choice(_, ty) => ty.clone(),
        }
    }
}

/// The type of a value before its pattern takes it apart, if this is what the variable has.
fn type_before(known: &Known, ty: &Ty) -> Ty {
    match &known.value {
        KnownValue::Fixed(value) => value.ty.clone(),
        _ => ty.clone(),
    }
}

/// Call this function right here.
fn called_here(closure: typed::Closure, span: &Span) -> Expr {
    let ty = closure.result.clone();
    let function = Expr { ty: Ty::Func(Vec::new(), Box::new(ty.clone())), kind: ExprKind::Closure(Box::new(closure)), span: span.clone() };
    let shape = function.ty.clone();
    Expr { kind: ExprKind::Call(Callee::Value(Box::new(function), shape), Vec::new()), ty, span: span.clone() }
}

/// The items and states of loops that this value needs.
fn needed_items(known: &Known, found: &mut Items) {
    match &known.value {
        KnownValue::Is(_) | KnownValue::Outside(_) => {}
        KnownValue::Item(index) => drop(found.insert((*index, None), (0, Ty::Error))),
        KnownValue::State(index, state) => drop(found.insert((*index, Some(*state)), (0, Ty::Error))),
        KnownValue::Variant(part) => drop(found.insert((VARIANT, Some(part.index)), (0, Ty::Error))),
        KnownValue::Of(_, known) => known.iter().for_each(|(_, known)| needed_items(known, found)),
        KnownValue::Fixed(value) => {
            found.extend(value.loops.iter().map(|index| ((*index, Some(POSITION)), (0, Ty::Error))));
            found.extend(value.variants.iter().map(|part| ((VARIANT, Some(*part)), (0, Ty::Error))));
        }
    }
}

/// Let a function use these variables of the one around it. Gives what they are called in there.
fn capture_items(closure: &mut typed::Closure, needed: &Items, items: &Items, span: &Span) -> Items {
    let mut inside = Items::new();
    for key in needed.keys() {
        let (item, ty) = &items[key];
        let id = closure.body.locals.len();
        closure.body.locals.push(Local { name: "this item".to_string(), is_param: true, is_captured: true, ..plain_local(ty.clone()) });
        let place = Expr { kind: ExprKind::Local(*item), ty: ty.clone(), span: span.clone() };
        closure.captures.push(typed::Capture { place, id, changes: false });
        inside.insert(*key, (id, ty.clone()));
    }
    inside
}

/// Whether this certainly has a value, so that it does not matter if it is computed for nothing.
fn never_stops(expr: &Expr) -> bool {
    use BinaryOp::*;
    let mut is_safe = match &expr.kind {
        ExprKind::Literal(_) | ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::TypeName(_) | ExprKind::Fields(_) | ExprKind::Variants(_) | ExprKind::Tuple(_) | ExprKind::Coerce(_) => true,
        ExprKind::Access(op, _) => *op == ast::AccessOp::Share,
        ExprKind::Unary(op, _) => *op == UnaryOp::Not,
        ExprKind::Binary(_, op, _) => matches!(op, Eq | NotEq | Less | LessEq | Greater | GreaterEq | And | Or),
        _ => false,
    };
    expr.children(&mut |child| is_safe &= never_stops(child));
    is_safe
}

/// What is after a `=`, as a body.
fn as_control(value: &AssignExpr) -> ControlExpr {
    match value {
        AssignExpr::Expr(value) => ControlExpr::Expr(value.clone()),
        AssignExpr::BlockExpr(_, span) => ControlExpr::Block(ast::Block { body: vec![(Statement::Expr(Box::new(value.clone())), span.clone())] }),
    }
}

/// Only the lines of a body that change something for the compiler, as normal ones.
fn const_lines(body: &ControlExpr) -> Vec<Spanned<Statement>> {
    let ControlExpr::Block(block) = body else { return Vec::new() };
    let mut found = Vec::new();
    for (statement, span) in &block.body {
        let line = match statement {
            Statement::ConstLet(let_) => Statement::Let(let_.clone()),
            Statement::ConstAssign(name, value) => {
                let target = ast::Expr::QualifiedIdent(ast::QualifiedType { path: vec![name.clone()], type_args: Vec::new() });
                Statement::Assign(Box::new(ast::Assign { target: (target, name.1.clone()), op: None, value: value.clone() }))
            }
            Statement::Expr(value) => {
                let AssignExpr::BlockExpr(block, place) = &**value else { continue };
                let inner = |body: &ControlExpr| ControlExpr::Block(ast::Block { body: const_lines(body) });
                let is_empty = |body: &ControlExpr| matches!(body, ControlExpr::Block(block) if block.body.is_empty());
                let block = match &**block {
                    BlockExpr::If(if_) if if_.is_const => {
                        let branches: Vec<_> = if_.branches.iter().map(|(conditions, body)| (conditions.clone(), inner(body))).collect();
                        let else_body = (*if_.else_body).as_ref().map(inner);
                        if branches.iter().all(|(_, body)| is_empty(body)) && else_body.as_ref().map_or(true, is_empty) {
                            continue;
                        }
                        BlockExpr::If(ast::IfExpr { branches, else_body: Box::new(else_body), is_const: false })
                    }
                    BlockExpr::For(for_) if for_.is_const => {
                        let body = inner(&for_.body);
                        if is_empty(&body) {
                            continue;
                        }
                        BlockExpr::For(ast::ForExpr { body: Box::new(body), otherwise: None, ..for_.clone() })
                    }
                    _ => continue,
                };
                Statement::Expr(Box::new(AssignExpr::BlockExpr(Box::new(block), place.clone())))
            }
            Statement::Continue => Statement::Continue,
            // Nothing comes after a `return` either.
            Statement::Break(_) | Statement::Return(_) => Statement::Break(None),
            _ => continue,
        };
        found.push((line, span.clone()));
    }
    found
}

/// Whether the compiler could leave the loop with these lines in it.
fn has_break(lines: &[Spanned<Statement>]) -> bool {
    lines.iter().any(|(line, _)| match line {
        Statement::Break(_) => true,
        Statement::Expr(value) => match &**value {
            AssignExpr::BlockExpr(block, _) => match &**block {
                BlockExpr::If(if_) => if_.branches.iter().map(|(_, body)| body).chain(if_.else_body.iter()).any(|body| matches!(body, ControlExpr::Block(block) if has_break(&block.body))),
                _ => false,
            },
            _ => false,
        },
        _ => false,
    })
}

/// The variables that such lines change, except for those that they make.
fn changed_names(lines: &[Spanned<Statement>], found: &mut Vec<String>) {
    let mut own: Vec<&str> = Vec::new();
    let add = |name: &String, own: &[&str], found: &mut Vec<String>| {
        if !own.contains(&&name[..]) && !found.contains(name) {
            found.push(name.clone());
        }
    };
    for (line, _) in lines {
        match line {
            Statement::Let(let_) => {
                if let ast::Pattern::Name((name, _), None) = &let_.pattern {
                    own.push(name);
                }
            }
            Statement::Assign(assign) => {
                let ast::Expr::QualifiedIdent(name) = &assign.target.0 else { continue };
                add(&name.path[0].0, &own, found);
            }
            Statement::Expr(value) => {
                let AssignExpr::BlockExpr(block, _) = &**value else { continue };
                let bodies: Vec<&ControlExpr> = match &**block {
                    BlockExpr::If(if_) => if_.branches.iter().map(|(_, body)| body).chain(if_.else_body.iter()).collect(),
                    BlockExpr::For(for_) => vec![&*for_.body],
                    _ => continue,
                };
                for body in bodies {
                    let ControlExpr::Block(block) = body else { continue };
                    let mut inner = Vec::new();
                    changed_names(&block.body, &mut inner);
                    inner.iter().for_each(|name| add(name, &own, found));
                }
            }
            _ => {}
        }
    }
}

fn error_expr(span: &Span) -> Expr {
    Expr { kind: ExprKind::Error, ty: Ty::Error, span: span.clone() }
}

fn unit_expr(kind: ExprKind, span: &Span) -> Expr {
    Expr { kind, ty: Ty::unit(), span: span.clone() }
}

fn control_span(value: &ControlExpr) -> Option<Span> {
    match value {
        ControlExpr::Expr(value) => Some(value.1.clone()),
        ControlExpr::Block(block) => Some(block.body.first()?.1.start..block.body.last()?.1.end),
    }
}

/// The expressions that decide what this is, one for each branch.
fn results(value: &AssignExpr) -> Vec<Span> {
    fn block(value: &BlockExpr, found: &mut Vec<Span>) {
        match value {
            BlockExpr::Block(block) => match block.body.last() {
                Some((Statement::Expr(value), _)) => found.extend(results(value)),
                _ => {}
            },
            BlockExpr::If(if_) => {
                if_.branches.iter().for_each(|(_, body)| control(body, found));
                if_.else_body.iter().for_each(|body| control(body, found));
            }
            BlockExpr::Match(match_) => match_.branches.iter().for_each(|branch| control(&branch.body, found)),
            BlockExpr::For(ast::ForExpr { otherwise, .. }) | BlockExpr::While(ast::WhileExpr { otherwise, .. }) => {
                otherwise.iter().for_each(|body| control(body, found))
            }
        }
    }
    fn control(value: &ControlExpr, found: &mut Vec<Span>) {
        match value {
            ControlExpr::Expr(value) => found.extend(values_of(value)),
            ControlExpr::Block(value) => block(&BlockExpr::Block(value.clone()), found),
        }
    }
    let mut found = Vec::new();
    match value {
        AssignExpr::Expr(value) => return values_of(value),
        AssignExpr::BlockExpr(value, _) => block(value, &mut found),
    }
    found
}

fn has_spread(args: &Args) -> bool {
    args.iter().any(|(_, value)| matches!(value.0, ast::Expr::Spread(_)))
}

/// For a loop that only passes on its variable `one`: the `.share` of all is one of each, and what is new or given away moves.
fn each_whole(items: &Spanned<ast::Expr>, one: &Spanned<ast::Expr>) -> (Spanned<ast::Expr>, Spanned<ast::Expr>) {
    let access = |op| (ast::Expr::Access(Box::new(one.clone()), op), one.1.clone());
    match &items.0 {
        ast::Expr::Access(inner, ast::AccessOp::Share) => ((**inner).clone(), access(ast::AccessOp::Share)),
        ast::Expr::Access(_, ast::AccessOp::Give) | ast::Expr::Call(..) => (items.clone(), access(ast::AccessOp::Give)),
        _ => (items.clone(), one.clone()),
    }
}

/// Whether it stands for several values.
fn is_several(value: &Spanned<ast::Expr>) -> bool {
    matches!(value.0, ast::Expr::Spread(_) | ast::Expr::Unpack(_) | ast::Expr::Each(_))
}

/// `const if c: x` without an `else`, which is no element of a list if `c` is false.
fn is_optional(value: &Spanned<ast::Expr>) -> bool {
    matches!(&value.0, ast::Expr::Control(control) if matches!(&**control, BlockExpr::If(if_) if if_.is_const && if_.else_body.is_none()))
}

/// Whether there is something like that in the brackets.
fn has_several(expr: &ast::Expr) -> bool {
    match expr {
        ast::Expr::Call(_, args) | ast::Expr::Object(args) => args.iter().any(|(_, value)| is_several(value)),
        ast::Expr::Tuple(items) => items.iter().any(is_several),
        ast::Expr::List(items) => items.iter().any(|item| is_several(item) || is_optional(item)),
        _ => false,
    }
}

/// A variable, or a field of one.
fn is_plain(place: &Expr) -> bool {
    match &place.kind {
        ExprKind::Local(_) => true,
        ExprKind::Field(object, _) => is_plain(object),
        _ => false,
    }
}

fn values_of(value: &Spanned<ast::Expr>) -> Vec<Span> {
    match &value.0 {
        ast::Expr::Control(control) => results(&AssignExpr::BlockExpr(control.clone(), value.1.clone())),
        _ => vec![value.1.clone()],
    }
}
