//! Functions and types that are written in C.
//!
//! A module `sqlite.end` can have a file `sqlite.c` next to it. `def f(...) -> T = c` is a function in there, and `def type A = c` a
//! handle, which is something that only the C code knows how to use and release. `header` declares all of them for C, so that `clang` finds
//! mistakes on that side. There is nothing in the language that could be used wrongly: no pointers, and no conversions.

use super::infer::Infer;
use super::permissions::{passing, Passing};
use super::typed::{Body, Checked, ExprKind};
use super::types::*;
use crate::ast::{AssignExpr, Expr, QualifiedType, Type};
use crate::diagnostics::Diagnostic;
use std::collections::BTreeSet;
use std::fmt::Write;

/// The word for them, unless the module has something with that name.
pub const WORD: &str = "c";

/// For somebody who uses it without that.
pub const NO_FILE: &str = ". If this is written in C, that goes into a file next to this one, with the same name and `.c`. A package also needs a `[c]` in its `dacapo.toml`";

/// A value that C gets, or gives.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Cross {
    Prim(Prim),
    Text,
    /// A `Vec` of numbers.
    List(Prim),
    Handle(TypeId),
    /// An `Option`, whose `None` is a null pointer.
    MaybeHandle(TypeId),
    /// Only for arguments: C can call it until its own function is done.
    Function,
}

#[derive(Debug)]
pub enum Gives {
    Nothing,
    One(Cross),
    /// C gets a pointer to a struct with these.
    Record(Vec<(String, Cross)>),
}

pub fn is_word(name: &QualifiedType) -> bool {
    matches!(&name.path[..], [(text, _)] if text == WORD) && name.type_args.is_empty()
}

pub fn is_type(ty: &Type) -> bool {
    matches!(ty, Type::Ident(name) if is_word(name))
}

pub fn is_body(body: &AssignExpr) -> bool {
    matches!(body, AssignExpr::Expr(expr) if matches!(&expr.0, Expr::QualifiedIdent(name) if is_word(name)))
}

/// Whether the body of this function is in C.
pub fn is_foreign(env: &Env, id: FuncId, body: &AssignExpr) -> bool {
    let module = &env.modules[id.module];
    let is_param = env.func(id).params.iter().any(|param| param.name.as_deref() == Some(WORD));
    module.has_c && is_body(body) && !is_param && !module.scope.contains_key(WORD)
}

pub fn cross(env: &Env, ty: &Ty) -> Option<Cross> {
    let handle = |ty: &Ty| match ty {
        Ty::Named(id, _) if env.type_(*id).is_foreign => Some(*id),
        _ => None,
    };
    let infer = Infer::new(env, &[]);
    match ty {
        ty if lent(env, ty).is_some() => Some(Cross::Function),
        Ty::Prim(Prim::String) => Some(Cross::Text),
        Ty::Prim(prim) => Some(Cross::Prim(*prim)),
        ty if handle(ty).is_some() => handle(ty).map(Cross::Handle),
        Ty::Named(id, args) if Some(*id) == env.prelude_type("Option") => handle(&args[0]).map(Cross::MaybeHandle),
        ty => match infer.as_vec(ty) {
            Some(Ty::Prim(prim)) if prim.is_number() => Some(Cross::List(prim)),
            _ => None,
        },
    }
}

/// What a function gets from C, and what it gives back.
pub fn lent(env: &Env, ty: &Ty) -> Option<(Vec<(Cross, Ty)>, Option<Prim>)> {
    let Ty::Func(params, result) = ty.unheld() else { return None };
    let params = params.iter().map(|ty| match ty {
        Ty::Held(Hold::MutParam, _) => None,
        ty => cross(env, ty.unheld()).filter(|cross| *cross != Cross::Function).map(|cross| (cross, ty.unheld().clone())),
    });
    let result = match &**result {
        ty if ty.is_unit() => None,
        Ty::Prim(prim) if *prim != Prim::String => Some(*prim),
        _ => return None,
    };
    Some((params.collect::<Option<_>>()?, result))
}

pub fn gives(env: &Env, ty: &Ty) -> Option<Gives> {
    if ty.is_unit() {
        return Some(Gives::Nothing);
    }
    if let Some(one) = cross(env, ty).filter(|one| *one != Cross::Function) {
        return Some(Gives::One(one));
    }
    let fields = Infer::new(env, &[]).facts(ty).fields;
    let fields = fields.into_iter().map(|(name, ty)| Some((name, cross(env, &ty).filter(|one| *one != Cross::Function)?))).collect::<Option<Vec<_>>>()?;
    if fields.is_empty() { None } else { Some(Gives::Record(fields)) }
}

/// Whether C can have such a function.
pub fn check(env: &Env, id: FuncId) -> Vec<Diagnostic> {
    const ALLOWED: &str = "numbers, `bool`, `char`, `String`, a `Vec` of numbers, and types that are `= c`";
    let def = env.func(id);
    let mut errors = Vec::new();
    let mut error = |message: String, span: &crate::diagnostics::Span| errors.push(Diagnostic::new(message, span.clone()));
    if !matches!(def.owner, Owner::Module) || def.is_test {
        error("only a function without a type can be written in C. Call it from the method".to_string(), &def.span);
    } else if !def.generics.is_empty() {
        let message = match def.generics.iter().any(|param| param.is_implicit && param.is_function()) {
            true => "C cannot get a function of any type. Write a `dyn (A) -> B`, or a `mut dyn (A) -> B` if it can change something",
            false => "a function that is written in C cannot have type parameters",
        };
        error(message.to_string(), &def.span);
    } else {
        for param in &def.params {
            let is_function = matches!(param.ty.unheld(), Ty::Func(..));
            if is_function && lent(env, &param.ty).is_none() {
                let message = format!(
                    "C cannot call a `{}`. Such a function can get {}, and give a number, `bool`, `char` or nothing",
                    env.show(&param.ty),
                    ALLOWED
                );
                error(message, &param.span);
            } else if passing(param) != Passing::Borrow && !is_function {
                error("C only borrows its arguments. Leave out `given` and `mut`".to_string(), &param.span);
            } else if cross(env, &param.ty).is_none() && !param.ty.has_error() {
                error(format!("C cannot get a `{}`, only {}", env.show(&param.ty), ALLOWED), &param.span);
            }
        }
        if def.result_permission.is_some() {
            error("what C gives cannot be borrowed".to_string(), &def.span);
        } else if gives(env, &def.result).is_none() && !def.result.has_error() {
            error(format!("C cannot give a `{}`, only {}, or a record of these", env.show(&def.result), ALLOWED), &def.span);
        }
    }
    errors
}

/// How the C code of a module calls its functions and types: `sqlite` for `database/sqlite.end` and `sqlite/mod.end`. The name of the
/// package is not a part of it, since that is only there if others use it.
fn prefix(path: &str) -> String {
    match path.rsplit(['.', '/']).next() {
        Some("") | None => "main".to_string(),
        Some(name) => name.to_string(),
    }
}

/// The name in the compiled program, which no other package can have.
pub fn symbol(env: &Env, id: FuncId) -> String {
    let mut symbol = "end_c".to_string();
    for part in env.modules[id.module].path.split(['.', '/']).chain([&env.func(id).name[..]]) {
        let _ = write!(symbol, "_{}{}", part.len(), part);
    }
    symbol
}

/// What C calls to call a function that it got as an argument.
pub fn bridge_symbol(env: &Env, id: FuncId, param: usize) -> String {
    format!("{}_{}", symbol(env, id), param)
}

fn c_number(prim: Prim) -> &'static str {
    match prim {
        Prim::Bool => "bool",
        Prim::Char => "uint32_t",
        Prim::Int(8, true) => "int8_t",
        Prim::Int(16, true) => "int16_t",
        Prim::Int(32, true) => "int32_t",
        Prim::Int(_, true) => "int64_t",
        Prim::Int(8, false) => "uint8_t",
        Prim::Int(16, false) => "uint16_t",
        Prim::Int(32, false) => "uint32_t",
        Prim::Int(_, false) => "uint64_t",
        Prim::Float(64) => "double",
        Prim::Float(_) => "float",
        Prim::String => unreachable!("a text is a `Cross::Text`"),
    }
}

/// Names of fields and parameters that mean something else in C.
fn c_name(name: &str) -> String {
    const WORDS: &str = " auto bool break case char const continue default do double else enum extern false float for goto if inline int long \
        register restrict return short signed sizeof static struct switch true typedef union unsigned void volatile while NULL ";
    if WORDS.contains(&format!(" {} ", name)) { format!("{}_", name) } else { name.to_string() }
}

/// What every C file can use. The functions are in `runtime.c`.
const COMMON: &str = include_str!("../codegen/foreign.h");

/// Those of a module that are written in C.
pub fn functions(checked: &Checked, module: usize) -> Vec<FuncId> {
    let bodies = checked.modules[module].funcs.iter().enumerate();
    let is_in_c = |(_, body): &(usize, &Body)| matches!(body.value.kind, ExprKind::Builtin);
    bodies.filter(is_in_c).map(|(index, _)| FuncId { module, index }).collect()
}

fn handle_name(env: &Env, id: TypeId) -> String {
    format!("{}_{}", prefix(&env.modules[id.module].path), env.type_(id).name)
}

/// What C gives, as a result or to a function.
fn given_type(env: &Env, cross: Cross) -> String {
    match cross {
        Cross::Prim(prim) => format!("{} ", c_number(prim)),
        Cross::Text => "end_new_text *".to_string(),
        Cross::List(prim) => format!("end_new_{}s *", env.show(&Ty::Prim(prim))),
        Cross::Handle(id) | Cross::MaybeHandle(id) => format!("{} *", handle_name(env, id)),
        Cross::Function => unreachable!("C has no functions to give"),
    }
}

/// Declares the functions and types of a module for its C file, which has to include it.
pub fn header(env: &Env, module: usize, funcs: &[FuncId]) -> String {
    let own = prefix(&env.modules[module].path);
    let mut handles = BTreeSet::new();
    let handle = |id: TypeId| handle_name(env, id);
    let mut text = String::new();
    for id in funcs {
        let def = env.func(*id);
        let name = format!("{}_{}", own, def.name);
        let mut params = Vec::new();
        for (index, param) in def.params.iter().enumerate() {
            let Some(cross) = cross(env, &param.ty) else { continue };
            let ty = match cross {
                Cross::Function => {
                    let own = format!("{}_{}", name, param.name.as_deref().unwrap_or_default());
                    let Some((params, result)) = lent(env, &param.ty) else { continue };
                    let mut args = vec![format!("struct {} *{}", own, c_name(param.name.as_deref().unwrap_or_default()))];
                    for (index, (cross, _)) in params.iter().enumerate() {
                        if let Cross::Handle(id) | Cross::MaybeHandle(id) = cross {
                            handles.insert(*id);
                        }
                        args.push(format!("{}value{}", given_type(env, *cross), index + 1));
                    }
                    let result = result.map_or("void", c_number);
                    let symbol = bridge_symbol(env, *id, index);
                    // Only for those that can be kept, there is something to call `end_keep` with.
                    let inside = if passing(param) == Passing::Own { " { end_kept kept; }" } else { "" };
                    let _ = write!(text, "\nstruct {}{};\n{} {}({}) END_SYMBOL(\"{}\");\n", own, inside, result, own, args.join(", "), symbol);
                    format!("struct {} *", own)
                }
                Cross::Prim(prim) => format!("{} ", c_number(prim)),
                Cross::Text => "const end_text *".to_string(),
                Cross::List(prim) => format!("const end_{}s *", env.show(&Ty::Prim(prim))),
                Cross::Handle(id) | Cross::MaybeHandle(id) => {
                    handles.insert(id);
                    format!("{} *", handle(id))
                }
            };
            params.push(ty + &c_name(param.name.as_deref().unwrap_or_default()));
        }
        let mut given = |cross: Cross| {
            if let Cross::Handle(id) | Cross::MaybeHandle(id) = cross {
                handles.insert(id);
            }
            given_type(env, cross)
        };
        let result = match gives(env, &def.result) {
            None | Some(Gives::Nothing) => "void ".to_string(),
            Some(Gives::One(one)) => given(one),
            Some(Gives::Record(fields)) => {
                let fields: String = fields.iter().map(|(name, cross)| format!("    {}{};\n", given(*cross), c_name(name))).collect();
                let _ = write!(text, "\n// All of this is zero in the beginning.\ntypedef struct {{\n{}}} {}_result;", fields, name);
                params.push(format!("{}_result *result", name));
                "void ".to_string()
            }
        };
        let params = if params.is_empty() { "void".to_string() } else { params.join(", ") };
        let _ = write!(text, "\n{}{}({}) END_SYMBOL(\"{}\");\n", result, name, params, symbol(env, *id));
    }
    let handles: String = handles.into_iter().map(|id| format!("typedef struct {0} {0};\n", handle(id))).collect();
    format!("{}\n// Of this module\n\n{}{}", COMMON, handles, text)
}
