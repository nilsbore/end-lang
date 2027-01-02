//! Checks the result of the type checker, independently of how it was found.
//!
//! In a typed tree all conversions are explicit, so everywhere else types must simply be equal.
//! A violation is a bug in the compiler. This runs in debug builds.

use super::permissions::{is_mut, passing, Passing};
use super::infer::Infer;
use super::typed::*;
use super::types::*;
use crate::ast::{AccessOp, BinaryOp, Literal, UnaryOp};

pub fn verify(checked: &Checked) {
    let env = &checked.env;
    for (module, bodies) in checked.modules.iter().enumerate() {
        assert_eq!(bodies.funcs.len(), env.modules[module].funcs.len());
        assert_eq!(bodies.consts.len(), env.modules[module].consts.len());
        for (index, (def, body)) in env.modules[module].funcs.iter().zip(&bodies.funcs).enumerate() {
            if checked.skipped.contains(&FuncId { module, index }) || env.is_offer(FuncId { module, index }) || env.any_shape(FuncId { module, index }).is_some() {
                continue;
            }
            let params = body.locals.iter().zip(&def.params);
            assert!(body.locals.len() >= def.params.len());
            params.for_each(|(local, param)| assert_eq!(local.ty, param.ty));
            Verifier::run(env, &def.generics, &end_of(def, body), body);
        }
        for (def, body) in env.modules[module].consts.iter().zip(&bodies.consts) {
            Verifier::run(env, &[], &def.ty, body);
        }
    }
}

/// What the body of a function gives at its end.
fn end_of(def: &FuncDef, body: &Body) -> Ty {
    match &body.yields {
        Some(_) => Ty::unit(),
        None => def.given().with_hidden(&body.hidden),
    }
}

struct Verifier<'a> {
    env: &'a Env,
    infer: Infer<'a>,
    locals: &'a [Local],
    result: &'a Ty,
    yields: Option<&'a Ty>,
    /// The types of the loops around this that a `break` can leave.
    loops: Vec<Ty>,
}

impl<'a> Verifier<'a> {
    fn run(env: &'a Env, generics: &'a [GenericParam], result: &'a Ty, body: &'a Body) {
        let infer = Infer::new(env, generics);
        let mut verifier = Verifier { env, infer, locals: &body.locals, result, yields: body.yields.as_ref(), loops: Vec::new() };
        body.locals.iter().for_each(|local| verifier.known(&local.ty));
        verifier.expr(&body.value);
        verifier.gives(&body.value, result);
    }

    fn known(&self, ty: &Ty) {
        let unknown = ty.any(&mut |ty| matches!(ty, Ty::Meta(_) | Ty::Error));
        assert!(!unknown, "unknown type {:?}", ty);
    }

    fn equal(&mut self, a: &Ty, b: &Ty) {
        assert!(self.infer.unify(a, b), "{} is not {}", self.env.show(a), self.env.show(b));
    }

    /// The expression has exactly this type, or never finishes.
    fn gives(&mut self, expr: &Expr, ty: &Ty) {
        if expr.ty != Ty::Never {
            assert!(self.infer.unify(&expr.ty, ty), "{:?} is not {}", expr, self.env.show(ty));
        }
    }

    /// Like `gives`, for branches. Without a result, they can have any type.
    fn branch(&mut self, expr: &Expr, ty: &Ty) {
        if !ty.is_unit() {
            self.gives(expr, ty);
        }
    }

    fn all(&mut self, exprs: &[Expr], types: &[Ty]) {
        assert_eq!(exprs.len(), types.len());
        for (expr, ty) in exprs.iter().zip(types) {
            self.expr(expr);
            self.gives(expr, ty);
        }
    }

    fn expr(&mut self, expr: &Expr) {
        let env = self.env;
        let bool_ = Ty::Prim(Prim::Bool);
        let ty = &expr.ty;
        self.known(ty);
        match &expr.kind {
            ExprKind::Builtin => {}
            ExprKind::Fields(_) | ExprKind::Variants(_) | ExprKind::TypeName(_) | ExprKind::Default(_) | ExprKind::PerField { .. } | ExprKind::Build { .. } => panic!("this has to be written out: {:?}", expr),
            ExprKind::Fixed(..) => panic!("this has to be a constant: {:?}", expr),
            ExprKind::Error => panic!("an error was not reported: {:?}", expr),
            ExprKind::Literal(literal) => assert!(
                match (literal, ty) {
                    (Literal::Bool(_), Ty::Prim(Prim::Bool))
                    | (Literal::Char(_), Ty::Prim(Prim::Char))
                    | (Literal::Str(_), Ty::Prim(Prim::String))
                    | (Literal::Real(_), Ty::Prim(Prim::Float(_))) => true,
                    (Literal::Nat(_), Ty::Prim(prim)) => prim.is_number(),
                    _ => false,
                },
                "{:?}",
                expr
            ),
            ExprKind::Local(id) => self.equal(&self.locals[*id].ty, ty),
            ExprKind::Size(size) => {
                assert!(matches!(size, Ty::Size(_) | Ty::Param(_) | Ty::Sum(..)), "{:?}", size);
                self.equal(&Ty::Prim(Prim::Int(32, true)), ty);
            }
            ExprKind::Const(id) => self.equal(&env.const_(*id).ty, ty),
            ExprKind::Func(id, args) => {
                let (params, result) = self.signature(*id, args);
                let func = env.func(*id);
                let written = |(ty, param): (Ty, &ParamDef)| match passing(param) {
                    Passing::Mut => Ty::held(Hold::MutParam, ty),
                    _ => ty,
                };
                let params = params.into_iter().zip(&func.params).map(written).collect();
                self.equal(&Ty::Func(params, Box::new(given(&func.result_permission, result))), ty);
            }
            ExprKind::Closure(closure) => {
                let locals = &closure.body.locals;
                for Capture { place, id, .. } in &closure.captures {
                    self.expr(place);
                    self.gives(place, &locals[*id].ty);
                }
                let params = locals[..closure.params].iter().map(|local| match is_mut(&local.permission) {
                    true => Ty::held(Hold::MutParam, local.ty.clone()),
                    false => local.ty.clone(),
                });
                let func = Ty::Func(params.collect(), Box::new(closure.result.clone()));
                let changes = closure.captures.iter().any(|capture| capture.changes);
                let shape = match ty {
                    Ty::Own(own) => own.shape(),
                    ty => ty.clone(),
                };
                self.equal(&if changes { Ty::held(Hold::Mut, func) } else { func }, &shape);
                Verifier::run(env, &self.infer.generics, &closure.result, &closure.body);
            }
            ExprKind::Tuple(items) => match ty {
                Ty::Tuple(types) => self.all(items, types),
                _ => panic!("{:?}", expr),
            },
            ExprKind::Record(values) => {
                let mut fields = self.infer.facts(ty).fields;
                for (name, value) in values {
                    self.expr(value);
                    self.gives(value, &fields.remove(name).expect("a known field, once"));
                }
                assert!(fields.is_empty(), "missing {:?}", fields);
            }
            ExprKind::Variant(index, values) => match ty {
                Ty::Named(id, args) => {
                    let variant = &env.variants(*id).expect("an enum")[*index];
                    let types: Vec<_> = variant.values.iter().map(|ty| ty.subst(args)).collect();
                    self.all(values, &types);
                }
                _ => panic!("{:?}", expr),
            },
            ExprKind::Dyn(inner) => {
                self.expr(inner);
                assert!(matches!(ty, Ty::Dyn(_)), "{:?}", expr);
            }
            ExprKind::OneOf(inner) => {
                self.expr(inner);
                assert!(matches!(ty, Ty::Union(types) if types.contains(&inner.ty)), "{:?}", expr);
            }
            ExprKind::Name(inner) => {
                self.expr(inner);
                assert!(matches!(ty, Ty::Named(..)));
                let base = self.infer.underlying(ty).expect("a type based on another");
                self.gives(inner, &base);
            }
            ExprKind::Field(object, name) => {
                self.expr(object);
                match object.ty.unheld() {
                    // Only in what is written once for all tuples.
                    Ty::Tuple(items) => self.equal(&items[name.parse::<usize>().expect("a position")], ty),
                    _ => self.equal(&self.infer.facts(&object.ty).fields[name].clone(), ty),
                }
            }
            ExprKind::Index(object, index) => {
                self.expr(object);
                self.expr(index);
                let element = self.infer.element(&object.ty).expect("a `Vec`");
                self.equal(&element, ty);
                assert!(matches!(index.ty, Ty::Prim(Prim::Int(..))));
            }
            ExprKind::List(items) => {
                let element = self.infer.element(ty).expect("a `Vec`");
                if let Some((_, size)) = self.infer.as_array(ty) {
                    self.equal(&size, &Ty::Size(items.len() as u64));
                }
                self.all(items, &vec![element; items.len()]);
            }
            ExprKind::Convert(inner) => {
                self.expr(inner);
                assert!(matches!((&inner.ty, ty), (Ty::Prim(_), Ty::Prim(_))));
            }
            ExprKind::Access(op, inner) => {
                self.expr(inner);
                match op {
                    AccessOp::Ref => self.equal(&Ty::held(Hold::Ref, inner.ty.unheld().clone()), ty),
                    AccessOp::Share => self.equal(inner.ty.unheld(), ty),
                    AccessOp::Give | AccessOp::Mut => self.equal(&inner.ty, ty),
                }
            }
            ExprKind::Unary(op, inner) => {
                self.expr(inner);
                self.gives(inner, ty);
                assert!(match (op, ty) {
                    (UnaryOp::Not, ty) => *ty == bool_,
                    (UnaryOp::Neg, Ty::Prim(prim)) => prim.is_number(),
                    _ => false,
                });
            }
            ExprKind::Binary(left, op, right) => {
                self.expr(left);
                self.expr(right);
                let count = Ty::Prim(Prim::Int(32, true));
                let operand = if left.ty == Ty::Never { &right.ty } else { &left.ty };
                let is_shift = matches!(op, BinaryOp::ShiftLeft | BinaryOp::ShiftRight);
                self.gives(right, if is_shift { &count } else { operand });
                assert!(matches!(operand, Ty::Prim(_) | Ty::Never), "{:?}", expr);
                match op {
                    BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem | BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor | BinaryOp::ShiftLeft | BinaryOp::ShiftRight
                    | BinaryOp::WrappingAdd | BinaryOp::WrappingSub | BinaryOp::WrappingMul => {
                        self.equal(operand, ty)
                    }
                    BinaryOp::And | BinaryOp::Or => {
                        self.equal(operand, &bool_);
                        self.equal(ty, &bool_);
                    }
                    _ => self.equal(ty, &bool_),
                }
            }
            ExprKind::Call(callee, args) => self.call(callee, args, ty),
            ExprKind::Coerce(inner) => {
                self.expr(inner);
                assert!(self.infer.coerce(&inner.ty, ty), "{:?}", expr);
            }
            ExprKind::Block(items) => {
                items.iter().for_each(|item| self.expr(item));
                match ty {
                    Ty::Never => assert!(items.iter().any(|item| item.ty == Ty::Never)),
                    ty if ty.is_unit() => {}
                    ty => self.gives(items.last().expect("a value"), ty),
                }
            }
            ExprKind::Let(id, value) => {
                self.expr(value);
                self.gives(value, &self.locals[*id].ty);
            }
            ExprKind::Destructure(pattern, value, otherwise) => {
                self.expr(value);
                self.pattern(pattern, &value.ty);
                if let Some(otherwise) = otherwise {
                    self.expr(otherwise);
                    assert_eq!(otherwise.ty, Ty::Never);
                }
            }
            ExprKind::Assign(target, value) => {
                let mut root = &**target;
                while let ExprKind::Field(inner, _) | ExprKind::Index(inner, _) | ExprKind::Access(_, inner) =
                    &root.kind
                {
                    root = inner;
                }
                assert!(matches!(root.kind, ExprKind::Local(_)) || root.gives_mut(self.infer.env));
                self.expr(target);
                self.expr(value);
                self.gives(value, &target.ty);
            }
            ExprKind::Return(value) => {
                let result = self.result;
                match value {
                    Some(value) => {
                        self.expr(value);
                        self.gives(value, result);
                    }
                    None => self.equal(&Ty::unit(), result),
                }
            }
            ExprKind::Yield(value) => {
                let item = self.yields.expect("only generators have a `yield`");
                self.expr(value);
                self.gives(value, item);
                assert!(ty.is_unit());
            }
            ExprKind::If(condition, then, otherwise) => {
                self.expr(condition);
                self.gives(condition, &bool_);
                self.expr(then);
                self.branch(then, ty);
                match otherwise {
                    Some(otherwise) => {
                        self.expr(otherwise);
                        self.branch(otherwise, ty);
                    }
                    None => assert!(ty.is_unit()),
                }
            }
            ExprKind::Otherwise(first, second) => {
                self.expr(first);
                self.branch(first, ty);
                self.expr(second);
                self.branch(second, ty);
            }
            ExprKind::Leave | ExprKind::Continue => assert_eq!(*ty, Ty::Never),
            ExprKind::Loop(loop_, otherwise) => {
                self.loops.push(ty.clone());
                self.expr(loop_);
                self.loops.pop();
                match otherwise {
                    Some(otherwise) => {
                        self.expr(otherwise);
                        self.branch(otherwise, ty);
                    }
                    None => self.branch(loop_, ty),
                }
            }
            ExprKind::Round(body) => self.expr(body),
            ExprKind::Break(value) => {
                assert_eq!(*ty, Ty::Never);
                let result = self.loops.last().expect("a loop around this").clone();
                match value {
                    Some(value) => {
                        self.expr(value);
                        self.branch(value, &result);
                    }
                    None => assert!(result.is_unit() || result == Ty::Never),
                }
            }
            ExprKind::While(condition, body) => {
                self.expr(condition);
                self.gives(condition, &bool_);
                self.expr(body);
            }
            ExprKind::For(id, values, body) => {
                self.expr(values);
                let element = self.infer.element(&values.ty).unwrap_or(Ty::Prim(Prim::Int(32, true)));
                self.equal(&element, &self.locals[*id].ty);
                self.expr(body);
            }
            ExprKind::Match(value, arms) => {
                self.expr(value);
                for (pattern, body) in arms {
                    self.pattern(pattern, &value.ty);
                    self.expr(body);
                    self.branch(body, ty);
                }
            }
        }
    }

    fn signature(&self, id: FuncId, args: &[Ty]) -> (Vec<Ty>, Ty) {
        let def = self.env.func(id);
        assert_eq!(def.generics.len(), args.len());
        args.iter().for_each(|ty| self.known(ty));
        let params = def.params.iter().map(|param| param.ty.subst(args)).collect();
        (params, def.result.subst(args))
    }

    fn call(&mut self, callee: &Callee, args: &[(usize, Expr)], ty: &Ty) {
        let env = self.env;
        let (params, result) = match callee {
            Callee::Func(id, type_args) => {
                let generics = &env.func(*id).generics;
                for (param, arg) in generics.iter().zip(type_args) {
                    let bound = param.bound.subst(type_args);
                    assert_eq!(self.infer.unsatisfied(arg, &bound), None);
                }
                let (params, result) = self.signature(*id, type_args);
                (params, given(&env.func(*id).result_permission, result))
            }
            Callee::TraitMember { trait_, member, ty, args: own } => {
                self.known(ty);
                assert!(self.infer.implementation(ty, trait_).is_ok());
                let member = &env.trait_(trait_.id).members[*member];
                trait_.args.iter().chain(own).for_each(|ty| self.known(ty));
                let self_type = [&trait_.with(ty)[..], own].concat();
                for (param, arg) in member.generics.iter().zip(own) {
                    assert_eq!(self.infer.unsatisfied(arg, &param.bound.subst(&self_type)), None);
                }
                let params = member.params.iter().map(|param| param.ty.subst(&self_type)).collect();
                (params, given(&member.result_permission, member.result.subst(&self_type)))
            }
            Callee::Value(function, shape) => {
                self.expr(function);
                let found = self.infer.function_shape(&function.ty);
                assert!(found.map_or(false, |found| self.infer.unify(&found, shape)), "{:?}", function);
                let Ty::Func(params, result) = shape else { panic!("{:?} is not a function", function) };
                for (index, arg) in args {
                    let is_mut = matches!(arg.kind, ExprKind::Access(AccessOp::Mut, _) | ExprKind::Call(..));
                    assert!(is_mut || !params[*index].as_param().1, "{:?}", arg);
                }
                (params.iter().map(|param| param.as_param().0.clone()).collect(), (**result).clone())
            }
        };
        let mut indices: Vec<_> = args.iter().map(|(index, _)| *index).collect();
        indices.sort();
        assert_eq!(indices, (0..params.len()).collect::<Vec<_>>());
        for (index, arg) in args {
            self.expr(arg);
            self.gives(arg, &params[*index]);
        }
        if *ty != Ty::Never {
            self.equal(&result, ty);
        }
    }

    fn pattern(&mut self, pattern: &Pattern, ty: &Ty) {
        match pattern {
            Pattern::Any => {}
            Pattern::Each { .. } => panic!("this has to be written out: {:?}", pattern),
            Pattern::Bind(id) => self.equal(&self.locals[*id].ty, ty),
            Pattern::Held(hold, inner) => match ty {
                Ty::Held(other, ty) if hold == other => self.pattern(inner, ty),
                _ => panic!("{:?} for {:?}", pattern, ty),
            },
            Pattern::Or(patterns) => patterns.iter().for_each(|pattern| self.pattern(pattern, ty)),
            Pattern::Tuple(values) => {
                let Ty::Tuple(types) = ty else { panic!("{:?} for {:?}", pattern, ty) };
                assert_eq!(values.len(), types.len());
                for (value, ty) in values.iter().zip(types) {
                    self.pattern(value, ty);
                }
            }
            Pattern::Fields { of, fields, .. } => {
                self.equal(of, ty);
                for ty in ty.members() {
                    let known = self.infer.facts(ty).fields;
                    fields.iter().for_each(|(name, value)| self.pattern(value, &known[name]));
                }
            }
            Pattern::Is(value) => {
                self.expr(value);
                assert_eq!(self.infer.facts(ty).base.as_ref(), Some(&value.ty), "{:?} for {:?}", pattern, ty);
            }
            Pattern::Part(part, inner) => {
                assert!(part.members().iter().all(|part| ty.members().contains(part)), "{:?} for {:?}", pattern, ty);
                self.pattern(inner, part);
            }
            Pattern::Several { of, part, inner } => {
                self.equal(&Ty::Union(of.clone()), ty);
                assert!(part.members().iter().all(|part| of.contains(part)), "{:?} for {:?}", pattern, ty);
                self.pattern(inner, part);
            }
            Pattern::Variant { of: Cases::Union(cases), index, values } => {
                self.equal(&Ty::Union(cases.clone()), ty);
                self.pattern(&values[0], &cases[*index]);
            }
            Pattern::Variant { of: Cases::Enum(enum_), index, values } => {
                let Ty::Named(id, args) = ty else { panic!("{:?} for {:?}", pattern, ty) };
                assert_eq!(id, enum_);
                let variant = &self.env.variants(*enum_).expect("an enum")[*index];
                assert_eq!(values.len(), variant.values.len());
                for (value, ty) in values.iter().zip(&variant.values) {
                    self.pattern(value, &ty.subst(args));
                }
            }
        }
    }
}
