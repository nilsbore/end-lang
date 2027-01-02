use std::collections::BTreeSet;
use std::fmt;

use crate::diagnostics::{Span, Spanned};

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    NotEq,
    Less,
    LessEq,
    Greater,
    GreaterEq,
    And,
    Or,
    /// These are written as methods, such as `a.bitAnd(b)`. Only the typed tree has them.
    BitAnd,
    BitOr,
    BitXor,
    ShiftLeft,
    ShiftRight,
    /// Without what does not fit
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    /// If the result does not fit. These give a `bool`.
    AddOverflows,
    SubOverflows,
    MulOverflows,
}

impl BinaryOp {
    /// What is computed without looking if it fits, or only to find that out
    pub fn plain(self) -> Option<BinaryOp> {
        Some(match self {
            BinaryOp::WrappingAdd | BinaryOp::AddOverflows => BinaryOp::Add,
            BinaryOp::WrappingSub | BinaryOp::SubOverflows => BinaryOp::Sub,
            BinaryOp::WrappingMul | BinaryOp::MulOverflows => BinaryOp::Mul,
            _ => return None,
        })
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Literal {
    Bool(bool),
    Nat(u64),
    Real(f64),
    Char(char),
    Str(String),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Generics {
    pub args: Vec<Item>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Item {
    pub name: String,
    pub name_span: Span,
    pub ty: Spanned<Type>,
    /// Only for a field: other modules do not see it.
    pub private: bool,
    /// `lazy` in front of a field or parameter: the program computes its default once, and not the compiler.
    pub is_lazy: bool,
    /// For a field or parameter: where the value after the `=` is, which is in `defaults` of the definition.
    pub default: Option<Span>,
    /// For a type parameter of a type or trait: what it is if nobody says it, as in `for T: type, Other: type = T`.
    pub default_type: Option<Spanned<Type>>,
}

impl Item {
    pub fn end(&self) -> usize {
        let of_type = self.default_type.as_ref().map(|ty| &ty.1);
        self.default.as_ref().or(of_type).map_or(self.ty.1.end, |value| value.end)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct EnumVariant {
    pub name: Spanned<String>,
    pub values: Vec<Spanned<Type>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LiteralType {
    Bool,
    Nat,
    Int,
    Real,
    Char,
    Str,
}

impl fmt::Display for LiteralType {
    fn fmt(&self, f: &mut fmt::Formatter) -> Result<(), fmt::Error> {
        match self {
            LiteralType::Char => write!(f, "char"),
            LiteralType::Str => write!(f, "str"),
            LiteralType::Int => write!(f, "int"),
            LiteralType::Nat => write!(f, "nat"),
            LiteralType::Real => write!(f, "real"),
            LiteralType::Bool => write!(f, "bool"),
        }
    }
}

/// A variable, or a field reached through one: `p.address.city`.
#[derive(Clone, Debug, PartialEq)]
pub struct Place {
    pub root: String,
    pub fields: Vec<String>,
}

impl fmt::Display for Place {
    fn fmt(&self, f: &mut fmt::Formatter) -> Result<(), fmt::Error> {
        write!(f, "{}", self.root)?;
        self.fields.iter().try_for_each(|field| write!(f, ".{}", field))
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum PermissionKind {
    Given,
    Ref,
    Mut,
}

/// What the holder of a value may do with it. `origins` are the places a `ref` or `mut` was
/// borrowed from, and are empty when not written out.
#[derive(Clone, Debug, PartialEq)]
pub struct Permission {
    pub kind: PermissionKind,
    pub origins: Vec<Spanned<Place>>,
}

impl fmt::Display for Permission {
    fn fmt(&self, f: &mut fmt::Formatter) -> Result<(), fmt::Error> {
        write!(
            f,
            "{}",
            match self.kind {
                PermissionKind::Given => "given",
                PermissionKind::Ref => "ref",
                PermissionKind::Mut => "mut",
            }
        )?;
        if !self.origins.is_empty() {
            let origins: Vec<_> = self.origins.iter().map(|o| o.0.to_string()).collect();
            write!(f, "[{}]", origins.join(", "))?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Type {
    /// `bool`, `str` and other names that are keywords.
    Literal(LiteralType),
    Ident(QualifiedType),
    /// The bound in `for T: type`.
    UniverseType,
    /// The bound in `for N: size`.
    AnySize,
    /// `fields ToJson` or `tuple Order` in a bound: what kind of type it is, and what all of its parts have.
    Parts(PartsKind, Box<Spanned<Self>>),
    /// A number as a type argument, as in `Array[f64, 3]`.
    Size(u64),
    /// `N + 1` or `2 * N` as a type argument. The parser also takes `N - 1`, for a better error.
    Arithmetic(Box<Spanned<Self>>, char, Box<Spanned<Self>>),
    /// `pass`: a type that is declared but not defined yet.
    Opaque,
    Tuple(Vec<Spanned<Self>>),
    Struct(Vec<Item>),
    Enum(Vec<EnumVariant>),
    /// `A & B`
    Intersection(Box<Spanned<Self>>, Box<Spanned<Self>>),
    /// `A | B`, a value of one of these types.
    Union(Vec<Spanned<Type>>),
    /// Parameters and result.
    Func(Vec<Spanned<Self>>, Box<Spanned<Self>>),
    Permission(Permission, Box<Spanned<Self>>),
    /// `dyn Show`
    Dyn(Box<Spanned<Self>>),
}

fn write_list<T>(
    f: &mut fmt::Formatter,
    items: &[T],
    mut item: impl FnMut(&mut fmt::Formatter, &T) -> fmt::Result,
) -> fmt::Result {
    for (index, value) in items.iter().enumerate() {
        if index > 0 {
            write!(f, ", ")?;
        }
        item(f, value)?;
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartsKind {
    /// A type with fields.
    Fields,
    /// An enum.
    Variants,
    /// Any tuple.
    Tuple,
}

impl PartsKind {
    /// They are only special in front of another type.
    pub fn from_word(word: &str) -> Option<Self> {
        match word {
            "fields" => Some(PartsKind::Fields),
            "variants" => Some(PartsKind::Variants),
            "tuple" => Some(PartsKind::Tuple),
            _ => None,
        }
    }
}

impl fmt::Display for PartsKind {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(match self {
            PartsKind::Fields => "fields",
            PartsKind::Variants => "variants",
            PartsKind::Tuple => "tuple",
        })
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Type::Literal(literal) => write!(f, "{}", literal),
            Type::Ident(ident) => write!(f, "{}", ident),
            Type::UniverseType => write!(f, "type"),
            Type::AnySize => write!(f, "size"),
            Type::Parts(kind, part) => match part.0 {
                Type::Intersection(..) => write!(f, "{} ({})", kind, part.0),
                _ => write!(f, "{} {}", kind, part.0),
            },
            Type::Size(size) => write!(f, "{}", size),
            Type::Arithmetic(left, operator, right) => {
                let part = |ty: &Type| match ty {
                    Type::Arithmetic(_, '+' | '-', _) if *operator == '*' => format!("({})", ty),
                    ty => ty.to_string(),
                };
                write!(f, "{} {} {}", part(&left.0), operator, part(&right.0))
            }
            Type::Opaque => write!(f, "pass"),
            Type::Tuple(items) => {
                write!(f, "(")?;
                write_list(f, items, |f, ty| write!(f, "{}", ty.0))?;
                write!(f, ")")
            }
            Type::Struct(fields) => {
                write!(f, "{{")?;
                write_list(f, fields, |f, field| write!(f, "{}: {}", field.name, field.ty.0))?;
                write!(f, "}}")
            }
            Type::Enum(variants) => {
                for variant in variants {
                    write!(f, "| {}", variant.name.0)?;
                    if !variant.values.is_empty() {
                        write!(f, "(")?;
                        write_list(f, &variant.values, |f, ty| write!(f, "{}", ty.0))?;
                        write!(f, ")")?;
                    }
                }
                Ok(())
            }
            Type::Intersection(a, b) => {
                let part = |ty: &Type| match ty {
                    Type::Union(_) => format!("({})", ty),
                    _ => ty.to_string(),
                };
                write!(f, "{} & {}", part(&a.0), part(&b.0))
            }
            Type::Union(types) => {
                for (index, ty) in types.iter().enumerate() {
                    write!(f, "{}{}", if index == 0 { "" } else { " | " }, ty.0)?;
                }
                Ok(())
            }
            Type::Func(parameters, result) => {
                write!(f, "(")?;
                write_list(f, parameters, |f, ty| write!(f, "{}", ty.0))?;
                write!(f, ") -> {}", result.0)
            }
            Type::Permission(permission, ty) => write!(f, "{} {}", permission, ty.0),
            Type::Dyn(trait_) => write!(f, "dyn {}", trait_.0),
        }
    }
}

/// `= 80` after a field or parameter. It is a constant without a name that the program could use. If it is `lazy` and has type
/// parameters, it is a function without parameters, which has a single value for each type (`FuncDef::is_lazy`).
#[derive(Debug)]
pub enum Default {
    Const(Const),
    Func(Func),
}

/// `the default of `Server.port``, or `limit` in backticks for other constants.
pub fn shown_constant(name: &str) -> String {
    match name.strip_suffix(" default") {
        Some(name) => format!("the default of `{}`", name),
        None => format!("`{}`", name),
    }
}

/// What such a constant or function is called. No name of a program has a space.
pub fn is_default(name: &str) -> bool {
    name.ends_with(" default")
}

#[derive(Debug)]
pub struct DefType {
    pub name: Spanned<String>,
    pub generics: Option<Generics>,
    /// `without copy`: values move, so there is never a second one by accident.
    pub without_copy: Option<Span>,
    pub ty: Spanned<Type>,
    /// The values of fields that can be left out, by their names.
    pub defaults: Vec<(String, Default)>,
    pub exported: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct QualifiedType {
    pub path: Vec<Spanned<String>>,
    pub type_args: Vec<Spanned<Type>>,
}

impl fmt::Display for QualifiedType {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let path: Vec<_> = self.path.iter().map(|part| part.0.as_str()).collect();
        write!(f, "{}", path.join("::"))?;
        if !self.type_args.is_empty() {
            write!(f, "[")?;
            write_list(f, &self.type_args, |f, ty| write!(f, "{}", ty.0))?;
            write!(f, "]")?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Open {
    pub ty: Spanned<Type>,
    pub generics: Option<Generics>,
    pub exported: bool,
}

/// `def MustUse & Change`: the type has this trait. If that has methods, it takes those that the trait offers.
#[derive(Debug)]
pub struct Implement {
    pub open: Open,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Close {
    pub ty: Spanned<Type>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FromImport {
    pub module_path: Vec<String>,
    pub module_span: Span,
    pub items: Vec<String>,
    pub item_spans: Vec<Span>,
    pub span: Span,
    /// Whether others can import the names from this module as well.
    pub exported: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub struct DirectImport {
    pub module_path: Vec<String>,
    pub module_span: Span,
    pub item: String,
    pub item_span: Span,
    pub span: Span,
    pub exported: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ImportStatement {
    From(FromImport),
    Direct(DirectImport),
}

#[derive(Clone, Debug)]
pub enum Expr {
    Literal(Literal),
    /// `f"{count} files"`. The text between the values is there as literals.
    Text(Vec<(Spanned<Self>, Option<Spanned<Format>>)>),
    Tuple(Vec<Spanned<Self>>),
    /// `[a, b]`: a `Vec`.
    List(Vec<Spanned<Self>>),
    /// `{x = 1, **other}`. What has no name is a `Spread`.
    Object(Vec<(Option<Spanned<String>>, Spanned<Self>)>),
    QualifiedIdent(QualifiedType),
    Unary(UnaryOp, Box<Spanned<Self>>),
    Binary(Box<Spanned<Self>>, BinaryOp, Box<Spanned<Self>>),
    Call(
        Box<Spanned<Self>>,
        Vec<(Option<Spanned<String>>, Spanned<Self>)>,
    ),
    /// `**value` in a call or an `Object`: all fields that are needed there, by their names.
    Spread(Box<Spanned<Self>>),
    /// `*pair` in a call: all values of a tuple, in their order.
    Unpack(Box<Spanned<Self>>),
    /// `const for x in pair: value` in brackets, which stands for several values. As in `T(const for field in T.fields: field = value)`, they can have names.
    Each(Box<EachArg>),
    Member(Box<Spanned<Self>>, Spanned<String>),
    /// `v[i]`. When the parser cannot tell this from type arguments, it is a `QualifiedIdent`.
    Index(Box<Spanned<Self>>, Box<Spanned<Self>>),
    /// `x.dyn`, which goes on the heap, and of which only its methods for a trait are known then
    Dyn(Box<Spanned<Self>>),
    /// `a..b`, `a..` or `..b`, which is only possible as an index
    Range(Option<Box<Spanned<Self>>>, Option<Box<Spanned<Self>>>),
    Access(Box<Spanned<Self>>, AccessOp),
    /// `value?` returns from the function if there is no value.
    Try(Box<Spanned<Self>>),
    Closure(Box<Closure>),
    /// An `if` or `match` inside of brackets.
    Control(Box<BlockExpr>),
    /// `const f(x)`, or `const:` and a block: computed by the compiler.
    Const(Box<ControlExpr>),
}

/// How a value in a text is shown, as in `f"{price:>8.2}"`.
#[derive(Clone, Debug, PartialEq)]
pub struct Format {
    pub digits: Digits,
    /// `<8` or `>8`: the side where the value is, and how wide the column is.
    pub column: Option<(Side, u32)>,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Digits {
    AsTheyAre,
    /// `.2`: so many after the point
    After(u32),
    /// `02`: at least so many, with zeros in front
    Whole(u32),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Side {
    Left,
    Right,
}

/// `fn(x, y: i32) => x + y`
#[derive(Clone, Debug)]
pub struct Closure {
    pub params: Vec<(Pattern, Option<Spanned<Type>>)>,
    pub result: Option<Spanned<Type>>,
    pub body: AssignExpr,
}

/// How a value is taken from a place: `x.give`, `x.share`, `x.ref`, `x.mut`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AccessOp {
    Give,
    Share,
    Ref,
    Mut,
}

#[derive(Debug)]
pub struct Trait {
    pub name: Spanned<String>,
    pub generics: Generics,
    pub members: Vec<Item>,
    /// Whoever implements it has to say this too, if a method changes the value.
    pub without_copy: Option<Span>,
    /// The names of the parameters of each member, or none.
    pub params: Vec<Vec<Spanned<String>>>,
    /// The type parameters of each member, which whoever calls it decides, as in `visit: (T, U) -> U for U: type`.
    pub member_generics: Vec<Option<Generics>>,
    pub exported: bool,
}

#[derive(Debug)]
pub struct Const {
    /// The program computes it when it first uses it, and not the compiler.
    pub is_lazy: bool,
    pub name: Spanned<String>,
    pub ty: Spanned<Type>,
    pub generics: Option<Generics>,
    pub value: Box<Spanned<Expr>>,
    pub exported: bool,
}

/// A value in brackets that is there for each value of a tuple or variant, or for each field.
#[derive(Clone, Debug)]
pub struct EachArg {
    pub pattern: Pattern,
    pub type_name: Option<Spanned<String>>,
    pub items: Spanned<Expr>,
    /// The name in front of the `=`, which has to be the variable for a field.
    pub field: Option<Spanned<String>>,
    pub value: Spanned<Expr>,
}

#[derive(Clone, Debug)]
pub struct Assign {
    /// A variable or a field of one. The parser accepts nothing else.
    pub target: Spanned<Expr>,
    /// For `target += value` and so on
    pub op: Option<BinaryOp>,
    pub value: Box<AssignExpr>,
}

#[derive(Clone, Debug)]
pub struct Let {
    pub pattern: Pattern,
    pub ty: Option<Spanned<Type>>,
    pub value: Box<AssignExpr>,
    /// `let Some(x) = value else: ...`, which has to leave the function if the pattern does not fit.
    pub otherwise: Option<ControlExpr>,
}

/// Something that has to be true or, as in `let Some(x) = value`, a pattern that has to fit.
#[derive(Clone, Debug)]
pub struct Condition {
    pub pattern: Option<Pattern>,
    pub value: Spanned<Expr>,
}

#[derive(Clone, Debug)]
pub struct ForExpr {
    pub pattern: Pattern,
    pub expr: Box<Spanned<Expr>>,
    pub body: Box<ControlExpr>,
    /// What happens if no `break` stops the loop.
    pub otherwise: Option<ControlExpr>,
    /// `const for`: the compiler knows what this goes through.
    pub is_const: bool,
    /// `F` in `const for field: F in T.fields`, a name for the type of the field.
    pub type_name: Option<Spanned<String>>,
}

#[derive(Clone, Debug)]
pub struct WhileExpr {
    /// More than one only if there is a pattern.
    pub conditions: Vec<Condition>,
    pub body: Box<ControlExpr>,
    pub otherwise: Option<ControlExpr>,
}

#[derive(Clone, Debug)]
pub enum Pattern {
    /// `_`, a variable, or a variant with patterns for its values.
    Name(Spanned<String>, Option<Vec<Self>>),
    /// A number, which can be negative, a text, a character or a `bool`.
    Literal { value: Literal, negative: bool, span: Span },
    Tuple(Vec<Self>, Span),
    /// `{name, age = 3}`. Of `name`, there is also a pattern for a variable, with the same place.
    Fields(Vec<(Spanned<String>, Self)>, Span),
    /// `*values` for all values of a variant.
    Rest(Spanned<String>),
    /// `1 | 2`: any of them, which have no variables.
    Or(Vec<Self>, Span),
}

impl Pattern {
    pub fn span(&self) -> &Span {
        match self {
            Pattern::Name((_, span), _) | Pattern::Rest((_, span)) | Pattern::Tuple(_, span) | Pattern::Fields(_, span) | Pattern::Or(_, span) | Pattern::Literal { span, .. } => span,
        }
    }
}

#[derive(Clone, Debug)]
pub struct MatchBranch {
    /// `const for variant in T.variants:` before it, so it is there for each of them.
    pub each: Option<(Spanned<String>, Spanned<Expr>)>,
    pub pattern: Pattern,
    /// What is after an `if`. Without it, there is none.
    pub conditions: Vec<Condition>,
    pub body: Box<ControlExpr>,
}

#[derive(Clone, Debug)]
pub struct MatchExpr {
    pub expr: Box<Spanned<Expr>>,
    pub branches: Vec<MatchBranch>,
}

#[derive(Clone, Debug)]
pub struct IfExpr {
    /// The `if`, and every `elif`. There are only several conditions if one has a pattern.
    pub branches: Vec<(Vec<Condition>, ControlExpr)>,
    pub else_body: Box<Option<ControlExpr>>,
    /// `const if`, which the compiler decides.
    pub is_const: bool,
}

#[derive(Clone, Debug)]
pub enum Statement {
    Expr(Box<AssignExpr>),
    Let(Box<Let>),
    /// `const let n = 0`, a variable of the compiler. It never has an `else`.
    ConstLet(Box<Let>),
    /// `const n = n + 1`
    ConstAssign(Spanned<String>, Box<AssignExpr>),
    Assign(Box<Assign>),
    Return(Option<Box<AssignExpr>>),
    Break(Option<Box<AssignExpr>>),
    Continue,
    /// The next value of a generator.
    Yield(Box<AssignExpr>),
}

#[derive(Clone, Debug)]
pub struct Block {
    pub body: Vec<Spanned<Statement>>,
}

#[derive(Clone, Debug)]
pub enum BlockExpr {
    For(ForExpr),
    While(WhileExpr),
    Match(MatchExpr),
    If(IfExpr),
    Block(Block),
}

#[derive(Clone, Debug)]
pub enum ControlExpr {
    Expr(Box<Spanned<Expr>>),
    Block(Block),
}

#[derive(Clone, Debug)]
pub enum AssignExpr {
    Expr(Box<Spanned<Expr>>),
    BlockExpr(Box<BlockExpr>, Span),
}

#[derive(Debug)]
pub struct Func {
    pub ty: Option<Spanned<Type>>,
    pub ident: String,
    pub ident_span: Span,
    pub args: Vec<Item>,
    /// The last one is `*values` or `**values`, for any number of arguments.
    pub rest: Option<PartsKind>,
    /// The values of parameters that can be left out, by their names.
    pub defaults: Vec<(String, Default)>,
    pub rtn: Spanned<Type>,
    pub generics: Option<Generics>,
    pub body: Box<AssignExpr>,
    pub exported: bool,
    /// There is a `const` in its body.
    pub has_const: bool,
    /// There is a `yield` in its body, but not only in a function without a name or a `const`. So it is a generator.
    pub has_yield: bool,
    /// `def test "name" = ...`. The name includes the quotes, so it is none that a program can use.
    pub is_test: bool,
}

#[derive(Debug)]
pub enum Def {
    Func(Func),
    Type(DefType),
    Trait(Trait),
    Const(Const),
    Open(Open),
    Close(Close),
    Implement(Implement),
    Import(ImportStatement),
}

#[derive(Debug)]
pub struct Program {
    pub defs: Vec<Def>,
    /// Names in the brackets after others, some of which are sizes: `width` of `Array[i32, width]`, but also `T` of `Vec[T]` and `i` of `v[i]`.
    pub maybe_sizes: BTreeSet<String>,
}
