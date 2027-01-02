use super::{check, Source};
use crate::parser::parse_program;

/// Check modules given as (path, source). Errors are `path:line: message`.
fn run(modules: &[(&str, &str)], threads: usize) -> Result<(), Vec<String>> {
    let programs: Vec<_> = modules
        .iter()
        .map(|(_, source)| parse_program(source).expect("the test program should parse"))
        .collect();
    let sources: Vec<_> = modules
        .iter()
        .zip(&programs)
        .map(|((path, _), program)| Source { path: path.to_string(), imports: Default::default(), has_c: false, program })
        .collect();
    check(&sources, threads).map(|_| ()).map_err(|errors| {
        let show = |(module, error): (usize, crate::diagnostics::Diagnostic)| {
            let (path, source) = modules[module];
            let (line, _) = crate::diagnostics::line_and_column(source, error.span.start);
            format!("{}:{}: {}", path, line, error.message)
        };
        errors.into_iter().map(show).collect()
    })
}

pub fn accepts(source: &str) {
    accepts_modules(&[("", source)]);
}

pub fn rejects(source: &str, message: &str) {
    rejects_modules(&[("", source)], message);
}

fn accepts_modules(modules: &[(&str, &str)]) {
    if let Err(errors) = run(modules, 2) {
        panic!("should be accepted, but:\n{}", errors.join("\n"));
    }
}

/// For tests about what can change, where it does not matter if something uses the new value.
fn accepts_changes(source: &str) {
    let errors = run(&[("", source)], 2).err().unwrap_or_default();
    let others: Vec<_> = errors.iter().filter(|error| !error.contains("this has no effect, because nothing uses")).collect();
    assert!(others.is_empty(), "should be accepted, but:\n{:#?}", others);
}

fn rejects_modules(modules: &[(&str, &str)], message: &str) {
    match run(modules, 2) {
        Ok(_) => panic!("should be rejected with: {}", message),
        // That one is easily forgotten in a test about something else.
        Err(errors) => assert!(
            errors.iter().any(|error| error.contains(message))
                && (message.contains("without copy") || !errors.iter().any(|error| error.contains("has to say `without copy`"))),
            "expected: {}\nfound:\n{}",
            message,
            errors.join("\n")
        ),
    }
}

/// Definitions that many tests use.
const COMMON: &str = "
def type Person = {name: String, age: i32}
def type Pet = {name: String, age: i32}
def type Option for T: type = | None | Some(T)
def trait Show for T: type = {show: (T) -> String}
open Show & Person
def show(p: Person) -> String = p.name
close Show & Person
";

fn accepts_with_common(source: &str) {
    accepts(&format!("{}{}", COMMON, source));
}

fn rejects_with_common(source: &str, message: &str) {
    rejects(&format!("{}{}", COMMON, source), message);
}

// Numbers

#[test]
fn literals_take_the_type_they_are_used_as() {
    accepts(
        "
def a(x: u8) -> u8 = x + 1
def b(x: f64) -> f64 = 2 * x
def c() -> i64 =
    let x = 1
    let y: i64 = x
    x + y
def d(n: u32) -> () =
    let i = 0
    while i < n:
        i = i + 1
def e() -> f32 = 1 + 2.5
def f() -> (u8, f64) = (1, 2)
",
    );
    rejects("def a(x: i64, y: i32) -> i64 = x + y", "`+` cannot be applied to `i64` and `i32`");
    rejects("def a() -> i32 = 1.5", "found a number with a decimal point");
    rejects("def a() -> i32 =\n    let x = 1\n    let y: i64 = x\n    x", ":4: expected `i32`, found `i64`");
}

#[test]
fn literals_must_fit() {
    accepts("def a: u8 = 255\ndef b: i8 = -128\ndef c: u64 = 18446744073709551615");
    rejects("def a: u8 = 256", "`256` does not fit in `u8`");
    rejects("def a: i8 = 128", "`128` does not fit in `i8`");
    rejects("def a: i8 = -129", "`-129` does not fit in `i8`");
    rejects("def a: u8 = -1", "`-1` does not fit in `u8`");
    rejects("def a() -> i32 =\n    let x = 3000000000\n    1", "does not fit in `i32`");
    rejects("def a(x: u8) -> u8 = -x", "`u8` cannot be negative");
}

#[test]
fn operators_need_matching_operands() {
    accepts("def a(x: String) -> bool = x + \"!\" == \"hi!\" and 'a' < 'b' and true != false");
    accepts("def a(x: bool) -> bool = x < true and max(x, false)");
    rejects("def a(x: bool) -> bool = x + true", "`+` cannot be applied to `bool`");
    rejects("def a(x: i32) -> bool = (1 < x) < 3", "`<` cannot be applied to `bool` and an integer");
    rejects("def a(x: String) -> String = x - x", "`-` cannot be applied to `String`");
    rejects("def a(x: i32) -> bool = x and true", "expected `bool`, found `i32`");
    rejects("def a(x: i32) -> bool = not x", "expected `bool`, found `i32`");
    rejects("def a(x: String) -> String = -x", "`-` needs a number");
    rejects_with_common("def f(a: Person, b: Person) -> bool = a == b", "`==` cannot be applied");
}

#[test]
fn operators_on_other_types_are_methods() {
    let vector = "
def type V = {x: i32}
open Add & V
def add(a: V, b: V) -> V = V(x = a.x + b.x)
close Add & V
def (Multiply[i32] & V).multiply(self: V, by: i32) -> V = V(x = self.x * by)
def V.divide(self: V, by: i32) -> V = self
";
    accepts_with_common(&format!("{}def f(a: V) -> V = a + a * 2 + a", vector));
    accepts_with_common("def double(x: T) -> T for T: Add = x + x");
    rejects_with_common(&format!("{}def f(a: V) -> V = a - a", vector), "needs the trait `Subtract`, which `V` does not implement. Write `def (Subtract & V).subtract(a: V, b: V) -> V = ...`");
    // A method with that name is not enough.
    rejects_with_common(&format!("{}def f(a: V) -> V = a / 2", vector), "Write `def (Divide[i32] & V).divide(a: V, b: i32) -> V = ...`");
    rejects_with_common(&format!("{}def f(a: V) -> bool = a == a", vector), "needs the trait `Equal`");
    rejects_with_common("def double(x: T) -> T for T: Show = x + x", "needs the trait `Add`, which `T` does not implement. Write `for T: Show & Add`");
}

#[test]
fn a_minus_in_front_uses_a_trait() {
    accepts("def type V = {x: i32}\ndef (Negate & V).negate(self: V) -> V = {x = -self.x}\ndef f(a: V) -> V = - -a\ndef g(x: T) -> T for T: Negate = -x\ndef h(a: V) -> i32 = g(a).x + g(1)");
    rejects("def type V = {x: i32}\ndef f(a: V) -> V = -a", "Other types need the trait `Negate`. Write `def (Negate & V).negate(self: V) -> V = ...`");
    rejects("def f(a: T) -> T for T: Add = -a", "Write `for T: Add & Negate`");
    rejects("def f(a: T) -> T for T: Negate = -a\ndef g(a: u8) -> u8 = f(a)", "`u8` does not implement `Negate`");
    // A method with that name is not enough.
    rejects("def type V = {x: i32}\ndef V.negate(self: V) -> V = self\ndef f(a: V) -> V = -a", "`-` needs a number, found `V`");
}

#[test]
fn an_index_uses_a_trait() {
    let rows = "
def type Rows without copy = {all: Vec[Vec[i32]]}
def (Index[String, Vec[i32]] & Rows).elementAt(self: Rows, key: String) -> ref[self] Vec[i32] = self.all[key.len()]
def (IndexMut[String, Vec[i32]] & Rows).changeElementAt(self: mut Rows, key: String) -> mut[self] Vec[i32] = self.all[key.len()].mut
def type Fixed without copy = {all: Vec[i32]}
def (Index[i32, i32] & Fixed).elementAt(self: Fixed, key: i32) -> i32 = self.all[key]
";
    let with = |body: &str| format!("{}{}", rows, body);
    accepts(&with("def f(r: mut Rows) -> () =\n    r[\"a\"][0] += r[\"b\"][1]\n    r[\"a\"].mut.push(r[\"a\"].len())\n    r[\"\"] = r[\"a\"].share"));
    accepts(&with("def f(r: Rows) -> ref[r] Vec[i32] = r[\"a\"]"));
    accepts("def f(c: mut C, key: K) -> () for C: IndexMut[K, i32], K: type = c[key] += c[key]\ndef g(v: mut Vec[i32]) -> () = f(v.mut, 0)");
    rejects(&with("def f(r: Rows) -> Vec[i32] = r[1]"), "expected `String`, found an integer");
    rejects(&with("def f(r: Rows) -> () = r[\"a\"][0] = 1"), "`r` can only be read here");
    rejects(&with("def f(r: Rows) -> Vec[i32] = r[\"a\"]"), "this is only borrowed");
    for change in ["f[0] = 1", "f[0] += 1", "change(f[0].mut)"] {
        rejects(&with(&format!("def change(n: mut i32) -> () = n = 1\ndef g(f: mut Fixed) -> () = {}", change)), "the elements of `Fixed` can only be read with `[...]`. To change them, `Fixed` needs the trait `IndexMut`");
    }
    // What is borrowed cannot change, as with a list.
    rejects(&with("def f(r: mut Rows) -> i32 =\n    let row = r[\"a\"]\n    r[\"b\"] = []\n    row.len()"), "cannot be changed while it is borrowed");
    rejects(&with("def f(r: mut Rows) -> () =\n    let row = r[\"a\"].mut\n    r[\"b\"] = []\n    row.mut.push(1)"), "cannot be changed while it is borrowed");
    rejects(&with("def keep(*values: T) -> T for T: tuple type = values.share\ndef f(r: mut Rows) -> () =\n    let kept = keep(r[\"a\"])\n    r[\"b\"] = []\n    print(kept)"), "cannot be changed while it is borrowed");
    // What a loop goes through is only there for an index if the type says so.
    let bag = "
def type Bag without copy = {all: Vec[String]}
open Collection[String, i32] & Bag
def nextPlace(self: Bag, place: given Option[i32]) -> Option[i32] = self.all.nextPlace(place.give)
def itemAt(self: Bag, place: i32) -> ref[self] String = self.all[place]
close Collection[String, i32] & Bag
";
    rejects(&format!("{}def f(b: Bag) -> String = b[0]", bag), "Write `def Index[i32, String] & Bag` to use the places of a loop");
    accepts(&format!("{}def Index[i32, String] & Bag\ndef f(b: Bag) -> String = b[0]", bag));
    rejects(&format!("{}def Index[i32, String] & Bag\ndef IndexMut[i32, String] & Bag", bag), "CollectionMut");
    rejects("def type P = {x: i32}\ndef f(p: P) -> i32 = p[0]", "as in `def (Index[i32, T] & P).elementAt(self: P, key: i32) -> ref[self] T = ...`");
    // `map[key] = value` adds a key, which the trait does not say.
    rejects("def f(c: mut IndexMut[String, i32]) -> () = c[\"a\"] = 1\ndef g(m: mut Map[String, i32]) -> () = f(m.mut)", "does not implement `IndexMut[String, i32]`");
}

// Structure and names

#[test]
fn names_are_strict_and_fields_are_not() {
    accepts_with_common(
        "
def name(x: {name: String}) -> String = x.name
def f(a: Person, b: Pet) -> String = name(a) + name(b) + name({name = \"c\"})
def g(a: Person) -> {age: i32} = a
",
    );
    rejects_with_common(
        "def f(a: Pet) -> Person = a",
        "expected `Person`, found `Pet`. It has the fields, but it was not declared as `Person`",
    );
    rejects_with_common(
        "def f() -> Person =\n    let a = {name = \"a\", age = 1}\n    a",
        "it was not declared as `Person`",
    );
    rejects_with_common("def f(a: {name: String}) -> {age: i32} = a", "which has no field `age`");
    rejects_with_common("def f(a: Person) -> {name: i32} = a", "field `name` must be `i32`, not `String`");
}

#[test]
fn fields_inside_fields_convert_too() {
    accepts_with_common(
        "
def type House = {owner: Person, rooms: i32}
def f(h: House) -> {owner: {name: String}} = h
",
    );
}

#[test]
fn type_arguments_do_not_convert() {
    rejects_with_common(
        "def f(a: Option[Person]) -> Option[{name: String}] = a",
        "expected `Option[{name: String}]`, found `Option[Person]`",
    );
    rejects_with_common("def f(a: (Person, i32)) -> ({name: String}, i32) = a", "expected `({name: String}, i32)`");
    rejects_with_common("def f(a: Option[dyn (Person) -> i32]) -> Option[dyn ({age: i32}) -> i32] = a", "found `Option[dyn (Person) -> i32]`");
    // A literal is checked part by part, so its parts do convert.
    accepts_with_common("def f(a: Person) -> (Option[{name: String}], {age: i32}) = (Some(a), a)");
}

#[test]
fn intersections_combine_names_and_fields() {
    accepts_with_common(
        "
def type Tagged = {tag: i32}
def f(x: Person & Tagged) -> String = x.name + x.tag.toString()
def g(x: Tagged & Person) -> String = f(x)
def h(x: Person & {tag: i32}) -> i32 = x.tag
def i(x: Person & {name: String}) -> Person = x
def j(x: Option[Person]) -> Option[Person & {name: String}] = x
def make() -> Person & Tagged = {name = \"a\", age = 1, tag = 2}
def both() -> String = f(make()) + make().show()
",
    );
    rejects_with_common(
        "def type Tagged = {tag: i32}\ndef f(x: Person & {tag: i32}) -> Person & Tagged = x",
        "it was not declared as `Tagged`",
    );
    rejects("def type A = {x: i32}\ndef f(a: A & {x: String}) -> i32 = 1", "field `x` cannot be both");
    rejects("def f(a: i32 & String) -> i32 = 1", "no value can have both");
    rejects_with_common("def f(a: Option[i32] & Option[String]) -> i32 = 1", "no value can have both");
    rejects_with_common("def f(a: Option[i32] & {x: i32}) -> i32 = 1", "cannot have fields");
    rejects_with_common("def f(a: i32 & {x: i32}) -> i32 = 1", "cannot be combined");
}

#[test]
fn a_type_defined_from_another_is_new() {
    let point = "
def type Point for T: type = {x: T, y: T}
def type Point2D = Point[f64]
";
    accepts(&format!("{}def f(p: Point2D) -> Point[f64] = p\ndef g() -> Point2D = {{x = 1, y = 2}}", point));
    accepts(&format!("{}def f(p: Point2D) -> f64 = p.x + Point2D(x = 1.0, y = 2.0).y", point));
    rejects(&format!("{}def f(p: Point[f64]) -> Point2D = p", point), "it was not declared as `Point2D`");
    rejects(&format!("{}def f(p: Point2D) -> Point[f32] = p", point), "expected `Point[f32]`");
}

#[test]
fn types_can_name_a_number_or_tuple() {
    let metres = "def type Metres = f64\ndef type Pair = (i32, String)\n";
    accepts(&format!(
        "{}
def a: Metres = 3.5
def b(x: f64) -> Metres = Metres(x)
def c(x: Metres) -> f64 = x + 1.0
def d(x: Metres) -> String = x.toString()
def e: Pair = (1, \"a\")
def f(x: Pair) -> (i32, String) = x
def g: Metres = -2
",
        metres
    ));
    rejects(&format!("{}def b(x: f64) -> Metres = x", metres), "expected `Metres`, found `f64`");
    rejects(&format!("{}def b(x: Metres) -> Metres = x + x", metres), "expected `Metres`, found `f64`");
    rejects(&format!("{}def b: Metres = \"a\"", metres), "expected `Metres`, found `String`");
    rejects(&format!("{}def b() -> Metres = Metres(1.0, 2.0)", metres), "built from exactly one value");
}

#[test]
fn object_literals_have_exactly_the_fields() {
    rejects_with_common("def a: Person = {name = \"a\"}", "missing field `age` of `Person`");
    rejects_with_common("def a: Person = {name = \"a\", age = 1, x = 2}", "`Person` has no field `x`");
    rejects_with_common("def a: Person = {name = \"a\", age = 1, age = 2}", "field `age` is repeated");
    rejects_with_common("def a() -> Person = Person(\"a\", 1)", "name the fields of `Person`");
    rejects_with_common("def a() -> Person = Person", "`Person` is a type, not a value");
    rejects_with_common("def a() -> i32 = {name = 1}", "expected `i32`");
}

#[test]
fn bad_definitions() {
    rejects("def type A = B\ndef type B without copy = A", "`A` is defined as itself");
    rejects("def type A = A & {x: i32}", "`A` is defined as itself");
    rejects("def type A = {x: i32}\ndef type A = {y: i32}", ":2: `A` is already defined");
    rejects("def f() -> i32 = 1\ndef f: i32 = 1", "`f` is already defined");
    rejects("def type A = {x: i32, x: i32}", "field `x` is repeated");
    rejects("def type A = | B | B", "variant `B` is repeated");
    rejects("def f(a: i32, a: i32) -> i32 = a", "parameter `a` is repeated");
    rejects("def f(a: Nope) -> i32 = 1", "type `Nope` is not defined");
    rejects("def f(a: int) -> i32 = 1", "`int` does not say how large it is");
    rejects("def f(a: i32[i32]) -> i32 = 1", "takes 0 type arguments, but 1 was given");
    rejects_with_common("def f(a: Option) -> i32 = 1", "`Option` takes 1 type argument, but 0 were given");
    rejects_with_common("def f() -> Show = 1", "`i32` does not implement `Show`");
    rejects_with_common("def type Kept = {a: Option[Show]}", "`Show` is a trait, and cannot be a type here, because only parameters and results of functions can have one in their type");
    rejects("def f(a: i32) -> ref[b] String = \"\"", "`b` is not a parameter");
    rejects("def type A = {x: mut String}", "`mut` cannot be used inside another type yet");
}

#[test]
fn types_can_contain_themselves() {
    accepts_with_common(
        "
def type List for T: type without copy = | End | Item(T, List[T])
def type Tree without copy = {value: i32, children: List[Tree], parent: Option[Tree]}
def sum(list: List[i32]) -> i32 = match list:
    | End => 0
    | Item(first, rest) => first + sum(rest)
def count(tree: Tree) -> i32 = tree.value + forest(tree.children)
def forest(trees: List[Tree]) -> i32 = match trees:
    | End => 0
    | Item(first, rest) => count(first) + forest(rest)
def three: i32 = sum(Item(1, Item(2, End)))
",
    );
}

// Generics

#[test]
fn type_arguments_are_inferred() {
    accepts_with_common(
        "
def same(x: given T) -> T for T: type = x
def pair(x: given T, y: given U) -> (T, U) for T: type, U: type = (x.give, y.give)
def either(x: given Option[T], y: given T) -> T for T: type = match x:
    | None => y
    | Some(z) => z
def a() -> i64 = same(5)
def b() -> (Option[u8], String) = pair(Some(3), \"a\")
def c() -> Person = either(None, Person(name = \"a\", age = 1))
def d() -> Option[Person] = Some({name = \"a\", age = 1})
def e() -> i64 = same[i64](1)
def f() -> i32 =
    let x = None
    either(x, 1)
def g() -> (i32) -> i32 = same
",
    );
    rejects_with_common("def f() -> i32 =\n    let x = None\n    1", "cannot tell what `T` of `Option` is here");
    rejects_with_common(
        "def f(a: Option[i32], b: Option[String]) -> i32 = 1\ndef g() -> i32 =\n    let x = None\n    f(x, x)",
        "expected `Option[String]`, found `Option[i32]`",
    );
    rejects("def f(x: T, y: T) -> T for T: type = x\ndef g() -> i32 = f(1, \"a\")", "expected an integer, found `String`");
    rejects("def f(x: T) -> T for T: type = x\ndef g() -> i32 = f[i32, i32](1)", "`f` takes 1 type argument, but 2 were");
}

#[test]
fn a_type_parameter_is_only_itself() {
    rejects("def f(x: T) -> T for T: type = 1", "expected `T`, found an integer");
    rejects("def f(x: T) -> U for T: type, U: type = x", "expected `U`, found `T`");
    rejects_with_common("def f(x: T) -> T for T: Person = Person(name = \"a\", age = 1)", "expected `T`, found `Person`");
    accepts_with_common("def f(x: T) -> Person for T: Person = x");
    accepts_with_common("def f(x: T) -> String for T: Person & Show = x.name + x.show()");
    rejects_with_common("def f(x: T) -> String for T: type = x.name", "`T` has no field `name`");
    rejects_with_common("def f(x: T) -> String for T: type = x.show()", "`T` has no method `show`");
}

#[test]
fn circular_bounds_and_types_end() {
    rejects("def f(a: T) -> T for T: T = a", "a type parameter cannot be the bound");
    rejects("def f(a: T) -> i32 for T: U, U: T = a", "a type parameter cannot be the bound");
    rejects("def type Same for T: type = T\ndef f(a: T) -> i32 for T: Same[T] = a", "expected `i32`, found `T`");
    accepts_with_common(
        "
def type A without copy = {x: i32, next: Option[A & {x: i32}]}
def f(a: given A, b: given Option[A]) -> Option[A & {x: i32}] = if a.x > 0: a.next
else: b
",
    );
}

#[test]
fn bounds_are_checked_at_calls() {
    let f = "def f(x: T) -> String for T: Show & {name: String} = x.name + x.show()\n";
    accepts_with_common(&format!("{}def g(a: Person) -> String = f(a)", f));
    rejects_with_common(&format!("{}def g(a: Pet) -> String = f(a)", f), "`Pet` does not implement `Show`");
    rejects_with_common(&format!("{}def g() -> String = f(1)", f), "expected `{name: String}`, found `i32`");
    rejects_with_common(
        &format!("{}def g(x: U) -> String for U: {{name: String}} = f(x)", f),
        "`U` does not implement `Show`",
    );
    rejects_with_common(&format!("{}def g() -> (Pet) -> String = f", f), "`Pet` does not implement `Show`");
    rejects_with_common(
        "def type Box for T: Show = {value: T}\ndef f(x: Box[i32]) -> i32 = 1",
        "`i32` does not implement `Show` (needed by `Box`)",
    );
    rejects_with_common(
        "def type Box for T: Show = {value: T}\ndef f() -> i32 =\n    let x = Box(value = 1)\n    1",
        "`i32` does not implement `Show`",
    );
}

// Traits

#[test]
fn implementations_must_match_the_trait() {
    rejects_with_common("open Show & Pet\nclose Show & Pet", "`Show` for `Pet` is missing `show`");
    rejects_with_common(
        "open Show & Pet\ndef show(p: Pet) -> i32 = 1\nclose Show & Pet",
        "`show` must have the type `(Pet) -> String` to implement `Show`, not `(Pet) -> i32`",
    );
    rejects_with_common(
        "open Show & Pet\ndef show(p: {name: String}) -> String = p.name\nclose Show & Pet",
        "`show` must have the type",
    );
    rejects_with_common(
        "open Show & Pet\ndef show(p: Pet) -> String = \"\"\ndef main() -> i32 = 1",
        "End its block with `close Show & Pet`",
    );
    rejects_with_common(
        "open Show & Person\ndef show(p: Person) -> String = \"\"\nclose Show & Person",
        "`show` is already defined",
    );
    rejects_with_common("open Show\nclose Show", "this says what `Show` offers, but not to which types");
    rejects_with_common("open Show & Pet\nclose Show & Person", "expected `close Show & Pet`, found `close Show & Person`");
    rejects_with_common("close Show & Person", "has no matching `open`");
}

#[test]
fn a_trait_can_be_implemented_method_by_method() {
    let trait_ = "def trait Two for T: type = {one: (T) -> i32, two: (T, T) -> T}\n";
    accepts_with_common(&format!(
        "{}def (Two & Pet).one(p: Pet) -> i32 = p.age\ndef (Two & Pet).two(a: Pet, b: Pet) -> Pet = b\n\
         def f(p: Pet) -> i32 = p.two(p).one()",
        trait_
    ));
    rejects_with_common(&format!("{}def (Two & Pet).one(p: Pet) -> i32 = p.age", trait_), "is missing `two`");
}

#[test]
fn generic_implementations_have_conditions() {
    let show = "
open Show & Option[T] for T: Show
def show(x: Option[T]) -> String = match x:
    | None => \"none\"
    | Some(y) => y.show()
close Show & Option[T]
";
    accepts_with_common(&format!("{}def f(x: Option[Option[Person]]) -> String = x.show()", show));
    rejects_with_common(&format!("{}def f(x: Option[Pet]) -> String = x.show()", show), "has no method `show`");
    rejects_with_common(
        &format!("{}open Show & Option[i32]\ndef show(x: Option[i32]) -> String = \"\"\nclose Show & Option[i32]", show),
        "`Show` is already implemented for `Option[T]`",
    );
}

#[test]
fn traits_can_require_traits() {
    let traits = "
def trait Print for T: Show = {print: (T) -> ()}
def twice(x: T) -> String for T: Print = x.show() + x.show()
";
    accepts_with_common(&format!(
        "{}open Print & T for T: Show\ndef print(x: T) -> () = pass\nclose Print & T\ndef f(p: Person) -> String = twice(p)",
        traits
    ));
    rejects_with_common(
        &format!("{}open Print & Pet\ndef print(x: Pet) -> () = pass\nclose Print & Pet", traits),
        "`Pet` does not implement `Show` (needed by `Print`)",
    );
}

#[test]
fn a_subtype_uses_the_implementation_of_its_supertype() {
    let student = "
def type Student = Person & {school: String}
def shout(x: T) -> String for T: Show = x.show() + \"!\"
open Add & Person
def add(a: Person, b: Person) -> Person = a
close Add & Person
def sum(a: T, b: T) -> T for T: Add = a.add(b)
";
    accepts_with_common(&format!("{}def f(s: Student) -> String = s.show() + shout(s)", student));
    accepts_with_common(&format!("{}def f(s: Student) -> Person = s + s", student));
    // `sum` promises to return a `Student`, but adding gives a `Person`.
    rejects_with_common(
        &format!("{}def f(s: Student) -> Student = sum(s, s)", student),
        "`Student` does not implement `Add`, only `Add & Person`",
    );
}

#[test]
fn competing_implementations_are_errors() {
    rejects_with_common(
        "
open Show & Pet
def show(p: Pet) -> String = \"\"
close Show & Pet
def f(x: Person & Pet) -> String = x.show()
",
        "implements `Show` in several ways: for `Person` and `Pet`",
    );
    rejects_with_common(
        "
def trait Display for T: type = {show: (T) -> String}
open Display & Person
def show(p: Person) -> String = \"\"
close Display & Person
def f(x: Person) -> String = x.show()
",
        "`Person` has several methods `show`, from the traits `Show` and `Display`",
    );
}

#[test]
fn a_type_can_require_traits_of_itself() {
    let traits = "def type Shown = Pet & Show\n";
    accepts_with_common(traits);
    rejects_with_common(
        &format!("{}def a() -> Shown = {{name = \"a\", age = 1}}", traits),
        "`Shown` does not implement `Show`",
    );
    rejects_with_common("def f(x: Pet & Show) -> i32 = 1", "`Pet` does not implement `Show`");
    // This is for any type that has both.
    accepts_with_common("def f(x: {name: String} & Show) -> i32 = 1");
    rejects_with_common("def f(x: {name: String} & Show) -> i32 = 1\ndef g(p: Pet) -> i32 = f(p)", "`Pet` does not implement `Show`");
    let inside = "def f(x: Vec[{name: String} & Show]) -> i32 = x.len()\n";
    accepts_with_common(&format!("{}def g(p: Person) -> i32 = f([p])", inside));
    rejects_with_common(&format!("{}def g(p: Pet) -> i32 = f([p])", inside), "`Pet` does not implement `Show`");
    rejects_with_common("def type Kept = {x: Option[{name: String} & Show]}", "does not implement `Show`");
}

#[test]
fn functions_of_types() {
    accepts_with_common(
        "
def trait Zero for T: type = {zero: () -> T}
open Zero & i32
def zero() -> i32 = 0
close Zero & i32
def Person.new(name: String) -> Person = {name = name, age = 0}
def Option[T].empty() -> Option[T] for T: type = None
def zero_or(x: given Option[T]) -> T for T: Zero = match x:
    | None => T.zero()
    | Some(y) => y
def f() -> i32 = i32.zero() + zero_or(None) + (zero_or(None) + 1) + Person.new(\"a\").age
def g() -> Option[u8] = Option[u8].empty()
",
    );
    rejects_with_common("def f() -> i32 = Person.new()", "`Person` has no function `new`");
    rejects_with_common(
        "def Person.new() -> Person = {name = \"\", age = 0}\ndef f(p: Person) -> Person = p.new()",
        "cannot be called on a value",
    );
}

#[test]
fn methods_and_fields() {
    accepts(
        "
def type Button = {label: String, action: dyn (i32) -> i32}
def Button.press(self: Button, times: i32) -> i32 = self.action(times)
def f(b: Button) -> i32 = b.press(times = 2) + b.press(1)
def g() -> String = 5.toString() + 1.5.toString()
",
    );
    rejects_with_common("def f(p: Person) -> String = p.show", "`show` is a method, call it with `show(...)`");
    rejects_with_common("def f(p: Person) -> String = p.name()", "this is `String`, and not a function");
    rejects_with_common(
        "def Person.a(self: Person) -> i32 = 1\ndef Person.a(self: Person) -> i32 = 2",
        "`Person` already has a method `a`",
    );
    rejects("def i32.double(self: i32) -> i32 = self * 2", "can only be added to a type defined in this module");
}

// Bodies

#[test]
fn arguments() {
    accepts("def f(a: i32, b: String) -> i32 = a\ndef g() -> i32 = f(b = \"x\", a = 1) + f(1, b = \"\")");
    rejects("def f(a: i32) -> i32 = a\ndef g() -> i32 = f(b = 1)", "`f` has no parameter `b`");
    rejects("def f(a: i32, b: i32) -> i32 = a\ndef g() -> i32 = f(1, a = 1)", "argument `a` is given twice");
    rejects("def f(a: i32) -> i32 = a\ndef g() -> i32 = f()", "`f` takes 1 argument, but 0 were given");
    rejects("def f() -> i32 = 1(2)", "this is an integer, and not a function");
}

#[test]
fn every_path_gives_the_result() {
    accepts(
        "
def a(x: bool) -> i32 =
    if x:
        return 1
    2
def b(x: bool) -> i32 =
    if x: return 1
    else: return 2
def c(x: bool) -> i32 =
    let y = if x: 1
    else: return 2
    y
def d() -> () =
    return
",
    );
    rejects("def a() -> i32 =\n    let x = 1", "expected a value of type `i32` at the end of this block");
    rejects("def a(x: bool) -> i32 =\n    if x: 1", "but there is no `else`");
    rejects("def a() -> i32 =\n    return", "expected a value of type `i32` to return");
    rejects("def a() -> () = 5", "expected no value, found an integer");
    rejects("def a(x: bool) -> i32 =\n    while x: 1", "expected `i32`, found no value");
    rejects("def a() -> i32 =\n    return \"a\"\n    1", "expected `i32`, found `String`");
}

#[test]
fn variables() {
    rejects("def a() -> i32 =\n    let x = x\n    1", ":2: `x` is not defined");
    rejects("def a: i32 = 1\ndef b() -> () =\n    a = 2", "`a` is not a variable");
    rejects_with_common("def f(p: Person) -> () =\n    p.nope = 2", "`Person` has no field `nope`");
    rejects_with_common("def f(p: Person) -> () =\n    p.name = 2", "expected `String`, found an integer");
    rejects("def f() -> i32 = i32", "`i32` is a type, not a value");
    rejects("def f(x: T) -> i32 for T: type = T", "`T` is a type, not a value");
    rejects_with_common("def f() -> i32 = Show", "`Show` is a trait, not a value");
}

#[test]
fn an_error_is_reported_once() {
    let errors = run(&[("", "def f() -> i32 =\n    let x = nope\n    let y = x.a + 1\n    y.b(x)")], 1);
    assert_eq!(errors.unwrap_err(), [":2: `nope` is not defined"]);
    let errors = run(&[("", "def f(x: Nope) -> Nope = x.a(1) + 2")], 1).unwrap_err();
    assert_eq!(errors.len(), 2, "{:?}", errors);
}

#[test]
fn conversions() {
    accepts(
        "
def f(x: i32, y: f64, c: char) -> f64 =
    let n = 3
    let m = u8(n)
    let k: i32 = n
    f64(x) + y * f64(i64(y)) + f64(u32(c)) + f64(3) + f64(f32(1.5))
def a: u8 = u8(255)
def b: i64 = i64(3000000000)
",
    );
    rejects("def f() -> u8 = u8(256)", "`256` does not fit in `u8`");
    rejects("def f(x: i32) -> i64 = x", "expected `i64`, found `i32`");
    rejects("def f() -> i32 = i32(\"1\")", "`String` cannot be converted to `i32`. For the number in a text, use `.toInt()`");
    rejects("def f() -> String = String(1)", "Use `.toString()`");
    rejects("def f() -> i32 = i32(1, 2)", "`i32` converts exactly one value");
    rejects("def f(x: bool) -> i32 = i32(x)", "cannot be converted");
}

#[test]
fn vecs() {
    accepts_with_common(
        "
def a: Vec[i64] = [1, 2]
def b() -> Vec[Person] = [{name = \"a\", age = 1}, Person(name = \"b\", age = 2)]
def c(v: Vec[Vec[i32]], i: i32) -> i32 = v[i][i + 1] + v[v[0][0]][0]
def d(p: {items: Vec[Person]}, i: u8) -> String = p.items[i].name
def e() -> Vec[u8] = []
def f(v: Vec[(Person, i32)]) -> i32 =
    let sum = 0
    for (p, n) in v: sum = sum + p.age * n
    sum
def g: i32 = a.len() + [1, 2][0]
def type Names without copy = Vec[String]
def h(n: Names) -> String = n[0]
def i() -> Names = [\"a\"]
def j(v: Vec[String]) -> Names = Names(v.share)
",
    );
    rejects("def f(v: Vec[i32]) -> i32 = v[true]", "an index must be an integer, not `bool`");
    rejects("def f(v: Vec[i32]) -> i32 = v[1.5]", "an index must be an integer");
    rejects("def f(v: String) -> char = v[0]", "this is `String`, which has no elements to index. Use `.chars()` for its characters");
    rejects("def f(v: Vec[i32], i: i32) -> i32 = v[i, i]", "there can only be one index");
    rejects("def f(v: Vec[i32]) -> i32 = v[(i32, i32)]", "`i32` is a type, not a value");
    rejects("def f() -> i32 = [1, \"a\"][0]", "found `String`");
    rejects("def f() -> i32 =\n    let v = []\n    1", "cannot tell what the type of the elements is here");
    rejects("def f() -> i32 = Vec[0]", "`Vec` is a type, not a value");
    rejects_with_common("def f(v: Vec[i32]) -> Option[i32] = v.first()", "The first `Option` is the one of the main module, the second the built-in one");
}

#[test]
fn vecs_are_borrowed_and_changed_like_fields() {
    let with = |lines: &[&str]| format!("{}def g(v: given Vec[Tree], w: Vec[Tree], i: i32) -> i32 =\n    {}\n    1", TREES, lines.join("\n    "));
    accepts(&with(&["v[i].n = 2", "change(v[0].mut)", "v[i] = leaf()", "see(v[i])", "eat(v[i].share)", "v.mut.push(leaf())"]));
    accepts_changes(&with(&["let t = v[0]", "see(t)", "v[1] = leaf()"]));
    rejects(&with(&["let t = v[0]", "v[1] = leaf()", "see(t)"]), "`v[...]` cannot be changed while it is borrowed");
    rejects(&with(&["let t = v[0]", "v.mut.push(leaf())", "see(t)"]), "`v` cannot be changed while it is borrowed");
    rejects(&with(&["eat(v[0].give)"]), "`v[...]` cannot be moved out, because the other elements stay");
    rejects(&with(&["eat(v[0])"]), "`v[...]` gets a new owner here");
    rejects(&with(&["w[0] = leaf()"]), "`w` can only be read here");
    rejects(&with(&["for t in v: v.mut.push(t.share)"]), "`v` cannot be changed while it is borrowed");
    rejects(&with(&["for t in v: t.n = 1"]), "`t` is only borrowed here");
    accepts(&with(&["for t in v.mut: t.n = 1", "for t in v.give:", "    t.n = 2", "    see(t)"]));
    rejects(&with(&["for t in v.give: see(t)", "see(v[0])"]), "is used after `v` was moved");
    rejects(&with(&["let u = v"]).replace("    1", "    v.mut.push(leaf())\n    u.len()"), "`v` cannot be changed");
    accepts(&with(&["match v.pop_it():"]).replace("match v.pop_it():", "let last = v.mut.pop()"));
}

#[test]
fn operators_use_traits() {
    accepts(
        "
def type P = {x: i32}
def (Equal & P).equals(a: P, b: P) -> bool = a.x == b.x
def (Order & P).compare(a: P, b: P) -> i32 = a.x - b.x
def f(a: P, b: P) -> bool = a == b or a != b or a < b or a >= b
def largest(v: Vec[T]) -> Option[ref T] for T: Order =
    if v.len() == 0: return None
    let best = v[0].ref
    for x in v:
        if x > best: best = x.ref
    Some(best)
",
    );
    rejects("def type P = {x: i32}\ndef f(a: P, b: P) -> bool = a == b", "It needs the trait `Equal`, which `P` does not implement");
}

#[test]
fn many_constant_conditions_are_fast() {
    let conditions = vec!["(true and false) or true"; 100].join(" and ");
    accepts(&body(&["let t = a", &format!("if {}: see(t)", conditions)]));
}

#[test]
fn threads() {
    let with = |lines: &[&str]| {
        format!(
            "
def type Tree without copy = {{n: i32, kids: Vec[Tree]}}
def type Job = {{name: String, task: Task[i32]}}
def f(t: given Tree, v: given Vec[i32], job: Job) -> () =
    let n = 0
    {}
",
            lines.join("\n    ")
        )
    };
    // A task sees what was there when it was made, so changes after that do not matter.
    accepts_changes(&with(&["let a = spawn(fn() => t.kids.len() + v.len())", "t.kids = []", "v.mut.push(1)", "print(a.wait() + a.wait())"]));
    accepts(&with(&["let other = job", "print(other.task.wait() + job.task.wait())"]));
    accepts(&with(&["let (a, b) = both(fn() => v.len(), fn() => \"b\")", "print(b + a.toString())"]));
    accepts(&with(&["print(v.parallelMap(fn(x) => (x, t.n)))"]));
    accepts(&with(&["let (put, get) = channel()", "spawn(fn() => put.put(t.share))", "for tree in get: print(tree.n)"]));
    let changes = "this function changes `n`, so it can only be called";
    rejects(&with(&["let a = spawn(fn() =>", "    n = 1)"]), changes);
    rejects(&with(&["let a = v.parallelMap(fn(x) =>", "    n = x)"]), changes);
    rejects(&with(&["let a = both(fn() => 1, fn() =>", "    n = 1)"]), changes);
    // What a result borrows from still cannot change.
    rejects(&with(&["let a = spawn(fn() => t.ref)", "t.n = 1", "print(a.wait().n)"]), "`t.n` cannot be changed while it is borrowed");
    rejects(&with(&["let (put, get) = channel()", "put.put(v)", "get.get()", "print(1)"]), "`v` gets a new owner here");
    rejects(&with(&["let (put, get) = channel()", "put.put(1)", "put.put(true)"]), "expected `i32`, found `bool`");
    rejects(&with(&["let c = channel()"]), "cannot tell what `T` of `channel` is here");
}

#[test]
fn mut_parameters_of_function_types() {
    let with = |lines: &[&str]| {
        format!(
            "
def type Tree without copy = {{n: i32, kids: Vec[Tree]}}
def leaf(n: i32) -> Tree = {{n = n, kids = []}}
def on(t: mut Tree, f: (mut Tree) -> U) -> U for U: type = f(t.mut)
def first(t: mut Tree) -> Option[ref Tree] = t.kids.first()
def keep(refs: mut Vec[ref Tree], t: Tree) -> () = refs.mut.push(t.ref)
def through(f: (mut Vec[ref Tree], Tree) -> (), refs: mut Vec[ref Tree], t: Tree) -> () = f(refs.mut, t)
def g(t: given Tree, v: given Vec[i32], refs: given Vec[ref Tree]) -> () =
    let m = Mutex.new([leaf(1)])
    let n = 0
    {}
",
            lines.join("\n    ")
        )
    };
    accepts(&with(&["on(t.mut, fn(x) => x.n = 2)", "print(on(t.mut, fn(x) => x.share).n)"]));
    accepts(&with(&["let f = fn(a: mut Vec[i32], (b, _): mut (i32, bool)) => a.mut.push(b)", "let p = (1, true)", "f(v.mut, p.mut)"]));
    accepts(&with(&["v.mut.parallelEach(fn(x) => x = x + n)", "m.change(fn(ts) => ts.mut.push(t.share))", "print(m.get().len())"]));
    accepts_changes(&with(&["through(keep, refs.mut, t)", "print(refs.len())", "t.n = 1"]));

    // While it can be changed, nothing else uses it.
    rejects(&with(&["v.mut.parallelEach(fn(x) => x = v.len())"]), "`v` cannot be changed while it is borrowed");
    rejects(&with(&["let q = t.kids", "on(t.mut, fn(x) => x.kids = [])", "print(q.len())"]), "`t` cannot be changed while it is borrowed");
    rejects(&with(&["let f = fn(a: mut Vec[i32], b: mut Vec[i32]) => a.mut.push(1)", "f(v.mut, v.mut)"]), "`v` is passed as `mut` twice in one call");
    rejects(&with(&["let f = fn(a: mut Vec[i32], b: Vec[i32]) => a.mut.push(1)", "f(v.mut, v)"]), "`v` cannot be changed while it is borrowed");
    rejects(&with(&["let f = fn(a: mut Vec[i32]) => a.mut.push(1)", "f(v)"]), "it must be passed as `");

    // It does not leave the function.
    let lent = "is only lent to this function while it runs, so the result cannot borrow from it";
    rejects(&with(&["let r = on(t.mut, fn(x) => x.ref)"]), lent);
    rejects(&with(&["let r = m.change(fn(ts) => ts.first())"]), lent);
    rejects(&with(&["let r = on(t.mut, fn(x) =>", "    fn() => x.kids.len())"]), lent);
    rejects(&with(&["let r = on(t.mut, fn(x) => x)"]), "`x` belongs to the caller, so it cannot be moved");
    rejects(&with(&["let r = on(t.mut, first)"]), "the result of `first` can borrow from what it changes");
    rejects(&with(&["let f = fn(r: mut Vec[ref Tree], x: Tree) => r.mut.push(x.ref)"]), "`x` is only lent to this function while it runs, so it cannot be kept");

    // What it puts into a parameter is known to the caller.
    rejects(&with(&["through(keep, refs.mut, t)", "t.n = 1", "print(refs.len())"]), "`t.n` cannot be changed while it is borrowed");
    rejects(&with(&["let f = fn(r: mut Vec[ref Tree]) => r.mut.push(t.ref)", "f(refs.mut)", "t.n = 1", "print(refs.len())"]), "`t.n` cannot be changed while it is borrowed");

    rejects(&with(&["v.mut.parallelEach(fn(x) => n = x)"]), "this function changes `n`");
    rejects(&with(&["let f = fn(x: i32) => print(x)", "v.mut.parallelEach(f)"]), "expected `(mut i32) -> ()`, found `(i32) -> ()`");
    rejects("def f(g: () -> mut i32) -> () = ()", "`mut` cannot be used inside another type yet");
    rejects("def f(g: (mut (i32) -> i32) -> ()) -> () = ()", "`mut` cannot be used inside another type yet");
}

#[test]
fn question_marks() {
    const COMMON: &str = "
def type A = {message: String, a: i32}
def type B = {message: String, b: i32}
def a() -> Result[i32, A] = Ok(1)
def b() -> Result[i64, B] = Ok(1)
def text() -> Result[i32, String] = Ok(1)
def maybe() -> Option[i32] = None
def id(x: given T) -> Result[T, String] for T: type = Ok(x.give)
";
    let accepts = |code: &str| accepts(&format!("{}{}", COMMON, code));
    let rejects = |code: &str, message: &str| rejects(&format!("{}{}", COMMON, code), message);
    // Different errors become what the function fails with, if they have all of its fields.
    accepts("def f() -> Result[i64, {message: String}] = Ok(i64(a()?) + b()?)");
    rejects("def f() -> Result[i32, B] = Ok(a()?)", "this fails with `A`, but the function with `B`");
    accepts("def f() -> Result[i32, String] = Ok(a().mapErr(fn(e) => e.message)?)");
    // The expected type goes through.
    accepts("def f() -> Result[(), String] =\n    let x: Array[i64, 2] = id([1, 2])?\n    Ok(())");
    accepts("def f() -> Option[i32] = Some(maybe()? + text().ok()?)");
    accepts("def f() -> Result[i32, String] = Ok(maybe().okOr(\"none\")?)");
    rejects("def f() -> Option[i32] = Some(text()?)", "Use `.ok()?` to leave out the error");
    rejects("def f() -> Result[i32, String] = Ok(maybe()?)", "Use `.okOr(...)?` to say what the error is");
    rejects("def f() -> i32 = text()?", "`?` returns the error, but this function gives `i32`");
    rejects("def f(x: i32) -> Result[i32, String] = Ok(x?)", "`?` is for an `Option` or a `Result`, not for `i32`");
    rejects("def x: i32 = text()?", "`?` returns from a function, and this is a constant");
    // Without it, a `Result` converts in the same way, but not if it is inside of another type.
    accepts("def f() -> Result[i32, {message: String}] = a()");
    accepts("def f() -> Result[i32, B | A] = a()\ndef g(r: Result[i32, A | B | i32]) -> () = ()\ndef h() -> () = g(a())");
    rejects("def f() -> Result[i32, B] = a()", "expected `Result[i32, B]`, found `Result[i32, A]`");
    rejects("def f() -> Vec[Result[i32, A]] = []\ndef g() -> Vec[Result[i32, A | B]] = f()", "expected `Vec[Result[i32, A | B]]`");
    let borrowed = "def f(r: Result[Vec[i32], A]) -> Result[Vec[i32], A | B] = r";
    rejects(borrowed, "`r` is only borrowed here");
    // It returns from the function without a name that it is in.
    accepts("def f(v: Vec[i32]) -> Vec[Result[i32, String]] = v.map(fn(x) => Ok(text()? + x))");
    rejects("def f(v: Vec[i32]) -> Result[Vec[i32], String] = Ok(v.map(fn(x) -> i32 => text()? + x))", "gives `i32`");
    // It moves the value out.
    let twice = "def f(r: given Result[Vec[i32], String]) -> Result[i32, String] =\n    let v = r.give?\n    Ok(r?.len() + v.len())";
    rejects(twice, "`r`");
}

#[test]
fn one_of_several_types() {
    const COMMON: &str = "
def type A = {message: String, a: i32}
def type B = {message: String, b: i32}
def type C = {c: String}
def type E = | X(i32) | Y
def type AB = A | B
def ab() -> Result[i32, AB] = Ok(1)
";
    let accepts = |code: &str| accepts(&format!("{}{}", COMMON, code));
    let rejects = |code: &str, message: &str| rejects(&format!("{}{}", COMMON, code), message);
    // The order does not matter, and neither does a name.
    accepts("def f(x: given Vec[A | B]) -> Vec[B | A] = x\ndef g(x: given Vec[B | A | A]) -> Vec[AB] = x");
    accepts("def f(x: A | B) -> C | B | A = x");
    rejects("def f(x: A | B | C) -> AB = x", "expected `A | B`, found `A | B | C`, which can also be `C`");
    rejects("def f(x: A | B) -> A = x", "Find out which one it is with `match`");
    rejects("def f(x: C) -> A | B = x", "expected `A | B`, found `C`");
    rejects("def f(x: Vec[A]) -> Vec[A | B] = x", "expected `Vec[A | B]`, found `Vec[A]`");
    // Literals become the only type that fits, or the usual one.
    accepts("def f() -> AB = {message = \"\", a = 1}");
    rejects("def f() -> AB = {message = \"\"}", "Say which one it is, as in `A(...)`");
    accepts("def f() -> i32 | f64 | u8 = 1\ndef g() -> f64 | String = 1\ndef h() -> Vec[i32 | Option[u8]] = [1, None, Some(2)]");
    rejects("def f() -> u8 | i64 = 1", "expected `u8 | i64`, found an integer");
    // Nothing becomes one of several types by itself.
    rejects("def f(b: bool) -> () =\n    let x = if b: 1 else: \"a\"\n    print(1)", "expected an integer, found `String`");

    // Fields that all of them have.
    accepts("def f(x: AB) -> String = x.message\ndef g(x: AB) -> {message: String} = x");
    accepts("def f() -> Result[i32, {message: String}] = Ok(ab()?)");
    rejects("def f(x: A | C) -> String = x.message", "`C` has no field `message`");
    rejects("def type D = {a: String}\ndef f(x: A | D) -> () = print(x.a)", "field `a` is `i32` in `A`, but `String` in `D`");
    rejects("def f(x: given AB) -> () =\n    x.message = \"\"", "the fields of an `A | B` can only be read");
    // Generic code finds the field of each type, but an `A | B` inside of something is not a `{message: String}` where it is.
    let generic = "def g(x: T) -> String for T: {message: String} = x.message\n";
    accepts(&format!("{}def f(x: AB) -> String = g(x.share)", generic));
    let nested = "def g(x: T) -> String for T: {e: {message: String}} = x.e.message\n";
    rejects(&format!("{}def f(x: AB) -> String = g({{e = x.give}})", nested), "Convert it first");

    // Patterns.
    accepts("def f(x: AB | i32) -> i32 = match x:\n    | A(a) => a.a\n    | i32(n) => n\n    | B => 0");
    rejects("def f(x: AB) -> i32 = match x:\n    | A(a) => a.a", "this `match` does not cover `B(_)`");
    rejects("def f(x: AB) -> i32 = match x:\n    | A => 1\n    | B => 2\n    | _ => 3", "the arms above already cover this");
    rejects("def f(x: AB) -> i32 = match x:\n    | C(c) => 1\n    | _ => 2", "`C` is not one of the types in `A | B`");
    rejects("def f(x: E | i32) -> i32 = match x:\n    | X(n) => n\n    | _ => 2", "Write `E(X(...))`");
    accepts("def f(x: E | i32) -> i32 = match x:\n    | E(X(n)) => n\n    | E(Y) => 0\n    | i32(n) => n");
    // A variable is what the arms above leave over.
    accepts("def f(x: AB | C) -> AB = match x:\n    | C(c) => {message = c.c, a = 1}\n    | rest => rest");
    accepts("def f(x: AB) -> B = match x:\n    | A(a) => {message = \"\", b = a.a}\n    | rest => rest");
    accepts("def f(r: Result[i32, AB]) -> Result[i32, B] = match r:\n    | Ok(n) => Ok(n)\n    | Err(A) => Ok(0)\n    | Err(b) => Err(b)");
    rejects("def f(x: E | i32) -> i32 = match x:\n    | E(Y) => 0\n    | rest => rest", "expected `i32`, found `i32 | E`");

    // A trait that all of them implement, if its methods only read one value of the type.
    let traits = "def trait Show for T: type = {show: (T) -> String}\ndef trait Same for T: type = {same: (T, T) -> bool}
def (Show & A).show(x: A) -> String = \"\"\ndef (Show & B).show(x: B) -> String = \"\"
def (Same & A).same(x: A, y: A) -> bool = true\ndef (Same & B).same(x: B, y: B) -> bool = true
def g(x: T) -> String for T: Show = x.show()\ndef s(x: T) -> bool for T: Same = true\n";
    accepts(&format!("{}def f(x: AB) -> String = x.show() + g(x.give)", traits));
    rejects(&format!("{}def f(x: AB | C) -> String = g(x.give)", traits), "`A | B | C` does not implement `Show`");
    rejects(&format!("{}def f(x: AB) -> bool = s(x.give)", traits), "`A | B` does not implement `Same`");

    // What can be in one.
    rejects("def f(x: {a: i32} | i32) -> () = ()", "only types with a name can be in an `A | B`");
    rejects("def f(x: Vec[i32] | Vec[u8]) -> () = ()", "cannot have the same type with different arguments");
    rejects("def f(x: T) -> () for T: i32 | String = ()", "cannot be combined with other types or bounds");
    rejects("def f(x: T) -> () for T: AB = ()", "an `A | B` cannot be a bound");
    rejects("def AB.f(self: AB) -> () = ()", "an `A | B` cannot have methods of its own");
    rejects("def type J without copy = i32 | Vec[J]", "`J` is defined as itself. Use an enum");
    rejects("def type J without copy = i32 | K\ndef type K = String | J", "`K` is defined as itself. Use an enum");
    accepts("def type J without copy = {value: i32 | String | Vec[J]}");
}

#[test]
fn one_of_several_types_in_generic_code() {
    const COMMON: &str = "
def type A = {message: String, a: i32}
def type B = {message: String, b: i32}
def a() -> Result[i32, A] = Ok(1)
def add(r: given Result[T, E]) -> Result[T, E | B] for T: type, E: type = Ok(r.give?)
def with(x: given E | B) -> E | B for E: type = x.give
";
    let accepts = |code: &str| accepts(&format!("{}{}", COMMON, code));
    let rejects = |code: &str, message: &str| rejects(&format!("{}{}", COMMON, code), message);
    accepts("def f() -> Result[i32, B | A] = add(a())\ndef g() -> Result[i32, A | B] = add(add(a()))");
    accepts("def f() -> Result[i32, {message: String}] = add(a())");
    rejects("def f() -> Result[i32, B] = add(a())", "found `Result[i32, A | B]`");
    // If all of it is a `B`, it is a `B`.
    accepts("def f(r: given Result[i32, B]) -> Result[i32, B] = add(r.give)\ndef g(b: B) -> B = with[B](b)");
    // The type parameter is what is left over.
    accepts("def f(x: A | B | i32) -> A | B | i32 = with(x)");
    rejects("def f() -> () =\n    let x = with(B(message = \"\", b = 1))\n    print(1)", "cannot tell what `E` of `with` is");

    // Patterns can name it, or leave it for a variable.
    accepts("def f(x: given E | B) -> Option[E] for E: type = match x.give:\n    | B => None\n    | rest => Some(rest.give)");
    accepts("def f(x: given E | B) -> Option[E] for E: type = match x.give:\n    | E(e) => Some(e.give)\n    | B => None");
    rejects("def f(x: E | B) -> i32 for E: type = match x:\n    | B => 1", "this `match` does not cover `E(_)`");
    rejects("def f(x: given E | B) -> E for E: type = x.give", "expected `E`, found `E | B`");
    rejects("def f(x: given E, y: given F | B) -> E | B for E: type, F: type = y.give", "which can also be `F`");
    // What is known about it still counts.
    accepts("def f(x: E | B) -> String for E: {message: String} = x.message");
    rejects("def f(x: E | B) -> String for E: type = x.message", "`E` has no field `message`");
    accepts("def f(x: E | i32) -> String for E: ToString = x.toString()");
    rejects("def f(x: E | i32) -> String for E: type = x.toString()", "has no method `toString`");
    // A caller can end up with types that a pattern cannot tell apart, but not write that.
    let options = "def g(x: given E) -> E | Option[i32] for E: type = x.give\ndef h() -> i32 = ";
    accepts(&format!("{}match g(Some(\"\")):\n    | _ => 1", options));
    rejects(&format!("{}match g(Some(\"\")):\n    | Option => 1\n    | _ => 2", options), "several types `Option`");
    rejects("def f(x: N | i32) -> () for N: size = ()", "`N` is a size, not a type");
}

#[test]
fn parts_of_a_result_move_by_themselves() {
    accepts("def f(a: given Vec[i32], b: Vec[i32]) -> Option[(i32, Vec[i32])] = Some((a.len() + b.len(), a))");
    accepts("def type P without copy = {a: Vec[i32], b: Vec[i32]}\ndef f(p: given P) -> P = {a = p.b, b = p.a}");
    accepts("def f(a: given Vec[i32], b: bool) -> Option[Vec[i32]] =\n    if b: return Some(a)\n    Some(a)");
    // Not if something still needs them.
    rejects("def f(a: given Vec[i32]) -> (Vec[i32], i32) = (a, a.len())", "`a` gets a new owner here");
    rejects("def f(a: given Vec[i32]) -> (Vec[i32], Vec[i32]) = (a, a)", "`a` gets a new owner here");
    rejects("def type P without copy = {a: Vec[i32]}\ndef f(p: given P) -> (Vec[i32], P) = (p.a, p)", "`p.a` gets a new owner here");
    rejects("def f(a: Vec[i32]) -> Option[Vec[i32]] = Some(a)", "`a` is only borrowed here");
    rejects("def f(a: given Vec[Vec[i32]]) -> Option[Vec[i32]] = Some(a[0])", "`a[...]` cannot be moved out");
    rejects("def f(a: given Vec[i32]) -> (ref[a] Vec[i32], Vec[i32]) = (a.ref, a)", "cannot be moved while it is borrowed");
    // Only where the function ends.
    rejects("def f() -> () =\n    let a = [1]\n    let b = Some(a)\n    print(1)", "`a` gets a new owner here");
}

#[test]
fn literal_patterns() {
    let with = |ty: &str, arms: &str| {
        let arms: Vec<_> = arms.split(';').map(|arm| format!("    | {} => 1\n", arm)).collect();
        format!("def type Age = i32\ndef f(x: {}) -> i32 = match x:\n{}", ty, arms.concat())
    };
    accepts(&with("i32", "1;-1;_"));
    accepts(&with("Age", "1;_"));
    accepts(&with("String", "\"a\";\"\";rest"));
    accepts(&with("(bool, Option[char])", "(true, _);(false, Some('a'));(_, Some(_));(false, None)"));
    accepts(&with("i32 | String", "1;\"1\";i32(2);i32(_);String"));
    rejects(&with("i32", "1;2"), "this `match` only covers some values");
    rejects(&with("Option[i32]", "None;Some(1)"), "this `match` does not cover `Some(_)`");
    rejects(&with("(bool, bool)", "(true, _);(_, true)"), "does not cover `(false, false)`");
    rejects(&with("bool", "true;false;_"), "the arms above already cover this");
    rejects(&with("String", "\"a\";\"b\";\"a\";_"), "the arms above already cover this");
    rejects(&with("i32", "0;-0;_"), "the arms above already cover this");
    rejects(&with("String", "1;_"), "this is a pattern for `integer`, but the value is `String`");
    rejects(&with("u8", "256;_"), "`256` does not fit in `u8`");
    rejects(&with("u8", "-1;_"), "`-1` does not fit in `u8`");
    rejects(&with("f64", "1.5;_"), "Compare it with `<` or `>`");
    rejects("def f() -> i32 =\n    let (1, b) = (1, 2)\n    b", "Use `match`, or `let ... else: return`");
}

#[test]
fn control_as_a_value() {
    accepts("def g(x: i64, y: Option[i32]) -> i64 = x\ndef f(b: bool) -> i64 = g(if b: 1 else: 2, if b: None else: Some(1)) + (if b: 1 else: 2)");
    accepts("def f(b: bool) -> Vec[i32 | String] = [if b: 1 else: \"a\", match b:\n    | true => 1\n    | false => \"\"]");
    rejects("def f(b: bool) -> Vec[i32] = [if b: 1 else: \"a\"]", "expected `i32`, found `String`");
    rejects("def g(x: i32) -> () = ()\ndef f(b: bool) -> () = g(if b: 1)", "there is no `else`");
    // What happens in one argument counts for the others.
    let with = |code: &str| {
        format!("def g(x: Vec[i32], y: i32) -> () = ()\ndef f(v: given Vec[i32]) -> () =\n    g(v, match 1:\n        | _ =>\n            {}\n            1)", code)
    };
    accepts(&with("print(v)"));
    rejects(&with("v = [1]"), "`v` cannot be changed while it is borrowed");
    rejects(&with("v.mut.push(1)"), "`v` cannot be changed while it is borrowed");
    rejects(&with("let w = v.give"), "`v` cannot be moved while it is borrowed");
}

#[test]
fn unknown_types_only_come_from_where_they_are_mentioned() {
    let with = |code: &str| {
        format!(
            "def type Box without copy = {{items: Vec[i32], f: dyn () -> i32}}
def pick(self: mut Box, compute: () -> T) -> T for T: type = compute()
def through(self: mut Box, v: given T, f: (T) -> U) -> U for T: type, U: type = f(v.give)
def f(b: given Box, v: given Vec[i32], k: i32) -> i32 =\n    let g = {}\n    g()",
            code
        )
    };
    // Not from the box, so that can be changed while `g` is still used.
    accepts(&with("pick(b.mut, fn() => fn() => k)\n    b.items.mut.push(1)"));
    rejects(&with("pick(b.mut, fn() => fn() => v.len())\n    v.mut.push(1)"), "`v` cannot be changed while it is borrowed");
    rejects(&with("through(b.mut, v.ref, fn(v) => fn() => v.len())\n    v.mut.push(1)"), "`v` cannot be changed while it is borrowed");
}

#[test]
fn results_of_functions_only_hold_what_they_can_give() {
    let with = |code: &str| {
        let code = code.replace('\n', "\n    ");
        format!(
            "def type Row = {{name: String, make: dyn () -> i32}}
def wrap(f: () -> T) -> () -> T for T: type = f
def call(f: () -> T) -> T for T: type = f()
def put(all: mut Vec[dyn () -> i32], f: () -> i32) -> () = all.mut.push(f.dyn)
def f(v: given Vec[i32], b: bool) -> i32 =\n    {}\n    v.mut.push(1)\n    g()",
            code
        )
    };
    let changed = "`v` cannot be changed while it is borrowed";
    // `v` is used, but only while the function runs.
    accepts(&with("let rows = [1].map(fn(i) => Row(name = v.len().toString(), make = (fn() => i).dyn))\nlet g = rows[0].make"));
    accepts(&with("let h = fn() => v.len()\nlet g = call(fn() =>\n    let n = h()\n    fn() => n)"));
    rejects(&with("let rows = [1].map(fn(i) => Row(name = \"\", make = (fn() => v.len()).dyn))\nlet g = rows[0].make"), changed);
    // The function itself still needs it.
    rejects(&with("let h = fn(i: i32) =>\n    let n = v.len()\n    fn() => n + i\nlet g = fn() => h(1)()"), changed);
    // Ways to get it out.
    rejects(&with("let h = fn() => v.len()\nlet g = (fn() => h)()"), changed);
    rejects(&with("let h = fn() => v.len()\nlet g = wrap(fn() => h)()"), changed);
    rejects(&with("let g = (fn() -> dyn () -> i32 =>\n    if b: return (fn() => v.len()).dyn\n    (fn() => 1).dyn)()"), changed);
    rejects(&with("let all = (fn() =>\n    let all: Vec[dyn () -> i32] = []\n    put(all.mut, fn() => v.len())\n    all)()\nlet g = all[0]"), changed);
    rejects(&with("let g = [1].fold((fn() => 0).dyn, fn(a, i) => (fn() => a() + v.len()).dyn)"), changed);
    // The second call gives what the first one stored.
    rejects(
        &with("let last: Vec[dyn () -> i32] = [(fn() => 0).dyn]\nlet next = fn() =>\n    let old = last[0]\n    last[0] = (fn() => v.len()).dyn\n    old\nlet a = next()\nlet g = next()"),
        changed,
    );
}

#[test]
fn borrowed_values_that_are_copied_have_the_type_itself() {
    let common = "def first(v: Vec[T]) -> Option[ref T] for T: type = v.first()\ndef same(a: ref T, b: Option[ref T]) -> () for T: type = ()\n";
    let with = |code: &str| format!("{}def f(v: Vec[String], n: Vec[i32], t: Vec[Vec[i32]]) -> () =\n    {}\n    print(1)", common, code);
    for code in [
        "let a: bool = v.first().isNone()",
        "let a: Option[String] = first(v)",
        "let a: Vec[Option[i32]] = [n.first(), n.last(), first(n), Some(1)]",
        "let a: Vec[Option[i32]] = [first([1]), Some(1)]",
        "let a: Option[i32] = v.first().map(fn(x) => x.len())",
        "let a: bool = t.first().isNone()",
        "let a: Vec[Option[ref Vec[i32]]] = [t.first(), t.last()]",
        "same(1, Some(2))",
        "same(v[0], first(v))",
        "same(t[0], first(t))",
        "let a: Option[Vec[i32]] = t.first().map(fn(x) => x.share)",
    ] {
        accepts(&with(code));
    }
    rejects(&with("let a: Option[Vec[i32]] = t.first()"), "expected `Option[Vec[i32]]`, found `Option[ref Vec[i32]]`");
    rejects(&with("let a: Option[i32] = v.first()"), "expected `Option[i32]`, found `Option[String]`");
    rejects(&with("same(1, first(v))"), "expected");
}

#[test]
fn tests_are_checked_like_functions() {
    accepts("def f() -> i32 = 1\ndef test \"f\" = assertEqual(f(), 1)\ndef test \"g\" -> Result[(), FileError] =\n    readFile(path(\"a\"))?\n    Ok(())");
    rejects("def test \"a\" = assertEqual(1, \"a\")", "expected");
    rejects("def test \"a\" = ()\ndef test \"a\" = ()", "`\"a\"` is already defined");
    rejects("def type P = {x: i32}\nopen P\ndef test \"a\" = ()\nclose P", "a test cannot be in an `open` block");
}

#[test]
fn endless_loops_need_no_value_after_them() {
    accepts("def f(n: given i32) -> i32 =\n    while true:\n        n = n + 1\n        if n > 5: return n");
    accepts("def f(n: i32) -> i32 =\n    if n > 1: 1\n    else:\n        while true: print(1)");
    accepts("def f() -> () =\n    while true: print(1)\ndef g() -> () =\n    f()\n    spawn(fn() =>\n        while true: print(1)).wait()");
    // It can end
    rejects("def f(b: bool) -> i32 =\n    while b: return 1", "expected `i32`, found no value");
    rejects("def f() -> i32 =\n    while true: return 1\n    print(1)", "expected `i32`");
    rejects("def f() -> i32 =\n    while true: return \"a\"", "expected `i32`, found `String`");
    // Nothing is used after the loop, but it is used again inside
    let with = |code: &str| format!("def take(v: given Vec[i32]) -> () = print(v.len())\ndef f(v: given Vec[i32]) -> i32 =\n    while true:\n        {}", code);
    accepts(&with("if v.isEmpty():\n            take(v.give)\n            return 1"));
    rejects(&with("take(v.give)"), "moved");
    rejects(
        "def f() -> ref Vec[i32] =\n    let v: Vec[i32] = [1]\n    while true: return v",
        "borrow",
    );
}

#[test]
fn types_without_copy_are_moved() {
    let with = |code: &str| {
        format!(
            "def type Random without copy = {{state: i32}}
def type Game without copy = {{name: String, random: Random}}
def type Better without copy = Random & {{extra: i32}}
def type Card without copy = | One(i32) | None_
def next(r: mut Random) -> i32 = r.state
def look(r: Random) -> i32 = r.state
def number(r: {{state: i32}}) -> i32 = r.state
def take(r: given Random) -> i32 = r.state
def same(x: given T) -> T for T: type = x
def f(r: given Random, g: given Game, c: given Card, b: given Better, a: given Array[Random, 2]) -> () =
    {}
    print(1)",
            code
        )
    };
    for code in [
        "print((next(r.mut), look(r), number(r) + r.state))\n    print(take(r.give))",
        "print((take(r.share), take(r.give)))",
        "let n = r.state\n    r.state = n + 1",
        "let v = [r.give]\n    print(take(v[0].share))",
        "let only: {state: i32} = r\n    print(take(r.give) + only.state)",
        "print(same(r.give).state)",
        "print(look(g.random))\n    let h = g.give",
    ] {
        accepts_changes(&with(code));
    }
    for (code, message) in [
        ("print(take(r))", "Write `r.give` to move it, or `r.share` to keep it too"),
        ("print((take(r.give), look(r)))", "`r` is used after it was moved"),
        ("let v = [r, r]", "`r` gets a new owner here"),
        ("let s = r\n    r.state = 1\n    print(s.state)", "cannot be changed while it is borrowed"),
        ("print(same(r).state)", "`r` gets a new owner here"),
        // What contains one, or is one of them.
        ("let v = [g]", "`g` gets a new owner here"),
        ("let v = [c]", "`c` gets a new owner here"),
        ("let v = [b]", "`b` gets a new owner here"),
        ("let v = [a]", "`a` gets a new owner here"),
        ("let v = [(r, 1)]", "`r` gets a new owner here"),
    ] {
        rejects(&with(code), message);
    }
    rejects("def type A = {x: i32}\ndef type B = {y: i32}\ndef type C without copy = A | B", "`C` is only a name for these types");
}

#[test]
fn types_say_that_their_values_move() {
    let says = |source: &str, reason: &str| rejects(source, &format!("has to say `without copy`, because its values move: {}", reason));
    says("def type A = {n: i32, all: Vec[i32]}", "`all` is `Vec[i32]`");
    says("def type A = {x: (i32, Option[Vec[i32]])}", "`x` is `(i32, Option[Vec[i32]])`");
    says("def type A = | X | Y(i32, Map[i32, i32])", "`Y` contains `Map[i32, i32]`");
    says("def type List = | End | Item(i32, List)", "`Item` contains `List`");
    says("def type Names = Vec[String]", "it is based on `Vec[String]`");
    says("def type A = (i32, Vec[i32])", "it is a `(i32, Vec[i32])`");
    says("def type A without copy = {n: i32}\ndef type B = {a: A}", "`a` is `A`");
    says("def type A without copy = {n: i32}\ndef type B = A & {m: i32}", "it is based on");
    says("def type A for T: type = {x: T, all: Vec[T]}", "`all` is `Vec[T]`");
    says("def type A for T: type, N: size = {x: Array[Vec[T], N]}", "`x` is `Array[Vec[T], N]`");
    rejects_modules(&[("a", "export def type A without copy = {private n: i32}"), ("", "from a import A\ndef type B = {a: A}")], "`B` has to say `without copy`");
    // Only one error for each, also in a circle
    let errors = run(&[("", "def type A = {b: Option[B]}\ndef type B = {a: Option[A]}")], 1).unwrap_err();
    assert_eq!(errors.len(), 2, "{:?}", errors);
    for source in [
        "def type A = {n: i32, name: String, f: dyn (Vec[i32]) -> Vec[i32], t: Task[Vec[i32]]}",
        // It depends on what they stand for.
        "def type A for T: type = {x: T}\ndef type B for T: type = | X(T) | Y(Option[T])\ndef type C without copy = {a: A[Vec[i32]]}",
        "def type A for N: size = {x: Array[i32, N]}",
        "def type A = NotFound | IoError\ndef type B = {error: A}",
        "def type A without copy = {n: i32}",
    ] {
        accepts(source);
    }
}

#[test]
fn one_of_several_types_can_have_the_fields_of_a_bound() {
    let common = "def type A = {message: String, a: i32}\ndef type B without copy = {message: String, list: Vec[i32]}\ndef type C without copy = {message: i32, list: Vec[i32]}\n\
        def told(e: E) -> String for E: {message: String} = e.message\ndef lists(e: E) -> i32 for E: {list: Vec[i32]} = e.list.len()\n";
    accepts(&format!("{}def f(x: given A | B) -> String = told(x.give)", common));
    accepts(&format!("{}def f(x: given Result[i32, A | B]) -> Result[i32, Problem] = x.give.context(\"x\")", common));
    rejects(&format!("{}def f(x: given A | C) -> String = told(x.give)", common), "expected `{message: String}`, found `A | C`");
    // It could be moved out, which would leave a part of a `B`.
    rejects(&format!("{}def f(x: given B | C) -> i32 = lists(x.give)", common), "expected `{list: Vec[i32]}`, found `B | C`");
}

#[test]
fn shares_are_checked_like_other_values() {
    let with = |lines: &[&str]| format!("def main() -> () =\n    let a = [[1], [2]]\n    let b = a.share\n    {}", lines.join("\n    "));
    accepts(&with(&["let first = b[0].ref", "a.mut.clear()", "print(first)"]));
    let borrowed = "`b` cannot be changed while it is borrowed";
    rejects(&with(&["let first = b[0].ref", "b.mut.clear()", "print(first)"]), borrowed);
    rejects(&with(&["let c = b", "b.mut.clear()", "print(c)"]), borrowed);
    rejects(&with(&["for x in b: b.mut.push(x.share)"]), borrowed);
    rejects(&with(&["let f = fn() => b.len()", "b.mut.clear()", "print(f())"]), borrowed);
    // The list is another one, but what is in it is still borrowed.
    let refs = ["let x = [1]", "let refs = [x.ref]", "let more = refs.share", "x.mut.push(1)", "print(more.len())"];
    rejects(&with(&refs), "`x` cannot be changed while it is borrowed");
    rejects(&with(&["let n = 0", "let f = fn() => n = n + 1", "let g = f.share"]), "is used without `.share`");
}

#[test]
fn collections_can_be_looped_over() {
    let bag = |name: &str| format!(
        "def type {0} without copy = {{things: Vec[Vec[i32]]}}\nopen Collection[Vec[i32], i32] & {0}\n\
         def nextPlace(self: {0}, place: given Option[i32]) -> Option[i32] = self.things.nextPlace(place.give)\n\
         def itemAt(self: {0}, place: i32) -> ref[self] Vec[i32] = self.things.itemAt(place)\n\
         close Collection[Vec[i32], i32] & {0}\n", name);
    let common = bag("Bag") + &bag("Other") + "def (CollectionMut[Vec[i32], i32] & Bag).changeAt(self: mut Bag, place: i32) -> mut[self] Vec[i32] = self.things.mut.changeAt(place)\n\
        def total(items: I) -> i32 for I: Iterate[i32] = 0\n";
    let with = |line: &str| format!("{}def main() -> () =\n    let b: Bag = {{things = [[1]]}}\n    let o: Other = {{things = [[1]]}}\n    {}", common, line);
    accepts(&with("for x in b: print(x.len())\n    for x in b.mut: x.mut.push(1)\n    b.things.mut.clear()"));
    accepts(&with("for x in b: print(x.len())\n    for x in o.items(): print(x.len())"));
    rejects(&with("for x in b: b.things.mut.clear()"), "`b.things` cannot be changed while it is borrowed");
    rejects(&with("for x in b.mut: b.things.mut.clear()"), "`b.things` cannot be changed while it is borrowed");
    rejects(&with("for x in b: x.mut.push(1)"), "`x` is a `ref`, so it cannot be changed");
    rejects(&with("for x in o.mut: x.mut.push(1)"), "a loop cannot change what is in a `Other`, because it does not implement `CollectionMut`");
    rejects(&with("for x in b.give: print(x.len())"), "a loop cannot take what is in a `Bag`, because it does not implement `CollectionGive`. Write it without `.give`");
    rejects(&with("for x in 1: print(x)"), "or a type that implements `Collection` or `Iterate`");
    // An element comes from the collection, and not from the loop.
    accepts(&format!("{}def find(b: Bag) -> Option[ref Vec[i32]] =\n    for x in b: if x.len() == 1: return Some(x)\n    None", common));
    accepts("def find(c: ref C) -> Option[ref T] for C: Collection[T, P], T: type, P: type =\n    for x in c: return Some(x)\n    None");
    rejects(&format!("{}def find() -> Option[ref Vec[i32]] =\n    let b: Bag = {{things = []}}\n    for x in b: return Some(x)\n    None", common), "which ends with the function");
    // Functions ask for an iterator.
    accepts(&with("print(total([1].items()) + total(toSet([1]).items()))"));
    rejects(&with("print(total([1]))"), "`Vec[i32]` does not implement `Iterate[i32]`. Its `.items()` does");
    accepts("def sum(items: I) -> i32 for I: Iterate[(i32, String)] = 0\ndef f(m: Map[i32, String]) -> i32 = sum(m.items())");
}

#[test]
fn traits_can_ask_for_without_copy() {
    let next = |mode: &str| format!("def (Iterate[i32] & A).next(self: {}A) -> Option[i32] = None\n", mode);
    accepts(&("def type A without copy = {n: i32}\n".to_string() + &next("mut ")));
    rejects(&("def type A = {n: i32}\n".to_string() + &next("mut ")), "`A` has to say `without copy`, because `Iterate` asks for it");
    // One that does not change itself can be copied.
    accepts(&("def type A = {n: i32}\n".to_string() + &next("")));
    accepts("def f(r: Receiver[i32]) -> Receiver[i32] = r");
    // With type parameters, what they stand for does not count.
    let pair = |word: &str| format!("def type P for T: type{} = {{inner: T}}\ndef (Iterate[T] & P[T]).next(self: mut P[T]) -> Option[T] for T: type = None", word);
    accepts(&pair(" without copy"));
    rejects(&pair(""), "`P` has to say `without copy`");
    // One mistake gives one error.
    rejects("def type A = {v: Vec[i32]}\ndef (Iterate[i32] & A).next(self: mut A) -> Option[i32] = None", "`A` has to say `without copy`, because its values move: `v` is `Vec[i32]`");
    // Own traits
    let own = "def trait Reset for T: type without copy, U: type = {reset: (mut T, U) -> (), show: (T) -> U}\n";
    let done = "open Reset[i32] & A\ndef reset(self: mut A, to: i32) -> () = self.n = to\ndef show(self: A) -> i32 = self.n\nclose Reset[i32] & A\n".replace("-> () = self.n = to", "-> () =\n    self.n = to");
    accepts(&format!("{}def type A without copy = {{n: i32}}\n{}def f(x: mut T) -> () for T: Reset[i32] = x.mut.reset(1)", own, done));
    rejects(&format!("{}def type A = {{n: i32}}\n{}", own, done), "`A` has to say `without copy`, because `Reset` asks for it");
    rejects_modules(
        &[("a", "export def type A = {n: i32}"), ("", "from a import A\ndef trait R for T: type without copy = {r: (mut T) -> ()}\ndef (R & A).r(self: mut A) -> () = ()")],
        "`R` can only be implemented for types that are `without copy`, and `A` is not",
    );
    // A range is one too.
    accepts("def f() -> () =\n    let r = range(0, 3)\n    for i in r: print(i)\n    for i in r: print(i)\n    print(r.share.count() + r.give.count())");
    rejects("def f() -> () =\n    let r = range(0, 3)\n    print(r.count() + r.count())", "`r` gets a new owner here. Write `r.give` to move it, or `r.share` to keep it too");
}

#[test]
fn loops_use_up_iterators() {
    let with = |line: &str| format!("def f(it: given Items[Vec[i32], i32], theirs: mut Items[Vec[i32], i32], c: given Chars) -> () =\n    {}", line);
    accepts(&with("for x in it.share: print(x)\n    for x in it.give: print(x)\n    for x in theirs.mut: print(x)\n    for x in theirs.share: print(x)"));
    rejects(&with("for x in it.mut: print(x)"), "this loop uses up `it`, so write `it.give`. `.mut` is for an iterator that belongs to somebody else");
    rejects(&with("for x in it: print(x)"), "this loop uses up `it`. Write `it.give` if nothing else needs it, or `it.share`");
    rejects(&with("for x in it.give: print(x)\n    for x in it.give: print(x)"), "`it` is used after it was moved");
    rejects(&with("for x in theirs: print(x)"), "this loop moves `theirs` forward, which belongs to the caller. Write `theirs.mut` to do that, or `theirs.share`");
    rejects(&with("for x in theirs.give: print(x)"), "`theirs` belongs to the caller");
    accepts("def f(items: given I) -> () for I: Iterate[i32] = for x in items.give: print(x)");
    rejects("def f(items: given I) -> () for I: Iterate[i32] = for x in items.mut: print(x)", "so write `items.give`");
    // A share goes its own way, but still needs the list.
    let own = |line: &str| format!("def f(v: mut Vec[Vec[i32]]) -> () =\n    let it = v.items()\n    {}", line);
    accepts(&own("let other = it.share\n    it.mut.next()\n    print(other.give.count())"));
    accepts(&own("let theirs = it.mut\n    let other = theirs.share\n    it.mut.next()\n    print(other.give.count())"));
    rejects(&own("let other = it.share\n    v.mut.clear()\n    print(other.give.count())"), "`v` cannot be changed while it is borrowed");
    rejects(&own("let theirs = it.mut\n    let other = theirs.share\n    v.mut.clear()\n    print(other.give.count())"), "`v` cannot be changed while it is borrowed");
    rejects("def f() -> Items[Vec[i32], i32] =\n    let v = [1]\n    let it = v.items()\n    it.share", "which ends with the function");
    accepts("def f(v: Vec[i32]) -> Items[Vec[i32], i32] =\n    let it = v.items()\n    it.share");
    // An iterator in something else belongs to whoever has that.
    let state = "def type S without copy = {items: Items[Vec[i32], i32], n: i32}\n";
    accepts(&format!("{}def f(s: mut S) -> () = for x in s.items.mut: s.n = s.n + x", state));
    rejects(&format!("{}def f(s: given S) -> () = for x in s.items.mut: print(x)", state), "so write `s.items.give`");
    // Collections stay, and only their elements change.
    accepts("def f(v: given Vec[i32]) -> () =\n    for x in v.mut: x = x + 1\n    for x in v.mut: x = x + 1\n    print(v)");
    // Nobody else moves with a copy.
    let skip = "def skip(c: given Chars) -> () = c.mut.next()\n";
    rejects(&(skip.to_string() + &with("skip(c)")), "`c` gets a new owner here. Write `c.give` to move it, or `c.share` to keep it too");
    accepts(&with("c.mut.next()\n    print(c.share.take(2).count())\n    print(c.rest())"));
}

#[test]
fn every_iterator_has_map_and_filter() {
    let with = |line: &str| format!("def f(v: Vec[i32], w: mut Vec[i32]) -> () =\n    {}", line);
    accepts(&with("print(collect(v.items().filter(fn(n) => n > 1).map(fn(n) => (n, n.toString()))))"));
    accepts(&with("for (i, (n, c)) in v.items().zip(\"abc\".chars()).skip(1).take(5).enumerate(): print(i + n)"));
    accepts(&with("let sum = 0\n    print(range(0, 3).any(fn(n) =>\n        sum = sum + n\n        false))\n    print(range(0, 3).fold(\"\", fn(text, n) => text + n.toString()))"));
    accepts("def total(items: given I) -> i32 for I: Iterate[i32] = items.give.map(fn(n) => n * 2).fold(0, fn(a, b) => a + b)");
    accepts("def evens(v: Vec[i32], limit: i32) -> Iterate[i32] = v.items().filter(fn(n) => n > limit)");
    // Also over references
    accepts("def f(v: Vec[Vec[i32]]) -> () =\n    let refs = [v[0].ref]\n    print(refs.items().map(fn(x) => x.len()).max())\n    print(collect(refs.items().filter(fn(x) => x.len() > 1)).len())");
    // Nothing would happen.
    rejects(&with("range(0, 3).map(fn(n) => print(n))"), "a `Mapped` has to be used, but nothing is done with this one");
    // It still needs what it goes through.
    rejects(&with("let big = w.items().filter(fn(n) => n > 1)\n    w.mut.clear()\n    print(big.give.count())"), "`w` cannot be changed while it is borrowed");
    rejects("def f() -> Iterate[i32] =\n    let v = [1]\n    v.items().map(fn(n) => n)", "which ends with the function");
    // The function keeps what it uses, as when it is returned alone. But that cannot be changed in the meantime.
    accepts("def f() -> Iterate[i32] =\n    let k = [1]\n    range(0, 3).map(fn(n) => n + k[0])");
    rejects(&with("let it = range(0, 3).filter(fn(n) => n > w[0]).take(1).enumerate()\n    w.mut.push(1)\n    print(collect(it.give))"), "`w` cannot be changed while it is borrowed");
    rejects(&with("let n = 0\n    print(collect(range(0, 3).map(fn(x) =>\n        n = n + x\n        n)))"), "this function changes `n`");
    accepts(&with("let twice = v.items().map(fn(n) => n * 2)\n    for n in twice.share: print(n)\n    print(twice.share.count())\n    for n in twice.give: print(n)"));
    rejects(&with("let twice = v.items().map(fn(n) => n * 2)\n    for (i, n) in twice.enumerate(): print(n)"), "`twice` gets a new owner here. Write `twice.give` to move it, or `twice.share` to keep it too");
    // What to write instead.
    rejects(&with("print(v.enumerate())"), "`Vec[i32]` has no method `enumerate`. Iterators have it, so write `.items().enumerate(...)`");
    rejects(&with("print(v.take(1))"), "so write `.items().take(...)`");
    rejects(&with("print(5.count())"), "`i32` has no method `count`. Iterators have it, such as the `items()` of a collection");
    rejects("def f(x: T) -> i32 for T: type = x.count()", "Iterators have it, which are types with `Iterate`");
    rejects(&with("print(v.items().map(fn(n) => n))"), "does not implement `ToString`. This is an iterator. Use `collect(...)` for a `Vec` with its items");
    rejects(&with("print(v.max())"), "so write `.items().max(...)`");
    rejects(&with("print(v.items().join(\"\"))"), "Only iterators over texts have it");
    rejects("def type P = {n: i32}\ndef f(v: Vec[P]) -> () = print(v.items().max().isSome())", "Only iterators whose items have `Order` have it");
    // The names are still free for others.
    accepts("def trait HasTake for I: type = {take: (I) -> i32}\ndef (HasTake & Range).take(self: Range) -> i32 = 1\ndef f() -> i32 = range(0, 3).take()");
    accepts("def type R without copy = {n: i32}\ndef (Iterate[i32] & R).next(self: mut R) -> Option[i32] = None\ndef R.count(self: R) -> String = \"\"\ndef f(r: R) -> String = r.count()");
}

#[test]
fn items_that_can_be_errors_are_gathered() {
    let common = "def type A = {message: String}\ndef type B = {message: String, b: i32}\ndef type C = {c: i32}\n\
        def one(s: String) -> Result[i32, A] = Ok(1)\ndef two(s: String) -> Result[i32, A | B] = Ok(1)\n";
    let with = |line: &str| format!("{}{}", common, line);
    accepts(&with("def f(v: Vec[String]) -> Result[Vec[i32], A] = gatherOk(v.items().map(fn(s) => one(s)))"));
    // The error converts like that of every other `Result`.
    accepts(&with("def f(v: Vec[String]) -> Result[Set[i32], A | B | C] = gatherOk(v.items().map(fn(s) => two(s)))"));
    accepts(&with("def f(v: Vec[String]) -> Result[i32, {message: String}] =\n    let all: Vec[i32] = gatherOk(v.items().map(fn(s) => two(s)))?\n    Ok(all.len())"));
    rejects(&with("def f(v: Vec[String]) -> Result[Vec[i32], A] = gatherOk(v.items().map(fn(s) => two(s)))"), "expected `Result[Vec[i32], A]`, found `Result[Vec[i32], A | B]`");
    rejects(&with("def f(v: Vec[String]) -> Result[Vec[String], A] = gatherOk(v.items().map(fn(s) => one(s)))"), "does not implement `Iterate[Result[String, A]]`, only `Iterate[Result[i32, A]]");
    // What is expected still decides for an error that is passed, for functions without a name, and if nothing else does.
    accepts(&with("def f(x: Option[i32]) -> Result[i32, A] = x.okOr({message = \"none\"})"));
    accepts(&with("def f(x: Option[i32]) -> Result[i32, A | C] = x.okOr(A(message = \"none\"))"));
    accepts(&with("def f(x: Option[i32]) -> Result[i32, {message: String}] = x.okOr(B(message = \"none\", b = 1))"));
    accepts(&with("def run(f: () -> Result[T, E]) -> Result[T, E] for T: type, E: type = f()\ndef g(x: bool) -> Result[i32, A | C] = run(fn() => if x: Err(A(message = \"\")) else: Err(C(c = 1)))"));
    accepts(&with("def none() -> Result[T, E] for T: type, E: type = none()\ndef g() -> Result[i32, A | C] = none()"));
}

#[test]
fn iterators_can_become_any_collection() {
    let common = "def type Bag without copy = {things: Vec[String]}\nopen CollectionFrom[String] & Bag\n\
        def empty() -> Bag = {things = []}\ndef addItem(self: mut Bag, item: given String) -> () = self.things.mut.push(item.give)\n\
        close CollectionFrom[String] & Bag\n";
    let with = |line: &str| format!("{}def f(b: mut Bag, v: mut Vec[i32], w: given Vec[Vec[i32]]) -> () =\n    {}", common, line);
    accepts(&with("let s: Set[i32] = gather(v.items())\n    let m: Map[i32, String] = gather([(1, \"a\")].items())\n    let c: Bag = gather(b.things.items())"));
    accepts(&with("b.mut.addAll([\"a\"].items())\n    v.mut.addAll(range(0, 3))\n    let all: Vec[Vec[i32]] = gather(w.give.taken())"));
    accepts(&format!("{}def f(v: Vec[String]) -> Bag = gather(v.items())", common));
    accepts("def f(items: given I) -> C for C: CollectionFrom[T], I: Iterate[T], T: type = gather(items.give)");
    rejects(&with("let s = gather(v.items())"), "cannot tell what `C` of `gather` is here. Add a type annotation");
    rejects(&with("let s: Set[String] = gather(v.items())"), "`Set[String]` does not implement `CollectionFrom[i32]`, only `CollectionFrom[String] & Set[String]`");
    rejects(&with("let s: Set[i32] = gather(v)"), "does not implement `Iterate[i32]`. Its `.items()` does");
    rejects(&with("let a: Vec[Vec[i32]] = gather(w.items())"), "The items are only borrowed. Write `values.items().shared()` for a share of each, or `values.give.taken()` to take them");
    rejects(&with("v.mut.addAll(v.items())"), "`v` cannot be");
    rejects(&with("v.addAll(range(0, 3))"), "must be passed as `v.mut`");
    rejects(&with("let a: Array[i32, 2] = gather(range(0, 2))"), "`Array[i32, 2]` does not implement `CollectionFrom[i32]`");
}

#[test]
fn loops_can_take_what_is_in_a_collection() {
    let common = "def type Bag without copy = {things: Vec[Vec[i32]]}\n\
        def (CollectionGive[Taken[Vec[i32]]] & Bag).taken(self: given Bag) -> Taken[Vec[i32]] = self.things.give.taken()\n\
        def keep(v: given Vec[i32]) -> i32 = v.len()\n";
    let with = |line: &str| format!("{}def f(b: given Bag, lent: Bag, v: given Vec[Vec[i32]], m: given Map[i32, Vec[i32]], s: given Set[i32]) -> () =\n    {}", common, line);
    accepts(&with("for x in b.give: keep(x.give)\n    for x in v.give: keep(x.give)\n    for (k, x) in m.give: keep(x.give)\n    for x in s.give: print(x)"));
    accepts(&with("for x in b.things.give:\n        x.mut.push(1)\n        keep(x.give)"));
    accepts(&with("for x in lent.share.give: keep(x.give)"));
    rejects(&with("for x in b.give: keep(x.give)\n    print(b.things.len())"), "is used after `b` was moved");
    rejects(&with("for x in v.give: keep(x.give)\n    print(v.len())"), "`v` is used after it was moved");
    rejects(&with("for x in lent.give: keep(x.give)"), "`lent` is only borrowed here, so it cannot be moved");
    rejects(&with("for x in b.give:\n        keep(x.give)\n        print(x.len())"), "`x` is used after it was moved");
    rejects(&with("while true: for x in v.give: keep(x.give)"), "moved");
    // Generic code, and what the trait asks for.
    accepts("def all(c: given C) -> Vec[T] for C: CollectionGive[I], I: Iterate[T], T: type =\n    let found: Vec[T] = []\n    for x in c.give: found.mut.push(x.give)\n    found");
    let wrong = "def type C without copy = {n: i32}\ndef (CollectionGive[i32] & C).taken(self: given C) -> i32 = 1\ndef f(c: given C) -> () = for x in c.give: print(1)";
    rejects(wrong, "`taken` of `C` gives a `i32`, which does not implement `Iterate`");
}

#[test]
fn what_an_iterator_gives_is_not_borrowed_from_it() {
    let common = "def type Tree without copy = {n: i32, kids: Vec[Tree]}\ndef type Nodes without copy = {next_: Vec[ref Tree], own: Tree}\n\
        def (Iterate[ref Tree] & Nodes).next(self: mut Nodes) -> Option[ref Tree] =\n    if self.next_.isEmpty(): return None\n    \
        let node: ref Tree = self.next_[self.next_.len() - 1]\n    self.next_.mut.pop()\n    Some(node)\n\
        def Tree.nodes(self: Tree) -> Nodes = {next_ = [self.ref], own = {n = 0, kids = []}}\n\
        def leaf() -> Tree = {n = 0, kids = []}\n";
    let with = |code: &str| format!("{}{}", common, code);
    let found = "-> Option[ref Tree] =";
    accepts(&with(&format!("def f(t: Tree) {}\n    for x in t.nodes(): if x.n == 1: return Some(x)\n    None", found)));
    accepts(&with(&format!("def f(t: Tree) {}\n    let nodes = t.nodes()\n    for x in nodes.share: return Some(x)\n    nodes.mut.next()", found)));
    accepts(&with(&format!("def f(t: Vec[Tree]) {}\n    for x in t.items(): return Some(x)\n    None", found)));
    accepts(&with("def f(t: Tree) -> () =\n    let nodes = t.nodes()\n    let a = nodes.mut.next()\n    let b = nodes.mut.next()\n    print((a.isSome(), b.isSome()))"));
    // The tree must stay as it is, and be there.
    let changed = "cannot be changed while it is borrowed";
    rejects(&with("def f(t: mut Tree) -> () =\n    let nodes = t.nodes()\n    let a = nodes.mut.next()\n    t.kids.mut.clear()\n    print(a.isSome())"), changed);
    rejects(&with("def f(t: mut Tree) -> () =\n    let nodes = t.nodes()\n    for x in nodes.give:\n        t.n = 2\n        print(x.n)"), changed);
    rejects(&with(&format!("def f() {}\n    let t = leaf()\n    for x in t.nodes(): return Some(x)\n    None", found)), "which ends with the function");
    rejects(&with(&format!("def f(t: Tree, u: Tree) -> Option[ref[t] Tree] =\n    for x in u.nodes(): return Some(x)\n    None")), "its type only names `t`");
    let twice = "def f(t: Tree) -> () =\n    let a: Option[ref Tree] = None\n    if true:\n        let own = leaf()\n        a = own.nodes().mut.next()\n    print(a.isSome())";
    rejects(&with(twice), "");
    let nested = "def f(t: Tree) -> () =\n    let a: Option[ref Tree] = None\n    if true:\n        let own = leaf()\n        let nodes = own.nodes()\n        a = nodes.mut.next()\n    print(a.isSome())";
    rejects(&with(nested), "ends with its block");
    // An iterator that gives its own things.
    let own = |result: &str| format!("def type Own without copy = {{all: Vec[Tree]}}\ndef (Iterate[ref Tree] & Own).next(self: mut Own) -> {} = Some(self.all[0].ref)", result);
    let wrong = "`next` cannot give something that is borrowed from `self.all[...]`, since the trait `Iterate` does not say so";
    rejects(&with(&own("Option[ref Tree]")), wrong);
    rejects(&with(&own("Option[ref[self] Tree]")), wrong);
    rejects(&with(&own("Option[ref Tree]").replace("Some(self.all[0].ref)", "\n    let all = self.all\n    all.first()")), "`next` cannot give something");
    // Any trait works like that, and can say otherwise.
    let get = |param: &str| format!("def trait Get for C: type, T: type = {{get: ({}) -> T}}\ndef (Get[Option[ref Tree]] & Tree).get(self: Tree) {} self.kids.first()\n", param, found);
    rejects(&with(&get("C")), "`get` cannot give something that is borrowed from `self.kids`, since the trait `Get` does not say so");
    accepts(&with(&get("ref C")));
    rejects(&with(&(get("ref C") + "def f(t: mut Tree) -> () =\n    let a = t.get()\n    t.n = 1\n    print(a.isSome())")), changed);
    rejects(&with("def f(v: given Vec[Tree]) -> () =\n    let all = v.items()\n    v.mut.clear()\n    print(collect(all.give).len())"), changed);
}

#[test]
fn traits_say_what_a_result_borrows_from() {
    let common = "def trait At for C: type, T: type = {at: (c: C, other: C) -> ref[c] T}\ndef type A without copy = {v: Vec[i32]}\n";
    let with = |line: &str| format!("{}{}", common, line);
    accepts(&with("def (At[Vec[i32]] & A).at(self: A, other: A) -> ref[self] Vec[i32] = self.v"));
    accepts(&with("def (At[Vec[i32]] & A).at(self: A, other: A) -> Vec[i32] = [1]"));
    accepts(&with("def f(a: ref C, b: ref C) -> ref[a] T for C: At[T], T: type = a.at(b)"));
    rejects(&with("def f(a: ref C, b: ref C) -> ref[b] T for C: At[T], T: type = a.at(b)"), "its type only names `b`");
    let wrong = "what `at` gives can only be borrowed from `self`. Write `ref[self]` in its result";
    rejects(&with("def (At[Vec[i32]] & A).at(self: A, other: A) -> ref Vec[i32] = self.v"), wrong);
    rejects(&with("def (At[Vec[i32]] & A).at(self: A, other: A) -> ref[other] Vec[i32] = other.v"), wrong);
    rejects("def trait At for C: type = {at: (c: C) -> ref[d] C}", "`d` is not a parameter");
    rejects("def trait At for C: type = {at: (c: C, c: C) -> i32}", "parameter `c` is repeated");
    // Without names, it can be from all of them.
    let open = "def trait At for C: type, T: type = {at: (C, C) -> ref T}\ndef f(a: ref C, b: ref C) -> ref[a] T for C: At[T], T: type = a.at(b)";
    rejects(open, "its type only names `a`");
}

#[test]
fn an_implementation_can_need_less_than_its_trait() {
    let trait_ = "def trait S for T: type = {s: (mut T) -> i32}\ndef type A = {x: i32}\n";
    accepts(&format!("{}def (S & A).s(a: A) -> i32 = a.x\ndef f(a: A) -> i32 = a.s()\ndef g(a: given T) -> i32 for T: S = a.mut.s()", trait_));
    rejects(&format!("{}def (S & A).s(a: A) -> i32 =\n    a.x = 1\n    1", trait_), "can only be read here");
    rejects(&format!("{}def (S & A).s(a: A) -> i32 = a.x\ndef f(a: mut A) -> i32 = a.mut.s()", trait_), "passed without `.mut`");
    rejects(&format!("{}def (S & A).s(a: A) -> i32 = a.x\ndef g(a: T) -> i32 for T: S = a.s()", trait_), ".mut");
    rejects(&format!("{}def (S & A).s(a: given A) -> i32 = a.x", trait_), "the same permissions");
}

#[test]
fn one_mistake_gives_one_error() {
    for (source, message) in [
        ("def type P = {birthYear: i32}\ndef f() -> P = P(birthyear = 1)", ":2: `P` has no field `birthyear`. Did you mean `birthYear`?"),
        ("from nowhere import a, B\ndef f(b: B) -> () = print(a(b))", ":1: there is no module `nowhere`"),
        ("def type C = Red | Green\ndef f(c: C) -> i32 = 1", ":1: there are no types `Red` and `Green`. For an enum, start with a `|`, as in `| Red | Green`"),
        ("def f() -> Vecc[i32] = []", ":1: type `Vecc` is not defined. Did you mean `Vec`?"),
        ("def f() -> ref Vec[i32] =\n    let a = [1]\n    a.ref", ":3: this borrows from `a`, which ends with the function"),
    ] {
        assert_eq!(run(&[("", source)], 1).err(), Some(vec![message.to_string()]), "{}", source);
    }
}

#[test]
fn what_tuples_can_do() {
    accepts("def f(a: (i32, String, (bool, i32), Vec[i32])) -> String = if a == a: a.toString()\nelse: \"\"");
    accepts("def f(a: (T, T, T, T, T, T, T, T), b: (T,)) -> u64 for T: Hash = a.hash() + b.hash()");
    // There is no limit.
    accepts("def f() -> bool = (1, 2, 3, 4, 5, 6, 7, 8, 9) == (1, 2, 3, 4, 5, 6, 7, 8, 9)");
    for (code, message) in [
        ("print((1, 2, 3, fn() => 1))".to_string(), "does not implement `ToString`, because value 4 is `() -> i32`"),
        ("print((1, 2, 3, fn() => 1) < (1, 2, 3, fn() => 2))".to_string(), "`Order`, which `(i32, i32, i32, () -> i32)` does not implement, because value 4 is `() -> i32`"),
        ("[(1, fn() => 1)].mut.sort()".to_string(), "`Order`, because value 2 is `() -> i32`"),
        ("print((1, 2, 3, 4) == (1, 2, 3))".to_string(), "expected `(i32, i32, i32, i32)`"),
    ] {
        rejects(&format!("def main() -> () =\n    {}", code), message);
    }
}

#[test]
fn traits_without_a_body() {
    let common = "def trait Marker for T: type = {}\ndef marked(x: T) -> i32 for T: Marker = 1\n";
    accepts(&format!("{}def type P = {{x: i32}}\ndef Marker & P\ndef f() -> i32 = marked(P(x = 1))", common));
    accepts(&format!("{}def Marker & Vec[T] for T: type\ndef f() -> i32 = marked([1])", common));
    accepts(&format!("{}def Marker & i32\ndef f() -> i32 = marked(1)", common));
    rejects(&format!("{}def f() -> i32 = marked(1)", common), "does not implement `Marker`");
    accepts("def type P = {x: i32}\ndef ToString & P");
    rejects("def trait S for T: type = {s: (T) -> i32}\ndef type P = {x: i32}\ndef S & P", "`S` for `P` is missing `s`");
    rejects("def type P = {x: i32}\ndef Nothing & P", "type `Nothing` is not defined");
    rejects("def ToString & i32", "either the trait or the type must be defined in this module");

    // `==` for all parts
    let with = |ty: &str, code: &str| format!("{}\ndef f(a: ref X, b: ref X) -> bool = {}", ty, code);
    for ty in [
        "def type X = {n: i32, name: String, private t: (i32, bool)}\ndef Equal & X",
        "def type X = | Red | Green\ndef Equal & X",
        "def type X = | Only(i32)\ndef X & Equal",
        "def type X without copy = {n: i32, kids: Vec[X]}\ndef Equal & X",
        "def type X without copy = | End | Item(i32, X)\ndef Equal & X",
        "def type Y = {n: i32}\ndef type X = Y & {m: Option[f64]}\ndef Equal & X",
        "def type P for T: type, U: type = {x: T, y: U}\ndef Equal & P[T, U] for T: Equal, U: Equal\ndef type X = P[i32, String]",
        "def type V for N: size = {x: Array[i32, N]}\ndef Equal & V[N] for N: size\ndef type X = V[3]",
    ] {
        accepts(&with(ty, "a == b and not (a != b)"));
    }
    for (ty, message) in [
        ("def type X = {n: i32}", "`==` cannot be applied to `X`"),
        ("def type X = {n: i32, f: dyn () -> i32}\ndef Equal & X", "`f` is `dyn () -> i32`, which does not implement `Equal`. Without that, write `equals` yourself"),
        ("def type Y = {n: i32}\ndef type X = | A | B(Y)\ndef Equal & X", "`B` has a `Y`, which does not implement `Equal`"),
        ("def type P for T: type = {x: T}\ndef Equal & P[T] for T: type\ndef type X = P[i32]", "`x` is `T`, which does not implement `Equal`. Write `for T: Equal`"),
        ("def type X = i32\ndef Equal & X", "`X` has no fields or variants, so `Equal` offers no `equals` for it"),
        ("def type X = {n: i32}\ndef Equal & X\ndef Equal & X", "`X` already has this trait"),
        ("def type X = {n: i32}\ndef Equal & X\ndef (Equal & X).equals(a: X, b: X) -> bool = true", "`equals` is already defined"),
        ("def type X = {n: i32}\ndef Equal & Nope", "type `Nope` is not defined"),
    ] {
        rejects(&with(ty, "a == b"), message);
    }
    let other = "export def type Secret = {private code: i32}";
    rejects_modules(
        &[("other", other), ("main", "from other import Secret\ndef type X = Secret & {m: i32}\ndef Equal & X")],
        "`code` is private to another module, so write `equals` yourself",
    );
    let union = "def type A = {x: i32}\ndef type B = {y: i32}\ndef type E = A | B\ndef Equal & E";
    assert_eq!(run(&[("main", union)], 1).err().map(|errors| errors.len()), Some(1));
    // An own trait with this name has nothing to do with that.
    rejects("def trait Equal for T: type = {same: (T) -> bool}\ndef type X = {n: i32}\ndef Equal & X", "`Equal` for `X` is missing `same`");
}

#[test]
fn values_that_must_be_used() {
    let with = |code: &str| {
        format!(
            "def type Change = | Insert(String) | Nothing
def MustUse & Change
def type Special = {{n: i32}}
def type Step = {{n: i32}}
def MustUse & Step
def type Better = Step & {{m: i32}}
def better() -> Better = {{n = 1, m = 2}}
def change() -> Change = Nothing
def either() -> Step | Special = Special(n = 1)
def pure(n: i32) -> i32 & MustUse = n
def T_pure(x: given T) -> T & MustUse for T: type = x
def f(words: given Vec[String]) -> () =
    {}
    print(1)",
            code
        )
    };
    for code in ["let _ = change()", "let c = change()", "print([change()].len())", "print(pure(1))", "let _ = pure(1)", "[1].each(fn(x) => print(pure(x)))",
        // Whatever is done with it, it is only an `i32` then.
        "let v: Vec[i32] = [pure(1)]\n    let n = pure(1)\n    let w: Vec[i32] = [n]"] {
        accepts(&with(code));
    }
    for (code, message) in [
        ("change()", "a `Change` has to be used, but nothing is done with this one"),
        ("if words.isEmpty(): change()", "a `Change` has to be used"),
        ("for w in words: change()", "a `Change` has to be used"),
        ("[1].each(fn(x) => change())", "a `Change` has to be used"),
        ("either()", "a `Step` has to be used"),
        ("better()", "a `Better` has to be used"),
        ("pure(1)", "`pure` only gives a result, and nothing is done with that"),
        ("T_pure(\"a\")", "`T_pure` only gives a result"),
        ("words[0].replace(\"-\", \"+\")", "`replace` only gives a result"),
        ("words.map(fn(w) => print(w))", "`map` only gives a result"),
        ("words.filter(fn(w) => w != \"\")", "`filter` only gives a result"),
    ] {
        rejects(&with(code), message);
    }
    rejects("def f() -> () & MustUse = ()", "`f` has no result that could be used");
    accepts("def f(v: Vec[i32]) -> ref[v] Vec[i32] & MustUse = v\ndef g() -> Result[i32, String] & MustUse = Ok(1)");
    // Only calls know that, so it means nothing elsewhere.
    rejects("def f(x: i32 & MustUse) -> i32 = x", "`i32` does not implement `MustUse`");
    // One with the same name is an ordinary trait.
    rejects("def trait MustUse for T: type = {}\ndef f() -> i32 & MustUse = 1", "`i32` does not implement `MustUse`");
}

#[test]
fn values_with_a_cleanup_are_moved() {
    let with = |code: &str| format!("def f(file: given Writer, all: given Vec[Writer], input: given Reader) -> Result[(), FileError] =\n    {}\n    Ok(())", code);
    accepts(&with("for line in input: file.write(line)\n    file.give.close()?\n    input.give.close()?"));
    accepts(&with("file.share.close()?\n    file.give.close()?"));
    accepts(&with("all.mut.push(file.give)\n    for file in all: file.write(\"a\")"));
    accepts(&with("let other = file\n    other.write(\"a\")\n    file.give.close()?"));
    accepts(&with("spawn(fn() => file.write(\"a\")).wait()\n    file.give.close()?"));
    rejects(&with("file.close()?"), "Write `file.give` to move it");
    rejects(&with("file.give.close()?\n    file.write(\"late\")"), "`file` is used after it was moved");
    rejects(&with("let other = file\n    file.give.close()?\n    other.write(\"a\")"), "`file` cannot be moved while it is borrowed");
    rejects(&with("all.mut.push(file)"), "gets a new owner here");
    accepts(&with("for line in input: print(line)\n    print(input.readLine())"));
    rejects(&with("for line in input.mut: print(line)"), "this loop does not change the `Reader`. Write it without `.mut`");
    let own = "def type Temp without copy = {path: String, cleanup: Cleanup}\ndef keep(t: Temp) -> Temp = t";
    rejects(own, "`t` is only borrowed here");
}

#[test]
fn arms_after_an_error_are_not_blamed() {
    let messages = run(&[("", "def f(v: Vec[i32]) -> i32 = match (v.gett(0), 1):\n    | (Some(1), _) => 1\n    | (Some(2), 2) => 2\n    | _ => 3")], 1).unwrap_err();
    assert_eq!(messages.len(), 1, "{:?}", messages);
}

#[test]
fn cleanups_need_an_owner() {
    let with = |code: &str| format!("def f() -> () =\n    {}\n    print(1)", code);
    accepts(&with("let timer = every(seconds(1.0), fn() => print(2))"));
    rejects(&with("every(seconds(1.0), fn() => print(2))"), "nobody has this `Cleanup`");
    rejects(&with("onRelease(fn() => print(2))"), "nobody has this `Cleanup`");
    accepts("def f(r: Receiver[i32]) -> Result[i32, TimedOut | Closed] = r.getWithin(seconds(1.5))");
}

#[test]
fn endings_without_a_result() {
    let with = |code: &str| format!("def g() -> i32 = 1\ndef r() -> Result[i32, String] = Ok(1)\ndef u(x: ()) -> () = ()\ndef f(b: bool) -> () = {}", code);
    accepts(&with("g()"));
    accepts(&with("\n    if b: g()\n    else: print(1)"));
    accepts(&with("[1].each(fn(x) => g())"));
    accepts(&with("max(1, 2)"));
    rejects(&with("5"), "expected no value, found an integer");
    rejects(&with("b"), "expected no value, found `bool`");
    rejects(&with("u(g())"), "expected no value, found `i32`");
    rejects(&with("\n    return g()"), "expected no value, found `i32`");
    rejects(&with("r()"), "this can fail, but nothing is done then");
    rejects(&with("[1].each(fn(x) => r())"), "this can fail, but nothing is done then");
}

#[test]
fn branches_copy_what_is_behind_a_ref() {
    let with = |ty: &str| {
        format!(
            "def type P = {{n: i32}}\ndef f(v: given Vec[{0}], other: given {0}) -> () =
    let x = match v.first():\n        | Some(x) => x\n        | None => other\n    v.mut.clear()\n    let y: {0} = x.share",
            ty
        )
    };
    accepts(&with("P"));
    rejects(&with("Vec[i32]"), "`v` cannot be changed while it is borrowed");
}

#[test]
fn what_a_call_gives_can_be_changed() {
    let with = |code: &str| format!("def f(m: given Map[i32, Vec[i32]], s: Vec[i32]) -> () =\n    {}", code);
    accepts(&with("m.mut.at(1, []).mut.push(2)\n    m.mut.at(1, []).push(2)"));
    rejects(&with("m.keys().mut.push(1)"), "this gives a `ref`, which cannot be changed");
    rejects(&with("print(m.mut.len())"), "the function does not change this, so it is passed without `.mut`");
}

/// Where a `ref` is written, there is one, also for a type that is always copied. `.share` or a type gives one of your own.
#[test]
fn a_written_ref_is_never_a_copy() {
    let with = |code: &str| {
        format!(
            "def type C = {{n: i32}}\ndef same(x: C) -> ref[x] C = x\ndef maybe(x: C) -> Option[ref C] = Some(x.ref)\ndef first(x: C, y: C) -> ref[x] C = x
def any(x: T) -> ref[x] T for T: type = x\ndef take(c: C) -> () = print(c.n)\ndef f() -> () =\n    let a = C(n = 1)\n    let o = C(n = 2)\n    {}",
            code
        )
    };
    let locked = "`a.n` cannot be changed while it is borrowed";
    rejects(&with("let b = same(a)\n    a.n = 2\n    print(b.n)"), locked);
    rejects(&with("let b = maybe(a)\n    a.n = 2\n    if let Some(c) = b: print(c.n)"), locked);
    rejects(&with("let b = any(a)\n    a.n = 2\n    print(b.n)"), locked);
    rejects(&with("let b = [same(a)]\n    a.n = 2\n    print(b[0].n)"), locked);
    rejects(&with("let b = first(a, o)\n    a.n = 2\n    print(b.n)"), locked);
    accepts(&with("let b = first(a, o)\n    o.n = 2\n    print(b.n)"));
    // Until it is used for the last time
    accepts(&with("let b = same(a)\n    print(b.n)\n    a.n = 2"));
    accepts(&with("let b = same(a).share\n    a.n = 2\n    b.n = 3\n    print(b.n)"));
    accepts(&with("let b: C = same(a)\n    a.n = 2\n    b.n = 3\n    print(b.n)"));
    accepts(&with("let b: Vec[C] = [same(a)]\n    a.n = 2\n    print(b[0].n)"));
    accepts(&with("take(same(a))\n    a.n = 2"));
    // Nobody has written one here
    accepts(&with("let all = [a]\n    let b = all[0]\n    all[0].n = 2\n    print(b.n)"));
    rejects(&with("let b = same(a)\n    b.n = 2\n    print(b.n)"), "`b` is a `ref`, so it cannot be changed. Write `.share` where `b` gets its value for one of your own");
    for code in ["let m = b.mut\n    print(m.n)", "match b.mut:\n        | {n} => print(n)"] {
        rejects(&with(&format!("let b = same(a)\n    {}", code)), "`b` is a `ref`, so it cannot be changed");
    }
    rejects(&with("let l = [1]\n    let b = any(l)\n    for x in b.mut: x = 5"), "`b` is a `ref`, so it cannot be changed");
    // Another value for the variable, which does not borrow from `a` any more
    accepts(&with("let b = same(a)\n    b = same(o)\n    a.n = 2\n    print(b.n)"));
    rejects(&with("let b = same(a)\n    b = same(o)\n    o.n = 2\n    print(b.n)"), "`o.n` cannot be changed while it is borrowed");
    rejects("def type C = {n: i32}\ndef f() -> ref C =\n    let c = C(n = 1)\n    c", "this borrows from `c`, which ends with the function");
    // Except for built-in types, where nothing in a value could be changed
    accepts("def same(x: String) -> ref[x] String = x\ndef f() -> () =\n    let a = \"a\"\n    let b = same(a)\n    a = \"b\"\n    print(b)");
}

/// The type of a function says if it gives a `ref`, also without a call.
#[test]
fn function_values_give_refs() {
    let with = |code: &str| {
        format!(
            "def type P without copy = {{n: i32}}\ndef type C = {{n: i32}}\ndef g(x: P) -> ref[x] P = x\ndef h(x: C) -> ref[x] C = x\ndef any(x: T) -> ref[x] T for T: type = x
def own(x: P) -> P = x.share\ndef use(f: (P) -> P, x: P) -> P = f(x)\ndef useC(f: (C) -> C, x: C) -> C = f(x)\ndef useN(f: (P) -> {{n: i32}}, x: P) -> i32 = f(x).n
def f() -> () =\n    let p = P(n = 1)\n    let c = C(n = 1)\n    let ps = [P(n = 1)]\n    {}",
            code
        )
    };
    let locked = "cannot be changed while it is borrowed";
    rejects(&with("let f = g\n    let b = f(p)\n    p.n = 2\n    print(b.n)"), locked);
    rejects(&with("let f = h\n    let b = f(c)\n    c.n = 2\n    print(b.n)"), locked);
    rejects(&with("let b = ps.map(g)\n    ps[0].n = 2\n    print(b[0].n)"), locked);
    rejects(&with("let b = ps.map(any)\n    ps[0].n = 2\n    print(b[0].n)"), locked);
    rejects(&with("let f = g\n    let b = f(p)\n    b.n = 2"), "`b` is a `ref`, so it cannot be changed");
    accepts(&with("let f = g\n    let b = f(p).share\n    p.n = 2\n    print(b.n)"));
    accepts(&with("let b = ps.map(own)\n    ps[0].n = 2\n    print(b[0].n)"));
    accepts(&with("let b = collect(ps.items().map(g).shared())\n    ps[0].n = 2\n    print(b[0].n)"));
    // Such a function is none that gives a value of its own, unless that is always copied
    let gives = "this function gives a `ref`, but one that gives a value of its own is needed. Write `fn(x) => f(x).share`";
    rejects(&with("print(use(g, p).n)"), gives);
    rejects(&with("let all: Vec[dyn (P) -> P] = [g]\n    print(all.len())"), gives);
    rejects(&with("let all: Vec[P] = ps.map(g)\n    print(all.len())"), gives);
    accepts(&with("print(use(fn(x) => g(x).share, p).n)"));
    accepts(&with("print(use(own, p).n)"));
    accepts(&with("print(useC(h, c).n)"));
    accepts(&with("print(useN(g, p))"));
    accepts(&with("let f: dyn (String) -> String = any\n    print(f(\"a\"))"));
}

#[test]
fn results_are_not_ignored() {
    let ignored = "this can fail, but nothing is done then";
    let with = |code: &str| format!("def g() -> Result[i32, String] = Ok(1)\ndef f() -> () =\n    {}", code);
    rejects(&with("g()\n    print(1)"), ignored);
    rejects(&with("print(1)\n    g()"), ignored);
    rejects(&with("if true: g()\n    print(1)"), ignored);
    rejects(&with("for i in range(0, 2):\n        g()\n        print(i)"), ignored);
    rejects(&with("let h = fn() =>\n        g()\n        1\n    print(h())"), ignored);
    accepts(&with("let _ = g()\n    print(g().isOk())"));
}

#[test]
fn private_fields() {
    const BANK: &str = "
export def type Account without copy = {owner: String, private balance: i64, private log: Vec[String]}
export def Account.new(owner: String) -> Account = {owner = owner, balance = 0, log = []}
export def Account.balance(self: Account) -> i64 = self.balance
export def balance_of(x: {balance: i64}) -> i64 = x.balance
export def inside(a: Account) -> i64 = balance_of(a) + Account(owner = \"\", balance = 1, log = []).balance
export def type Token = {private secret: i32}
";
    let with = |code: &str| {
        let main = "from bank import Account, balance_of, inside, Token\n";
        format!("{}def type Sub without copy = Account & {{n: i32}}\ndef f(a: given Account) -> () =\n    {}", main, code)
    };
    let accepts = |code: &str| accepts_modules(&[("", &with(code)), ("bank", BANK)]);
    let rejects = |code: &str, message: &str| rejects_modules(&[("", &with(code)), ("bank", BANK)], message);
    accepts("a.owner = \"x\"\n    print(a.balance() + inside(a))\n    let b: {owner: String} = a\n    let c = Account.new(\"y\")");
    rejects("print(a.log.len())", "field `log` of `Account` is private to the module `bank`");
    rejects("a.balance = 1", "is private to the module `bank`. There is also a method `balance(...)`");
    rejects("a.log.mut.push(\"\")", "field `log` of `Account` is private");
    rejects("let g = fn() => a.log.len()", "field `log` of `Account` is private");
    let make = "`Account` has private fields, so only the module `bank` can make one. Use `Account.new`";
    rejects("let b = Account(owner = \"\", balance = 1, log = [])", make);
    rejects("let b = Account(owner = \"\")", make);
    rejects("let b: Account = {owner = \"\", balance = 1, log = []}", make);
    rejects("let b: Sub = {owner = \"\", n = 1}", make);
    rejects("let t = Token(secret = 1)", "so only the module `bank` can make one");
    // Types that only ask for fields do not get at them either.
    let hidden = "expected `{balance: i64}`, found `Account`, whose field `balance` is private";
    rejects("print(balance_of(a))", hidden);
    rejects("let b: {balance: i64} = a", hidden);
    rejects("print(toMap([(1, 2)]).allKeys)", "field `allKeys` of `Map` is private to the library");

    // In its own module, a private field is like any other.
    super::tests::accepts("def type T = {private x: i32}\ndef f(t: T) -> i32 = t.x + T(x = 1).x");
    let misplaced = "only the fields in the definition of a type can be private";
    super::tests::rejects("def f(x: {private a: i32}) -> () = ()", misplaced);
    super::tests::rejects("def type T = {a: {private b: i32}}", misplaced);
}

const TENSORS: &str = "
def type tensor for T: type, M: size, N: size = {rows: Array[Array[T, N], M]}
def tensor[T, M, N].build(f: mut (i32, i32) -> T) -> tensor[T, M, N] for T: type, M: size, N: size =
    {rows = Array.build(fn(i) => Array.build(fn(j) => f(i, j)))}
def mmul(a: tensor[T, M, N], b: tensor[T, N, L]) -> tensor[T, M, L] for T: type, L: size, M: size, N: size =
    tensor.build(fn(i, j) => a.rows[i][0].share)
def same(a: Array[i32, N], b: Array[i32, N]) -> i32 for N: size = N
";

#[test]
fn sizes() {
    let with = |code: &str| format!("{}{}", TENSORS, code);
    accepts(&with(
        "
def a: tensor[f64, 2, 3] = {rows = [[1, 2, 3], [4, 5, 6]]}
def b: tensor[i32, 1, 2] = tensor.build(fn(i, j) => i + j)
def c() -> tensor[i32, 1, 4] = mmul(b, tensor.build(fn(i, j) => i * j))
def d() -> i32 = same([1, 2], [3, 4]) + same[1]([1], [2])
def e() -> i32 for N: size =
    let f = fn(x: i32) => x + N
    if N > 3: f(N) else: N
def g: i32 = e[3]()
def type Shape for N: size = | Polygon(Array[f64, N]) | Dot
def h(s: Shape[N]) -> i32 for N: size = match s:
    | Polygon(points) => points.len()
    | Dot => N
def trait Flat for A: type, T: type, N: size = {flat: (A) -> Array[T, N]}
def (Flat[T, 2] & tensor[T, 2, 1]).flat(a: tensor[T, 2, 1]) -> Array[T, 2] for T: type = [a.rows[0][0].share, a.rows[1][0].share]
def i(size: i32) -> i32 = size
".replace("if N > 3: f(N) else: N", "if N > 3: f(N)\n    else: N").as_str(),
    ));
    rejects(&with("def f(a: tensor[f64, 2, 3]) -> tensor[f64, 2, 3] = mmul(a, a)"), "found `tensor[f64, 2, 3]`");
    rejects(&with("def f() -> i32 = same([1, 2], [1, 2, 3])"), "expected 2 elements, found 3");
    rejects(&with("def f: tensor[i32, 2, 2] = {rows = [[1, 2], [3]]}"), "expected 2 elements, found 1");
    rejects(&with("def f: Array[i32, 1] = []"), "expected 1 element, found 0");
    rejects(&with("def f(a: Array[i32, N]) -> () for N: size =\n    let b: Array[i32, N] = [1, 2]"), "expected `N` elements, found 2");
    rejects(&with("def f(a: Array[i32, i32]) -> () = ()"), "expected a size, such as `3`, a constant, or a parameter `N: size`, found `i32`");
    rejects(&with("def f(a: Array[i32, T]) -> () for T: type = ()"), "expected a size, such as `3`, a constant, or a parameter `N: size`, found `T`");
    rejects(&with("def f() -> i32 = same[i32]([1], [2])"), "expected a size");
    rejects(&with("def f(a: Vec[N]) -> () for N: size = ()"), "`N` is a size, not a type");
    rejects(&with("def f(a: Array[3, 3]) -> () = ()"), "`3` is a size, not a type");
    rejects(&with("def f(a: 3) -> () = ()"), "`3` is a size, not a type");
    rejects(&with("def f(a: Array[i32, 3000000000]) -> () = ()"), "a size can be at most 2147483647");
    rejects(&with("def f() -> () for N: size =\n    N = 3"), "`N` is a size, so it cannot be changed");
    rejects(&with("def f() -> i32 for N: size = N\ndef g() -> i32 = f()"), "cannot tell what `N` of `f` is here");
    rejects("def trait Q for N: size = {q: (i32) -> i32}", "a trait is implemented for a type, not for a size");
    rejects(
        "def trait Q for T: type = {q: (T) -> i32}\ndef (Q & Array[i32, 2]).q(a: Array[i32, 2]) -> i32 = 2\ndef (Q & Array[i32, N]).q(a: Array[i32, N]) -> i32 for N: size = 3",
        "`Q` is already implemented for `Array[i32, 2]`",
    );
}

#[test]
fn arrays_are_values() {
    let with = |lines: &[&str]| {
        format!("def f(v: given Array[i32, 3], s: given Array[Vec[i32], 2]) -> () =\n    {}", lines.join("\n    "))
    };
    accepts(&with(&["let w = v", "v[0] = 1", "print(w)", "for x in v.mut: x = 2", "let e = s[0].mut", "e.mut.push(1)", "print(s)"]));
    rejects(&with(&["print(v[3])"]), "index 3 is outside of an `Array` with 3 elements");
    rejects(&with(&["for x in v: v[0] = x"]), "`v[...]` cannot be changed while it is borrowed");
    rejects(&with(&["let t = s", "s[0] = []", "print(t)"]), "`s[...]` cannot be changed while it is borrowed");
    rejects(&with(&["let t = (s, 1)"]), "`s` gets a new owner here");
    rejects(&with(&["let e = s[0].give"]), "cannot be moved out");
    rejects(&with(&["let a = v[0].mut", "let b = v[1].mut", "a = 1"]), "`v[...]` cannot be changed while it is borrowed");
}

#[test]
fn maps() {
    let with = |lines: &[&str]| {
        format!(
            "
def type P = {{x: i32}}
def type Q = {{x: i32}}
def (Equal & Q).equals(a: Q, b: Q) -> bool = a.x == b.x
def (Hash & Q).hash(q: Q) -> u64 = q.x.hash()
def f(m: given Map[String, Vec[i32]], c: given Map[String, i32], s: Set[i32]) -> () =
    {}
",
            lines.join("\n    ")
        )
    };
    accepts_changes(&with(&["c[\"a\"] = 1", "c[\"a\"] = c[\"a\"] + 1", "m[\"b\"] = []", "m[\"b\"].mut.push(1)", "m[\"b\"][0] = 2"]));
    accepts(&with(&["for (k, v) in c: print(k + v.toString())", "for (_, v) in m.mut: v.mut.push(1)", "for x in s: print(x)"]));
    accepts(&with(&["let t: Map[(i32, Q), Map[i32, bool]] = Map.new()", "let q = Q(x = 1)", "t[(1, q)] = Map.new()", "t[(1, q)][2] = true"]));
    accepts(&with(&["let v = m.get(\"a\")", "print(m[\"b\"])", "print(v)", "m[\"c\"] = []"]));
    accepts(&with(&["for (k, v) in toMap([(1, 2)]): print(k + v)", "print(toMap([(1, 2)])[1])"]));
    rejects(&with(&["print(c[1])"]), "expected `String`, found an integer");
    rejects(&with(&["c[\"a\"] = true"]), "expected `i32`, found `bool`");
    rejects(&with(&["let v = [1]", "m[\"a\"] = v"]), "`v` gets a new owner here");
    rejects(&with(&["let v = m[\"a\"]", "m[\"c\"] = []", "print(v)"]), "`m` cannot be changed while it is borrowed");
    rejects(&with(&["let v = m.get(\"a\")", "m[\"c\"] = []", "print(v)"]), "`m` cannot be changed while it is borrowed");
    rejects(&with(&["for (k, v) in m: m[k] = []"]), "`m` cannot be changed while it is borrowed");
    rejects(&with(&["for (k, _) in c: c.mut.remove(k)"]), "`c` cannot be changed while it is borrowed");
    rejects(&with(&["for entry in c: print(1)"]), "write `for (key, value) in ...`");
    rejects(&with(&["for x in s.mut: print(x)"]), "what is in a `Set` cannot be changed");
    rejects(&with(&["let t: Map[P, i32] = Map.new()", "t[P(x = 1)] = 1"]), "`P` does not implement `Hash`");
    rejects(&with(&["let t = toMap([(1.5, 1)])"]), "`f64` does not implement `Hash`");
    rejects("def type P = {x: i32}\ndef (Hash & P).hash(p: P) -> u64 = 1", "`P` does not implement `Equal` (needed by `Hash`)");
    rejects("def f(m: Map[i32, i32]) -> () =\n    m[1] = 2", "`m` can only be read here");
}

const COUNTDOWN: &str = "
def type Countdown = {n: i32}
def (Iterate[i32] & Countdown).next(self: Countdown) -> Option[i32] = None
def trait Into for A: type, B: type = {into: (A) -> B}
def (Into[i32] & Countdown).into(a: Countdown) -> i32 = 1
def (Into[String] & Countdown).into(a: Countdown) -> String = \"\"
def (Multiply[f64, Countdown] & Countdown).multiply(a: Countdown, b: f64) -> Countdown = a
def (Multiply[Countdown, f64] & Countdown).multiply(a: Countdown, b: Countdown) -> f64 = 1.0
def (Multiply[Countdown, bool] & f64).multiply(a: f64, b: Countdown) -> bool = true
";

#[test]
fn traits_with_arguments() {
    let with = |code: &str| format!("{}{}", COUNTDOWN, code);
    accepts(&with(
        "
def a(c: Countdown) -> Vec[i32] = collect(c)
def b(x: given I) -> Option[T] for I: Iterate[T], T: type =
    let own: I = x.give
    own.mut.next()
def c(c: Countdown) -> Option[i32] = b(c)
def d(c: Countdown) -> f64 = c * c
def e(c: Countdown) -> f64 = (c * 2.0) * (c * 2)
def f(c: Countdown) -> bool = 2.0 * c
def g(c: Countdown) -> String = c.into()
def h(x: T) -> i32 for T: Into[i32] & Into[String] = x.into()
def i(c: Countdown) -> i32 = h(c)
def type Twice for I: type without copy = {values: I}
def (Iterate[(T, T)] & Twice[I]).next(self: mut Twice[I]) -> Option[(T, T)] for I: Iterate[T], T: type =
    match self.values.mut.next():
    | Some(x) => Some((x.share, x.share))
    | None => None
def j(c: Countdown) -> i32 =
    for ((a, b), (c, d)) in Twice(values = Twice(values = c)): return a + b + c + d
    0
",
    ));
    rejects(&with("def f(x: T) -> () for T: Iterate = ()"), "`Iterate` takes 1 type argument, but 0 were given");
    rejects(&with("def f(x: T) -> () for T: Equal[i32] = ()"), "`Equal` takes 0 type arguments, but 1 was given");
    rejects(&with("def type Kept = {x: (Iterate[i32], i32)}"), "`Iterate[i32]` is a trait, and cannot be a type here");
    rejects(
        &with("def f(x: T) -> () for T: Iterate[String] = ()\ndef g(c: Countdown) -> () = f(c)"),
        "`Countdown` does not implement `Iterate[String]`, only `Iterate[i32] & Countdown`",
    );
    rejects(&with("def f(c: Countdown) -> () =\n    let x = c.into()"), "Nothing here tells which one is meant");
    rejects(&with("def f(c: Countdown) -> f64 = c * true"), "None of them takes these arguments");
    rejects(&with("def (Into[B] & Countdown).into(a: Countdown) -> B for B: type = panic(\"\")"), "is already implemented for `Countdown`");
    rejects(&with("def (Into[ref Countdown] & i32).into(a: i32) -> ref Countdown = panic(\"\")\ndef (Into[Countdown] & i32).into(a: i32) -> Countdown = panic(\"\")"), "is already implemented for `i32`");
    rejects(&with("def type D without copy = {n: i32}\ndef (Iterate[i32] & D).next(self: mut D) -> Option[String] = None"), "must have the type `(D) -> Option[i32]`");
    rejects(
        &with("def type Option for T: type = | None | Some(T)\ndef type D without copy = {n: i32}\ndef (Iterate[i32] & D).next(self: mut D) -> Option[i32] = None"),
        "The first `Option` is the built-in one, the second the one of the main module",
    );
    rejects(&with("def (Equal & Countdown).equals(a: Countdown, b: Countdown) -> bool for U: type = true"), "the trait does not say that `equals` is for more than one type");
    rejects(&with("def trait P for T: type, U: Order = {p: (T) -> U}\ndef f(x: T) -> () for T: P[Countdown] = ()"), "`Countdown` does not implement `Order` (needed by `P`)");
}

#[test]
fn loops_over_own_types() {
    let with = |lines: &[&str]| {
        format!(
            "
def type Tree without copy = {{n: i32, kids: Vec[Tree]}}
def type Kids without copy = {{of: ref Tree, at: i32}}
def (Iterate[ref Tree] & Kids).next(self: mut Kids) -> Option[ref Tree] = Some(self.of.kids[0].ref)
def Tree.items(self: Tree) -> Kids = {{of = self, at = 0}}
def type Queue without copy = {{waiting: Vec[i32]}}
def (Iterate[i32] & Queue).next(self: mut Queue) -> Option[i32] = self.waiting.mut.pop()
def f(t: given Tree, q: given Queue) -> () =
    {}
",
            lines.join("\n    ")
        )
    };
    accepts_changes(&with(&["for k in t.items(): print(k.n)", "t.n = 2"]));
    accepts(&with(&["for x in q.share: print(x)", "for x in q.give: print(x)"]));
    rejects(&with(&["for k in t.items(): t.n = 2"]), "`t.n` cannot be changed while it is borrowed");
    rejects(&with(&["let all = collect(t.items())", "t.n = 2", "print(all.len())"]), "`t.n` cannot be changed while it is borrowed");
    rejects(&with(&["for x in q: print(x)"]), "this loop uses up `q`. Write `q.give` if nothing else needs it, or `q.share` to go through the same items again later");
    rejects(&with(&["for x in q.mut: print(x)"]), "so write `q.give`");
    rejects(&with(&["for x in q.give: q.waiting.mut.push(x)"]), "after `q` was moved");
    rejects(&(with(&[]) + "    ()\ndef g(q: mut Queue) -> () = for x in q.mut: q.waiting.mut.push(x)"), "`q.waiting` cannot be changed while it is borrowed");
    rejects(&with(&["for x in q.give: print(x)", "print(q.waiting.len())"]), "was moved");
    let kept = ["let all: Vec[ref Tree] = []", "for k in t.items(): all.mut.push(k)", "print(all.len())"];
    accepts(&with(&kept));
    rejects(&with(&[kept[0], kept[1], "t.n = 2", kept[2]]), "`t.n` cannot be changed while it is borrowed");
    rejects(&with(&["for x in t: print(1)"]), "cannot loop over `Tree`");
}

#[test]
fn closures() {
    accepts(
        "
def type Op = dyn (i32) -> i32
def apply(f: (T) -> U, x: T) -> U for T: type, U: type = f(x)
def a: Op = (fn(x) => x + 1).dyn
def b(n: i32) -> (i32) -> i32 = fn(x) => x + n
def c() -> String = apply(fn(x) => x.toString(), 1)
def d() -> i32 = apply(fn(x: i32) => apply(fn(y) => x + y, 2), 1)
def e(v: Vec[(i32, String)]) -> Vec[String] = v.map(fn((n, s)) => s + n.toString())
def f() -> i64 =
    let g = fn(x) => x
    g(3000000000)
def g(x: T) -> () -> T for T: type = fn() => x.share
def h(v: Vec[i32]) -> Vec[i32] = v.filter(fn(x) =>
    if x < 0: return false
    x % 2 == 0
)
def i() -> i32 = (fn(x) => x + 1)(2)
def j: dyn () -> i32 = (fn() => panic(\"no\")).dyn
def k() -> () =
    let never = fn() => panic(\"no\")
    never()
",
    );
    rejects("def f() -> () =\n    let g = fn(x) => x", "cannot tell what the type of `x` is here");
    rejects("def f(v: Vec[i32]) -> Vec[bool] = v.map(fn(x) => x)", "expected `bool`, found `i32`");
    rejects("def f(v: Vec[i32]) -> Vec[i32] = v.map(fn(x: String) => 1)", "expected `mut (i32) -> i32`, found `(String) -> i32`");
    rejects("def f(v: Vec[i32]) -> Vec[i32] = v.map(fn(x, y) => 1)", "this function has 2 parameters, but it is called with 1 value");
    rejects("def f() -> i32 = (fn(a: i32, a: i32) => a)(1, 2)", "parameter `a` is repeated");
    rejects("def f(v: Vec[i32]) -> Vec[i32] = v.map(fn(x) => y)", "`y` is not defined");
}

#[test]
fn closures_borrow_what_they_capture() {
    let with = |lines: &[&str]| {
        format!("{}def g(t: given Tree, w: Tree, n: i32) -> i32 =\n    {}\n    1", TREES, lines.join("\n    "))
    };
    accepts(&with(&["let f = fn() => see(t)", "print(f())", "change(t.mut)"]));
    accepts(&with(&["let f = fn() => eat(t.share)", "print(f())"]));
    accepts(&with(&["let m = 1", "let f = fn() => m + n", "m = 2", "print(f())"]));
    rejects(&with(&["let f = fn() => see(t)", "change(t.mut)", "print(f())"]), "`t` cannot be changed while it is borrowed");
    rejects(&with(&["let f = fn() => see(t)", "eat(t.give)", "print(f())"]), "`t` cannot be moved while it is borrowed");
    rejects(&with(&["let f = (1, fn() => see(t))", "change(t.mut)", "let (_, g) = f", "print(g())"]), "`t` cannot be changed");
    rejects(&with(&["let f = fn(a: i32) => fn(b: i32) => see(t) + a + b", "let g = f(1)", "change(t.mut)", "print(g(2))"]), "`t` cannot be changed");
    rejects(&with(&["let f = fn(a: Tree) => fn(b: i32) => see(a) + b", "let g = f(t)", "change(t.mut)", "print(g(2))"]), "`t` cannot be changed");
    rejects(&with(&["let f = fn() => eat(t.give)"]), "`t` is borrowed from the function around this one");
    rejects(&with(&["let f = fn() => eat(t)"]), "`t` is borrowed from the function around this one");
    // Only the fields that they use. Numbers are copied.
    accepts_changes(&with(&["let f = fn() => t.n", "t.n = 2", "print(f())"]));
    accepts_changes(&with(&["let f = fn() => t.left.ref", "t.n = 2", "f()"]));
    rejects(&with(&["let f = fn() => t.left.ref", "t.left = None", "f()"]), "`t.left` cannot be changed while it is borrowed");
    rejects(&with(&["let f = fn(a: Tree) => eat(a.give)"]), "`a` is only borrowed here, so it cannot be moved");
    rejects(&with(&["let f = fn(a: Tree) => change(a.mut)"]), "`a`");
    rejects(&with(&["let f = fn(a: Tree) =>", "    a.n = 2"]), "`a`");
}

#[test]
fn closures_can_leave_the_function() {
    let with = |code: &str| format!("{}{}", TREES, code);
    // They keep what they capture.
    accepts(&with("def g(t: given Tree) -> () -> i32 = fn() => t.n"));
    accepts(&with("def g() -> () -> i32 =\n    let t = leaf()\n    fn() => t.n"));
    accepts(&with("def g(t: Tree) -> () -> i32 = fn() => see(t)"));
    // Nothing may change them all the same.
    rejects(
        &with("def g(t: Tree) -> () -> i32 = fn() => see(t)\ndef h(t: given Tree) -> i32 =\n    let f = g(t)\n    change(t.mut)\n    f()"),
        "`t` cannot be changed while it is borrowed",
    );
    rejects(
        &with("def g(fs: mut Vec[dyn () -> i32]) -> () =\n    let t = leaf()\n    fs.mut.push((fn() => see(t)).dyn)\n    change(t.mut)\n    print(fs[0]())"),
        "`t` cannot be changed while it is borrowed",
    );
    rejects(&with("def g(a: Tree, b: Tree) -> ref[a] dyn () -> i32 = (fn() => see(b)).dyn"), "its type only names `a`");
    rejects(&with("def g(t: given Tree) -> () -> i32 =\n    let o = (t.ref, 1)\n    fn() =>\n        let (x, _) = o\n        x.n"), "this borrows from `t`, which ends with the function");
}

#[test]
fn closures_can_change_variables() {
    let with = |lines: &[&str]| {
        format!(
            "{}
def two(f: mut () -> (), g: mut () -> ()) -> () =
    f()
    g()
def pure(f: () -> ()) -> () = f()
def lend(f: mut (ref Tree) -> (), t: Tree) -> () = f(t.ref)
def type Lists without copy = {{a: Vec[i32], b: Vec[i32]}}
def g(t: given Tree, w: Tree, n: i32) -> i32 =
    let out: Vec[i32] = []
    let refs: Vec[ref Tree] = []
    let s: Lists = Lists(a = [], b = [])
    let m = 1
    {}
    1",
            TREES,
            lines.join("\n    ")
        )
    };
    let push = "let f = fn() => out.mut.push(1)";
    accepts(&with(&[push, "f()", "f()", "print(out)"]));
    accepts(&with(&["let f = fn(x: i32) -> i32 =>", "    m = m + x", "    m", "print(f(f(1)))", "print(m)"]));
    accepts(&with(&[push, "let g = f", "g()", "f()", "let h = fn() => f()", "h()", "f()"]));
    accepts(&with(&["let f: mut dyn () -> () = fn() => print(1)", "two(f, fn() => change(t.mut))", "see(t)"]));
    accepts(&with(&["let f = fn() => print(1)", "two(f, f)"]));
    accepts(&with(&["s.a.each(fn(x) => s.b.mut.push(x))", "print(s.b)"]));

    // Nothing else uses a variable while such a function does.
    rejects(&with(&[push, "print(out)", "f()"]), "`out` cannot be used while something else can change it");
    rejects(&with(&[push, "let o = out.give", "f()"]), "`out` cannot be moved while it is borrowed");
    rejects(&with(&["out.each(fn(x) => out.mut.push(x))"]), "`out` cannot be changed while it is borrowed");
    rejects(&with(&["s.a.each(fn(x) =>", "    s = Lists(a = [], b = []))"]), "`s` cannot be changed while it is borrowed");
    rejects(&with(&["two(fn() => out.mut.push(1), fn() => out.mut.push(2))"]), "`out` cannot be changed while it is borrowed");
    rejects(&with(&["let f = if m == 1:", "    let v = [1]", "    fn() => v.mut.push(1)", "else: fn() => out.mut.push(1)", "f()"]), "`v` ends with its block");
    // It is never used twice at the same time.
    let twice = "`f` can change something, so it cannot be used twice at the same time";
    rejects(&with(&[push, "two(f, f)"]), twice);
    rejects(&with(&[push, "let g = f", "two(f, g)"]), twice);
    rejects(&with(&[push, "let g = f", "f()", "g()"]), twice);
    rejects(&with(&[push, "two(fn() => f(), fn() => f())"]), twice);
    rejects(&with(&[push, "let g = f", "two(g, g)"]), "`g` can change something");

    // It cannot be stored or copied.
    let stored = "this function changes `out`, so it can only be called, or passed to a parameter of the type `mut () -> ()`";
    for value in ["(1, F)", "[F]", "{f = F}", "pure(F)", "min(F, F)", "Some(F)"] {
        let value = value.replace('F', "fn() => out.mut.push(1)");
        rejects(&with(&[&format!("let x = {}", value)]), stored);
    }
    rejects(&with(&[push, "pure(f)"]), "`f` changes what it captured, so it can only be called");
    rejects(&with(&["let f = fn() => fn() => out.mut.push(1)"]), stored);
    rejects(&with(&[push, "let g = f.share"]), "is used without `.share`");
    rejects(&with(&[push, "two(f.mut, f)"]), "is used without `.mut`");
    rejects(&with(&[push, "f = fn() => out.mut.push(2)"]), "the variable cannot get another one");
    rejects(&with(&["let f = two"]), "`two` takes a function that can change something, so it cannot be used as a value yet");

    // What cannot be changed directly cannot be changed by a function either.
    rejects(&with(&["two(fn() => change(w.mut), fn() => print(1))"]), "`w` can only be read here");
    rejects(&with(&["let f = fn() =>", "    n = 2"]), "`n` can only be read here. Use `let n = n` first to change a copy");
    rejects(&with(&["let f = fn() => eat(t.give)"]), "so it cannot be moved");

    // References to what it changes, and to what is only lent to it, do not leave it.
    rejects(&with(&["let f = fn() =>", "    change(t.mut)", "    t.ref"]), "this borrows from `t`, which this function can change when it is called again");
    rejects(&with(&["let f = fn() =>", "    change(t.mut)", "    refs.mut.push(t.ref)"]), "this borrows from `t`, which this function can change");
    rejects(&with(&["[leaf()].each(fn(x) => refs.mut.push(x.ref))"]), "`x` is only lent to this function while it runs");
    accepts(&with(&["lend(fn(x) => refs.mut.push(x), t)", "print(refs.len())", "change(t.mut)"]));
    rejects(&with(&["lend(fn(x) => refs.mut.push(x), t)", "change(t.mut)", "print(refs.len())"]), "`t` cannot be changed while it is borrowed");
    rejects(&with(&["let f = fn() => refs.mut.push(t.ref)", "f()", "change(t.mut)", "print(refs.len())"]), "`t` cannot be changed while it is borrowed");
}

#[test]
fn functions_that_change_things_have_their_own_type() {
    accepts("def f(g: mut (i32) -> i32) -> i32 = g(g(1))\ndef h() -> i32 = f(fn(x) => x + 1)");
    accepts("def trait Each for T: type = {go: (T, mut dyn (i32) -> ()) -> ()}\ndef (Each & i32).go(t: i32, f: mut dyn (i32) -> ()) -> () = f(t)\ndef use(x: T, f: mut dyn (i32) -> ()) -> () for T: Each = x.go(f)");
    rejects("def f() -> mut () -> () = fn() => print(1)", "cannot be returned yet");
    rejects("def type T = {f: mut dyn () -> ()}", "`mut` cannot be used inside another type yet");
    rejects("def f(v: Vec[mut dyn () -> ()]) -> () = ()", "`mut` cannot be used inside another type yet");
    rejects(&format!("{}def g(f: mut (ref Tree) -> ()) -> () =\n    let t = leaf()\n    f(t.ref)", TREES), "this borrows from `t`, which ends before what it is stored in");
}

#[test]
fn panic_and_exit_never_return() {
    accepts("def f(x: i32) -> i32 =\n    if x > 0: x\n    else: panic(\"negative\")\ndef g() -> i32 = exit(1)");
    accepts(&body(&["if x:", "    eat(a.give)", "    exit(1)", "eat(a.give)"]));
}

#[test]
fn loops() {
    accepts("def f() -> i32 =\n    let sum = 0\n    for i in range(0, 5):\n        sum = sum + i\n    sum");
    rejects("def f() -> () =\n    for i in 5: pass", "cannot loop over `integer`, only over a `Vec`, `range(...)`, or a type that implements `Collection` or `Iterate`");
}

// Mut

#[test]
fn only_variables_that_may_change_are_passed_to_mut() {
    let bump = "
def type P = {n: i32, name: String}
def type S = P & {school: String}
def bump(p: mut P) -> () =
    p.n = p.n + 1
def count(n: mut i32) -> () =
    n = n + 1
def P.up(self: mut P) -> () = bump(self.mut)
";
    let with = |source: &str| format!("{}{}", bump, source);
    accepts_changes(&with(
        "
def f(a: mut P, b: given P, c: given T, d: mut T) -> () for T: P =
    bump(a.mut)
    a.mut.up()
    bump(b.mut)
    count(c.n.mut)
    c.n = 1
    d.n = 1
    let e = P(n = 1, name = \"\")
    count(e.n.mut)
",
    ));
    rejects(&with("def f(a: mut P) -> () = bump(a)"), "it must be passed as `");
    rejects(&with("def f(a: mut P) -> () = a.up()"), "it must be passed as `");
    rejects(&with("def f(a: P) -> () = bump(a.mut)"), "`a` can only be read here");
    rejects(&with("def f(a: P) -> () = count(a.n.mut)"), "`a` can only be read here");
    rejects(&with("def f(a: P) -> () =\n    a.n = 1"), "`a` can only be read here");
    rejects(&with("def f() -> () = bump(P(n = 1, name = \"\").mut)"), "only a variable");
    rejects(&with("def f(a: mut S) -> () = bump(a.mut)"), "must have exactly the type");
    rejects(&with("def f(a: mut P) -> P = a.mut"), "`.mut` is for arguments, results and variables");
    rejects(&with("def f(a: mut P) -> i32 =\n    let b: mut P = a\n    1"), "its value must be written as `x.mut`");
    rejects(&with("def f() -> (P) -> () = bump"), "expected `(P) -> ()`, found `(mut P) -> ()`");
    rejects(&with("def f(a: mut P) -> mut P = a"), "the result can be changed by the caller, so it must be a variable with `.mut`");
}

#[test]
fn a_field_that_could_be_more_specific_stays() {
    // `T` can be a type whose `home` has more fields, which this would lose.
    rejects(
        "def type A = {x: i32}\ndef f(t: mut T, a: A) -> () for T: {home: A} =\n    t.home = a",
        "field `home` of a `T` cannot be changed",
    );
}

#[test]
fn mut_parameters_can_ask_for_fields() {
    let rename = "
def type A = {name: String, n: i32}
def type B = {name: String, inner: A}
def rename(x: mut {name: String}, name: String) -> () =
    x.name = name
def both(x: mut {n: i32}, y: mut {name: String}, z: given T) -> T for T: type =
    x.n = x.n + 1
    rename(y.mut, x.n.toString())
    z
";
    let with = |source: &str| format!("{}{}", rename, source);
    accepts(&with("def f(a: mut A, b: mut B) -> i32 =\n    rename(a.mut, \"x\")\n    rename(b.inner.mut, \"y\")\n    both[i32](a.mut, b.mut, 1)"));
    rejects(&with("def f(a: mut {n: i32}) -> () = rename(a.mut, \"\")"), "has no field `name`");
    rejects(&with("def f(a: mut {name: String}) -> () =\n    a = {name = \"\"}"), "expected `{name: String}`");
    rejects(&with("def f(b: mut {inner: A}, a: A) -> () =\n    b.inner = a"), "its exact type is not known");
}

#[test]
fn implementations_agree_on_mut() {
    let trait_ = "def type A = {x: i32}\ndef trait R for T: type = {r: (mut T) -> ()}\n";
    accepts(&format!("{}def (R & A).r(a: mut A) -> () = pass", trait_));
    // One that only reads is fine too, but not the other way around.
    accepts(&format!("{}def (R & A).r(a: A) -> () = pass", trait_));
    let reads = trait_.replace("(mut T)", "(T)");
    rejects(&format!("{}def (R & A).r(a: mut A) -> () = pass", reads), "must have the same permissions on its parameters");
    rejects(
        &format!(
            "{}def (R & A).r(a: mut A) -> () = pass\ndef type B = A & {{y: i32}}\n\
             def f(x: mut T) -> () for T: R = x.mut.r()\ndef g(b: mut B) -> () = f(b.mut)",
            trait_
        ),
        "`B` does not implement `R`. `A` does",
    );
}

// Moves

/// `Tree` cannot be copied without saying so, because it contains itself.
const TREES: &str = "
def type Option for T: type = | None | Some(T)
def type Tree without copy = {n: i32, left: Option[Tree], right: Option[Tree]}
def type Plain = {n: i32, name: String}
def leaf() -> Tree = {n = 1, left = None, right = None}
def eat(t: given Tree) -> i32 = t.n
def see(t: Tree) -> i32 = t.n
def change(t: mut Tree) -> () =
    t.n = 1
def change_two(a: mut Tree, b: mut Tree) -> () = pass
";

/// A function body, with `a: given Tree`, `b: Tree`, `c: mut Tree` and `x: bool`.
fn body(lines: &[&str]) -> String {
    let lines = lines.join("\n    ");
    format!("{}def f(a: given Tree, b: Tree, c: mut Tree, x: bool) -> i32 =\n    {}\n    1", TREES, lines)
}

#[test]
fn values_are_moved_once() {
    accepts(&body(&["eat(a.give)"]));
    accepts(&body(&["eat(a.share)", "eat(a.give)"]));
    accepts(&body(&["see(a)", "let t = a.give", "see(t)", "eat(t.give)"]));
    accepts(&body(&["eat(a.give)", "a = leaf()", "eat(a.give)"]));
    accepts(&body(&["eat(leaf())"]));
    rejects(&body(&["eat(a.give)", "see(a)"]), "`a` is used after it was moved");
    rejects(&body(&["eat(a.give)", "eat(a.give)"]), "`a` is used after it was moved");
    rejects(&body(&["let t = a.give", "a.n = 2"]), "`a` is used after it was moved");
    rejects(&body(&["eat(a)"]), "`a` gets a new owner here. Write `a.give` to move it, or `a.share`");
    rejects(&body(&["let t: Option[Tree] = Some(a)"]), "`a` gets a new owner here");
    rejects(&body(&["a = b"]), "`b` is only borrowed here, so it cannot be moved. Use `b.share` for another owner, or take `b: given ...`");
    // Moving something that could be copied is still a move.
    rejects("def f(s: given String) -> i32 =\n    let t = s.give\n    print(s)\n    1", "`s` is used after it was moved");
}

#[test]
fn moves_follow_the_flow_of_control() {
    accepts(&body(&["if x: eat(a.give)", "else: eat(a.give)"]));
    accepts(&body(&["if x:", "    eat(a.give)", "    return 1", "eat(a.give)"]));
    accepts(&body(&["for i in range(0, 3):", "    let t = leaf()", "    eat(t.give)"]));
    accepts(&body(&["while x:", "    eat(a.give)", "    a = leaf()"]));
    accepts(&body(&["while x:", "    eat(a.give)", "    return 1"]));
    rejects(&body(&["if x: eat(a.give)", "see(a)"]), "`a` is used after it was moved");
    rejects(&body(&["while x:", "    eat(a.give)"]), "`a` is used after it was moved");
    rejects(&body(&["for i in range(0, 3):", "    see(a)", "    eat(a.give)"]), "`a` is used after it was moved");
    rejects(&body(&["let t = x and eat(a.give) == 1", "see(a)"]), "`a` is used after it was moved");
    let errors = run(&[("", &body(&["while x:", "    eat(a.give)"]))], 1).unwrap_err();
    assert_eq!(errors.len(), 1, "{:?}", errors);
}

#[test]
fn fields_move_on_their_own() {
    accepts(&body(&["let l = a.left.give", "let r = a.right.give", "see(a.left.share.n.toString() == \"\")"]).replace("see(a.left.share.n.toString() == \"\")", "print(a.n)"));
    accepts(&body(&["let l = a.left.give", "a.left = None", "eat(a.give)"]));
    rejects(&body(&["let l = a.left.give", "see(a)"]), "`a` is used after `a.left` was moved");
    rejects(&body(&["let l = a.left.give", "let m = a.left.give"]), "`a.left` is used after it was moved");
    rejects(&body(&["eat(a.give)", "print(a.n)"]), "`a.n` is used after `a` was moved");
    rejects(&body(&["eat(a.give)", "a.left = None"]), "`a` is used after it was moved");
}

#[test]
fn only_owners_can_move() {
    accepts(&body(&["eat(b.share)", "eat(c.share)", "let n = c.n.give"]));
    rejects(&body(&["eat(b.give)"]), "`b` is only borrowed here");
    rejects(&body(&["eat(c.give)"]), "`c` belongs to the caller");
    rejects(&body(&["let l = c.left.give"]), "`c.left` belongs to the caller");
    rejects(&body(&["let t = a", "eat(t.give)"]), "`t` is only borrowed here");
    rejects(&body(&["let t = b", "t.n = 1"]), "`t` is only borrowed here, so it cannot be changed");
    accepts(&body(&["let t: Tree = a.share", "t.n = 1"]));

    // What `.share` gives belongs to the variable, whatever it is a share of.
    for value in ["a.share", "a.share.give", "b.share", "c.share", "leaf().share", "b.ref.share"] {
        accepts(&body(&[&format!("let t = {}", value), "t.n = 1", "change(t.mut)", "eat(t.share)", "eat(t.give)", "see(b)"]));
    }
    rejects(&body(&["let t = a.share", "eat(t)"]), "`t` gets a new owner here. Write `t.give` to move it, or `t.share`");
    rejects(&body(&["let t = a.share", "eat(t.give)", "see(t)"]), "`t` is used after it was moved");
    accepts(&body(&["match b.left.share:\n    | Some(t) =>\n        t.n = 2\n        eat(t.give)\n    | None => 0"]));
    rejects(&body(&["let t = if x: a.share\n    else: b", "t.n = 1"]), "`t` is only borrowed here");
    // A type that is written changes nothing about who owns it.
    rejects(&body(&["let t: Tree = a", "eat(t.give)"]), "`t` is only borrowed here");
}

#[test]
fn results_move_by_themselves() {
    let with = |source: &str| format!("{}{}", TREES, source);
    accepts(&with("def f(a: given Tree) -> Tree = a"));
    accepts(&with("def f(a: given Tree, x: bool) -> Tree =\n    if x: return a\n    let b = a.give\n    b"));
    accepts(&with("def f(a: given Tree) -> Option[Tree] = a.left"));
    accepts(&with("def f() -> Tree =\n    let b =\n        let c = leaf()\n        c\n    b"));
    accepts(&with("def f(a: Tree) -> Tree = a.share\ndef g(a: Plain) -> Plain = a"));
    rejects(&with("def f(a: Tree) -> Tree = a"), "`a` is only borrowed here");
    rejects(&with("def f(a: Tree) -> Option[Tree] =\n    let b = a.left\n    b"), "`b` is only borrowed here");
    accepts(&with("def f(a: Tree, b: Tree, x: bool) -> ref[a, b] Tree =\n    if x: a\n    else: b"));
    rejects(
        &with("def f(a: Tree) -> ref[a] Tree = a\ndef g(a: Tree) -> Tree = f(a)"),
        "this is only borrowed, use `.share`",
    );
}

#[test]
fn patterns_move_parts() {
    let with = |source: &str| format!("{}{}", TREES, source);
    accepts(&with("def f(o: given Option[Tree]) -> Tree = match o:\n    | None => leaf()\n    | Some(t) => t"));
    rejects(
        &with("def f(o: Option[Tree]) -> Tree = match o:\n    | None => leaf()\n    | Some(t) => t"),
        "`t` is only borrowed here",
    );
    accepts(&with("def f() -> i32 =\n    let t = match Some(leaf()):\n        | None => leaf()\n        | Some(t) => t\n    eat(t.give)"));
    let two = "def type Two without copy = | Two(Tree, Tree)\n";
    accepts(&with(&format!("{}def f(t: given Two) -> i32 = match t:\n    | Two(a, b) => eat(a.give) + eat(b.give)", two)));
    rejects(
        &with(&format!(
            "{}def f(t: given Two) -> i32 =\n    match t:\n    | Two(a, b) => eat(a.give)\n    match t:\n    | Two(a, b) => see(a)",
            two
        )),
        "`t` is used after it was moved",
    );
    rejects(
        &with(&format!(
            "{}def g(t: given Two) -> i32 = 1\ndef f(t: given Two) -> i32 = match t:\n    | Two(a, b) => g(t.give) + eat(a.give)",
            two
        )),
        "`t` was already moved",
    );
}

#[test]
fn a_call_changes_each_value_once() {
    accepts(&body(&["change_two(a.mut, c.mut)"]));
    rejects(&body(&["change_two(a.mut, a.mut)"]), "`a` is passed as `mut` twice in one call");
    rejects(
        &format!("{}def g(a: mut Tree, b: given Tree) -> () = pass\ndef f(a: given Tree) -> () = g(a.mut, a.give)", TREES),
        "`a` is used after it was moved",
    );
}

#[test]
fn type_parameters_may_not_be_copyable() {
    rejects("def f(x: given T) -> (T, T) for T: type = (x, x)", "`x` gets a new owner here");
    accepts("def f(x: given T) -> (T, T) for T: type = (x.share, x.give)");
    // Every parameter is borrowed, whatever its type is.
    for ty in ["T", "ref T", "Vec[T]"] {
        let source = format!("def f(x: {}) -> {} for T: type = x", ty, ty.trim_start_matches("ref "));
        rejects(&source, "`x` is only borrowed here, so it cannot be moved. Use `x.share` for another owner, or take `x: given ...`");
    }
    let show = "def show(x: T) -> () for T: ToString = print(x)\ndef keep(x: given T) -> T for T: type = x\n";
    accepts(&format!("{}def f(v: Vec[i32]) -> () =\n    show(v)\n    show(v)\n    print(keep(v.share))", show));
    rejects(&format!("{}def f(v: given Vec[i32]) -> () = print(keep(v))", show), "`v` gets a new owner here");
    // So it can also be in the result, and in what the function changes. The caller knows.
    accepts("def f(a: T, b: T) -> ref[a, b] T for T: Order = if a < b: b\nelse: a");
    rejects("def f(a: given T, b: T) -> ref[a, b] T for T: Order = if a < b: b\nelse: a", "this borrows from `a`, which ends with the function");
    let put = "def put(all: mut Vec[ref T], x: T) -> () for T: type = all.mut.push(x.ref)\ndef f(v: Vec[i32]) -> () =\n    let all: Vec[ref Vec[i32]] = []\n";
    accepts(&format!("{}    put(all.mut, v)\n    print(all.len())", put));
    rejects(&format!("{}    let own = [1]\n    put(all.mut, own)\n    own.mut.push(2)\n    print(all.len())", put), "`own` cannot be changed while it is borrowed");
    rejects(&format!("{}    if true:\n        let own = [1]\n        put(all.mut, own)\n    print(all.len())", put), "`own` ends with its block");
    // The receiver of a method is no exception.
    accepts(
        "def trait S for T: type = {s: (T) -> i32}\ndef type A = {x: i32}\ndef A.twice(self: T) -> i32 for T: S = self.s() + self.s()",
    );
    rejects("def trait S for T: type = {s: (T) -> i32}\ndef type A = {x: i32}\ndef (S & A).s(a: given A) -> i32 = 1", "the same permissions");
}

// Borrows

/// More to borrow with. `body` has `a: given Tree`, `b: Tree`, `c: mut Tree` and `x: bool`.
const BORROWING: &str = "
def type View = {tree: ref Tree, n: i32}
def type Pair for T: type = {one: T, two: T}
def pick(a: Tree, b: Tree) -> ref[a] Tree = a
def left(t: mut Tree) -> mut[t] Option[Tree] = t.left.mut
def eat_two(a: given Tree, b: given Tree) -> i32 = 1
def with_view(v: View) -> i32 = v.tree.n
def see_two(a: Tree, b: Tree) -> i32 = 1
def give_view(t: Tree) -> View = {tree = t, n = 1}
def put(v: mut View, t: ref Tree) -> () =
    v.tree = t
";

fn borrow_accepts(lines: &[&str]) {
    accepts_changes(&format!("{}{}", body(lines), BORROWING));
}

fn borrow_rejects(lines: &[&str], message: &str) {
    rejects(&format!("{}{}", body(lines), BORROWING), message);
}

#[test]
fn borrowed_values_do_not_change() {
    let changed = "`a` cannot be changed while it is borrowed";
    borrow_rejects(&["let t = a", "change(a.mut)", "see(t)"], changed);
    borrow_rejects(&["let t = a", "a = leaf()", "see(t)"], changed);
    borrow_rejects(&["let t = a", "a.n = 2", "see(t)"], "`a.n` cannot be changed while it is borrowed");
    borrow_rejects(&["let t = a", "eat(a.give)", "see(t)"], "`a` cannot be moved while it is borrowed");
    borrow_rejects(&["let t = a.left", "eat(a.give)", "print(t == t)"], "cannot be applied");
    // It is only borrowed as long as it is used.
    borrow_accepts(&["let t = a", "see(t)", "change(a.mut)", "eat(a.give)"]);
    borrow_accepts(&["let t = a", "t = b.share", "change(a.mut)", "see(t)"]);
    // Copies and other owners are not borrowed.
    borrow_accepts(&["let n = a.n", "a.n = 2", "print(n)"]);
    borrow_accepts(&["let t = a.share", "change(a.mut)", "see(t)"]);
    // A borrow of a borrow is a borrow of the original.
    borrow_rejects(&["let t = a", "let u = t", "change(a.mut)", "see(u)"], changed);
}

#[test]
fn other_fields_can_change() {
    let look = "match t:\n    | None => 0\n    | Some(u) => u.n";
    borrow_accepts(&["let t = a.left", "a.right = None", "a.n = 1", look]);
    borrow_rejects(&["let t = a.left", "a.left = None", look], "`a.left` cannot be changed while it is borrowed");
    borrow_rejects(&["let t = a.left", "a = leaf()", look], "`a` cannot be changed while it is borrowed");
    borrow_rejects(&["match a.left:", "| None => ()", "| Some(u) =>", "    a.left = None", "    print(u.n)"], "`a.left` cannot be changed");
    borrow_accepts(&["match a.left:", "| None => ()", "| Some(u) =>", "    print(u.n)", "    a.left = None"]);
}

#[test]
fn borrows_follow_the_flow_of_control() {
    let changed = "`a` cannot be changed while it is borrowed";
    // S5 of the review of Dada: each branch starts from the same state, and either may have run.
    borrow_accepts(&["let t = a", "if x: change(a.mut)", "else: see(t)"]);
    borrow_rejects(&["let t = a", "if x: change(a.mut)", "see(t)"], changed);
    borrow_rejects(&["let t = b", "if x: t = a.share", "else: ()", "let u = if x: a", "else: b", "change(a.mut)", "see(u)"], changed);
    borrow_rejects(&["let t = a", "while x:", "    see(t)", "    change(a.mut)"], changed);
    borrow_accepts(&["while x:", "    let t = a", "    see(t)", "    change(a.mut)"]);
    borrow_accepts(&["let t = a", "if x:", "    change(a.mut)", "    return 1", "see(t)"]);
}

#[test]
fn values_under_construction_keep_their_borrows() {
    let with = |lines: &[&str]| lines.iter().map(|line| line.to_string()).collect::<Vec<_>>();
    // S1 of the review of Dada: a later part destroys what an earlier one borrowed.
    let lines = with(&["let p = Pair(one = a.ref, two = {", "    n = eat(a.give), left = None, right = None", "}.ref)", "see(p.one)"]);
    let lines: Vec<&str> = lines.iter().map(String::as_str).collect();
    borrow_rejects(&lines, "`a` cannot be moved while it is borrowed");
    borrow_rejects(&["let p = (a.ref, eat(a.give))", "print(1)"], "`a` cannot be moved while it is borrowed");
    borrow_rejects(&["see_two(a, pick(a, leaf()).share)", "let r = a.ref", "print(eat(a.give) + see(r))"], "`a` cannot be moved");
    borrow_rejects(&["change_two(a.mut, a.mut)"], "passed as `mut` twice");
    borrow_accepts(&["let p = (a.ref, a.ref)", "print(1)"]);
    borrow_accepts(&["let p = Pair(one = a.ref, two = b.ref)", "print(see(p.one) + see(p.two))", "change(a.mut)"]);
}

#[test]
fn borrows_end_before_their_owners() {
    // S2 of the review of Dada: a borrow leaves the block of its owner.
    borrow_rejects(
        &["let r = b.ref", "if x:", "    let t = leaf()", "    r = t.ref", "see(r)"],
        "`t` ends with its block, but what was borrowed from it is still used",
    );
    borrow_rejects(&["let r =", "    let t = leaf()", "    t.ref", "see(r)"], "`t` ends with its block");
    borrow_accepts(&["let r =", "    let t = a.ref", "    t", "see(r)"]);
    borrow_accepts(&["let r =", "    let t = leaf()", "    t", "see(r)"]);
    rejects(
        &format!("{}def f(a: Tree) -> ref[a] Tree =\n    let t = leaf()\n    let u = t\n    u", TREES),
        "this borrows from `t`, which ends with the function",
    );
    rejects(&format!("{}def f(a: given Tree) -> ref[a] Tree = a", TREES), "this borrows from `a`, which ends with the function");
    rejects(
        &format!("{}def f(a: Tree, b: Tree) -> ref[a] Tree = b", TREES),
        "this borrows from `b`, but its type only names `a`",
    );
    rejects(&format!("{}def f(a: Tree) -> ref[a.left] Option[Tree] = a.right", TREES), "but its type only names `a.left`");
    accepts(&format!("{}def f(a: Tree, b: Tree) -> ref Tree = b", TREES));
}

#[test]
fn calls_pass_borrows_on() {
    let changed = "`a` cannot be changed while it is borrowed";
    borrow_rejects(&["let t = pick(a, b)", "change(a.mut)", "see(t)"], changed);
    // The result only borrows from the first.
    borrow_accepts(&["let t = pick(b, a)", "change(a.mut)", "see(t)"]);
    borrow_rejects(&["let v = give_view(a)", "change(a.mut)", "with_view(v)"], changed);
    borrow_accepts(&["let v = give_view(a)", "with_view(v)", "change(a.mut)"]);
    borrow_rejects(&["let v = View(tree = a, n = 1)", "let w = v", "change(a.mut)", "with_view(w)"], changed);
    // Something borrowed is put into `v` by the call.
    borrow_rejects(&["let v = View(tree = b, n = 1)", "put(v.mut, a.ref)", "change(a.mut)", "with_view(v)"], changed);
    borrow_rejects(&["let o = Some(a.ref)", "change(a.mut)", "match o:", "| None => ()", "| Some(r) => print(r.n)"], changed);
    rejects(
        &format!("{}{}def f(v: mut View) -> () =\n    let t = leaf()\n    v.tree = t.ref", TREES, BORROWING),
        "this borrows from `t`, which ends before what it is stored in",
    );
    let generic = "def keep(list: mut Option[T], x: T) -> () for T: type =\n    list = Some(x.give)\n";
    rejects(
        &format!("{}\n{}{}", body(&["let o = Some(b.ref)", "keep(o.mut, a.ref)", "change(a.mut)", "match o:", "| None => ()", "| Some(r) => print(r.n)"]), generic, BORROWING),
        changed,
    );
}

#[test]
fn pointers_are_exclusive() {
    borrow_accepts(&["let l = left(a.mut)", "l = None", "see(a)"]);
    borrow_accepts(&["let m = a.mut", "change(m.mut)", "m.n = 3", "print(m.n)", "a.n = 4"]);
    borrow_rejects(&["let m = a.mut", "see(a)", "m.n = 1"], "`a` cannot be used while something else can change it");
    borrow_rejects(&["let m = a.mut", "a.n = 1", "m.n = 1"], "`a.n` cannot be changed while it is borrowed");
    borrow_rejects(&["let l = left(a.mut)", "see(a)", "l = None"], "`a` cannot be used while something else can change it");
    borrow_accepts(&["let l = a.left.mut", "let r = a.right.mut", "l = None", "r = None"]);
    borrow_rejects(&["let m = a.mut", "let n = m.mut", "m.n = 1", "n.n = 1"], "`m.n` cannot be changed while it is borrowed");
    borrow_rejects(&["let m = b.mut"], "`b` can only be read here");
    borrow_rejects(&["let m: mut Tree = a"], "its value must be written as `x.mut`");
    borrow_rejects(&["match a.left.mut:", "| None => ()", "| Some(l) =>", "    see(a)", "    l.n = 1"], "`a` cannot be used");
    borrow_accepts(&["match a.left.mut:", "| None => ()", "| Some(l) => l.n = 1", "see(a)"]);
    rejects(&format!("{}def f(t: mut Tree) -> mut[t] Tree = t", TREES), "it must be a variable with `.mut`");
    rejects(&format!("{}def f(t: mut Tree) -> mut[t] Tree =\n    let a = leaf()\n    a.mut", TREES), "which ends with the function");
    rejects(&format!("{}def f(t: mut Tree, u: mut Tree) -> mut[t] Tree = u.mut", TREES), "but its type only names `t`");
}

#[test]
fn tuples_borrow_and_move_like_other_values() {
    borrow_accepts(&["let p = (a.give, leaf())", "let (t, u) = p.give", "eat(t.give) + eat(u.give)"]);
    borrow_rejects(&["let p = (a.give, leaf())", "let (t, u) = p", "eat(t.give)"], "`t` is only borrowed here");
    borrow_rejects(&["let p = (a.give, 1)", "let (t, u) = p", "p = (leaf(), 2)", "see(t)"], "`p` cannot be changed while it is borrowed");
    borrow_accepts(&["let p = (a.give, 1)", "let (t, u) = p.mut", "u = u + 1", "t.n = u", "p = (leaf(), 2)"]);
    borrow_rejects(&["let r = a.left.ref", "match r:", "| None => ()", "| Some(t) => print(eat(t.give))"], "`t` is only borrowed here");
}

#[test]
fn nothing_changes_or_moves_through_a_ref() {
    borrow_rejects(&["let v = give_view(a)", "v.tree.n = 1"], "this is behind a `ref`");
    borrow_rejects(&["let v = give_view(a)", "eat(v.tree)"], "this is only borrowed, use `.share`");
    borrow_rejects(&["let v = give_view(a)", "let l = v.tree.left.give"], "`v.tree.left` is only borrowed here");
    borrow_accepts(&["let v = give_view(a)", "eat(v.tree.share)", "v.n = 2", "v.tree = b.ref"]);
    borrow_accepts(&["let r = a.ref", "see(r)", "print(r.n)", "let s = a.share", "eat(s.give)"]);
    // Not even when the field has a type with fewer fields.
    rejects(&format!("{}def type P = {{t: ref Tree}}\ndef f(p: P) -> {{t: Tree}} = p", TREES), "expected `{t: Tree}`, found `P`");
}

#[test]
fn variables_can_say_what_they_borrow_from() {
    borrow_accepts(&["let t: ref[a] Tree = a", "see(t)"]);
    borrow_accepts(&["let t: ref[a, b] Tree = pick(b, a)", "see(t)"]);
    borrow_rejects(&["let t: ref[b] Tree = a", "see(t)"], "this borrows from `a`, but its type only names `b`");
}

#[test]
fn a_changed_part_is_taken_out() {
    borrow_rejects(
        &["let o = Some(leaf())", "match o:", "| None => ()", "| Some(t) => t.n = 5", "match o:", "| None => ()", "| Some(t) => print(t.n)"],
        "`o` is used after it was moved. To change what is in `o`, take `o.mut` apart",
    );
    // Then it is not about changing `o`
    let given = "let o = Some([1])\n    match o:\n        | None => ()\n        | Some(v) =>\n            v.mut.push(5)\n            keep(v.give)\n    print(o)";
    let messages = run(&[("", &format!("def keep(v: given Vec[i32]) -> () = ()\ndef main() -> () =\n    {}", given))], 1).unwrap_err();
    assert!(messages.len() == 1 && messages[0].ends_with("`o` is used after it was moved"), "{:?}", messages);
}

#[test]
fn borrowed_variables_say_what_to_write() {
    let with = |code: &str| {
        format!(
            "def type P = {{n: i32}}\ndef type B without copy = {{v: Vec[i32]}}\ndef keep(v: given Vec[i32]) -> () = print(v)\n\
             def f(v: given Vec[i32], o: given (Vec[i32], i32), all: given Vec[Vec[i32]], p: P, w: Vec[i32], b: mut B, m: mut Vec[Vec[i32]]) -> () =\n    {}",
            code
        )
    };
    // What is wrong, the advice, and a program that keeps to it
    let cases = [
        ("let q = v\n    keep(q.give)", "Write `let q = v.give` if nothing else needs `v`, or use `q.share`", "let q = v.give\n    keep(q.give)"),
        ("let (a, _) = o\n    keep(a.give)", "Take `o.give` apart if nothing else needs `o`, or use `a.share`", "let (a, _) = o.give\n    keep(a.give)"),
        ("for a in all: keep(a.give)", "Loop over `all.give` if nothing else needs `all`, or use `a.share`", "for a in all.give: keep(a.give)"),
        ("let q = v\n    q.mut.push(1)", "Write `let q = v.mut` to change `v`, or `let q = v.share` for one of your own", "let q = v.mut\n    q.mut.push(1)"),
        ("let (a, _) = o\n    a.mut.push(1)", "Take `o.mut` apart to change `o`, or `o.share`", "let (a, _) = o.mut\n    a.mut.push(1)"),
        ("for a in all: a.mut.push(1)", "To change what is in `all`, loop over `all.mut`", "for a in all.mut: a.mut.push(1)"),
        ("keep(b.v.give)", "Use `b.v.share` for another owner, or `replace(b.v.mut, ...)`", "keep(replace(b.v.mut, []))"),
        ("keep(m[0].give)", "Use `.share` for another owner, or take it out with `pop`, `remove` or `replace`", "keep(m.mut.remove(0))"),
        ("p.n = 5\n    print(p.n)", "Or write `let p = p` first to change a copy", "let p = p\n    p.n = 5\n    print(p.n)"),
        ("w.mut.push(1)\n    print(w)", "Or write `let w = w.share` first to change one of your own", "let w = w.share\n    w.mut.push(1)\n    print(w)"),
    ];
    for (wrong, advice, right) in cases {
        rejects(&with(wrong), advice);
        accepts(&with(right));
    }
    // A second one would be a mistake
    let single = "def type R without copy = {n: i32}\ndef up(r: mut R) -> () = r.n = r.n + 1\n";
    for (code, end) in [("def f(r: R) -> () = up(r.mut)", "declare it as `r: mut ...`"), ("def f(r: mut R) -> () =\n    let q = r\n    up(q.mut)", "Write `let q = r.mut` to change `r`")] {
        let messages = run(&[("", &format!("{}{}", single, code))], 1).unwrap_err();
        assert!(messages.len() == 1 && messages[0].ends_with(end), "{:?}", messages);
    }
    // `w` belongs to the caller, so `w.give` would be wrong as well
    let messages = run(&[("", &with("let q = w\n    keep(q.give)"))], 1).unwrap_err();
    assert!(messages.len() == 1 && messages[0].ends_with("Use `q.share` for another owner"), "{:?}", messages);
}

#[test]
fn a_changed_part_is_not_lost() {
    let with = |code: &str| {
        format!(
            "def push(v: mut Vec[i32], n: i32) -> () = v.mut.push(n)\ndef keep(v: given Vec[i32]) -> () = ()\n\
             def type B without copy = {{v: Vec[i32]}}\ndef type E without copy = | X(B) | Y(Vec[i32])\n\
             def f(o: given Option[Vec[i32]], e: given E, m: mut Option[Vec[i32]]) -> () =\n    {}",
            code
        )
    };
    let lost = |name: &str, of: &str| {
        format!("this change is lost, because nothing uses `{}` after it. To change what is in `{}`, take `{1}.mut` apart", name, of)
    };
    let option = |of: &str, arm: &str| with(&format!("match {}:\n    | None => ()\n    | Some(x) =>{}", of, arm));
    rejects(&option("o", " x.mut.push(1)"), &lost("x", "o"));
    rejects(&option("o", " push(x.mut, 1)"), &lost("x", "o"));
    rejects(&option("o", "\n        print(x)\n        x.mut.push(1)"), &lost("x", "o"));
    rejects(&with("match e:\n    | X(b) => b.v.mut.push(1)\n    | Y(_) => ()"), &lost("b", "e"));
    accepts(&option("o.mut", " x.mut.push(1)"));
    accepts(&option("m.mut", " x.mut.push(1)"));
    // Somebody sees it
    accepts(&option("o", "\n        x.mut.push(1)\n        print(x)"));
    accepts(&option("o", "\n        x.mut.push(1)\n        keep(x.give)"));
    accepts(&option("o", "\n        while x.len() < 3: x.mut.push(1)"));
    accepts(&option("o", "\n        let last = x.mut.pop()\n        print(last.or(1))"));
    accepts(&option("o.share", "\n        x.mut.push(1)\n        print(x)"));
}

#[test]
fn errors_explain_borrows() {
    let program = parse_program(&body(&["let t = a", "change(a.mut)", "see(t)"])).unwrap();
    let error = check(&[Source { path: String::new(), imports: Default::default(), has_c: false, program: &program }], 1).unwrap_err().remove(0).1;
    let notes: Vec<_> = error.notes.iter().map(|note| note.message.as_str()).collect();
    assert_eq!(notes, ["borrowed here", "and used later here"]);
}

// Match

#[test]
fn matches_must_cover_everything() {
    let match_ = |arms: &str| {
        format!("def f(x: Option[Option[i32]], y: i32) -> i32 =\n    match x:\n    {}", arms.replace('/', "\n    "))
    };
    accepts_with_common(&match_("| None => 0/| Some(None) => 1/| Some(Some(z)) => z"));
    accepts_with_common(&match_("| Some(Some(z)) => z/| other => 0"));
    accepts_with_common(&match_("| _ => 0"));
    rejects_with_common(&match_("| None => 0/| Some(Some(z)) => z"), "does not cover `Some(None)`");
    rejects_with_common(&match_("| Some(None) => 0"), "does not cover `None`, `Some(Some(_))`");
    rejects_with_common(&match_("| None => 0/| Some(_) => 1/| Some(None) => 2"), "already cover this");
    rejects_with_common(&match_("| x => 0/| None => 1"), "already cover this");
    rejects_with_common(&match_("| Nome => 0"), "`Option[Option[i32]]` has no variant `Nome`");
    rejects_with_common(&match_("| None => 0/| Some => 1"), "`Some` has 1 value, but 0 were given");
    rejects_with_common(&match_("| None => \"\"/| Some(_) => 1"), "expected `i32`, found `String`");
}

#[test]
fn tuples_can_be_taken_apart() {
    accepts_with_common(
        "
def type Pair = (i32, (String, bool))
def f(p: Pair) -> String =
    let (n, (s, _)) = p
    let (m, n) = (n, s)
    n + m.toString()
def g(o: Option[(i32, Option[i32])]) -> i32 = match o:
    | None => 0
    | Some((n, None)) => n
    | Some((n, Some(m))) => n + m
def h(p: (i32,)) -> i32 =
    let (n,) = p
    n
",
    );
    rejects("def f() -> i32 =\n    let (a, b) = (1, 2, 3)\n    a", "this tuple has 3 values, but 2 were given");
    rejects("def f() -> i32 =\n    let (a, b) = 1\n    a", "and not a tuple");
    rejects("def f() -> i32 =\n    let (a, a) = (1, 2)\n    a", "`a` is already used in this pattern");
    rejects_with_common("def f(p: (Option[i32], i32)) -> i32 =\n    let (Some(a), b) = p\n    a", "this does not cover `(None, _)`");
    rejects_with_common("def f(p: (Option[i32], bool)) -> i32 = match p:\n    | (Some(a), _) => a", "does not cover `(None, _)`");
}

#[test]
fn matches_with_several_values() {
    let source = |arms: &str| {
        format!(
            "def type Pair = | P(Option[i32], Option[i32])\ndef f(x: Pair) -> i32 =\n    match x:\n    {}",
            arms.replace('/', "\n    ")
        )
    };
    accepts_with_common(&source("| P(None, _) => 0/| P(_, None) => 1/| P(Some(a), Some(b)) => a + b"));
    rejects_with_common(&source("| P(None, _) => 0/| P(_, None) => 1"), "does not cover `P(Some(_), Some(_))`");
    rejects_with_common(&source("| P(a, a) => 0"), "`a` is already used in this pattern");
}

#[test]
fn variants_with_the_same_name() {
    let enums = "def type Light = | Red | Green\ndef type Fruit = | Red | Apple\n";
    accepts(&format!(
        "{}def a: Light = Red\ndef b: Fruit = Red\ndef c() -> i32 =\n    let x = Light::Red\n    match x:\n    | Red => 1\n    | Green => 2",
        enums
    ));
    rejects(&format!("{}def a() -> i32 =\n    let x = Red\n    1", enums), "`Red` can mean `Light::Red` or `Fruit::Red`");
    rejects(&format!("{}def a: Light = Light::Apple", enums), "`Light` has no variant `Apple`");
}

// Modules

#[test]
fn modules_can_import_each_other() {
    accepts_modules(&[
        ("a", "from b import B\nexport def type A = {b: i32}\nexport def f(x: B) -> i32 = x.a.b"),
        ("b", "from a import A, f\nexport def type B = {a: A}\ndef g(x: B) -> i32 = f(x)"),
    ]);
}

#[test]
fn a_variant_cannot_be_imported_alone() {
    rejects_modules(
        &[("other", "export def type Zone = | Utc | Local"), ("main", "from other import Local")],
        "module `other` does not define `Local`. It comes with its type: import `Zone`",
    );
}

#[test]
fn importing_a_type_brings_its_variants() {
    accepts_modules(&[
        ("colors", "export def type Color = | Red | Green"),
        ("", "from colors import Color\ndef a: Color = Red"),
    ]);
}

#[test]
fn exports_carry_generics_traits_and_methods() {
    accepts_modules(&[
        (
            "lib",
            "
export def trait Show for T: type = {show: (T) -> String}
export def type Box for T: type = {value: T}
export def shout(x: T) -> String for T: Show = x.show()
open Show & Box[T] for T: Show
def show(x: Box[T]) -> String = x.value.show()
close Show & Box[T]
export def Box[T].get(self: given Box[T]) -> T for T: type = self.value
",
        ),
        (
            "",
            "
from lib import Show, Box, shout
def type A = {x: i32}
open Show & A
def show(a: A) -> String = \"A\"
close Show & A
def f(b: Box[A]) -> String = shout(b) + b.show() + b.get().show()
",
        ),
    ]);
}

#[test]
fn sizes_can_be_computed() {
    let with = |code: &str| {
        let rest = "def rest(a: Array[i32, N + 1]) -> Array[i32, N] for N: size = Array.build(fn(i) => a[i + 1])\n\
                    def both(a: Array[i32, N], b: Array[i32, M]) -> Array[i32, N + M] for N: size, M: size = a + b\n\
                    def split(a: Array[i32, N + M]) -> (Array[i32, N], Array[i32, M]) for N: size, M: size = a.split()\n";
        format!("{}{}", rest, code)
    };
    // What is always the same is the same, however it is written.
    accepts(&with("def f(a: Array[i32, N], b: Array[i32, M + 1]) -> Array[i32, 1 + M + N] for N: size, M: size = both(a, b)"));
    accepts(&with("def f(a: Array[i32, 2 * (N + M)]) -> Array[i32, M * 2 + N + N] for N: size, M: size = a"));
    accepts(&with("def f(a: Array[i32, N + 3]) -> Array[i32, N + 1] for N: size = rest(rest(a))"));
    accepts(&with("def f() -> Array[i32, 5] = both(rest([1, 2, 3]), [1, 2, 3])"));
    // Only what is found out later says how large the parts are.
    accepts(&with("def f(a: Array[i32, 5]) -> i32 =\n    let (b, c) = split(a)\n    let d: Array[i32, 2] = b\n    let e: Array[i32, 3] = c\n    d.len() + e.len()"));
    rejects(&with("def f(a: Array[i32, 5]) -> i32 =\n    let (b, c) = split(a)\n    b.len()"), "cannot tell what `N` of `split` is here");
    rejects(&with("def f(a: Array[i32, 5]) -> i32 =\n    let (b, c) = split(a)\n    let d: Array[i32, 2] = b\n    let e: Array[i32, 2] = c\n    1"), "expected `Array[i32, 2]`, found `Array[i32, 3]`");
    rejects(&with("def f(a: Array[i32, N]) -> Array[i32, N] for N: size = rest(a)"), "`N` could be 0, so if it never is, write `N + 1` in the signature");
    rejects(&with("def f() -> () =\n    let a: Array[i32, 0] = []\n    let b = rest(a)"), "expected `Array[i32, _ + 1]`, found `Array[i32, 0]`");
    rejects(&with("def f(a: Array[i32, N], b: Array[i32, M]) -> Array[i32, N * M] for N: size, M: size = both(a, b)"), "found `Array[i32, N + M]`");
    rejects(&with("def f(a: Array[i32, 2 * N]) -> i32 for N: size = N\ndef g() -> i32 = f([1, 2, 3])"), "expected `2 * _` elements, found 3");
    rejects("def f(a: Array[i32, N - 1]) -> () for N: size = ()", "sizes cannot be subtracted");
    rejects("def f(a: Vec[N + 1]) -> () for N: size = ()", "`N + 1` is a size, not a type");
    rejects("def f(a: Array[i32, 2147483647 * 2]) -> () = ()", "a size can be at most 2147483647");
    rejects(
        "def trait Q for T: type = {q: (T) -> i32}\ndef (Q & Array[i32, N + 1]).q(a: Array[i32, N + 1]) -> i32 for N: size = N",
        "a trait is implemented for one size, or for all as `N`",
    );
}

#[test]
fn a_function_can_be_one_assignment() {
    accepts("def type T = {n: i32}\ndef f(x: mut T) -> () = x.n = x.n + 1\ndef g(v: mut Vec[i32]) -> () = v[0] = 1");
    rejects("def type T = {n: i32}\ndef f(x: T) -> () = x.n = 1", "declare it as `x: mut ...`");
    rejects("def f(x: mut i32) -> i32 = x = 1", "expected a value of type `i32` at the end of this block");
    rejects("def f(a: i32, b: i32) -> bool = a = b", "To compare, write `==`");
}

#[test]
fn patterns_for_fields_ask_for_what_they_list() {
    let types = "def type A = {x: i32, s: String}\ndef type B = {y: i32, s: String}\n";
    // Every type with these fields, type parameters, and what all of an `A | B` have
    accepts(&format!("{}def f(e: A | B, t: T) -> String for T: {{s: String}} =\n    let {{s}} = e\n    let {{s = other}} = t\n    s + other", types));
    rejects(&format!("{}def f(t: T) -> i32 for T: {{s: String}} =\n    let {{x}} = t\n    x", types), "has no field `x`");
    rejects(&format!("{}def f(e: A | B) -> i32 =\n    let {{x}} = e\n    x", types), "`B` has no field `x`");
    rejects(&format!("{}def f(a: A) -> i32 = match a:\n    | {{x = 1}} => 1\n    | {{s = \"\"}} => 2", types), "only covers some values");
    accepts(&format!("{}def f(e: A | B) -> i32 = match e:\n    | A({{x = 1}}) => 1\n    | {{s = \"\"}} => 2\n    | A(_) => 3\n    | B({{y}}) => y", types));
    rejects(&format!("{}def f(e: A | B) -> i32 = match e:\n    | {{s}} => 1\n    | A(_) => 3", types), "the arms above already cover this");
    // Fields that others do not see
    let bank = ("bank", "export def type Account = {owner: String, private balance: i64}\nexport def Account.new() -> Account = {owner = \"\", balance = 0}");
    let uses = |pattern: &str| format!("from bank import Account\ndef f(a: Account) -> () =\n    let {} = a\n    ()", pattern);
    accepts_modules(&[bank, ("", &uses("{owner}"))]);
    rejects_modules(&[bank, ("", &uses("{balance}"))], "field `balance` of `Account` is private");
}

#[test]
fn patterns_for_fields_borrow_like_tuples() {
    let types = "def type P without copy = {a: Vec[i32], b: Vec[i32]}\ndef eat(v: given Vec[i32]) -> () = ()\n";
    let conflict = "`p` cannot be changed while it is borrowed";
    rejects(&format!("{}def f(p: mut P) -> () =\n    let {{a}} = p\n    p = {{a = [], b = []}}\n    print(a)", types), conflict);
    rejects(&format!("{}def f(p: given P) -> () =\n    let {{a}} = p\n    eat(a.give)", types), "`a` is only borrowed here");
    rejects(&format!("{}def f(p: given P) -> () =\n    let {{a}} = p.give\n    eat(a.give)\n    print(p.b)", types), "`p` was moved");
    accepts(&format!("{}def f(p: given P) -> () =\n    let {{a, b}} = p.give\n    eat(a.give)\n    eat(b.give)", types));
    accepts(&format!("{}def f(p: mut P) -> () =\n    let {{a, b}} = p.mut\n    a.mut.push(1)\n    b.mut.push(a.len())", types));
    rejects(&format!("{}def f(p: mut P) -> () =\n    let {{a}} = p.mut\n    print(p.b)\n    a.mut.push(1)", types), "`p.b` cannot be used while something else can change it");
}

#[test]
fn a_cleanup_is_not_left_out_by_accident() {
    let file = "def type File without copy = {path: String, cleanup: Cleanup}\ndef made() -> File = {path = \"\", cleanup = onRelease(fn() => ())}\n";
    let message = "this would release `cleanup` right away";
    rejects(&format!("{}def f() -> String =\n    let {{path}} = made()\n    path", file), message);
    rejects(&format!("{}def f(all: given Vec[File]) -> () =\n    for {{path}} in all.give: print(path)", file), message);
    rejects(&format!("{}def f() -> String = match Some(made()):\n    | Some({{path}}) => path\n    | None => \"\"", file), message);
    accepts(&format!("{}def f() -> String =\n    let {{path, cleanup = _}} = made()\n    path", file));
    // It stays where it is.
    accepts(&format!("{}def f(file: File) -> String =\n    let {{path}} = file\n    path", file));
    accepts(&format!("{}def f() -> String =\n    let file = made()\n    let {{path}} = file\n    path", file));
}

#[test]
fn a_cleanup_is_not_lost() {
    let with = |code: &str| {
        format!(
            "def type File without copy = {{name: String, tags: Vec[String], cleanup: Cleanup}}\ndef type Two without copy = {{file: File, n: i32}}\n\
             def made() -> File = {{name = \"\", tags = [], cleanup = onRelease(fn() => ())}}\ndef load() -> Result[File, String] = Ok(made())\n\
             def look(x: {{name: String}}) -> () = print(x.name)\ndef look_any(x: T) -> () for T: {{name: String}} = print(x.name)\n\
             def eat(x: given {{tags: Vec[String]}}) -> () = ()\ndef File.size(self: File) -> i32 = self.tags.len()\ndef lent(x: File) -> ref[x] File = x\n{}",
            code
        )
    };
    let new = "this would release the `File` right away, before its parts are used. Keep it in a variable first";
    for code in [
        "def f() -> String = made().name",
        "def f() -> Result[String, String] = Ok(load()?.name)",
        "def f() -> () = for x in made().tags: print(x)",
        "def f(b: bool) -> String = (if b: made() else: made()).name",
        "def f() -> () =\n    let x: {name: String} = made()\n    print(x.name)",
        "def f() -> {name: String} = made()",
        "def f() -> Result[{name: String}, String] = load()",
        "def f() -> () = look(made())",
        "def put(name: String) -> () = print(name)\ndef f() -> () = put(**made())",
    ] {
        rejects(&with(code), new);
    }
    let moved = "this would release the rest of `x` right away. Only move the fields that are needed, and it keeps the others";
    rejects(&with("def f(x: given File) -> () = eat(x.give)"), moved);
    rejects(&with("def f(x: given File) -> {tags: Vec[String]} = x"), moved);
    accepts(&with("def f(x: given File) -> () = eat({tags = x.tags.give})\ndef g(x: given File) -> {tags: Vec[String]} = {tags = x.tags}"));

    // Something still has it, or gets it
    for code in [
        "def f(x: File) -> () = look(x)",
        "def f() -> () =\n    let x = made()\n    let y: {name: String} = x\n    print(y.name + x.name)",
        "def f(x: File) -> String = lent(x).name",
        "def f(x: File) -> {tags: Vec[String]} = x.share",
        "def f() -> () = look_any(made())",
        "def f() -> i32 = made().size()",
        "def f() -> Cleanup = made().cleanup",
        "def f(x: given Two) -> i32 =\n    let y = x.file.give\n    y.size() + x.n",
        "def f() -> {name: String, cleanup: Cleanup} = made()",
        "def f() -> File | i32 = made()",
        "def f() -> Two = {file = made(), n = 1}",
        "def f() -> Two = {**{file = made(), n = 1}}",
    ] {
        accepts(&with(code));
    }
    // Nobody else can write `cleanup = _` for a private field
    let library = "export def type File without copy = {name: String, private cleanup: Cleanup}\nexport def made() -> File = {name = \"\", cleanup = onRelease(fn() => ())}";
    let messages = run(&[("", "from files import made\ndef f() -> () =\n    let {name} = made()\n    print(name)"), ("files", library)], 1).unwrap_err();
    assert!(messages.len() == 1 && messages[0].ends_with("Keep the whole value in a variable and take that apart"), "{:?}", messages);
}

#[test]
fn a_result_does_not_borrow_from_something_released() {
    let with = |code: &str| {
        format!(
            "def type File without copy = {{name: String, tags: Vec[String], cleanup: Cleanup}}\n\
             def made() -> File = {{name = \"\", tags = [], cleanup = onRelease(fn() => ())}}\ndef load() -> Result[File, String] = Ok(made())\n\
             def File.list(self: File) -> ref[self] Vec[String] = self.tags\ndef File.title(self: File) -> ref[self] String = self.name\n\
             def File.find(self: File) -> Option[ref Vec[String]] = Some(self.tags.ref)\ndef File.pick(self: File, other: Vec[String]) -> ref[other] String = other[0]\n\
             def File.size(self: File) -> i32 = self.tags.len()\ndef File.named(self: given File) -> File = self\ndef File.later(self: File) -> () -> i32 = fn() => self.size()\n\
             def lent(x: T) -> ref[x] T for T: type = x\ndef trait Shelf for C: type = {{shelf: (c: C) -> ref[c] Vec[String]}}\n\
             def (Shelf & File).shelf(c: File) -> ref[c] Vec[String] = c.tags\ndef shelved(x: given T) -> i32 for T: Shelf = x.shelf().len()\n{}",
            code
        )
    };
    let message = |ty: &str| format!("this would release the `{}` right away, but what this call gives can borrow from it. Keep it in a variable first", ty);
    for code in [
        "def f() -> i32 = made().list().len()",
        "def f() -> () =\n    let v = made().list()\n    print(v)",
        "def f() -> () = for x in made().list(): print(x)",
        // Although a `ref String` is a `String`
        "def f() -> String = made().title()",
        "def f() -> Result[String, String] = Ok(load()?.title())",
        "def f() -> bool = made().find().isSome()",
        "def f() -> i32 = lent(made()).size()",
        "def f() -> i32 = made().shelf().len()",
        "def f() -> () -> i32 = fn() => made().list().len()",
        "def f(g: (File) -> ref File) -> i32 = g(made()).size()",
    ] {
        rejects(&with(code), &message("File"));
    }
    rejects(&with("def f() -> Vec[i32] = collect([made()].items().map(fn(x) => x.size()))"), &message("Vec[File]"));
    for code in [
        "def f() -> i32 =\n    let x = made()\n    x.list().len()",
        "def f(x: File) -> i32 = x.share.list().len()",
        // It is not borrowed from the new value, or nothing says so
        "def f(v: Vec[String]) -> String = made().pick(v)",
        "def f() -> i32 = made().size()",
        "def f() -> i32 = made().named().size()",
        "def f() -> () -> i32 = made().later()",
        "def f() -> Vec[i32] = [made()].map(fn(x) => x.size())",
        "def f() -> i32 = shelved(made())",
        // Nothing happens when these are released
        "def f() -> i32 = lent([1]).len()",
        "def f() -> Vec[i32] = collect([1, 2].items().map(fn(x) => x + 1))",
    ] {
        accepts(&with(code));
    }
}

/// `-> () -> i32` is a function that can use what it was made from. `-> ref[self] () -> i32` is one that was there before, so a copy of it
/// does not need `self`.
#[test]
fn a_reference_to_a_function_is_not_a_new_one() {
    let with = |code: &str| {
        format!(
            "def type T without copy = {{v: Vec[i32], run: dyn () -> i32, all: Vec[dyn () -> i32]}}\n\
             def made() -> T = {{v = [1], run = (fn() => 1).dyn, all = []}}\ndef T.fresh(self: T) -> () -> i32 = fn() => self.v.len()\n\
             def T.kept(self: T) -> ref[self] dyn () -> i32 = self.run\ndef T.first(self: T) -> ref[self] dyn () -> i32 = self.all[0]\n{}",
            code
        )
    };
    let uses = [
        ("def f() -> () =\n    let x = made()\n    let g = x.NAME()\n    x.v.mut.push(2)\n    print(g())", "`x.v` cannot be changed while it is borrowed"),
        ("def f() -> () =\n    let x = made()\n    let g = x.NAME()\n    let _ = x.give\n    print(g())", "`x` cannot be moved while it is borrowed"),
        ("def f() -> () -> i32 =\n    let x = made()\n    x.NAME()", "this borrows from `x`, which ends with the function"),
        ("def f(all: mut Vec[dyn () -> i32]) -> () =\n    let x = made()\n    all.mut.push(x.NAME()DYN)", "this borrows from `x`"),
    ];
    for (code, message) in uses {
        rejects(&with(&code.replace("NAME", "fresh").replace("DYN", ".dyn")), message);
        accepts(&with(&code.replace("NAME", "kept").replace("DYN", "").replace("-> () -> i32", "-> dyn () -> i32")));
        accepts(&with(&code.replace("NAME", "first").replace("DYN", "").replace("-> () -> i32", "-> dyn () -> i32")));
    }
}

#[test]
fn what_is_taken_out_is_not_borrowed() {
    let job = "def type Job = {run: dyn () -> i32}\n";
    accepts(&format!(
        "{}def f(all: mut Vec[Job]) -> Option[Job] =\n    let a = all.mut.pop()\n    all.mut.pop()\n    a",
        job
    ));
    // The rule for that is checked where the function is written.
    rejects(
        "def f(x: mut Vec[i32]) -> () -> i32 = fn() => x.len()",
        "`f` cannot give something that borrows from `x`, which it can change",
    );
    accepts("def f(x: mut Vec[i32]) -> () -> i32 =\n    let own = x.share\n    fn() => own.len()");
    // What a function in the list uses is still borrowed.
    rejects(
        &format!(
            "{}def f() -> i32 =\n    let v = [1]\n    let all: Vec[Job] = [{{run = (fn() => v.len()).dyn}}]\n    let a = all.mut.pop()\n    v.mut.push(2)\n    \
             match a:\n    | Some(job) => job.run()\n    | None => 0",
            job
        ),
        "`v` cannot be changed while it is borrowed",
    );
    // Also through a function that changes something, whose result is kept.
    rejects(
        "def add(all: mut Vec[dyn () -> i32], make: mut () -> dyn () -> i32) -> () = all.mut.push(make())\n\
         def f() -> () =\n    let (v, n) = ([1], 0)\n    let all: Vec[dyn () -> i32] = []\n    add(all.mut, fn() =>\n        n = n + 1\n        \
         (fn() => v.len()).dyn)\n    v.mut.push(2)\n    print(all[0]())",
        "`v` cannot be changed while it is borrowed",
    );
    rejects(
        "def add(all: mut Vec[dyn () -> i32], v: Vec[i32]) -> Option[dyn () -> i32] =\n    all.mut.push((fn() => v.len()).dyn)\n    all.mut.pop()\n\
         def f(all: mut Vec[dyn () -> i32]) -> i32 =\n    let v = [1]\n    let a = add(all.mut, v)\n    v.mut.push(2)\n    \
         match a:\n    | Some(f) => f()\n    | None => 0",
        "`v` cannot be changed while it is borrowed",
    );
}

#[test]
fn a_name_can_be_used_and_passed_on() {
    let lib = ("lib", "export def one() -> i32 = 1");
    let between = ("between", "from lib import one\nexport from lib import one\ndef two() -> i32 = one() + one()");
    accepts_modules(&[lib, between, ("", "from between import one\ndef f() -> i32 = one()")]);
}

#[test]
fn private_names_stay_private() {
    let lib = ("lib", "def secret() -> i32 = 1\nexport def type A = {x: i32}\ndef A.hidden(self: A) -> i32 = 1");
    rejects_modules(&[lib, ("", "from lib import secret")], "`secret` is private to module `lib`");
    rejects_modules(&[lib, ("", "from lib import nope")], "module `lib` does not define `nope`");
    rejects_modules(&[lib, ("", "from nope import a")], "there is no module `nope`");
    rejects_modules(&[lib, ("", "from lib import A\ndef f(a: A) -> i32 = a.hidden()")], "method `hidden` is private");
    rejects_modules(&[lib, ("", "from lib import A\ndef type A = {y: i32}")], "`A` is already defined");
}

#[test]
fn implementations_live_with_the_trait_or_the_type() {
    let traits = ("traits", "export def trait Show for T: type = {show: (T) -> String}");
    let types = ("types", "export def type A = {x: i32}");
    let show = "open Show & A\ndef show(a: A) -> String = \"\"\nclose Show & A";
    let both = format!("from traits import Show\nfrom types import A\n{}", show);
    rejects_modules(&[traits, types, ("", &both)], "either the trait or the type must be defined in this module");
    rejects_modules(
        &[types, ("", "from types import A\ndef A.f(self: A) -> i32 = 1")],
        "can only be added to a type defined in this module",
    );
    // An implementation applies everywhere, also where nothing imports its module.
    let types = format!("from traits import Show\nexport def type A = {{x: i32}}\n{}", show);
    accepts_modules(&[
        traits,
        ("types", &types),
        ("", "from types import A\nfrom types import Show & A\ndef f(a: A) -> String = a.show()"),
    ]);
    rejects_modules(&[traits, ("", "from traits import Show & i32")], "does not implement `Show & i32`");
}

#[test]
fn own_names_hide_built_in_ones() {
    accepts("def print(x: i32) -> i32 = x\ndef range: i32 = print(1)\ndef type Range = {a: i32}\ndef r: Range = {a = 1}");
    accepts("def f() -> () =\n    print(1)\n    print(\"a\")\n    pass");
    rejects_with_common("def f(p: Person) -> () = print(p)", "`Person` does not implement `ToString`");
}

#[test]
fn errors_are_in_order_of_position() {
    let source = "def a: i32 = \"\"\ndef f(x: Nope) -> i32 = 1\ndef b: i32 = \"\"";
    let modules = [("a", source), ("b", source)];
    let expected = run(&modules, 1).unwrap_err();
    let lines: Vec<_> = expected.iter().map(|error| &error[..4]).collect();
    assert_eq!(lines, ["a:1:", "a:2:", "a:3:", "b:1:", "b:2:", "b:3:"]);
    for threads in [2, 3, 8] {
        assert_eq!(run(&modules, threads).unwrap_err(), expected);
    }
}

#[test]
fn fields_can_be_spread() {
    let with = |code: &str| {
        format!(
            "def type Order = {{id: i32, count: i32}}\ndef type Priced = Order & {{price: i32}}\n\
             def type Box without copy = {{tags: Vec[i32], n: i32}}\ndef type E = | A(i32) | B\n\
             def worth(count: i32, price: i32) -> i32 = count * price\ndef keep(tags: given Vec[i32]) -> i32 = tags.len()\n\
             def change(n: mut i32) -> () = print(n)\n{}",
            code
        )
    };
    accepts(&with("def f(o: Order) -> Priced = {**o, price = 1}"));
    accepts(&with("def f(o: Order) -> Priced = Priced(price = 1, **o)"));
    accepts(&with("def f(p: Priced) -> i32 = worth(**p)"));
    accepts(&with("def f(p: Priced) -> i32 = worth(2, **{price = 1})"));
    accepts(&with("def f(p: Priced) -> Order = {**p}"));
    accepts(&with("def f(o: Order) -> i32 =\n    let p = {**o, extra = 1}\n    p.id + p.extra"));
    accepts(&with("def f(all: Vec[T]) -> i32 for T: {count: i32, price: i32} = all.fold(0, fn(sum, x) => sum + worth(**x))"));
    // Only what the bound names is there
    rejects(&with("def f(x: T) -> i32 for T: {count: i32} = worth(**x)"), "`worth` also needs `price: i32`");
    rejects(&with("def f(o: Order) -> i32 = worth(**o)"), "`worth` also needs `price: i32`");
    rejects(&with("def f(o: Order) -> Priced = {**o}"), "missing field `price` of `Priced`");
    // Nothing is overwritten
    rejects(&with("def f(p: Priced) -> Priced = {**p, price = 1}"), "`price` is given twice, because `**p` has it too");
    rejects(&with("def f(p: Priced) -> Order = {**p, **{id = 1}}"), "`id` is given twice");
    rejects(&with("def f(p: Priced) -> i32 = worth(1, **p)"), "`count` is given twice");
    rejects(&with("def f(p: Priced) -> i32 = worth(1, 2, **{x = 1})"), "`**value` has no field that is needed here");
    rejects(&with("def f() -> i32 = worth(**5)"), "`**` is for a value with fields");
    rejects(&with("def f() -> E = A(**{n = 1})"), "`A` has no names for its arguments");
    rejects(&with("def f(g: (i32) -> i32) -> i32 = g(**{n = 1})"), "this function has no names for its arguments");
    rejects(&with("def f() -> i32 = i32(**{n = 1})"), "`i32` converts exactly one value");
    // The usual rules about owners
    accepts(&with("def f(b: Box) -> Box = {**b.share}"));
    accepts(&with("def f(b: given Box) -> Box = {**b.give}"));
    // A result moves by itself
    accepts(&with("def f(b: given Box) -> Box = {**b}"));
    rejects(&with("def f(b: given Box) -> i32 =\n    let c = Box(**b)\n    c.n"), "field `tags` gets a new owner here. Write `**b.give` to move the fields, or `**b.share` to keep them too");
    rejects(&with("def f(b: Box) -> Box = {**b.give}"), "field `tags` cannot be moved from here. Write `**b.share` for another owner");
    rejects(&with("def f(b: Vec[Box]) -> Box = {**b[0]}"), "Write `**b[...].share`");
    rejects(&with("def f(b: given Box) -> i32 = keep(**b.give) + b.tags.len()"), "`b.tags` is used after it was moved");
    accepts(&with("def f(b: given Box) -> i32 = keep(**b.give) + b.n"));
    rejects(&with("def f(b: mut Box) -> () = change(**b)"), ".mut");
    rejects(&with("def f(b: mut Box) -> () = change(**b.mut)"), "`**` cannot be used with `.mut`");
    // Private fields of others stay private
    rejects("from std.date import Date\ndef f(d: Date) -> Date = {**d}", "");
}

#[test]
fn errors_know_what_they_should_become() {
    let with = |code: &str| format!("def type Bad = {{message: String}}\ndef one(n: i32) -> Result[i32, {{message: String}}] = Ok(n)\n{}", code);
    accepts(&with("def f(x: Option[i32]) -> Result[i32, Bad] =\n    let n = x.okOr({message = \"none\"})?\n    Ok(n)"));
    accepts(&with("def f(x: Option[i32]) -> Result[i32, Bad] = Ok(x.okOr({message = \"none\"})? + 1)"));
    rejects(&with("def f() -> Result[i32, Bad] = Ok(one(1)?)"), "this fails with `{message: String}`, but the function with `Bad`");
    let unknown = "def f() -> Result[(), {message: String}] =\n    let all = gatherOk(range(0, 3).map(fn(n) => one(n)))?\n    for x in all: print(x)\n    Ok(())";
    rejects(&with(unknown), "the type must be known before a loop. Add a type annotation");
}

#[test]
fn values_of_a_map_can_be_lent() {
    let with = |code: &str| {
        format!(
            "def scale(all: mut C, by: i32) -> () for C: CollectionMut[i32, P], P: type =\n    for x in all.mut: x = x * by\n\
             def f(m: mut Map[String, i32]) -> () =\n    {}",
            code
        )
    };
    accepts(&with("scale(m.mut.valuesMut(), 2)"));
    accepts(&with("scale(m.mut.valuesMut().mut, 2)"));
    accepts(&with("for x in m.mut.valuesMut(): x = x + 1"));
    rejects(&with("scale(m.mut, 2)"), "The keys of a `Map` cannot change, but its values can. Pass `map.mut.valuesMut()`");
    rejects(&with("m.mut.valuesMut().push(1)"), "`Values[i32]` has no method `push`");
    rejects(&with("for x in m.valuesMut(): x = 1"), "must be passed as `m.mut`");
    rejects(&with("for x in m.mut.valuesMut(): m[\"a\"] = x"), "`m` cannot be changed while it is borrowed");
    rejects(&with("for x in m.mut.valuesMut(): print(m.len() + x)"), "`m` cannot be used while something else can change it");
    rejects(&with("m.mut.valuesMut().allValues.mut.clear()"), "private");
}

#[test]
fn changing_an_item_of_a_loop_has_an_effect() {
    let with = |code: &str| {
        format!(
            "def type P = {{name: String, age: i32}}\ndef f(v: Vec[i32], ps: Vec[P], m: Map[String, i32], vv: Vec[Vec[i32]]) -> () =\n    {}",
            code
        )
    };
    let nothing = |name: &str, advice: &str| format!("this has no effect, because nothing uses `{}` after it{}", name, advice);
    let list = |name: &str| format!(". To change what is in `{0}`, loop over `{0}.mut`", name);
    rejects(&with("for x in v: x = 0"), &nothing("x", &list("v")));
    rejects(&with("for x in v: x = x * 2"), &nothing("x", &list("v")));
    rejects(&with("for p in ps: p.age = p.age + 1"), &nothing("p", &list("ps")));
    rejects(&with("for w in vv: w = [2]"), &nothing("w", &list("vv")));
    rejects(&with("for (_, x) in m: x = 2"), &nothing("x", &list("m")));
    rejects(&with("for (k, x) in m: k = \"b\""), &nothing("k", ". The keys of a `Map` cannot change"));
    rejects(&with("for x in m.values(): x = 2"), &nothing("x", ". To change the values, loop over `m.mut.valuesMut()`"));
    rejects(&with("for i in range(0, 3): i = i + 1"), &nothing("i", ". A loop over a `range` always goes on with the next number"));
    rejects(&with("for x in v.share.give: x = 0"), &nothing("x", ""));
    rejects(&with("for x in v:\n        if x == 1: x = 5\n        elif x == 2:\n            print(x)\n            x = 6"), "nothing uses `x`");
    rejects(&with("spawn(fn() =>\n        for x in [1]: x = 3)"), "nothing uses `x`");
    rejects("def f(c: C) -> () for C: Collection[i32, P], P: type = for x in c: x = 1", "nothing uses `x`");
    // A variable of its own that is used later
    accepts(&with("for x in v:\n        x = x * 2\n        print(x)"));
    accepts(&with("for x in v:\n        if x == 1: x = 5\n        print(x)"));
    accepts(&with("for x in v: while x > 0: x = x - 1"));
    accepts(&with("let out: Vec[P] = []\n    for p in ps:\n        p.age = 5\n        out.mut.push(p)"));
    accepts(&with("for x in v:\n        let f = fn() => x = x + 1\n        f()"));
    accepts("def f(v: mut Vec[i32], m: mut Map[i32, i32]) -> () =\n    for x in v.mut: x = 1\n    for (_, x) in m.mut: x = 2\n    for x in m.mut.valuesMut(): x = 3");
    // Replacing a `Cleanup` calls the one before
    accepts("def f(v: Vec[Cleanup]) -> () = for c in v.share.give: c = onRelease(fn() => print(1))");
}

#[test]
fn replacing_a_parameter_has_an_effect() {
    let nothing = |name: &str, advice: &str| format!("this has no effect, because nothing uses `{}` after it. {}", name, advice);
    let caller = |name: &str, ty: &str| nothing(name, &format!("To change the one of the caller, write `{}: mut {}`", name, ty));
    let own = nothing("x", "It only belongs to this function, and not to the caller");
    rejects("def f(n: i32) -> () = n = 0", &caller("n", "i32"));
    rejects("def f(s: ref String) -> () = s = \"a\"", &caller("s", "String"));
    rejects("def f(v: given Vec[i32]) -> () = v = []", &caller("v", "Vec[i32]"));
    rejects("def f(v: given Vec[i32]) -> () = v[0] = 1", &caller("v", "Vec[i32]"));
    rejects("def f(x: given T, y: T) -> () for T: type = x = y.share", &caller("x", "T"));
    rejects("def f(n: i32) -> i32 =\n    let m = n\n    n = 5\n    m", &caller("n", "i32"));
    // The trait or the caller decides about these.
    rejects("def trait Q for T: type = {q: (T, i32) -> ()}\ndef type P = {age: i32}\ndef (Q & P).q(self: P, x: i32) -> () = x = 1", &own);
    rejects("def f(v: Vec[i32]) -> () = v.each(fn(x) => x = x + 1)", &own);
    accepts("def f(n: i32, s: String) -> i32 =\n    n = n + 1\n    s = s.trim()\n    n + s.len()");
    accepts("def f(n: i32) -> () = while n > 0: n = n - 1");
    accepts("def f(n: mut i32, v: mut Vec[i32]) -> () =\n    n = 1\n    v.mut.parallelEach(fn(x) => x = 2)");
    // Replacing a `Cleanup` calls the one before
    accepts("def f(c: given Cleanup) -> () = c = onRelease(fn() => print(1))");
}

#[test]
fn changing_a_copy_has_an_effect() {
    let with = |code: &str| {
        format!(
            "def type P = {{age: i32}}\ndef type Q = {{p: P}}\ndef type E = | A(P) | B(i32)\n\
             def f(ps: mut Vec[P], q: Q, m: Map[String, P], o: Option[i32], e: E, pair: mut (P, i32)) -> () =\n    {}",
            code
        )
    };
    let copy = |name: &str, of: &str| {
        format!("nothing uses `{}` after it. This is a copy of `{}`. Write `.mut` after that to change the original", name, of)
    };
    rejects(&with("let p = ps[0]\n    p.age = 5"), &copy("p", "ps[...]"));
    rejects(&with("let p = q.p\n    p.age = 5"), &copy("p", "q.p"));
    rejects(&with("let p = m[\"a\"]\n    p.age = 5"), &copy("p", "m[...]"));
    rejects(&with("let (p, _) = pair\n    p.age = 5"), &copy("p", "pair"));
    accepts(&with("let p = ps[0]\n    p.age = 5\n    print(p.age)"));
    accepts(&with("let p = ps[0].mut\n    p.age = 5\n    let (r, _) = pair.mut\n    r.age = 5"));
    // Nobody expects these to change something else
    accepts(&with("let n = o\n    n = None\n    let p = P(age = 1)\n    p.age = 5"));

    let part = |name: &str, of: &str| format!("nothing uses `{}` after it. To change what is in `{}`, take `{1}.mut` apart", name, of);
    rejects(&with("match o:\n    | Some(x) => x = 2\n    | None => ()"), &part("x", "o"));
    rejects(&with("match e:\n    | A(p) => p.age = 2\n    | B(_) => ()"), &part("p", "e"));
    rejects(&with("match (o, 1):\n    | (Some(x), _) => x = 2\n    | _ => ()"), "nothing uses `x` after it");
    accepts(&with("match o:\n    | Some(x) =>\n        x = x + 1\n        print(x)\n    | None => ()"));
    accepts("def f(o: mut Option[i32]) -> () = match o.mut:\n    | Some(x) => x = 2\n    | None => ()");
}

#[test]
fn functions_with_a_name_as_values() {
    let with = |code: &str| {
        format!(
            "def type P = {{name: String, age: i32}}\ndef label(x: {{name: String}}) -> String = x.name\ndef size(v: Vec[i32]) -> i32 = v.len()\n\
             def grow(p: mut P) -> () = p.age = 1\ndef keep(p: given Vec[i32]) -> i32 = p.len()\n\
             def f(ps: Vec[P], vs: Vec[Vec[i32]], ns: Vec[i32]) -> () =\n    {}",
            code
        )
    };
    accepts(&with("print(ps.map(label))"));
    accepts(&with("print(collect(ps.items().map(label)))"));
    accepts(&with("print(collect(vs.items().map(size)))"));
    accepts(&with("let g: dyn (P) -> String = label\n    print(g(ps[0]))"));
    // Somebody has to write that there is another owner
    let owns = "`keep` takes `p` over, but a function that is used as a value only borrows. Write `fn(p) => keep(p.share)` to give it another owner";
    rejects(&with("print(vs.map(keep))"), owns);
    rejects(&with("print(collect(vs.items().map(keep)))"), owns);
    rejects(&with("let g = keep"), owns);
    accepts(&with("print(vs.map(fn(p) => keep(p.share)))"));
    let more = "def put(v: mut Vec[i32], w: given Vec[i32], n: i32) -> () = ()\ndef same(x: given T) -> T for T: type = x\ndef g(vs: Vec[Vec[i32]]) -> () =\n    ";
    rejects(&format!("{}let h: dyn (mut Vec[i32], Vec[i32], i32) -> () = put", more), "Write `fn(v, w, n) => put(v.mut, w.share, n)`");
    accepts(&format!("{}let h: dyn (mut Vec[i32], Vec[i32], i32) -> () = (fn(v, w, n) => put(v.mut, w.share, n)).dyn", more));
    rejects(&format!("{}print(vs.map(same))", more), "Write `fn(x) => same(x.share)`");
    rejects("def same(x: given T) -> T for T: type = x\ndef g(v: Vec[T]) -> Vec[T] for T: type = v.map(same)", "Write `fn(x) => same(x.share)`");
    // What is always copied, and a `ref`
    accepts(&format!("{}print(([1].map(same), [\"a\"].map(same), collect(vs.items().map(same)).len()))", more));
    rejects(&with("print(ns.map(label))"), "expected `mut (i32) -> String`, found `({name: String}) -> String`");
    rejects(&with("print(ps.map(size))"), "found `(Vec[i32]) -> i32`");
    rejects(&with("ps.each(grow)"), "expected `mut (P) -> ()`, found `(mut P) -> ()`");
    rejects(&with("let g: dyn (P, P) -> String = label\n    print(g(ps[0], ps[0]))"), "found `dyn ({name: String}) -> String`");
}

#[test]
fn an_unknown_type_is_no_second_error() {
    rejects("def f() -> () =\n    let a = missing(fn(x) => x.name).filter(fn((a, b)) => a.len() > 1)\n    print(a)", "`missing` is not defined");
    rejects("def g() -> Vec[Missing] = []\ndef f() -> () = print(g().map(fn(x) => (x, 1)).filter(fn((a, b)) => a.len() > 1))", "`Missing` is not defined");
    rejects("def f() -> () =\n    let g = fn(x) => x.name", "the type must be known before `.name`");
}

#[test]
fn what_is_borrowed_can_be_shared() {
    let with = |code: &str| {
        format!(
            "def type P = {{n: i32}}\ndef type F = {{call: dyn () -> i32}}\ndef type W for I: type without copy = {{inner: I}}\n\
             def (Iterate[T] & W[I]).next(self: mut W[I]) -> Option[T] for I: Iterate[ref T], T: type = self.inner.mut.next().shared()\n{}",
            code
        )
    };
    accepts(&with("def f(ps: Vec[P]) -> Option[P] = ps.first().shared()"));
    accepts(&with("def f(ps: Vec[Vec[i32]]) -> Option[Vec[i32]] = ps.first().shared()"));
    accepts(&with("def f(ps: Vec[T]) -> Option[T] for T: type = ps.first().shared()"));
    accepts(&with("def f(ps: Vec[P]) -> Vec[P] = collect(ps.items().filter(fn(p) => p.n > 1).shared())"));
    accepts(&with("def f(ps: Vec[P]) -> Vec[P] = collect(W(inner = ps.items()))"));
    // It is another owner, so the original can change
    accepts(&with("def f(ps: mut Vec[P]) -> i32 =\n    let p = ps.first().shared()\n    ps.mut.pop()\n    p.map(fn(p) => p.n).or(0)"));
    // What a function has borrowed stays borrowed.
    let borrowed = "def f() -> () =\n    let v = [1]\n    let fs = [F(call = (fn() => v.len()).dyn)]\n    let f = fs.first().shared()\n    v.mut.push(1)\n    print(f.map(fn(f) => f.call()))";
    rejects(&with(borrowed), "`v` cannot be changed while it is borrowed");

    rejects(&with("def f(ps: Vec[P]) -> Option[P] = ps.first()"), "The value in it is only borrowed. Write `.shared()` after it for one of your own");
    rejects(&with("def f(ps: Vec[P]) -> Vec[P] =\n    let all = collect(ps.items())\n    all"), "`collect(v.items().shared())` has a share of each");
    rejects(&with("def f(ps: Vec[P]) -> Vec[P] = collect(ps.items())"), "this iterator gives `ref P`, which is only borrowed, and not `P`. Write `.shared()`");
    rejects(
        &with("def f(ps: Vec[P]) -> Vec[(P, i32)] = collect(ps.items().map(fn(p) => (p, 1)))"),
        "gives `(ref P, i32)`, which is only borrowed, and not `(P, i32)`. Write `.share` where the `P` is put in, as in `(x.share, 1)`",
    );
    rejects(&with("def f(p: Option[P]) -> Option[P] = p.shared()"), "It is your own already");
    // The same for a `Result`, which only converts by itself if the value is always copied
    let result = |code: &str| with(&format!("def f(v: Vec[Vec[i32]], ps: Vec[P]) -> Result[Vec[i32], String] =\n    {}", code));
    accepts(&result("v.first().okOr(\"none\").shared()"));
    accepts(&with("def f(v: Vec[T]) -> Result[T, String] for T: type = v.first().okOr(\"none\").shared()"));
    accepts(&with("def f(ps: Vec[P]) -> Result[P, String] = ps.first().okOr(\"none\")"));
    accepts(&with("def f(v: mut Vec[Vec[i32]]) -> bool =\n    let r = v.first().okOr([1]).shared()\n    v.mut.pop()\n    r.isOk()"));
    rejects(&with("def f(v: mut Vec[Vec[i32]]) -> bool =\n    let r = v.first().okOr([1])\n    v.mut.pop()\n    r.isOk()"), "`v` cannot be changed while it is borrowed");
    rejects(&result("v.first().okOr(\"none\")"), "The value in it is only borrowed. Write `.shared()` after it for one of your own");
    rejects(&with("def f(p: Result[P, String]) -> Result[P, String] = p.shared()"), "It is your own already");
    rejects(&with("def f(ps: given Vec[P]) -> Vec[P] = collect(ps.give.taken().shared())"), "That is only for iterators whose items are borrowed");
    rejects(&with("def f(ps: Vec[P]) -> () =\n    ps.items().shared()\n    ()"), "has to be used");
}

#[test]
fn a_name_for_several_types_in_a_pattern() {
    let with = |code: &str| {
        format!(
            "def type A = {{n: i32}}\ndef type B = {{n: i32, b: bool}}\ndef type C = {{n: i32}}\ndef type AB = A | B\ndef type D = {{n: i32}}\n\
             def type DE = D | String\ndef type ABD = AB | D\ndef f(x: A | B | C) -> i32 = match x:\n    {}",
            code
        )
    };
    accepts(&with("| AB(y) => y.n\n    | C(c) => c.n"));
    accepts(&with("| AB => 1\n    | C => 2"));
    accepts(&with("| AB({n = 1}) => 1\n    | AB({n}) => n\n    | _ => 2"));
    // Not all of its types have to be possible.
    accepts(&with("| ABD(y) => y.n\n    | C => 2"));
    // Only what the arms above leave over
    accepts(&with("| A => 1\n    | AB(y) => if y.b: y.n else: 2\n    | C => 3"));
    rejects(&with("| AB(y) => y.n"), "does not cover `C(_)`");
    rejects(&with("| AB({n = 1}) => 1\n    | C => 2"), "does not cover `A(_)`, `B(_)`");
    rejects(&with("| A => 1\n    | B => 2\n    | AB => 3\n    | C => 4"), "the arms above already cover this");
    rejects(&with("| DE => 1\n    | _ => 2"), "none of the types in `DE` is one of `A | B | C`");
    rejects(&with("| AB(y) => if y.b: 1 else: 2\n    | C => 1"), "`A` has no field `b`");
    rejects(&with("| AB(y, z) => 1\n    | _ => 1"), "`AB` stands for types here, and has one value: `AB(x)`");
}

#[test]
fn functions_in_variables_can_ask_for_less() {
    let with = |code: &str| format!("def type P = {{name: String, age: i32}}\ndef type E = {{message: String}}\ndef f(ps: Vec[P], text: String) -> () =\n    {}", code);
    accepts(&with("let name = fn(p: {name: String}) => p.name\n    print(ps.map(name))\n    print(collect(ps.items().map(name)))"));
    accepts(&with("let wrong = fn(e: {message: String}) => E(message = e.message)\n    let _ = readFile(path(text)).mapErr(wrong)"));
    rejects(&with("let name = fn(p: {nick: String}) => p.nick\n    print(ps.map(name))"), "expected `mut (P) -> String`, found `({nick: String}) -> String`");
    rejects(
        "def g(ps: Vec[{name: String}]) -> () = ()\ndef type P = {name: String, age: i32}\ndef f(ps: Vec[P]) -> () = g(ps)",
        "A function for all types with these fields takes a `T`, with `for T: {name: String}`",
    );
}

#[test]
fn conditions_with_patterns() {
    let with = |code: &str| {
        format!(
            "def type T without copy = | Leaf | Node(T, i32, T)\ndef type E = | A(i32) | B(String)\ndef eat(t: given T) -> () = ()\n\
             def f(o: Option[i32], p: Option[i32], e: E, t: given Option[T], v: mut Vec[Vec[i32]]) -> () =\n    {}",
            code
        )
    };
    accepts(&with("if let Some(n) = o: print(n)"));
    accepts(&with("if let Some(n) = o and n > 1 and let Some(m) = p and m > n: print(n + m)\n    elif let A(n) = e: print(n)\n    else: print(0)"));
    accepts(&with("if (o == p or p == o) and let Some(n) = o: print(n)"));
    accepts(&with("let s: String = if let A(n) = e: n.toString() else: \"none\"\n    print(s)"));
    accepts(&with("while let Some(x) = v.mut.pop() and let Some(y) = x.first(): print(y)"));
    // The variables of a pattern are there for what comes after it, up to the end of the branch.
    rejects(&with("if n > 1 and let Some(n) = o: print(n)"), "`n` is not defined");
    rejects(&with("if let Some(n) = o: print(n)\n    else: print(n)"), "`n` is not defined");
    rejects(&with("if let Some(n) = o: print(n)\n    print(n)"), "`n` is not defined");
    accepts(&with("if let Some(n) = o and let Some(n) = Some(n.toString()): print(n + \"\")"));

    rejects(&with("if let n = o: print(n)"), "this pattern fits every value, so it is no condition");
    rejects(&with("while let (a, b) = (o, p): print(a == b)"), "this pattern fits every value, so it is no condition");
    rejects(&with("if let Same(n) = o: print(n)"), "has no variant `Same`");
    rejects(&with("if let Some(n) = o and n: print(n)"), "expected `bool`");
    rejects(&with("let n: i32 = if let Some(n) = o: n"), "there is no `else`");
    // One mistake in an `else` that several conditions share is one error.
    let errors = run(&[("", &with("if let Some(n) = o and let Some(m) = p and n > m: print(n)\n    else: print(missing)"))], 1).unwrap_err();
    assert_eq!(errors.len(), 1, "{:?}", errors);
}

#[test]
fn conditions_move_and_borrow() {
    let with = |code: &str| {
        format!(
            "def type T without copy = | Leaf | Node(T, i32, T)\ndef eat(t: given T) -> () = ()\ndef all(t: given Option[T]) -> () = ()\n\
             def f(c: bool, t: given Option[T], v: mut Vec[Vec[i32]]) -> () =\n    {}",
            code
        )
    };
    accepts(&with("if let Some(x) = t.give: eat(x.give)"));
    accepts(&with("if let Some(x) = t and c: eat(x.give)\n    else: all(t.give)"));
    accepts(&with("if c and let Some(x) = t.give: eat(x.give)"));
    // It is only gone if `c` is true, but nobody knows that.
    rejects(&with("if c and let Some(x) = t.give and let Node(_, _, _) = x: eat(x.give)\n    else: all(t.give)"), "`t` is used after it was moved");
    rejects(&with("if let Some(x) = t.give and c: eat(x.give)\n    all(t.give)"), "`t` is used after it was moved");
    rejects(&with("while let Some(x) = t.give and c: eat(x.give)"), "`t` is used after it was moved");
    rejects(&with("while let Some(x) = t and c: eat(x.give)"), "`t` is used after it was moved");
    rejects(&with("let Some(x) = t.give else: return all(t.give)\n    eat(x.give)"), "`t` is used after it was moved");
    accepts(&with("let Some(x) = t.give else: return\n    eat(x.give)"));
    accepts(&with("let Some(x) = v.first() else:\n        v.mut.push([1])\n        return\n    print(x)"));
    // A `return` in the `else` does not count for what comes after it.
    accepts(&with("let Some(x) = v.first() else: return all(t.give)\n    print(x)\n    all(t.give)"));

    accepts(&with("if let Some(x) = v.first() and x.len() > 1: print(x)\n    else: v.mut.push([1])"));
    rejects(&with("if let Some(x) = v.first() and let Some(y) = v.mut.pop(): print((x.len(), y.len()))"), "`v` cannot be changed while it is borrowed");
    rejects(&with("if let Some(x) = v.first():\n        v.mut.push([1])\n        print(x)"), "`v` cannot be changed while it is borrowed");
    rejects(&with("while let Some(x) = v.first():\n        v.mut.pop()\n        print(x)"), "`v` cannot be changed while it is borrowed");
    rejects(&with("let Some(x) = v.first() else: return\n    v.mut.push([1])\n    print(x)"), "`v` cannot be changed while it is borrowed");
    // What a pattern found ends before the `else`, also if something outside still refers to it.
    let kept = |last: &str| {
        with(&format!(
            "let refs: Vec[ref Vec[i32]] = []\n    let empty = [1]\n    refs.mut.push(empty.ref)\n    \
             if let Some(x) = v.mut.pop() and add(refs.mut, x) and c: print(1)\n    else: {}\n\
             def add(refs: mut Vec[ref Vec[i32]], x: ref Vec[i32]) -> bool =\n    refs.mut.push(x)\n    true",
            last
        ))
    };
    rejects(&kept("print(refs.len())"), "`x`");
    accepts(&kept("print(2)"));
    let result = "def f(v: Vec[Vec[i32]], other: Vec[i32]) -> ref[v] Vec[i32] =\n    if let Some(x) = v.first() and x.len() > 1: x\n    else: ";
    accepts(&format!("{}v[0]", result));
    rejects(&format!("{}other", result), "`other`");

    accepts("def f(o: mut Option[i32]) -> () =\n    if let Some(x) = o.mut and x > 1: x = 2");
    rejects("def f(o: Option[i32]) -> () =\n    if let Some(x) = o and x > 1: x = 2", "To change what is in `o`, take `o.mut` apart");
    accepts("def f(o: mut Option[i32]) -> () =\n    let Some(x) = o.mut else: return\n    x = 2");
}

#[test]
fn let_with_an_else() {
    let with = |code: &str| format!("def type T without copy = | Leaf | Node(T, i32, T)\ndef f(o: Option[i32], r: Result[i32, String]) -> i32 =\n    {}", code);
    accepts(&with("let Some(n) = o else: return 1\n    n"));
    accepts(&with("let Some(n): Option[i32] = o else:\n        print(1)\n        panic(\"none\")\n    n"));
    accepts(&with("let Ok(n) = r else: return 1\n    n"));
    accepts(&with("let (Some(n), Ok(m)) = (o, r) else: return 1\n    n + m"));
    rejects(&with("let Some(n) = o else: print(1)\n    n"), "without the value, this cannot go on. End the `else` with a `return`");
    rejects(&with("let Some(n) = o else:\n        if o == None: return 1\n    n"), "without the value, this cannot go on");
    rejects(&with("let Some(n) = o else: return n\n    n"), "`n` is not defined");
    rejects(&with("let n = o else: return 1\n    1"), "this fits every value, so the `else` would never be used");
    rejects(&with("let (n, m) = (o, r) else: return 1\n    1"), "this fits every value, so the `else` would never be used");
    rejects(&with("let Some(n) = o\n    n"), "this does not cover `None`. Use `match`, or `let ... else: return`");
    // It owns what it finds, like every `let`.
    accepts("def type T without copy = | Leaf | Node(T, i32, T)\ndef f(o: given Option[T]) -> T =\n    let Some(t) = o.give else: return Leaf\n    t");
}

#[test]
fn what_must_be_used_needs_an_else() {
    let with = |code: &str| {
        format!(
            "def type Change = | Insert(String) | Delete(i32)\ndef MustUse & Change\ndef type Plain = | X(i32) | Y\n\
             def risky() -> Result[i32, String] = Err(\"x\")\ndef f(c: Change, p: Plain, r: Result[i32, String], b: bool) -> () =\n    {}",
            code
        )
    };
    let result = "a `Result` has to be used, but this ignores one that does not fit";
    rejects(&with("if let Ok(n) = risky(): print(n)"), &format!("{}. Add an `else`. If the error does not matter, write `let Some(...) = value.ok()`", result));
    rejects(&with("if let Err(e) = risky(): print(e)"), &format!("{}. Add an `else`. If only the error matters, write `let Some(...) = value.err()`", result));
    rejects(&with("if let Ok(n) = r: print(n)"), result);
    rejects(&with("if b and let Ok(n) = r and n > 1: print(n)\n    elif b: print(1)"), result);
    rejects(&with("while let Ok(n) = risky(): print(n)"), &format!("{}. Use a `match` in the loop", result));
    // Any type can say it.
    rejects(&with("if let Insert(s) = c: print(s)"), "a `Change` has to be used, but this ignores one that does not fit. Add an `else`");
    accepts(&with("if let X(n) = p: print(n)"));
    accepts(&with("if let Ok(n) = risky() and n > 1: print(n)\n    else: print(1)"));
    accepts(&with("if let Insert(s) = c: print(s)\n    else: ()"));
    accepts(&with("if let Some(n) = risky().ok(): print(n)\n    if let Some(e) = r.err(): print(e)\n    while let Some(n) = risky().ok(): print(n)"));
    accepts(&with("let Ok(n) = risky() else: return\n    print(n)"));
}

#[test]
fn loops_that_stop() {
    let with = |code: &str| format!("def f(v: Vec[i32], o: Option[i32], c: bool) -> () =\n    {}", code);
    let value = |code: &str| format!("def f(v: Vec[i32], o: Option[i32], c: bool) -> i32 =\n    {}", code);
    accepts(&with("for x in v:\n        if c: break\n        print(x)"));
    accepts(&with("while let Some(x) = o:\n        if x > 1: continue\n        break"));
    accepts(&with("for x in v:\n        if c: break\n    else: print(1)"));
    accepts(&with("for x in v:\n        if c: break x\n    else: 0\n    ()"));
    accepts(&value("for x in v:\n        if c: break x\n    else: 0"));
    accepts(&value("for x in v:\n        if c: break x\n    else: return 1"));
    accepts(&value("while true:\n        if c: break 1"));
    accepts(&value("while true:\n        if c: return 1"));
    accepts(&value("while true:\n        if c: break\n    1"));
    accepts(&value("let n = while true: break if c: 1 else: 2\n    n"));
    accepts(&value("let n = while true:\n        let Some(n) = o else: continue\n        break n\n    n"));
    // It has the type that is expected, like the branches of an `if`.
    accepts("def f(v: Vec[i64]) -> i64 | String = for x in v:\n    if x > 1: break x\nelse: \"none\"");
    accepts("def f(v: Vec[i32]) -> Option[i64] =\n    let n: Option[i64] = for x in v:\n        if x > 1: break Some(2)\n    else: None\n    n");

    // After a `break`, there is no value.
    rejects(&value("while true:\n        if c: break"), "this loop has a value of type `i32`, so its `break` needs one too, as in `break x`");
    rejects(&value("for x in v:\n        if c: break\n    else: 1"), "this loop has a value of type `i32`, so its `break` needs one too");
    rejects(&value("for x in v:\n        if c: break x"), "this loop can also end without a `break`, and there is no value then. Add an `else` to the loop");
    rejects(&with("for x in v:\n        if c: break x"), "this loop can also end without a `break`");
    for mixed in ["if c: break x\n        break", "if c: break\n        break x"] {
        for end in ["    else: 0\n    ()", ""] {
            let errors = run(&[("", &with(&format!("for x in v:\n        {}\n{}", mixed, end)))], 1).unwrap_err();
            assert!(errors.len() == 1 && errors[0].contains("every `break` of this loop has to give a value, or none of them"), "{:?}", errors);
        }
    }
    rejects(&with("let n = for x in v:\n        if c: break x\n    else: \"a\"\n    print(n)"), "expected `i32`");
    rejects(&with("let n = while true:\n        if c: break 1\n        break \"a\"\n    print(n)"), "expected an integer, found `String`");
    rejects(&with("for x in v: print(x)\n    else: print(1)"), "there is no `break` in this loop, so the `else` would always be used");
    rejects(&with("while true:\n        if c: break\n    else: print(1)"), "this loop never ends without a `break`, so the `else` would never be used");

    rejects(&with("break"), "there is no loop around this `break`. To leave the function, write `return`");
    rejects(&with("if c: continue"), "there is no loop around this `continue`");
    rejects(&with("for x in v: v.each(fn(y) => if y == x: break)"), "a function without a name cannot leave the loop around it");
    accepts(&with("for x in v: v.each(fn(y) =>\n        for z in v: if z == y: break)"));
    rejects(&with("for x in (match o:\n        | Some(n) => [n]\n        | None => break): print(x)"), "this is before the body of the loop");
    rejects(&with("while true: break (if c: break 1\n        else: 2)"), "cannot be in the value of a `break`");
    // In the `else`, it is for the loop around both.
    accepts(&with("for x in v:\n        for y in v:\n            if c: break\n        else: break"));
    rejects(&with("for y in v:\n        if c: break\n    else: break"), "there is no loop around this `break`");
    rejects(&with("for x in v:\n        let Some(n) = o else: print(1)\n        print(n)"), "End the `else` with a `return`, `break`, `continue` or `panic(...)`");
    // A value that must be used is used by a `break`, but not if nobody wants the value of the loop.
    let risky = "def r() -> Result[i32, String] = Ok(1)\n";
    accepts(&format!("{}def f() -> Result[i32, String] = while true: break r()", risky));
    rejects(&format!("{}def f() -> () =\n    while true: break r()\n    ()", risky), "this can fail, but nothing is done then");
}

#[test]
fn breaks_move_and_borrow() {
    let with = |code: &str| {
        format!(
            "def type T without copy = {{v: Vec[i32], kids: Vec[T]}}\ndef eat(t: given T) -> () = ()\n\
             def f(c: bool, t: given T, w: mut Vec[T]) -> () =\n    {}",
            code
        )
    };
    // It can only happen once.
    accepts(&with("while c:\n        eat(t.give)\n        break"));
    accepts(&with("while true:\n        if c:\n            eat(t.give)\n            break"));
    rejects(&with("while c:\n        eat(t.give)\n        if c: break"), "`t` is used after it was moved");
    rejects(&with("while c:\n        eat(t.give)\n        continue"), "`t` is used after it was moved");
    rejects(&with("while true:\n        if c:\n            eat(t.give)\n            break\n    eat(t.give)"), "`t` is used after it was moved");
    rejects(&with("for x in w:\n        if c:\n            eat(t.give)\n            break\n    else: ()\n    print(t.v)"), "`t.v` is used after `t` was moved");
    // The `else` is only reached if that did not happen.
    accepts(&with("for x in w:\n        if c:\n            eat(t.give)\n            break\n    else: eat(t.give)"));
    accepts(&with("for x in w:\n        if c: continue\n        print(x.v)\n    eat(t.give)"));

    // Variables of the loop move by themselves, also as a part of the value, but not others.
    accepts(&with("let r = while true:\n        let own = [1]\n        break Some((own, 1))\n    print(r.give.isSome())"));
    accepts(&with("let r = for x in w.share.give:\n        if c: break {x, n = 1}\n    else: return\n    eat(r.x.give)"));
    rejects(&with("let r = while true: break Some(t)\n    print(r.isSome())"), "`t` gets a new owner here");
    rejects(&with("let r = while true:\n        let own = [1]\n        break (own, own.len(), t)\n    let (a, _, _) = r\n    print(a)"), "gets a new owner here");
    rejects(&with("let r = for x in w:\n        if c: break Some(x)\n    else: None\n    print(r.isSome())"), "`x`");
    // What a round has ends with it.
    rejects(&with("let r = while true:\n        let own = [1]\n        break own.ref\n    print(r)"), "`own`");
    rejects(&with("let r = for x in w.share.give:\n        break x.v.ref\n    else: t.v.ref\n    print(r)"), "`x`");
    rejects(
        &with("let refs = [t.ref]\n    for x in w.share.give:\n        refs.mut.push(x.ref)\n        break\n    print(refs.len())"),
        "`x`",
    );
    rejects(
        &with("let refs = [t.ref]\n    for x in w.share.give:\n        refs.mut.push(x.ref)\n        continue\n    print(refs.len())"),
        "`x`",
    );
    // An element of a borrowed list stays there, so the list cannot change.
    let found = "let r = for x in w:\n        if c: break x\n    else: t\n    ";
    accepts(&with(&format!("{}print(r.v)", found)));
    rejects(&with(&format!("{}w.mut.pop()\n    print(r.v)", found)), "`w` cannot be changed while it is borrowed");
    rejects(&with(&format!("{}eat(t.give)\n    print(r.v)", found)), "`t` cannot be moved while it is borrowed");
    rejects(&with(&format!("{}eat(r.give)", found)), "`r` is only borrowed");
    accepts(&with(&format!("{}print(r.v)\n    w.mut.pop()\n    eat(t.give)", found)));
    rejects(&with("for x in w:\n        w.mut.pop()\n        print(x.v)"), "`w` cannot be changed while it is borrowed");
    accepts(&with("for x in w:\n        w.mut.pop()\n        break"));

    let result = |code: &str| format!("def type T without copy = {{v: Vec[i32]}}\ndef f(c: bool, a: Vec[T], b: T) -> ref[a] T =\n    {}", code);
    accepts(&result("for x in a:\n        if c: break x\n    else: a[0]"));
    rejects(&result("for x in a:\n        if c: break x\n    else: b"), "`b`");
    rejects(&result("for x in a:\n        if c: break b\n    else: a[0]"), "`b`");
    let owned = |code: &str| format!("def type T without copy = {{v: Vec[i32]}}\ndef f(c: bool, a: Vec[T], b: given T) -> T =\n    {}", code);
    accepts(&owned("for x in a.share.give:\n        if c: break x\n    else: b"));
    rejects(&owned("for x in a:\n        if c: break x\n    else: b"), "`x`");
}

#[test]
fn iterators_after_a_break() {
    let with = |code: &str| format!("def f(v: Vec[String]) -> () =\n    let it = v.items()\n    {}", code);
    accepts(&with("for x in it.mut:\n        if x == \"\": break\n    for x in it.give: print(x)"));
    rejects(&with("for x in it.mut: print(x)"), "this loop uses up `it`, so write `it.give`");
    // The `break` is for another loop.
    rejects(&with("while true:\n        for x in it.mut: print(x)\n        break"), "this loop uses up `it`, so write `it.give`");
    rejects(&with("for x in it.mut:\n        for y in v: break"), "this loop uses up `it`, so write `it.give`");
}

#[test]
fn constants_are_sizes() {
    let with = |code: &str| format!("def width: i32 = 3\ndef twice: i64 = 2 * 3\ndef small: i8 = -2 + 4\n{}", code);
    accepts(&with("def f(a: Array[i32, width]) -> Array[i32, 3] = a"));
    accepts(&with("def f() -> Array[i32, twice - width * small + 1] = [1]"));
    accepts(&with("def f(a: Array[i32, N]) -> Array[i32, width + N] for N: size = Array.filled(0)\ndef g() -> Array[i32, 5] = f([1, 2])"));
    accepts(&with("def f() -> () =\n    let a: Array[i32, width] = [1, 2, 3]\n    let b = Array[bool, small].filled(true)"));
    // A parameter hides it, and an index is no size.
    accepts(&with("def f(a: Array[i32, width]) -> i32 for width: size = width\ndef g(v: Vec[i32]) -> i32 = v[width]"));
    // Those that need a function, also one with such a type itself
    accepts("def n: i32 = double(m)\ndef double(x: i32) -> i32 = 2 * x\ndef m: i32 = made().len()\ndef made() -> Array[i32, 2] = [1, 2]\ndef f(a: Array[i32, n]) -> Array[i32, 4] = a");
    // The value of another one is fine, but not a type with it.
    accepts("def m: i32 = [1].len()\ndef n: i32 = m + [1].len()\ndef f(a: Array[i32, n], b: Array[i32, m]) -> Array[i32, 2] = a");
    rejects("def m: i32 = [1].len()\ndef made() -> Array[i32, m] = [1]\ndef n: i32 = made().len() + 1\ndef f(a: Array[i32, n]) -> Array[i32, 2] = a", "`n` cannot be a size, since what computes it has a type whose size has to be computed too");
    // An implementation for a size that is not known yet is not one for 3, wherever it is.
    accepts("def type Box for N: size = {a: Array[i32, N]}\ndef trait Num for T: type = {num: (T) -> i32}\ndef (Num & Box[n]).num(self: Box[n]) -> i32 = 4\ndef (Num & Box[3]).num(self: Box[3]) -> i32 = 5\ndef f() -> i32 =\n    let b: Box[3] = {a = Array.filled(0)}\n    b.num()\ndef n: i32 = f()\ndef main() -> () = print((n, f()))\n");
    accepts("def type Box for N: size = {a: Array[i32, N]}\ndef trait Num for T: type = {num: (T) -> i32}\ndef (Num & Box[3]).num(self: Box[3]) -> i32 = 5\ndef (Num & Box[n]).num(self: Box[n]) -> i32 = 4\ndef f() -> i32 =\n    let b: Box[3] = {a = Array.filled(0)}\n    b.num()\ndef n: i32 = f()\ndef main() -> () = print((n, f()))\n");
    // Without the second one, `n` would be 3, and then it would be 4.
    rejects("def type Box for N: size = {a: Array[i32, N]}\ndef type Named for N: size = Box[N] & {name: String}\ndef trait Num for T: type = {num: (T) -> i32}\ndef (Num & Box[N]).num(self: Box[N]) -> i32 for N: size = 3\ndef (Num & Named[n]).num(self: Named[n]) -> i32 = 4\ndef f() -> i32 =\n    let b: Named[3] = {a = Array.filled(0), name = \"\"}\n    b.num()\ndef n: i32 = f()\ndef main() -> () = print((n, f()))\n", "the value of `n` depends on itself");
    accepts_modules(&[
        ("", "from b import n, f\ndef g() -> Array[i32, 2] = f()\ndef h: Array[i32, n + 1] = [1, 2, 3]"),
        ("b", "from c import one\nexport def n: i32 = one() + 1\nexport def f() -> Array[i32, n] = [1, 2]"),
        ("c", "export def one() -> i32 = 1"),
    ]);

    rejects(&with("def f(a: Array[i32, width]) -> Array[i32, 4] = a"), "expected `Array[i32, 4]`, found `Array[i32, 3]`");
    rejects(&with("def f(a: Array[i32, N]) -> Array[i32, N - width] for N: size = a"), "sizes cannot be subtracted");
    rejects(&with("def f(a: Array[i32, width - twice]) -> () = ()"), "less than nothing: 3 - 6");
    rejects(&with("def f(a: width) -> () = ()"), "width");
    rejects("def n: i32 = one() + 1\ndef one() -> i32 = 1\ndef f() -> Array[i32, n] = [1]", "expected 2 elements, found 1");
    // A mistake in what computes it is the only error.
    rejects("def n: i32 = one()\ndef one() -> i32 = \"a\"\ndef f() -> Array[i32, n] = [1]", "expected `i32`, found `String`");
    rejects("def n: i32 = n + 1\ndef f() -> Array[i32, n] = [1]", "the value of `n` depends on itself");
    rejects("def n: i32 = 2147483647 + 1\ndef f() -> Array[i32, n] = [1]", "the constant `n` cannot be computed: integer overflow");
}

#[test]
fn constants_in_functions() {
    accepts("def f(n: i32) -> i32 = n + const g(3)\ndef g(n: i32) -> i32 = const n2 + 1\ndef n2: i32 = 2");
    accepts("def f() -> Vec[f64] =\n    let v: Vec[f64] = const [1, 2]\n    v.share");
    accepts("def f() -> i32 = const:\n    let all: Vec[i32] = []\n    for i in range(0, 3): all.mut.push(i)\n    all.fold(0, fn(a, b) => a + b)");
    accepts("def f(x: T) -> T for T: type =\n    let table = const [1, 2].map(fn(y) => y + 1)\n    print(table[0])\n    x.share");
    accepts("def f() -> (i32) -> i32 = const fn(x) => x + 1");
    accepts("def f(x: i32) -> () =\n    const (if 1 > 2: panic(\"no\"))\n    print(fn() => x + const 2)\ndef print(f: () -> i32) -> () = ()");
    let known = "a `const` is computed by the compiler, which does not know the value of `n`";
    rejects("def f(n: i32) -> i32 = const n + 1", known);
    rejects("def f() -> i32 =\n    let n = 1\n    (const 1 + n)", known);
    rejects("def f(n: i32) -> () -> i32 = fn() => const n", known);
    rejects("def f(x: T) -> i32 for T: type =\n    let y = const None[T]\n    1", "a `const` is computed once, so it cannot depend on `T`");
    rejects("def f(a: Array[i32, N]) -> i32 for N: size = const N + 1", "it cannot depend on `N`");
    rejects("def f() -> Option[i32] = Some(const Some(1)?)", "`?` returns from a function, and this is a constant");
    rejects("def f() -> i32 = const:\n    return 1", "a `return` cannot leave a `const`");
    rejects("def f() -> () =\n    for i in range(0, 3):\n        const:\n            break", "`break`");
    rejects("def trait S for T: type = {s: (T) -> i32}\ndef (S & Vec[T]).s(x: Vec[T]) -> i32 for T: S = const [none[T]()].len()\ndef none() -> Option[A] for A: type = None", "cannot depend on `T`");
    // Nobody but the compiler owns it.
    rejects("def f() -> Vec[i32] =\n    let v = const [1]\n    v.mut.push(1)\n    [1]", "constant");
    rejects("def f() -> i32 = const \"a\"", "expected `i32`, found `String`");
}

#[test]
fn loops_that_the_compiler_writes_out() {
    accepts("def f(t: (i32, String)) -> () =\n    const for x in t: print(x)\ndef print(x: T) -> () for T: type = ()");
    // Each round has types of its own, which can be decided later.
    accepts("def f() -> f64 =\n    let sum = 0\n    const for (x, y) in (1, 2).zip((3, 4)): sum = sum + x * y\n    sum + 0.5");
    accepts("def f(x: T, y: U) -> String for T: ToString, U: ToString =\n    const for z in (x, y): return z.toString()\n    \"\"");
    accepts("def f(t: mut (Vec[i32], Vec[i32])) -> () =\n    const for (i, v) in t.mut.enumerate(): v.mut.push(i)");
    accepts("def f(t: given (Vec[i32], Vec[i32])) -> Vec[Vec[i32]] =\n    let all = []\n    const for v in t.give: all.mut.push(v.give)\n    all");
    // The next round uses it.
    accepts("def f(n: i32) -> () =\n    const for _ in (1, 2):\n        print(n)\n        n = n + 1");
    accepts("def f() -> i32 =\n    const for i in range(0, 3):\n        const for j in range(0, i): return const i * j\n    1");
    accepts("def f() -> () =\n    const for i in range(0, 3): g(fn() => i + const i * 2)\ndef g(f: () -> i32) -> () = ()");
    let rounds = |head: &str, body: &str| format!("def f(t: (i32, String), v: given Vec[i32], n: i32) -> () =\n    const for {}: {}\ndef eat(v: given Vec[i32]) -> () = ()", head, body);
    rejects(&rounds("x in t", "print(x + 1)"), "`+` cannot be applied to `String` and an integer");
    rejects(&rounds("x in v", "print(x)"), "only the program knows `v`. Leave out the `const`");
    rejects(&rounds("x in range(0, n)", "print(x)"), "only the program knows `n`");
    rejects(&rounds("x in t", "print(const x)"), "does not know the value of `x`");
    rejects(&rounds("x in t.zip((1, 2, 3))", "print(x)"), "the first has 2, and this one 3");
    rejects(&rounds("(x, y) in t.zip([1, 2])", "print(x)"), "so this has to be one too, and not `Vec[_]`");
    rejects(&rounds("x in t.enumerate()", "print(x)"), "write `const for (a, b) in ...`");
    rejects(&rounds("(x, x) in t.enumerate()", "print(x)"), "`x` is already used in this pattern");
    rejects(&rounds("Some(x) in (Some(1), None)", "print(x)"), "this only fits some values");
    rejects(&rounds("x in ()", "print(1)"), "there is nothing in this tuple");
    rejects(&rounds("x in 5", "print(1)"), "cannot loop over");
    rejects(&rounds("x in t", "eat(v.give)"), "`v` is used after it was moved");
    rejects(&rounds("x in (v, v)", "eat(x.give)"), "`x` is only borrowed here");
    rejects(&rounds("x in (v.mut, v.mut)", "x.mut.push(1)"), "`v`");
    rejects(&rounds("x in (1, 2)", "x = x + 1"), "this has no effect, because nothing uses `x` after it");
    rejects("def f() -> Option[i32] =\n    const for x in range(0, Some(1)?): print(x)\n    None", "so this cannot leave the function");
    rejects("def f(t: (i32, i32)) -> i32 =\n    const for x in t: break x", "this loop can also end without a `break`");
    // One mistake, although there are two rounds
    let errors = run(&[("", "def type P = {x: i32}\ndef f(t: (P, P)) -> () =\n    const for x in t:\n        print(x)\n        zz(x)")], 2).err().unwrap_or_default();
    assert_eq!(errors.len(), 2, "{:#?}", errors);
}

#[test]
fn what_a_trait_offers() {
    let common = "def trait Show for T: type = {show: (T) -> String}\ndef (Show & i32).show(x: i32) -> String = \"i\"\ndef type P = {name: i32, age: i32}\ndef type C = | A | B(i32)\n";
    let offer = "def Show.show(self: T) -> String for T: fields Show =\n    const for field in T.fields: print(field.of(self).show())\n    T.name\n";
    let with = |rest: &str| format!("{}{}{}", common, offer, rest);
    accepts(&with("def Show & P\ndef f(p: P) -> String = p.show()"));
    accepts(&with("def type Q for T: type = {n: T}\ndef Show & Q[T] for T: Show\ndef f() -> String = Q(n = Q(n = 1)).show()"));
    // One that contains itself
    accepts(&with("def (Show & Vec[T]).show(x: Vec[T]) -> String for T: Show = \"\"\ndef type Q without copy = {all: Vec[Q]}\ndef Show & Q"));
    for (rest, message) in [
        ("def f(p: P) -> String = p.show()", "`P` has no method `show`. `Show` has it, so write `def Show & P`"),
        ("def f(p: P) -> () = g(p)\ndef g(x: T) -> () for T: Show = ()", "Write `def Show & P` to go through all fields, or `show` yourself"),
        ("def Show & C", "`C` has variants and no fields, and `Show` only offers `show` to types with fields"),
        ("def type Q = {n: String}\ndef Show & Q", "`n` is `String`, which does not implement `Show`. Without that, write `show` yourself"),
        ("def type Q for T: type = {n: T}\ndef Show & Q[T] for T: type", "`n` is `T`, which does not implement `Show`. Write `for T: Show`"),
        ("def Show & P\ndef Show & P", "`P` already has this trait"),
        ("def Show & P\ndef (Show & P).show(x: P) -> String = \"\"", "`show` is already defined for `P`, so there is nothing that this could take"),
        ("def Show.show(self: T) -> String for T: type = \"\"\ndef Show & P", "in several ways that all fit `P`"),
        ("def Show.show(self: T) -> String for T: type = 1", "expected `String`"),
        ("def Show.other(self: T) -> i32 for T: type = 1", "`other` is not a member of the trait `Show`. End its block with `close Show` before"),
        ("def Show.show(self: T) -> i32 for T: type = 1", "`show` must have the type `(T) -> String`"),
        ("def Order.compare(a: T, b: T) -> i32 for T: type = 1", "only the module of `Order` can offer something for it"),
    ] {
        rejects(&with(rest), message);
    }

    // Other bounds
    let needs = |bound: &str, body: &str| format!("{}def Show.show(self: T) -> String for T: {} = {}\ndef Show & P", common, bound, body);
    accepts(&needs("{name: i32}", "self.name.show()"));
    accepts(&format!("{}\ndef Order & P", needs("Order & {age: i32} & fields (Show & Equal)", "if self < self: \"\" else: self.age.show()").replace("if self < self: \"\" else: self.age.show()", "self.compare(self).show() + self.age.show()")));
    rejects(&needs("{name: String}", "self.name"), "`Show` does not offer `show` to this type, because expected `{name: String}`, found `P`");
    rejects(&needs("Order", "\"\""), "because `P` does not implement `Order`. Write `def Order & P`");
    // It has the trait itself, since only types that take it get here.
    accepts("def trait S for T: type = {one: (T) -> i32, two: (T) -> i32}\ndef S.two(x: T) -> i32 for T: type = x.one() * 2\ndef type P = {n: i32}\ndef (S & P).one(x: P) -> i32 = x.n\ndef S & P\ndef f(p: P) -> i32 = p.two()");
    rejects("def trait S for T: type = {one: (T) -> i32, two: (T) -> i32}\ndef S.two(x: T) -> i32 for T: type = x.one() * 2\ndef S & i32", "`S` for `i32` is missing `one`");

    // Checked once, where it is written
    for (body, message) in [
        ("self.other()", "`T` has no method `other`"),
        ("T.fields[0].of(self).show()", "the compiler has to know which field this is"),
        ("\n    for field in T.fields: print(field.of(self).show())\n    \"\"", "the compiler has to know which field this is"),
        ("\n    const for field in T.fields: print(field.of(self))\n    \"\"", "`type of field` does not implement `ToString`. Write `for T: fields (Show & ToString)`"),
        ("\n    const for field in T.fields: return field.of(self)\n    \"\"", "expected `String`, found `type of field`"),
        ("\n    let all = []\n    const for field in T.fields: all.mut.push(field.of(self))\n    \"\"", "this has the `type of field`, which is another one in each round"),
        ("\n    const for field in T.fields: print(const field.of(self).show())\n    \"\"", "does not know the value of `self`"),
        ("\n    const for field in T.fields: print(field.of(1).show())\n    \"\"", "this is a field of `T`, and not of an integer"),
        ("\n    const for field in T.fields: print(field.of())\n    \"\"", "`field.of` needs one value of the type `T`"),
        ("\n    const for field in T.fields: print([field.of(self).give].len())\n    \"\"", "`field.of(self)`"),
    ] {
        rejects(&needs("fields Show", body), message);
        let errors = run(&[("", &needs("fields Show", body))], 2).err().unwrap_or_default();
        assert_eq!(errors.len(), 1, "{}: {:#?}", body, errors);
    }
    rejects(&needs("type", "\n    const for field in T.fields: print(1)\n    \"\""), "nothing says that `T` has fields");
    rejects("def f(x: T) -> () for T: fields ToString = ()", "`fields` is only possible for something that a trait offers");
    rejects("def type Q for T: fields ToString = {x: T}", "`fields` is only possible for something that a trait offers");
    rejects("def f(x: fields ToString) -> () = ()", "`fields` is only possible in a bound");
    // What a `Cleanup` does is only known for each type.
    accepts("def trait S for T: type = {s: (T) -> i32}\ndef S.s(x: T) -> i32 for T: fields type =\n    let n = 0\n    const for f in T.fields:\n        let y = f.of(x)\n        n = n + g(y)\n    n\ndef g(x: T) -> i32 for T: type = 1\ndef type P without copy = {c: Cleanup, n: i32}\ndef S & P");
}

#[test]
fn fields_of_known_types() {
    let with = |body: &str| format!("def type P = {{name: String, age: i32}}\ndef type C = | A | B(i32)\ndef type Q for T: type = {{x: T}}\ndef f(p: P, q: Q[i32]) -> () =\n    {}\ndef none(all: Vec[Field[T]]) -> Vec[Field[T]] for T: type = all.filter(fn(f) => f.name == \"\")", body);
    accepts(&with("const for field in P.fields: print(field.of(p).toString() + const field.name.toUpper())"));
    accepts(&with("const for (i, field) in Q[i32].fields.enumerate(): print(i + field.of(q) + 1)"));
    accepts(&with("print(P.name + P.fields.len().toString() + P.fields[0].name)"));
    accepts(&with("const for field in none(P.fields): print(field.of(p))"));
    accepts(&with("const for (a, b) in P.fields.zip([1, 2]): print(a.of(p).toString() + b.toString())"));
    for (body, message) in [
        ("const for field in P.fields: print(field.of(p) + 1)", "`+` cannot be applied to `String` and an integer"),
        ("const for field in none(P.fields): print(field.of(p) + 1)", "`+` cannot be applied to `String` and an integer"),
        ("const for field in P.fields: print(field.of(q))", "this is a field of `P`, and not of `Q[i32]`"),
        ("const for field in C.fields: print(1)", "`C` has variants and no fields"),
        ("const for field in i32.fields: print(1)", "`i32` has no fields"),
        ("print(P.fields[0].of(p))", "the compiler has to know which field this is"),
        ("print(Field(name = \"a\", position = 1).name)", "`Field` has private fields"),
        ("print(P.other)", "`P` is a type"),
    ] {
        rejects(&with(body), message);
    }
    rejects("def f(x: T) -> () for T: type = print(T.name)", "only something that a trait offers knows the name of `T`");
    rejects("def f(x: T) -> () for T: type =\n    const for field in T.fields: print(1)", "only something that a trait offers can go through the fields of `T`");
}

#[test]
fn implementations_for_all_tuples() {
    let common = "def trait Show for T: type = {show: (T) -> String}\ndef (Show & i32).show(x: i32) -> String = \"i\"\ndef gen(x: T) -> () for T: Show = ()\n";
    let with = |rest: &str| format!("{}def (Show & T).show(x: T) -> String for T: tuple Show =\n    const for y in x: print(y.show())\n    \"\"\n{}", common, rest);
    accepts(&with("def f() -> String = (1, 2, (3, 4), ()).show()"));
    accepts(&with("def f(x: T, y: U) -> String for T: Show, U: Show = (x.share, y.share, 1).show()"));
    accepts(&with("def type P = (i32, i32)\ndef f(p: P) -> () = gen(p)"));
    rejects(&with("def f() -> String = (1, \"a\").show()"), "`(i32, String)` has no method `show`");
    rejects(&with("def f() -> () = gen((1, \"a\"))"), "`(i32, String)` does not implement `Show`, because value 2 is `String`");
    rejects(&with("def f() -> () = gen(1.5)"), "`f64` does not implement `Show`");
    rejects(&with("def (Show & (i32, i32)).show(x: (i32, i32)) -> String = \"\""), "`Show` is already implemented for all tuples");

    // Checked once, for any tuple
    let body = |bound: &str, body: &str| format!("{}def (Show & T).show(x: T) -> String for T: {} =\n    {}", common, bound, body);
    accepts(&body("tuple (Show & ToString)", "x.toString()"));
    accepts(&body("tuple Show", "const for (i, (y, _)) in x.zip(x).enumerate(): return y.show() + i.toString()\n    x.show()"));
    for (code, message) in [
        ("const for y in x: print(y)\n    \"\"", "`type of y` does not implement `ToString`. Write `for T: tuple (Show & ToString)`"),
        ("const for (y, z) in x.zip((1, 2)): print(y.show())\n    \"\"", "but one of them can be any tuple"),
        ("const for y in x.give: print(y.show())\n    \"\"", "cannot be moved out one after another yet"),
        ("const for y in x: print([y.give].len())\n    \"\"", "`y` is only borrowed here"),
        ("const for y in x: return y\n    \"\"", "expected `String`, found `type of y`"),
        ("let all = []\n    const for y in x: all.mut.push(y)\n    \"\"", "another one in each round of the loop"),
        ("const for (i, _) in x.enumerate(): print(const i + 1)\n    \"\"", "does not know the value of `i`"),
        ("const for (y, y) in x.zip(x): print(y.show())\n    \"\"", "`y` is already used in this pattern"),
        ("T.fields.len().toString()", "the values of a tuple have no names"),
        ("let (a, b) = x\n    a.show()", "this value is `T`, and not a tuple"),
        ("\"a\".repeat(*x)", "nobody knows how many values this has"),
    ] {
        rejects(&body("tuple Show", code), message);
    }
    rejects("def f(x: T) -> () for T: tuple ToString = ()", "`tuple` is only possible for the type that a trait is implemented for");
    rejects(&format!("{}def Show.show(x: T) -> String for T: tuple Show = \"\"", common), "a tuple has no name to ask with");
    rejects(&body("tuple Show & fields Show", "\"\""), "no type has fields and is a tuple too");
}

#[test]
fn values_of_tuples_as_arguments() {
    let with = |head: &str, body: &str| format!("def add(a: i32, b: i32) -> i32 = a + b\ndef eat(v: given Vec[i32], n: i32) -> i32 = n\ndef type P = {{x: i32, y: i32}}\ndef type E = | A(i32, i32)\ndef P.plus(self: P, a: i32, b: i32) -> i32 = a\ndef f({}) -> () =\n    let _ = {}", head, body);
    for (head, body) in [
        ("p: (i32, i32)", "add(*p)"), ("p: (i32,)", "add(*p, 1) + add(1, *p) + add(*p, b = 2)"), ("p: (i32, i32)", "A(*p)"), ("p: (i32, i32), s: P", "s.plus(*p)"),
        ("p: (i32, i32), g: (i32, i32) -> i32", "g(*p)"), ("p: given (Vec[i32], i32)", "eat(*p.share) + eat(*p.give)"), ("p: (i32,), s: {b: i32}", "add(*p, **s)"),
        ("p: i32", "add(*(p, 1)) + eat(*([1], 2))"), ("p: Vec[(i32, i32)]", "p.map(fn(x) => add(*x))"), ("p: ()", "add(*p, 1, *p, 2)"),
    ] {
        accepts(&with(head, body));
    }
    for (head, body, message) in [
        ("p: (i32, i32, i32)", "add(*p)", "`add` takes 2 arguments, but 3 were given"),
        ("p: (i32, String)", "add(*p)", "expected `i32`, found `String`"),
        ("p: P", "add(*p)", "and this is `P`. For its fields, write `**`"),
        ("p: Vec[i32]", "add(*p)", "`*` is for the values of a tuple, and this is `Vec[i32]`"),
        ("p: given (Vec[i32], i32)", "eat(*p) + p.count()", "has no method"),
        ("p: given (Vec[i32], i32)", "eat(*p)", "a value in `*p` gets a new owner here. Write `*p.give` to move the values, or `*p.share` to keep them too"),
        ("p: given (Vec[i32], i32)", "eat(*p.give) + eat(*p.give)", "`p` is used after it was moved"),
        ("p: mut (i32, i32)", "add(*p.mut)", "`*` cannot be used with `.mut`"),
    ] {
        rejects(&with(head, body), message);
    }
}

#[test]
fn any_number_of_arguments() {
    let common = "def all(*xs: T) -> () for T: tuple ToString = ()\ndef js(**xs: T) -> () for T: fields ToString = ()\ndef sep(s: String, *xs: T) -> () for T: tuple type = ()\ndef tag(s: String, **xs: T) -> () for T: fields type = ()\ndef own(*xs: given T) -> T for T: tuple type = xs\ndef type P = {s: String, n: i32}\ndef P.log(self: P, *xs: T) -> i32 for T: tuple ToString = self.n\n";
    let with = |body: &str| format!("{}def f(v: given Vec[i32], p: P, t: (i32, String)) -> () =\n    {}", common, body);
    for body in [
        "all()", "all(1, \"a\", v, v)", "all(*t, 1, *t)", "sep(\"a\")", "sep(1, 2, s = \"a\")", "js()", "js(**p)", "js(a = 1, **p, b = v)", "tag(\"a\")", "tag(s = \"a\", b = 1)", "tag(\"a\", n = v, m = v)",
        "print(p.log(1) + p.log(*t) + p.log())", "let (a, b) = own(v.give, 1)\n    print(a.len() + b)", "[1].each(fn(x) => all(x))", "[1].each(all)", "let g: dyn (i32, String) -> () = all\n    g(1, \"a\")",
    ] {
        accepts(&with(body));
    }
    for (body, message) in [
        ("all(1, fn() => 1)", "`() -> i32` does not implement `ToString`"),
        ("js(a = 1, b = fn() => 1)", "for `b`, `() -> i32` does not implement `ToString`"),
        ("all(a = 1)", "`all` has no parameter `a`"),
        ("all(xs = 1)", "`*xs` takes the arguments one after another"),
        ("all(**p)", "`**` is for names, and `*xs` takes the arguments by their positions"),
        ("js(1)", "`**xs` takes arguments with names"),
        ("js(a = 1, a = 2)", "`a` is given twice"),
        ("js(s = 1, **p)", "`s` is given twice"),
        ("sep()", "`sep` also needs `s: String`"),
        ("tag(**p)", "`tag` also needs `s: String`"),
        ("print(own(v).count())", "has no method `count`"),
        ("let _ = own(v)", "`v` gets a new owner here. Write `v.give` to move it"),
        ("let _ = own(v.give)\n    print(v.len())", "`v` is used after it was moved"),
        ("let g = all\n    ()", "`all` takes any number of arguments, and nothing says how many it gets here"),
        ("[fn() => 1].each(all)", "`() -> i32` does not implement `ToString`"),
        ("all(v.mut)", "can only read them, so leave out the `.mut`"),
        ("all(zz)", "`zz` is not defined"),
    ] {
        rejects(&with(body), message);
    }
    // Passed on as a whole, if all values have what is needed
    let inside = |head: &str, body: &str| format!("{}def g({}) -> () for T: {}", common, head, body);
    accepts(&inside("*ys: T", "tuple ToString = all(*ys)"));
    accepts(&inside("**ys: T", "fields ToString = js(**ys)"));
    rejects(&inside("*ys: T", "tuple type = all(*ys)"), "Write `for T: tuple ToString`");
    rejects(&inside("**ys: T", "fields type = js(**ys)"), "Write `for T: fields ToString`");
    rejects(&inside("*ys: T", "tuple ToString = all(1, *ys)"), "so it can only be passed on alone");
    // It is never a single argument.
    rejects(&inside("*ys: T", "tuple ToString = one(*ys)\ndef one(x: U) -> () for U: type = ()"), "nobody knows how many values this has");
    rejects(&inside("*ys: T", "tuple ToString = sep(*ys)"), "nobody knows how many values this has");
    rejects(&inside("**ys: T", "fields ToString = js(a = 1, **ys)"), "so it can only be passed on alone");
    rejects(&inside("**ys: T", "fields type = print(ys.a)"), "`T` has no field `a`");
    for (head, bound, message) in [
        ("*xs: String", "type", "are a tuple of any length, so write `*xs: T` with `for T: tuple ToString`"),
        ("*xs: T", "type", "are a tuple of any length"),
        ("**xs: T", "tuple type", "are a record with any fields, so write `**xs: T` with `for T: fields ToString`"),
        ("*xs: mut T", "tuple type", "Leave out the `mut`"),
        ("xs: T", "tuple type", "`tuple` is only possible for"),
        ("xs: T", "fields type", "`fields` is only possible for"),
    ] {
        rejects(&format!("def g({}) -> () for T: {} = ()", head, bound), message);
    }
    rejects("def trait S for T: type = {s: (T) -> ()}\ndef (S & T).s(*x: T) -> () for T: tuple type = ()", "a trait cannot ask for any number of arguments");
    // What is only there for the call can be given back, but what is borrowed in it stays borrowed.
    rejects("def r(*xs: T) -> ref T for T: tuple type = xs\ndef f() -> () =\n    let v = [1]\n    let x = r(v, 1)\n    v.mut.push(1)\n    let (a, _) = x\n    print(a.len())", "`v` cannot be changed while it is borrowed");
}

#[test]
fn an_arm_for_each_variant() {
    let common = "def trait S for T: type = {s: (T) -> String}\ndef (S & i32).s(self: i32) -> String = \"a\"\ndef type C without copy = | R | G(i32, i32) | V(Vec[i32])\ndef type P = {a: i32}\ndef takes(*xs: T) -> i32 for T: tuple S = 1\ndef takesAny(*xs: T) -> i32 for T: tuple type = 1\n";
    for code in [
        "def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(*xs) => v.name + takes(*xs).toString()",
        "def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(*_) => v.name\ndef type E = | X(i32)\ndef S & E\ndef f(e: E) -> String = e.s()",
        "def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(*xs) => if let v(*ys) = self: \"\" else: \"a\"",
        "def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(*xs) =>\n                const for (x, y) in xs.zip(xs): print(x.s() + y.s())\n                \"\"",
        "def S.s(self: T) -> String for T: variants S =\n    match (self.ref, self.ref):\n        const for v in T.variants:\n            | (v(*xs), v(*ys)) => \"\"\n        | _ => \"\"",
        "def S.s(self: T) -> String for T: variants S =\n    const for v in T.variants: print(v.name, v.position)\n    \"\"",
        "def f(c: C) -> i32 = match c:\n    | R => 1\n    | G(*g) => takes(*g)\n    | V(*b) => takesAny(*b)",
        "def f(c: C) -> i32 = match c:\n    | R => 1\n    const for v in C.variants: | v(*xs) => takesAny(*xs) + const v.name.len()",
        "def f(c: Option[i32]) -> i32 = match c:\n    const for v in Option[i32].variants:\n        | v(*g) => takes(*g)",
        "def f(c: given C) -> Vec[i32] = match c.give:\n    | V(*xs) =>\n        let (all,) = xs.give\n        all\n    | _ => []",
    ] {
        accepts(&format!("{}{}", common, code));
    }
    for (code, message) in [
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(*xs) => v.name\ndef S & C", "`V` has a `Vec[i32]`, which does not implement `S`"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(*xs) => v.name\ndef S & P", "`P` has fields and no variants, and `S` only offers `s` to types with variants"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v => v.name", "`v` stands for a variant here, so write `v(*values)`"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(a, b) => v.name", "`v` stands for a variant here, so write `v(*values)`"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | _ => v.name", "so it needs a `v(*values)`"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.fields:\n            | v(*xs) => v.name", "`T` has variants and no fields"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in [1]:\n            | v(*xs) => v.name", "goes through all variants of a type"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in C.variants:\n            | v(*xs) => v.name", "`v` is a variant of `C`, but this is `T`"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(*xs) => xs.toString()", "write `for T: variants (S & ToString)`"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(*xs) =>\n                const for x in xs: print(x)\n                \"\"", "Write `for T: variants (S & ToString)`"),
        ("def S.s(self: T) -> String for T: variants S =\n    match (self.ref, self.ref):\n        const for v in T.variants:\n            | (v(*xs), v(*ys)) => \"\"", "this `match` only covers some values"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(*xs) => \"\"\n        | _ => \"\"", "the arms above already cover this"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(*xs) => match self:\n                const for w in T.variants:\n                    | w(*ys) =>\n                        const for (x, y) in xs.zip(ys): print(x.s() + y.s())\n                        \"\"", "these are the values of two variants"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(*xs) => match self:\n                | v(*ys) => \"\"", "this `match` only covers some values"),
        ("def S.s(self: T) -> String for T: variants S =\n    let v = T.variants[0]\n    if let v(*xs) = self: return \"a\"\n    \"\"", "the compiler has to know which variant this is"),
        ("def S.s(self: T) -> String for T: variants S =\n    let all = match self:\n        const for v in T.variants:\n            | v(*xs) => xs\n    \"\"", "this has the `values of v`, which is another one in each round"),
        ("def S.s(self: T) -> String for T: variants S =\n    match self:\n        const for v in T.variants:\n            | v(*xs) => takesAny(xs.give).toString()", "`xs` is only borrowed here"),
        ("def S.s(self: T) -> String for T: type =\n    let v = T.variants\n    \"\"", "nothing says that `T` has variants"),
        ("def f(c: T) -> i32 for T: type =\n    let x = T.variants\n    1", "only something that a trait offers can go through the variants of `T`"),
        ("def f(c: T) -> i32 for T: variants S = 1", "`variants` is only possible for something that a trait offers"),
        ("def f(c: C) -> i32 = match c:\n    const for v in C.variants: | v(*xs) => takes(*xs)", "`Vec[i32]` does not implement `S`"),
        ("def f(c: C) -> i32 = match c:\n    const for v in C.variants: | v(*xs) => 2\n    const for v in C.variants: | v(*xs) => 2", "the arms above already cover all variants"),
        ("def f(c: P) -> i32 = match c:\n    const for v in P.variants: | v(*xs) => 2", "`P` has no variants"),
        ("def f(c: mut C) -> () = match c.mut:\n    | G(*g) => ()\n    | _ => ()", "all values of a variant together can only be read"),
        ("def f(c: C) -> i32 =\n    let G(*x) = c else: return 1\n    2", "only possible in a `match` or an `if let`"),
        ("def f(c: mut C) -> i32 = match c:\n    const for v in C.variants:\n        | v(*xs) =>\n            c = R\n            takesAny(*xs)", "`c` cannot be changed while it is borrowed"),
        ("def trait M for T: type = {m: (mut T, T) -> i32}\ndef M.m(self: mut T, other: T) -> i32 for T: variants type = match self:\n    const for v in T.variants:\n        | v(*xs) =>\n            self = other.share\n            takesAny(*xs)", "`self` cannot be changed while it is borrowed"),
        ("def ToString & C\ndef type D = | A(dyn () -> i32)\ndef Order & D", "`A` has a `dyn () -> i32`, which does not implement `Order`"),
    ] {
        rejects(&format!("{}{}", common, code), message);
    }
}

#[test]
fn values_from_their_parts() {
    let common = "def trait M for T: type = {m: (i32) -> T}\ndef (M & i32).m(n: i32) -> i32 = n\ndef (M & Vec[i32]).m(n: i32) -> Vec[i32] = [n]\ndef type C without copy = | R | G(i32, i32) | V(Vec[i32])\ndef type P without copy = {a: i32, b: Vec[i32]}\ndef type H = {private x: i32}\ndef eat(v: given Vec[i32]) -> i32 = v.len()\n";
    for code in [
        "def M.m(n: i32) -> T for T: fields M =\n    T(const for f: F in T.fields: f = F.m(n))\ndef M & P\ndef M & H",
        "def M.m(n: i32) -> T for T: fields M =\n    const for f: F in T.fields:\n        let all: Vec[F] = [F.m(1)]\n    panic(\"\")",
        "def M.m(n: i32) -> T for T: variants M =\n    const for v in T.variants: return v(const for x: X in v.values: X.m(n))\n    panic(\"\")\ndef M & C",
        "def f(p: P, c: C) -> () =\n    let q = P(const for f: F in P.fields: f = f.of(p).share)",
        "def f(p: P, c: C) -> () =\n    const for v in C.variants:\n        let q = v(const for x: X in v.values: X.m(1))",
        "def f(p: P, c: C) -> () =\n    const for v in C.variants:\n        if let v(*xs) = c: print(v.name)",
        "def f(p: P, c: C) -> () =\n    const for x: X in (1, \"a\"):\n        let l: Vec[X] = [x]\n        print(l)",
        "def g(*xs: T) -> T for T: tuple M = T(const for x: X in T.values: X.m(x.position))\ndef h() -> i32 =\n    let (a, b) = g(1, 2)\n    a + b",
    ] {
        accepts(&format!("{}{}", common, code));
    }
    for (code, message) in [
        ("def M.m(n: i32) -> T for T: fields M =\n    T(const for f in T.fields: f = 1)", "expected `type of f`, found an integer"),
        ("def M.m(n: i32) -> T for T: fields M =\n    T(const for f: F in T.fields: F.m(n))", "a field needs its name. Write `f = ...`"),
        ("def M.m(n: i32) -> T for T: fields M =\n    T(const for f: F in T.fields: g = F.m(n))", "this has to be the variable of the loop"),
        ("def M.m(n: i32) -> T for T: fields M =\n    T(a = 1)", "its only argument is `const for field in T.fields: field = ...`"),
        ("def M.m(n: i32) -> T for T: fields M =\n    T(const for f: F in P.fields: f = F.m(n))", "this has to go through `T.fields`"),
        ("def M.m(n: i32) -> T for T: fields M =\n    let v = [1]\n    T(const for f: F in T.fields: f = F.m(eat(v.give)))", "`v` is used after it was moved"),
        ("def M.m(n: i32) -> T for T: fields M =\n    T(const for f: F in T.fields: f = F.zz(n))", "`F` has no function `zz`"),
        ("def M.m(n: i32) -> T for T: fields M =\n    const for f: T in T.fields: print(f.name)\n    panic(\"\")", "there is a type parameter `T` already"),
        ("def M.m(n: i32) -> T for T: fields M =\n    let all: Vec[F] = []\n    panic(\"\")", "type `F` is not defined"),
        ("def M.m(n: i32) -> T for T: fields M =\n    eat(const for f: F in T.fields: f = F.m(n))\n    panic(\"\")", "Only a value with these parts can be made from them"),
        ("def M.m(n: i32) -> T for T: fields M =\n    T(const for f: F in T.fields: f = F.m(n))\ndef type Q = {a: String}\ndef M & Q\n", "`a` is `String`, which does not implement `M`"),
        ("def M.m(n: i32) -> T for T: variants M =\n    return T(const for v in T.variants: v = 1)\n    panic(\"\")", "`T` is an enum here, and only one of its variants can be made"),
        ("def M.m(n: i32) -> T for T: variants M =\n    const for v in T.variants: return v(1, 2)\n    panic(\"\")", "its only argument is `const for value in v.values: ...`"),
        ("def M.m(n: i32) -> T for T: variants M =\n    const for v: V in T.variants: print(v.name)\n    panic(\"\")", "a variant has no type of its own"),
        ("def M.m(n: i32) -> T for T: variants M =\n    const for v in T.variants: return v(const for x: X in v.values: x = X.m(n))\n    panic(\"\")", "these values have no names"),
        ("def M.m(n: i32) -> T for T: variants M =\n    const for v in T.variants: const for w in T.variants: return v(const for x: X in w.values: X.m(n))\n    panic(\"\")", "this has to go through `v.values`"),
        ("def M.m(n: i32) -> T for T: variants M =\n    let v = T.variants[0]\n    print(v.values.len())\n    panic(\"\")", "the compiler has to know which variant this is"),
        ("def f(p: P, c: C) -> () =\n    let q = P(const for f: F in P.fields: f = 1)", "expected `Vec[i32]`, found an integer"),
        ("def f(p: P, c: C) -> () =\n    let q = P(const for f: F in P.fields: f = f.of(p))", "`p.b` is only borrowed here"),
        ("def f(p: P, c: C) -> () =\n    let q = P(const for f: F in P.fields: f = f.of(p).share, a = 2)", "`a` is given twice"),
        ("def f(p: P, c: C) -> () =\n    const for x: X in [1, 2]: print(x)", "all items have the same type here"),
        ("def g(x: T) -> T for T: type = T(x)", "nothing is known about `T`, so nothing can make one"),
        ("def type D without copy = C\ndef Equal & D", "`D` is a `C`, and uses what that has. Write `def Equal & C`"),
    ] {
        rejects(&format!("{}{}", common, code), message);
    }
}

#[test]
fn several_values_in_brackets() {
    let common = "def type P without copy = {a: i32, b: Vec[i32]}\ndef add(a: i32, b: i32) -> i32 = a + b\ndef look(a: Vec[i32], b: Vec[i32]) -> i32 = 1\ndef eat(a: given Vec[i32], b: given Vec[i32]) -> i32 = 1\ndef push(a: mut Vec[i32], b: i32) -> i32 = 1\ndef add2(n: mut i32) -> i32 =\n    n = n + 1\n    n\n";
    for code in [
        "def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print([const for x in range(0, 3): x])",
        "def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    let m = (1, 2)\n    print((const for x in m.mut: add2(x.mut)), m)",
        "def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    let q = {const for f in P.fields: f = f.of(p).share}\n    print(q.a)",
        "def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print([const for x in n: if x > 1: x else: 0])",
        "def g(*xs: T) -> () for T: tuple ToString =\n    print([const for x in xs: x.toString()], [const for (i, x) in xs.enumerate(): i])",
        "def h(r: Result[i32, String]) -> Result[Vec[i32], String] = Ok([const for x in (1, 2): x + r?])",
        "def type K = {a: i32}\ndef trait N for T: type = {n: (T) -> Vec[String]}\ndef N.n(self: T) -> Vec[String] for T: fields ToString = [const for f in T.fields: f.of(self).toString()]\ndef N & K\ndef N.n(self: T) -> Vec[String] for T: variants ToString = [const for v in T.variants: v.name]",
    ] {
        accepts(&format!("{}{}", common, code));
    }
    for (code, message) in [
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print(add(const for x in v: x))", "so that it is known how many there are, and not `Vec[i32]`"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print([const for x in v: x])", "only the program knows `v`"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print(add(const for x in (1, \"a\"): x))", "expected `i32`, found `String`"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print(add(const for x in n: x.foo()))", "`i32` has no method `foo`"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print(add(const for x in n: zz))", "`zz` is not defined"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print(add(const for x in n: x, 1))", "`add` takes 2 arguments, but 3 were given"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print(eat(const for x in two: x))", "`two` is only borrowed here"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print(eat(*two))", "a value in `*two` cannot be moved from here"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    let t = (*two, 1)\n    print(t)", "a value in `*two` cannot be moved from here"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print((const for (x, y) in n.zip((1, 2, 3)): x))", "the first has 2, and this one 3"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print({const for x in n: x = 1}.a)", "has to be the variable for a field"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print({const for f in P.fields: f = 1, a = 2}.a)", "`a` is given twice"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    let q = P(**p.share, const for f in P.fields: f = f.of(p).share)\n    print(q.a)", "`a` is given twice, because `**p` has it too"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    let a: Array[i32, 2] = [*n, 1]\n    print(a.len())", "expected 2 elements, found 3"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    let a: Vec[String] = [*n, 1]\n    print(a)", "expected `String`, found `i32`"),
        ("def f(p: P, two: (Vec[i32], Vec[i32]), n: (i32, i32), v: Vec[i32]) -> () =\n    print([*v])", "`*` is for the values of a tuple"),
        ("def g(*xs: T) -> () for T: tuple ToString =\n    print((const for x in xs: x.toString()))", "nobody knows how many values this has"),
        ("def g(*xs: T) -> () for T: tuple ToString =\n    print((*xs, 1))", "nobody knows how many values this has"),
        ("def g(*xs: T) -> () for T: tuple ToString =\n    print([const for x in xs: x])", "which is another one in each round"),
        ("def g(*xs: T) -> () for T: tuple ToString =\n    let a: Array[i32, 2] = [const for x in xs: 1]\n    print(a.len())", "nobody knows how many values this has"),
        ("def g(*xs: T) -> () for T: tuple ToString =\n    print([*xs])", "these values can have different types"),
    ] {
        rejects(&format!("{}{}", common, code), message);
    }
}

#[test]
fn variables_and_branches_of_the_compiler() {
    let common = "def type P = {a: i32, b: String}\ndef trait S for T: type = {s: (T) -> String}\ndef fail(n: i32) -> i32 =\n    if n > 0: panic(\"too large\")\n    n\n";
    for code in [
        "def f(x: i32, v: Vec[i32]) -> i32 =\n    const if false: const fail(1)\n    else: 2",
        "def f(x: i32, v: Vec[i32]) -> i32 =\n    const if false:\n        const let n = fail(1)\n        n\n    else: 3",
        "def f(x: i32, v: Vec[i32]) -> () =\n    const let (a, b) = (1, \"x\")\n    const a = a + 1\n    print(a, b)",
        "def f(x: i32, v: Vec[i32]) -> () =\n    const let k = 1\n    const let k = k + 1\n    print(k)",
        "def f(x: i32, v: Vec[i32]) -> () =\n    const let k = 1\n    let k = k + x\n    print(k)",
        "def f(x: i32, v: Vec[i32]) -> () =\n    const let k = 1\n    let f = fn(y: i32) =>\n        const let m = k + 1\n        const m = m + 1\n        m + y\n    print(f(1))",
        "def f(x: i32, v: Vec[i32]) -> () =\n    const let k = fail\n    print(k(0))",
        "def S.s(self: T) -> String for T: fields ToString =\n    const if T.fields.len() > 9: const panic(\"too many\")\n    \"\"\ndef S & P",
        "def S.s(self: T) -> String for T: fields ToString =\n    const let n = 0\n    const for f in T.fields: const n = n + f.name.len()\n    n.toString()\ndef S & P",
        "def g(*xs: T) -> i32 for T: tuple type =\n    const let n = 2\n    const if n > 1: n\n    else: 0",
        "def f(x: i32, v: Vec[i32]) -> () =\n    const let n = 5\n    const assert(n > 2)\n    const if n > 7: const assert(false)",
        "def type U without copy = {v: Vec[i32]}\ndef f(u: given U) -> U =\n    const if true: return u\n    u",
    ] {
        accepts(&format!("{}{}", common, code));
    }
    for (code, message) in [
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n = x\n    print(n)", "which does not know the value of `x`"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n: String = 1\n    print(n)", "expected `String`, found an integer"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n = 1\n    n = 2", "only the compiler has `n`, so the program cannot change it"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n = 1\n    const n = \"a\"", "expected an integer, found `String`"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    let n = 1\n    const n = 2", "`n` is a variable of the program"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const n = 2", "`n` is not defined, use `const let n = ...`"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n = 1\n    if x > 0: const n = 2", "does not know if this runs, or how often"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n = 1\n    for i in v: const n = n + i", "does not know if this runs, or how often"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n = 1\n    v.each(fn(i) =>\n        const n = 2)", "nobody knows when or how often this function runs"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n = 1\n    while x > n: const n = n + 1", "does not know if this runs, or how often"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n = 1\n    match x:\n        | 0 => const n = 2\n        | _ => ()\n    print(n)", "does not know if this runs, or how often"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let v = [1]\n    v.mut.push(2)", "only the compiler has `v`"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const if x > 0: print(1)", "does not know the value of `x`"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const if 1: print(1)", "expected `bool`, found an integer"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const if true: print(zz)\n    else: print(yy)", "`yy` is not defined"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const if let Some(y) = Some(1): print(y)", "a `const if` has a single condition and no patterns"),
        ("def f(x: i32, v: Vec[i32]) -> i32 =\n    const if true: 1", "but there is no `else`"),
        ("def f(x: i32, v: Vec[i32]) -> i32 =\n    const if true: 1\n    else: \"a\"", "expected `i32`, found `String`"),
        ("def f(x: i32, v: Vec[i32]) -> i32 =\n    const if v.len() > 0: 1\n    else: 2", "does not know the value of `v`"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let Some(a) = Some(1)\n    print(a)", "this only fits some values. Use a `match` in the value"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n = 0\n    const for i in range(0, 3): const n = n + \"a\"", "`+` cannot be applied to an integer and `String`"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n = 0\n    const for i in range(0, 3): const n = n + zz", "`zz` is not defined"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n = 0\n    const for i in range(0, 3):\n        if x > 0: const n = n + 1", "does not know if this runs, or how often"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    const let n = 0\n    const for i in v: const n = n + 1", "only the program knows `v`"),
        ("def f(x: i32, v: Vec[i32]) -> () =\n    print([const if x > 1: 1])", "does not know the value of `x`"),
        ("def g(*xs: T) -> i32 for T: tuple type =\n    const let n = 0\n    const for x in xs: const n = n + 1\n    n", "does not know yet how many rounds there are"),
    ] {
        rejects(&format!("{}{}", common, code), message);
    }
}

#[test]
fn fields_can_have_defaults() {
    let types = "def type P = {price: i64, count: i32 = 1}\ndef type Box for T: type without copy = {lazy items: Vec[T] = [], n: i32 = 2}\n";
    let accepted = |source: &str| accepts(&format!("{}{}", types, source));
    let rejected = |source: &str, message: &str| rejects(&format!("{}{}", types, source), message);
    accepted("def f() -> P = P(price = 1)\ndef g() -> P = {price = 1}\ndef h() -> Box[String] = Box()\ndef i() -> Box[T] for T: type = Box(n = 1)");
    accepted("def f(x: {price: i64}) -> P = P(**x)\ndef g(x: T) -> P for T: {price: i64, count: i32} = P(**x)\ndef h(x: T) -> P for T: {price: i64} = P(**x, count = 2)");
    // Used before it is defined, and by itself
    accepted("def type A = {n: i32 = many, p: P = P(price = 3)}\ndef many: i32 = P(price = 2).count");
    rejected("def f() -> P = P(count = 1)", "missing field `price` of `P`");
    rejected("def f(x: T) -> P for T: {price: i64} = P(**x)", "`x` can have a `count` that nobody knows about here, and `P` has a default for it. Add `count: i32` to the bound of `T`, or write `count = ...`");
    rejected("def f(x: T) -> P for T: {price: i64} = {**x}", "`x` can have a `count`");
    rejected("def f(x: T) -> P for T: {inner: {price: i64}} = P(**x.inner)", "`x.inner` can have a `count`");
    accepted("def type W = {inner: {price: i64}}\ndef f(x: W) -> P = P(**x.inner)");
    rejected("def f() -> {price: i64, count: i32} = {price = 1}", "missing field `count`");
    rejected("def type A = {n: i32 = \"a\"}", "expected `i32`, found `String`");
    rejected("def type A for T: type = {lazy n: Option[T] = Some(1)}", "expected `T`, found an integer");
    rejected("def type A = {n: i32 = nope}", "`nope` is not defined");
    rejected("def type A = {x: i32 = 1}\ndef type B = {x: i32 = 2}\ndef type C = A & B", "`x` has a default in `A` and in `B`. Add `{x: ... = ...}` to say which it is here");
    // The type is only reported once.
    let errors = run(&[("", "def type A = {n: Nope = 1}\ndef type B for T: type without copy = {lazy n: Vec[(T, Nope)] = []}")], 1).err().unwrap_or_default();
    assert_eq!(errors, [":1: type `Nope` is not defined", ":2: type `Nope` is not defined"]);
    // Private fields stay private.
    let library = "export def type Closed = {name: String, private n: i32 = 1}\nexport def type Open = {n: i32 = own()}\ndef own() -> i32 = 3";
    accepts_modules(&[("lib", library), ("main", "from lib import Open\ndef f() -> Open = Open()")]);
    rejects_modules(&[("lib", library), ("main", "from lib import Closed\ndef f() -> Closed = Closed(name = \"a\")")], "`Closed` has private fields");
}

#[test]
fn traits_can_use_defaults() {
    let trait_ = "def trait Usual for T: type = {usual: () -> Vec[String]}\ndef type A = {n: i32, m: i32 = 1}\ndef Usual & A\n";
    let offered = |body: &str| format!("{}def Usual.usual() -> Vec[String] for T: fields ToString =\n    let all: Vec[String] = []\n    const for field: F in T.fields:\n        {}\n    all", trait_, body);
    accepts(&offered("if let Some(x) = field.default: all.mut.push(x.toString())"));
    accepts(&offered("const if field.hasDefault: all.mut.push(field.name)"));
    accepts(&offered("const if field.hasDefault: continue\n        let own: Option[F] = field.default\n        all.mut.push(own.isSome().toString())"));
    rejects(&offered("const if field.default.isSome(): all.mut.push(field.name)"), "a `const` cannot use `field.default`");
    rejects(&offered("all.mut.push(field.default)"), "expected `String`, found `Option[type of field]`");
    accepts("def type A = {n: i32, m: i32 = 1}\ndef f() -> () =\n    const for field in A.fields: print(field.default)");
    rejects("def type A = {n: i32, m: i32 = 1}\ndef f() -> () = print(A.fields[0].default)", "the compiler has to know which field this is");
}

#[test]
fn parameters_can_have_defaults() {
    let f = "def f(a: i32, b: i32 = 1, c: String = \"c\") -> i32 = a + b\n";
    let accepted = |source: &str| accepts(&format!("{}{}", f, source));
    let rejected = |source: &str, message: &str| rejects(&format!("{}{}", f, source), message);
    accepted("def g() -> i32 = f(1) + f(1, 2) + f(1, c = \"d\") + f(b = 2, a = 1)");
    accepted("def g() -> Vec[i32] = [1, 2].map(f)\ndef h() -> (i32, i32) -> i32 = f\ndef i() -> i32 = [1, 2].fold(0, f)");
    accepted("def g(x: T) -> i32 for T: {a: i32, b: i32} = f(**x, c = \"d\")\ndef h(x: {a: i32}) -> i32 = f(**x)");
    accepted("def g(x: T, lazy all: Vec[T] = [], lazy f: (T) -> T = fn(x) => x.share) -> i32 for T: type = all.len()\ndef h() -> i32 = g(\"a\") + g(1, [2])");
    rejected("def g() -> i32 = f()", "`f` also needs `a: i32`");
    rejected("def g() -> i32 = f(c = \"d\")", "`f` also needs `a: i32`");
    rejected("def g() -> i32 = f(1, 2, \"c\", 4)", "`f` takes at most 3 arguments, but 4 were given");
    rejected("def g() -> i32 = f(1, bb = 2)", "`f` has no parameter `bb`");
    rejected("def g() -> i32 = f(1, a = 2)", "argument `a` is given twice");
    rejected("def g(x: T) -> i32 for T: {a: i32} = f(**x)", "`x` can have a `b` that nobody knows about here, and `f` has a default for it. Add `b: i32` to the bound of `T`, or write `b = ...`");
    rejected("def g() -> () -> i32 = f", "expected `() -> i32`, found `(i32, i32, String) -> i32`");
    rejected("def g() -> i32 =\n    let all = f\n    all(1)", "takes 3 arguments, but 1 was given");
    rejected("def g(a: i32, b: i32 = a) -> i32 = b", "`a` is not defined. A default is computed once, so it cannot use other fields or parameters");
    rejected("def type P = {a: i32, b: i32 = a}", "`a` is not defined. A default is computed once");
    rejected("def g(a: i32 = \"x\") -> i32 = a", "expected `i32`, found `String`");
    rejected("def g(lazy a: T = 1) -> i32 for T: type = 1", "expected `T`, found an integer");
    let show = "def trait Show for T: type = {show: (T, i32) -> String}\n";
    rejects(&format!("{}def (Show & i32).show(x: i32, n: i32 = 1) -> String = \"\"", show), "a method of a trait cannot have a default");
    // After `*values`, only a name gives them something.
    let many = "def many(sep: String = \", \", *values: T) -> i32 for T: tuple type = 1\n";
    accepts(&format!("{}def g() -> i32 = many() + many(1, 2) + many(1, sep = \"a\")", many));
    // The type is only reported once.
    let errors = run(&[("", "def g(a: Nope = 1) -> i32 = 1\ndef h(lazy a: Vec[(T, Nope)] = []) -> i32 for T: type = 1")], 1).err().unwrap_or_default();
    assert_eq!(errors, [":1: type `Nope` is not defined", ":2: type `Nope` is not defined"]);
}

#[test]
fn defaults_of_parameters_that_cannot_be() {
    for (source, message) in [
        ("def f(a: i32 = 1, b: i32) -> i32 = a", "`b` comes after `a`, which has a default, so it needs one too. Or write `b` before `a`"),
        ("def f(a: mut i32 = 1) -> i32 = a", "a `mut` parameter changes something that the caller has, so it cannot have a default"),
        ("def f(*a: T = 1) -> i32 for T: tuple type = 1", "this takes any number of arguments, also none, so it cannot have a default"),
        ("def f(x: T, all: Vec[T] = []) -> i32 for T: type = 1", "the compiler computes this default, and does not know what `T` is. Write `lazy all: ...`, and the program computes it once for each type"),
        ("def type A for T: type = {private n: i32 = f[T]()}", "Write `lazy n: ...`"),
        ("def f(lazy a: i32) -> i32 = a", "`lazy` is about a default, so write `lazy a: ... = ...`, or leave it out"),
        ("def type A = {lazy a: i32}", "`lazy` is about a default"),
        ("def f() -> i32 = (fn(x = 1) => x)(2)", "expected `,` or `)`, found `=`"),
    ] {
        let errors = parse_program(source).expect_err(source);
        assert!(errors[0].message.contains(message), "{}", errors[0].message);
    }
    // It is an ordinary name otherwise.
    accepts("def type A = {lazy: i32 = 1}\ndef f(lazy: i32 = 2) -> i32 = lazy + A().lazy\ndef type B for T: type = {private lazy lazy: Option[T] = None}");
}

#[test]
fn texts_have_values_in_them() {
    accepts("def f(a: T, n: i32) -> String for T: ToString = f\"{a} {n + 1} {(if n == 1: \"\" else: \"s\")}{{\"");
    accepts("def f(a: String) -> Option[String] = Some(f\"{a.toInt()?}\")\ndef c: String = f\"{const 1 + 2}\"");
    // A name of the program does not get in the way.
    accepts("def shownText(a: i32) -> i32 = a\ndef joined(a: i32) -> i32 = a\ndef f() -> String = f\"{1} a {2} b {3}\"");
    // Each value is a text before the next one changes something.
    accepts("def f(a: String) -> String = rf\"\\d{a}\" + f\"\"\"\n    {a.trim()}\n    \"\"\".trim()\ndef g(a: String) -> i32 = match a:\n    | r\"\\\" => 1\n    | _ => 2");
    accepts("def f(v: mut Vec[i32]) -> String = f\"{v} {v.mut.pop()} {v}\"");
    accepts("def type M = f64\ndef f(a: T, n: u8, x: f32, m: M) -> String for T: ToString = f\"{a:<8}{n:02}{x:.2}{m:>8.1}{1:03}{1.5:.0}\"");
    // The digits do not decide what number it is.
    accepts("def g(n: i64) -> i64 = n\ndef f() -> i64 =\n    let n: i64 = 1\n    let text = f\"{n:02}\"\n    g(n) + i64(text.len())");
    for (value, format, message) in [
        ("n", ".2", "`.2` is for numbers with a decimal point, and this is a whole one. Write `f64(...)` around it"),
        ("1", ".2", "this is a whole one"),
        ("x", "02", "`02` is for whole numbers. For digits after the point, write `.2`"),
        ("s", ">8.2", "`.2` is for an `f64` or `f32`, and not for a `String`"),
        ("a", "02", "`02` is for whole numbers, and not for a `T`"),
        ("P(n = 1)", ">8", "`P` does not implement `ToString`"),
        ("b", ".2", "`b` is not defined"),
    ] {
        rejects(&format!("def type P = {{n: i32}}\ndef f(a: T, n: i32, x: f64, s: String) -> String for T: ToString = f\"{{{}:{}}}\"", value, format), message);
    }
    // It keeps nothing of them.
    accepts("def f(v: given Vec[i32]) -> (String, Vec[i32]) =\n    let text = f\"{v}\"\n    (text, v.give)");
    rejects("def type P = {n: i32}\ndef f(p: P) -> String = f\"{p}\"", "`P` does not implement `ToString`");
    rejects("def f(a: T) -> String for T: type = f\"a{a}\"", "`T` does not implement `ToString`");
    rejects("def f(v: Vec[i32]) -> i32 = f\"{v}\"", "expected `i32`, found `String`");
    rejects("def f(v: given Vec[i32]) -> String =\n    let w = v.give\n    f\"{v}{w}\"", "`v` is used after it was moved");
    for (source, message) in [
        ("def f(a: String) -> i32 = match a:\n    | f\"{a}\" => 1\n    | _ => 2", "a text with values in it cannot be a pattern"),
        ("def test f\"{1}\" = assert(true)", "the name of a test cannot have values in it"),
        ("def f(a: i32) -> String = f\"{a=}\"", "Write `a = {a}` to show the name too"),
        ("def f(a: i32) -> String = f\"{a b}\"", "expected `}`, found `b`"),
        ("def f(a: i32) -> () = print(fr\"{a}\")", "A text without escapes is written `r\"...\"`, and with values in it `rf\"...\"`"),
        ("def f(a: i32) -> () = print(s\"{a}\")", "A text with values in it is written `f\"{a} and {b}\"`"),
    ] {
        let errors = parse_program(source).expect_err(source);
        assert!(errors[0].message.contains(message), "{}", errors[0].message);
    }
}

#[test]
fn arms_have_several_patterns() {
    accepts("def f(n: i32) -> i32 = match n:\n    | 1 | 2 => 1\n    | -3\n    | 4 => 2\n    | _ => 3");
    accepts("def f(a: bool, n: Option[i32]) -> i32 = match (a, n):\n    | (true | false, Some(1 | 2)) => 1\n    | (_, Some(_) | None) => 2");
    accepts("def type A = {n: i32}\ndef type B = {n: i32}\ndef type C = {s: String}\ndef f(x: A | B | C) -> i32 = match x:\n    | C({s = \"\" | \" \"}) => 1\n    | C => 2\n    | rest => rest.n");
    accepts("def f(n: i32) -> i32 = if let 1 | 2 = n: 1 else: 2");
    for (arms, message) in [
        ("| Some(1) | None => 1", "does not cover `Some(_)`"),
        ("| Some(1 | 2) | None => 1\n    | Some(2 | 1) => 2\n    | _ => 3", "the arms above already cover this"),
        ("| None | Some(1) | None => 1\n    | _ => 3", "this is covered already"),
        ("| Some(x) | None => 1", "this has no `x`, but another pattern next to it has"),
        ("| Some(\"a\" | 1) => 1\n    | _ => 2", "this is a pattern for `String`, but the value is `i32`"),
    ] {
        rejects(&format!("def f(n: Option[i32]) -> i32 = match n:\n    {}", arms), message);
    }
}

#[test]
fn arms_have_conditions() {
    const TREE: &str = "def type Tree without copy = {n: i32, kids: Vec[Tree]}\ndef eat(t: given Tree) -> bool = true\ndef grow(o: mut Option[Tree]) -> bool = true\n";
    let program = |start: &str, value: &str, arms: &str| format!("{}def f(o: {}) -> i32 = match {}:\n    {}\n    | Some(_) => 2\n    | None => 3", TREE, start, value, arms);
    // The condition only reads, and the arm can take the value or change it.
    for (start, value, arms) in [
        ("Option[Tree]", "o", "| Some(t) if t.n > 1 and t.kids.isEmpty() => t.n"),
        ("given Option[Tree]", "o.give", "| Some(t) if t.n > 1 => if eat(t.give): 1 else: 2\n    | Some(t) if t.n == 1 => if eat(t.give): 1 else: 2"),
        ("mut Option[Tree]", "o.mut", "| Some(t) if t.n > 1 =>\n        t.kids.mut.pop()\n        1"),
        ("Option[Tree]", "o.share", "| None if true => 1\n    | Some(t) if t.n > 1 => if eat(t.give): 1 else: 2"),
        ("Option[Tree]", "o", "| Some(t) if let Some(t) = t.kids.first() and t.n > 1 => t.n"),
        ("Option[Tree]", "o", "| None => 1\n    | Some(t) if t.kids.items().any(fn(k) => k.n > t.n) => 1"),
    ] {
        accepts(&program(start, value, arms).replace("| None => 3", if arms.starts_with("| None => 1") { "" } else { "| None => 3" }));
    }
    let only_reads = "the condition of an arm can only read variables";
    for (start, value, arms, message) in [
        ("mut Option[Tree]", "o", "| Some(t) if grow(o.mut) => 1", only_reads),
        ("mut Option[Tree]", "o.mut", "| Some(t) if grow(o.mut) => 1", only_reads),
        ("given Option[Tree]", "o", "| Some(t) if eat(t.give) => 1", only_reads),
        ("given Option[Tree]", "o.give", "| Some(t) if [1].any(fn(x) =>\n        o = None\n        true) => 1", only_reads),
        ("Option[Tree]", "o", "| Some(t) if t.n => 1", "expected `bool`, found `i32`"),
        ("Option[Tree]", "o", "| Some(t) if t.n > 1 => if eat(t.give): 1 else: 2", "`t` is only borrowed here"),
        ("Option[Tree]", "o", "| Some(t) => 1\n    | Some(t) if t.n > 1 => 2", "the arms above already cover this"),
    ] {
        rejects(&program(start, value, arms), message);
    }
    rejects("def f(n: Option[i32]) -> i32 = match n:\n    | Some(x) if x > 1 => 1\n    | None => 2", "does not cover `Some(_)`. An arm with an `if` does not count, since the condition can be false");
    rejects("def f(n: i32) -> i32 = match n:\n    | x if x > 1 => 1\n    | x if x < 2 => 2", "Add an arm such as `| _ => ...` for the others. An arm with an `if` does not count");
    // The types that are left over are only those of arms without a condition.
    rejects(
        "def type A = {a: i32}\ndef type B = {b: i32}\ndef f(x: A | B) -> i32 = match x:\n    | A(a) if a.a > 1 => 1\n    | rest => rest.b",
        "has no field `b`",
    );
    rejects(
        "def trait Show for T: type = {show: (T) -> i32}\ndef Show.show(self: T) -> i32 for T: variants Show = match self:\n    const for v in T.variants:\n        | v(*_) if true => 1\n    | _ => 2",
        "an arm for each variant has a single pattern and no condition",
    );
}

#[test]
fn arms_have_the_same_variables_in_several_places() {
    const TYPES: &str = "def type Tree without copy = {n: i32, kids: Vec[Tree]}\ndef type E = | A(i32) | B(i32, i32) | S(String) | C\ndef type F without copy = | L(Tree) | R(i32, Tree)\ndef eat(t: given Tree) -> i32 = 1\n";
    for source in [
        "def f(e: E) -> i32 = match e:\n    | A(x) | B(_, x) => x\n    | _ => 0",
        "def f(e: Option[E]) -> i32 = match e:\n    | Some(A(x) | B(x, 1 | 2)) if x > 1 => x\n    | _ => 0",
        "def f(a: F) -> ref[a] Tree = match a:\n    | L(t) | R(_, t) => t",
        "def f(a: given F) -> i32 = match a.give:\n    | L(t) | R(_, t) => eat(t.give)",
        "def f(a: given F) -> i32 = match a.give:\n    | L(t) | R(_, t) if t.n > 1 => eat(t.give)\n    | L(t) | R(_, t) => t.n",
        "def f(a: mut F) -> () = match a.mut:\n    | L(t) | R(_, t) => t.kids.mut.push(Tree(n = 1, kids = []))",
        "def f(e: E) -> i32 = if let A(x) | B(x, _) = e and x > 1: x elif let S(_) = e: 1 else: 0",
        "def f(e: E) -> () =\n    let e = e\n    while let A(x) | B(x, _) = e: e = if x > 1: A(x - 1) else: C",
        "def f(x: Option[{n: i32}], y: {n: i32}) -> i32 = match (x, y):\n    | (Some({n}), _) | (None, {n}) => n",
        // Nested ones multiply.
        "def f(a: E, b: E) -> i32 = match (a, b):\n    | (A(x) | B(x, _), A(y) | B(_, y)) => match a:\n        | A(z) | B(z, _) => x + y + z\n        | _ => 1\n    | _ => 0",
    ] {
        accepts(&format!("{}{}", TYPES, source));
    }
    let only_arms = "here, patterns with a `|` between them cannot have variables such as `x`";
    for (source, message) in [
        ("def f(e: E) -> i32 = match e:\n    | A(x) | S(x) => 1\n    | _ => 0", "the type of `x` is `String` here, and `i32` in another pattern of this arm"),
        ("def f(e: E) -> i32 = match e:\n    | A(x) | B(x, y) => 1\n    | _ => 0", "this has no `y`"),
        ("def f(e: E) -> i32 = match e:\n    | A(x) | C => 1\n    | _ => 0", "this has no `x`"),
        ("def f(e: E) -> i32 = match e:\n    | A(x) | B(x, _) | A(x) => x\n    | _ => 0", "this is covered already"),
        ("def f(e: E) -> i32 = match e:\n    | A(x) | B(x, 1) => x\n    | S(_) | C => 0", "does not cover `B(_, _)`"),
        ("def f(a: F) -> i32 = match a:\n    | L(t) | R(_, t) => eat(t.give)", "is only borrowed here"),
        ("def f(a: given F) -> i32 = match a.give:\n    | L(t) | R(_, t) => eat(t.give) + a.kind()", "has no method `kind`"),
        ("def f(e: E) -> i32 =\n    let A(x) | B(x, _) = e else: return 0\n    x", only_arms),
        ("def f(e: E) -> i32 = match e:\n    | C if let A(x) | B(x, _) = e => x\n    | _ => 0", only_arms),
        ("def f(r: Result[i32, i32]) -> i32 = if let Ok(x) | Err(x) = r: x else: 0", "this pattern fits every value"),
        ("def f(r: Result[E, E]) -> () = if let Ok(A(x)) | Err(A(x)) = r: print(x)", "a `Result` has to be used"),
    ] {
        rejects(&format!("{}{}", TYPES, source), message);
    }
    let each: Vec<String> = ["a", "b", "c", "d", "e", "g", "h"].iter().map(|name| format!("A({0}) | B({0}, _)", name)).collect();
    let many = |count: usize| format!("{}def f(e: E) -> i32 = match ({}):\n    | ({}) => 1\n    | _ => 0", TYPES, vec!["e"; count].join(", "), each[..count].join(", "));
    accepts(&many(6));
    rejects(&many(7), "what this arm does would be there 128 times in the program");
}

#[test]
fn what_a_call_lends_can_be_assigned_to() {
    let with = |body: &str| format!(
        "def type P without copy = {{n: i32, v: Vec[i32]}}\ndef type R without copy = {{all: Vec[Option[ref P]]}}\n\
        def big(a: mut P, b: mut P) -> mut[a, b] P = if a.n > b.n: a.mut else: b.mut\ndef one(a: P) -> ref[a] P = a\n\
        def made() -> P = {{n = 1, v = []}}\ndef maps(m: mut Map[i32, P]) -> mut[m] Map[i32, P] = m.mut\n\
        def refs(r: mut R) -> mut[r] Vec[Option[ref P]] = r.all.mut\ndef count(v: mut Vec[i32]) -> i32 = v.len()\ndef grow(n: mut i32) -> () = n = 2\ndef eat(p: given P) -> i32 = p.n\n\
        def f(a: mut P, b: mut P, m: mut Map[i32, P], r: mut R) -> () =\n    {}\n",
        body.replace('\n', "\n    ")
    );
    for body in [
        "big(a.mut, b.mut) = made()",
        "big(a.mut, b.mut).n = a.n + b.n",
        "big(a.mut, b.mut).v[0] = 1",
        "grow(big(a.mut, b.mut).n.mut)",
        "let n = big(a.mut, b.mut).n.mut\nn = 3\na.n = 4",
        "m.mut.at(1, made()).n = m.len()",
        "maps(m.mut)[1] = made()",
        "maps(m.mut) = Map.new()",
        "maps(m.mut).mut.at(m.len(), made()).v.mut.push(m.len())",
    ] {
        accepts(&with(body));
    }
    for (body, message) in [
        ("made() = made()", "what this call gives is a value of its own"),
        ("made().n = 3", "Put it into a variable first"),
        ("a.v.len() = 3", "what this call gives is a value of its own"),
        ("grow(made().n.mut)", "what this call gives is a value of its own"),
        ("one(a).n = 3", "what this call gives is a `ref`"),
        ("i32(3) = 4", "only a variable, a field, or what a call gives as a `mut` can be assigned to"),
        ("Some(a) = None", "only a variable, a field, or what a call gives as a `mut` can be assigned to"),
        ("let c = made()\nbig(a.mut, c.mut).v.mut.push(eat(c.give))", "`c` is used after it was moved"),
        ("let c = made()\nbig(a.mut, c.mut) = c.give", "`c` is used after it was moved"),
        ("big(a.mut, b.mut).n = \"x\"", "expected `i32`, found `String`"),
        ("big(a.mut, b.mut) = a", "`a.share`"),
        ("maps(m.mut)[1].n = 3", "after it was put into a variable"),
        ("big(a.mut, b.mut).v[a.n] = 1", "`a.n` cannot be used while something else can change it"),
        ("big(a.mut, b.mut).v[count(a.v.mut)] = 1", "`a.v` cannot be changed while it is borrowed"),
        ("let n = big(a.mut, b.mut).n.mut\na.n = 4\nn = 3", "`a.n` cannot be changed while it is borrowed"),
        ("let c = made()\nlet own = R(all = [None])\nrefs(own.mut)[0] = Some(c.ref)\nc.n = 5\nprint(own.all.len())", "`c.n` cannot be changed while it is borrowed"),
        // Also for what is changed in another way
        ("let c = made()\nlet own = R(all = [])\nrefs(own.mut).mut.push(Some(c.ref))\nc.n = 5\nprint(own.all.len())", "`c.n` cannot be changed while it is borrowed"),
        ("let c = made()\nrefs(r.mut)[0] = Some(c.ref)", "`c`"),
        ("let c = made()\nrefs(r.mut).mut.push(Some(c.ref))", "`c`"),
        ("let c = made()\nlet all = r.all.mut\nall[0] = Some(c.ref)", "`c`, which ends before what it is stored in"),
    ] {
        rejects(&with(body), message);
    }
}

#[test]
fn arithmetic_that_may_not_fit() {
    accepts("def f(a: u32, b: u32) -> u32 = a.wrappingAdd(b).wrappingSubtract(1).wrappingMultiply(16777619).saturatingAdd(b).saturatingSubtract(1).saturatingMultiply(2)");
    accepts("def f(a: i64, b: i64) -> Option[i64] = Some(a.checkedAdd(b)?.checkedSubtract(1)?.checkedMultiply(2)?)");
    rejects("def f(a: u8) -> u8 = a.wrappingAdd(256)", "`256` does not fit in `u8`");
    rejects("def f(a: u8, b: i32) -> Option[u8] = a.checkedAdd(b)", "expected `u8`, found `i32`");
    rejects("def f(a: i32) -> i32 = a.checkedAdd(1)", "expected `i32`, found `Option[i32]`");
    rejects("def f(a: f64) -> f64 = a.wrappingAdd(1.0)", "`f64` has no method `wrappingAdd`");
    for method in ["wrappingAdd", "checkedAdd", "saturatingAdd"] {
        rejects(&format!("def f(a: i32) -> () =\n    a.{}(1)\n    ()", method), "nothing is done with that");
    }
    rejects("def f(a: i32) -> i32 = a.wrapping_mul(1)", "Did you mean `wrappingMultiply(...)`?");
    // Only the library has these.
    rejects("def f(a: i32) -> bool = addOverflows(a, 1)", "`addOverflows`");
    accepts("def addOverflows(a: i32, b: i32) -> i32 = a + b\ndef f(a: i32) -> i32 = addOverflows(a, 1)");
}

#[test]
fn numbers_have_bits() {
    accepts("def f(a: u8, n: i32) -> u8 = a.bitAnd(0x0f).bitOr(0b1).bitXor(a).bitNot().shiftLeft(n).shiftRight(1)");
    accepts("def f(all: Vec[i64]) -> Vec[i64] = all.map(fn(x) => x.bitNot())");
    rejects("def f(a: u8) -> u8 = a.bitAnd(0x100)", "`256` does not fit in `u8`");
    rejects("def f(a: u8, b: i32) -> u8 = a.bitAnd(b)", "expected `u8`, found `i32`");
    rejects("def f(a: u8, b: u8) -> u8 = a.shiftLeft(b)", "expected `i32`, found `u8`");
    rejects("def f(a: f64) -> f64 = a.bitNot()", "`f64` has no method `bitNot`");
    rejects("def f(a: i32) -> () =\n    a.shiftLeft(1)\n    ()", "nothing is done with that");
    rejects("def f(a: i32) -> i32 = a.xor(1)", "Did you mean `bitXor(...)`?");
    // Somebody else can have a method with the same name.
    accepts("def type Set8 = {bits: u8}\ndef Set8.bitAnd(self: Set8, other: Set8) -> Set8 = {bits = self.bits.bitAnd(other.bits)}");
}

#[test]
fn type_parameters_have_defaults() {
    let with = |rest: &str| format!("def trait Plus for T: type, Other: type = T, Sum: type = T = {{plus: (T, Other) -> Sum}}\ndef type V = {{x: i32}}\ndef type P for A: type, B: type = A = {{a: A, b: B}}\n{}", rest);
    for source in [
        "def (Plus & V).plus(self: V, other: V) -> V = self\ndef f(a: V) -> V = a.plus(a)",
        "def (Plus[i32] & V).plus(self: V, other: i32) -> V = self\ndef (Plus[bool, i32] & V).plus(self: V, other: bool) -> i32 = 1",
        "def f(a: T, b: T) -> T for T: Plus = a.plus(b)",
        "def f(a: P[i32]) -> P[i32, i32] = a",
        "def f() -> P[i32, bool] = P(a = 1, b = true)",
        "def f() -> P[i32] = P[i32](a = 1, b = 2)",
        "def type S for N: size = 3 = {a: Array[i32, N]}\ndef f(a: S) -> S[3] = a",
        "def type L for T: type = i32 = {a: T, b: i32 = 3}\ndef f(a: L) -> i32 = a.a",
        "def type E for T: type, U: type = Vec[T] = T | U\ndef f(a: given E[i32]) -> E[i32] = a",
        // No default: these are the whole definition.
        "def type L for T: type = (i32, T)\ndef f(a: L[i32]) -> i32 = 1",
        "def type L for T: type = {\n    a: T,\n    b: i32 = 3,\n}",
    ] {
        accepts(&with(source));
    }
    for (source, message) in [
        ("def type A for T: type = T = {a: T}", "the default of `T` cannot be `T` itself"),
        ("def type A for T: type = U, U: type = i32 = {a: T, b: U}", "`U` comes after `T`"),
        ("def type A for T: type = B = {a: T}\ndef type B for T: type = A = {b: T}", "the default of `T` needs itself"),
        ("def type A for T: type = Nope = {a: T}", "type `Nope` is not defined"),
        ("def type A for T: Plus = V = {a: T}", "`V` does not implement `Plus`"),
        ("def type A for T: type, U: Plus = T = {a: T, b: U}", "`T` does not implement `Plus`"),
        ("def type A for N: size = i32 = {a: Array[i32, N]}", "expected a size"),
        ("def f(a: P) -> () = ()", "`P` takes 1 to 2 type arguments, but 0 were given"),
        ("def f(a: P[i32, i32, i32]) -> () = ()", "`P` takes 1 to 2 type arguments, but 3 were given"),
        ("def f(a: P[i32, bool]) -> P[i32] = a", "expected `P[i32]`, found `P[i32, bool]`"),
        ("def f() -> P[i32] = P[i32](a = 1, b = true)", "expected `i32`, found `bool`"),
        ("def (Plus & V).plus(self: V, other: i32) -> V = self", "`(V, V) -> V` to implement `Plus`"),
        ("def f(a: T) -> i32 for T: Plus = 1\ndef g(v: V) -> i32 = f(v)", "`V` does not implement `Plus`. Write `def (Plus & V).plus(a: V, b: V) -> V = ...`"),
        ("def f(a: T) -> i32 for T: Plus[i32] = 1\ndef g(v: V) -> i32 = f(v)", "`V` does not implement `Plus[i32]`"),
    ] {
        rejects(&with(source), message);
    }
    // A private type of another module
    accepts_modules(&[("", "from a import Box, one\ndef f() -> Box[i32] = one()"), ("a", "def type Secret = {n: i32}\nexport def type Box for T: type, U: type = Secret = {a: T, b: U}\nexport def one() -> Box[i32] = {a = 1, b = {n = 2}}")]);
}

#[test]
fn a_variable_can_be_changed_with_an_operator() {
    for source in [
        "def f(n: mut i32, v: mut Vec[u8], m: mut Map[String, f64]) -> () =\n    n += 1\n    v[n] -= 2\n    m[\"a\"] *= 2",
        "def f(m: mut Map[String, i32]) -> () = m.mut.at(\"a\", 0) += m.len()",
        "def lent(m: mut Map[String, i32]) -> mut[m] Map[String, i32] = m.mut\ndef f(m: mut Map[String, i32]) -> () = lent(m.mut)[\"a\"] += 1",
        "def f(a: mut T, b: T) -> () for T: AddInPlace = a += b",
        "def f() -> i32 =\n    const let n = 1\n    const n += 2\n    const n",
        "def f(v: mut Vec[i32]) -> () = v[0] += v.mut.pop().or(0)",
        "def f(text: String) -> String =\n    text += \"a\"\n    text",
        "def f(t: mut Duration, i: mut Instant, p: mut Path) -> () =\n    t += t\n    t *= 2\n    i += t\n    p /= \"a\"",
    ] {
        accepts(source);
    }
    let with = |code: &str| format!("def type P = {{x: i32}}\ndef (Add & P).add(self: P, other: P) -> P = {{x = self.x + other.x}}\ndef type T without copy = {{v: Vec[i32]}}\ndef (AddInPlace & T).addInPlace(self: mut T, other: T) -> () = self.v.mut.extend(other.v)\n{}", code);
    accepts(&with("def AddInPlace & P\ndef f(p: mut P) -> () = p += {x = 1}"));
    accepts(&with("def f(t: mut T) -> () = t += t.share"));
    for (source, message) in [
        ("def f(n: i32) -> () = n += 1", "this has no effect"),
        ("def f(text: String) -> () = text += \"a\"", "this has no effect"),
        ("def f(v: Vec[i32]) -> () =\n    for x in v: x += 1", "loop over `v.mut`"),
        ("def f(v: Vec[String]) -> () =\n    for x in v: x += \"a\"", "loop over `v.mut`"),
        ("def f(v: Vec[i32]) -> () = v[0] += 1", "`v`"),
        ("def f(n: mut i64, k: i32) -> () = n += k", "`+` cannot be applied to `i64` and `i32`"),
        ("def f(text: mut String) -> () = text += 1", "expected `String`, found an integer. Use `.toString()`"),
        ("def f(text: mut String) -> () = text -= \"a\"", "`-=` cannot be applied to `String` and `String`"),
        ("def f() -> () = n += 1", "`n` is not defined"),
        ("def made() -> i32 = 1\ndef f() -> () = made() += 1", "what this call gives is a value of its own"),
        ("def f(v: mut Vec[i32]) -> () = v += [1]", "A list has `.mut.push(x)` and `.mut.extend(others)`"),
        ("def f(t: mut T) -> () = t += t", "`t` cannot be changed while it is borrowed"),
        ("def f(t: mut T) -> () = t += t.give", "`t`"),
        // A `+` is not enough.
        ("def f(p: mut P, q: P) -> () = p += q", "Write `def AddInPlace & P`, which makes it `self = self + other`, or the method `addInPlace` yourself"),
        ("def f(p: mut P) -> () = p -= 1", "Write `def (SubtractInPlace[i32] & P).subtractInPlace(a: mut P, b: i32) -> () = ...`"),
        ("def f(a: mut X, b: X) -> () for X: Add = a += b", "Write `for X: Add & AddInPlace`"),
        ("def type Q = {x: i32}\ndef AddInPlace & Q", "because `Q` does not implement `Add`"),
    ] {
        rejects(&with(source), message);
    }
}

#[test]
fn a_list_has_parts() {
    let with = |code: &str| format!("def type S without copy = {{part: Slice[i32]}}\ndef type P without copy = {{tags: Vec[i32]}}\ndef read(s: Slice[i32]) -> i32 = s.len()\ndef keep(s: given Slice[i32]) -> () = ()\ndef vec(v: Vec[i32]) -> () = ()\ndef made() -> Vec[i32] = [1]\n{}", code);
    for source in [
        "def f(v: Vec[i32]) -> i32 = read(v) + read(v[1..]) + read(v[..2][1..]) + read(made()[1..]) + read([1, 2]) + v[1..][0]",
        "def f(v: Vec[i32]) -> ref[v] Slice[i32] = v[1..]",
        "def f(v: Vec[i32]) -> Slice[i32] = v[1..].share",
        "def f(v: given Vec[i32]) -> Slice[i32] = v[1..]",
        "def f(v: given Vec[i32]) -> Slice[i32] = v",
        "def f(n: i32) -> (Slice[i32], i32) =\n    let v = made()\n    (v[n..], n)",
        "def f(p: given P) -> Slice[i32] = p.tags[1..].give",
        "def f(v: mut Vec[i32]) -> S =\n    let s = v[1..].share\n    v.mut.push(1)\n    {part = s.give}",
        "def f(v: Vec[i32]) -> bool = v == v[1..] and v[1..] == v and v[1..] == [1]",
        "def f(t: String) -> String = t[1..] + t[..2]",
        "def f(v: Vec[T]) -> Option[ref[v] T] for T: type = v[1..].first()",
        "def f(v: Vec[i32]) -> Vec[i32] = v[1..].map(fn(x) => x)",
    ] {
        accepts(&with(source));
    }
    for (source, message) in [
        ("def f(v: mut Vec[i32]) -> i32 =\n    let s = v[1..]\n    v.mut.push(1)\n    s[0]", "`v` cannot be changed while it is borrowed"),
        ("def f(v: mut Vec[Vec[i32]]) -> () =\n    let s = v[1..].first()\n    v.mut.push([1])\n    print(s)", "`v` cannot be changed while it is borrowed"),
        ("def f(v: given Vec[i32]) -> i32 =\n    let s = v[1..].give\n    v.len()", "`v` is used after it was moved"),
        ("def f(v: given Vec[i32]) -> i32 =\n    keep(v[1..])\n    1", "Use `.share` to keep both, or `.give` to move the whole list into the slice"),
        ("def f(v: given Vec[i32]) -> i32 =\n    keep(v)\n    1", "this slice only borrows the list"),
        ("def f(v: Vec[i32]) -> Slice[i32] = v[1..]", "Use `.share` for another owner of it"),
        ("def f(v: Vec[i32]) -> Slice[i32] = v", "Use `.share` for another owner of it"),
        ("def f(v: Vec[i32]) -> Slice[i32] = v[1..].give", "`v`"),
        ("def f(v: given Vec[i32]) -> (Slice[i32], i32) = (v[1..], v.len())", "this slice only borrows the list"),
        ("def f(v: given Vec[Vec[i32]]) -> () = keep(v[0][1..].give)", "cannot be moved out"),
        ("def f() -> ref Slice[i32] =\n    let v = made()\n    v[1..]", "`v`"),
        ("def f(v: Vec[i32]) -> () = vec(v[1..])", "expected `Vec[i32]`, found `ref Slice[i32]`. Write `.toVec()`"),
        ("def f(v: Vec[i32]) -> () = v[1..].push(1)", "as it is only a part of a list. With `.toVec()`"),
        ("def f(v: Vec[i32]) -> i32 = v.slice(1, 2).len()", "Write `list[start..end]`"),
        ("def f(v: Vec[i32]) -> i32 = v.mut.map(fn(x) => x).len()", "it is passed without `.mut`"),
        ("def f(v: Vec[i32]) -> i32 = v[\"a\"..].len()", "expected `i32`, found `String`"),
        ("def f(v: Array[i32, 3]) -> i32 = v[1..].len()", "Write `.toVec()[a..b]`"),
        ("def f(v: i64) -> i32 = v[1..].len()", "only a `Vec` or `String` has parts"),
    ] {
        rejects(&with(source), message);
    }
    // Nothing else can look inside.
    rejects("def f(s: Slice[i32]) -> i32 = s.start", "`start`");
}

#[test]
fn a_part_of_a_list_can_change() {
    let with = |code: &str| format!("def type P without copy = {{tags: Vec[i32]}}\ndef change(s: mut Slice[i32]) -> () = s.mut.sort()\ndef read(s: Slice[i32]) -> i32 = s.len()\ndef two(a: mut Slice[i32], b: Slice[i32]) -> () = ()\n{}", code);
    for source in [
        "def f(v: mut Vec[i32]) -> () =\n    change(v.mut)\n    change(v[1..].mut)\n    v[..2].mut.reverse()\n    v[1..][..2].mut.sort()",
        "def f(v: mut Vec[i32]) -> () =\n    v[1..][0] = 1\n    v[1..3][0] += 1\n    for x in v[1..].mut: x = 2",
        "def f(p: mut Vec[P]) -> () =\n    p[1..][0].tags[1..].mut.sort()\n    p[1..][0].tags.mut.push(1)\n    p[0].tags[1..][0] = 1",
        "def f(s: mut Slice[i32]) -> () =\n    s[0] = 1\n    s[1..].mut.reverse()\n    change(s.mut)\n    for x in s.mut: x += 1",
        "def f(v: mut Vec[i32]) -> () = two(v.mut, [1])",
        "def f(v: Vec[i32]) -> () =\n    let s = v[1..].share\n    change(s.mut)\n    s = [1]\n    let _ = replace(s.mut, [2])",
        "def f(m: mut Map[String, Vec[i32]]) -> () = m[\"a\"][1..].mut.sort()",
    ] {
        accepts(&with(source));
    }
    for (source, message) in [
        ("def f(v: Vec[i32]) -> () = v[1..].mut.sort()", "`v` can only be read here"),
        ("def f(v: Vec[i32]) -> () = v[1..][0] = 1", "`v` can only be read here"),
        ("def f(v: mut Vec[i32]) -> () = v.sort()", "it must be passed as `v.mut`"),
        ("def f(v: mut Vec[i32]) -> () = v[1..].sort()", "it must be passed as `v[a..b].mut`"),
        ("def f(v: mut Vec[i32]) -> i32 = read(v[1..].mut)", "it is passed without `.mut`"),
        ("def f(v: mut Vec[i32]) -> () = two(v[..1].mut, v[1..])", "`v` cannot be changed while it is borrowed"),
        ("def f(v: mut Vec[i32]) -> i32 =\n    let s = v[1..]\n    v[..1].mut.sort()\n    s[0]", "`v` cannot be changed while it is borrowed"),
        ("def f(v: mut Vec[i32]) -> () =\n    for x in v[1..].mut: v.mut.push(x)", "`v` cannot be changed while it is borrowed"),
        ("def f(v: mut Vec[i32]) -> () = v[1..] = [1]", "a part of a list cannot be replaced"),
        ("def f(v: mut Vec[i32]) -> () =\n    let s = v[1..].mut\n    change(s.mut)", "is only possible as an argument"),
        ("def f(v: mut Vec[i32]) -> mut[v] Slice[i32] = v[1..].mut", "is only possible as an argument"),
        ("def f(v: mut Vec[i32]) -> () = v[1..].mut.push(1)", "as it is only a part of a list"),
        // Nothing else can take the place of a part.
        ("def f(s: mut Slice[i32]) -> () = s = [1]", "it cannot become another list"),
        ("def f(s: mut Slice[i32]) -> () =\n    let _ = replace(s.mut, [1])", "its parameter has to be a `mut Slice[...]`"),
        ("def f(v: mut Vec[i32]) -> () =\n    let _ = replace(v[1..].mut, [1])", "its parameter has to be a `mut Slice[...]`"),
        ("def set(x: mut T) -> () for T: type = ()\ndef f(v: mut Vec[i32]) -> () =\n    let g = set\n    g(v[1..].mut)", "its parameter has to be a `mut Slice[...]`"),
        ("def f(v: mut Vec[i32]) -> () =\n    let g = fn(s: mut Slice[i32]) => s = [1]\n    g(v[1..].mut)", "it cannot become another list"),
        ("def at(s: mut Slice[i32]) -> mut[s] i32 = s[0].mut\ndef f(v: mut Vec[i32]) -> () = at(v[1..].mut) = 1", "only there during the call"),
        ("def made() -> Vec[i32] = [1]\ndef f() -> () = made()[1..].mut.sort()", "nobody would see the change"),
    ] {
        rejects(&with(source), message);
    }
}

#[test]
fn a_trait_can_be_the_type_of_a_parameter() {
    let with = |code: &str| format!("def trait Grow for T: type = {{grow: (mut T) -> ()}}\ndef type A = {{n: i32}}\ndef type B without copy = {{v: Vec[i32]}}\ndef (Show & A).show(self: A) -> String = \"\"\ndef (Show & B).show(self: B) -> String = \"\"\ndef trait Show for T: type = {{show: (T) -> String}}\n{}", code);
    for source in [
        "def f(x: Show) -> String = x.show()\ndef g(a: A, b: B) -> String = f(a) + f(b)",
        "def f(a: Show, b: Show) -> String = a.show() + b.show()\ndef g(a: A, b: B) -> String = f(a, b)",
        "def f(x: {n: i32} & Show) -> i32 = x.n\ndef g(a: A) -> i32 = f(a)",
        // Inside of another type, each is one type
        "def f(x: Vec[Show]) -> String = x[0].show()\ndef g(a: A, b: B) -> String = f([a]) + f([b.share])",
        "def f(x: (Show, Show)) -> String =\n    let (a, b) = x\n    a.show() + b.show()\ndef g(a: A, b: B) -> String = f((a, b.share))",
        "def f(n: i32, make: (i32) -> Show) -> String = make(n).show()\ndef g() -> String = f(1, fn(n) => A(n = n))",
        "def f(n: i32, make: F) -> String for F: (i32) -> Show = make(n).show()\ndef g() -> String = f(1, fn(n) => A(n = n))",
        "def f(x: mut Show & Grow) -> () = x.mut.grow()",
        "def f(x: given Iterate[T]) -> Vec[T] for T: type = collect(x.give)",
        "def f(x: Show) -> i32 = 1\ndef g(v: Vec[A]) -> Vec[i32] = v.map(f)",
        "def f(a: T, b: Show) -> i32 for T: type = 1\ndef g(a: A) -> i32 = f[i32](1, a)",
        "def f(x: Show & ToString) -> String = g(x)\ndef g(x: Show) -> String = x.show()",
        // As before, a `B`
        "def f(x: B & Show) -> i32 = x.v.len()",
    ] {
        accepts(&with(source));
    }
    for (source, message) in [
        ("def f(x: Show) -> i32 = 1\ndef g() -> i32 = f(1)", "`i32` does not implement `Show`"),
        ("def f(x: Show) -> i32 = x.n", "`Show` has no field `n`"),
        ("def f(x: Show) -> () = x.grow()", "write `Show & Grow` as the type of the parameter"),
        ("def f(x: Show) -> i32 = g(x)\ndef g(x: Grow) -> i32 = 1", "Write `Show & Grow` as the type of the parameter"),
        ("def f(a: Add, b: Add) -> () =\n    let c = a + b", "Each of these parameters can have another type. For the same one, write `a: T, b: T`"),
        ("def f(x: Show) -> Show = x", "`x` is only borrowed here"),
        ("def f(x: Vec[Show]) -> i32 = 1\ndef g(a: A, b: B) -> i32 = f([a, b.share])", "A `Vec[Show]` has values of a single type. For different ones, it has to be a `Vec[dyn Show]`"),
        ("def f(x: Vec[Show]) -> i32 = 1\ndef g() -> i32 = f([1])", "`i32` does not implement `Show`"),
        ("def f(x: A | Show) -> i32 = 1", "because each type in an `A | B` has to be known"),
        ("def f(x: (Show) -> i32) -> i32 = 1", "nothing says who chooses the type"),
        ("def f(x: dyn () -> Show) -> i32 = 1", "because a `dyn` has to say exactly"),
        ("def type C = {x: Show}", "only parameters and results of functions can have one"),
        ("def f(x: Iterate) -> i32 = 1", "`Iterate` takes 1 type argument"),
        ("def f(x: B & Grow) -> i32 = 1", "`B` does not implement `Grow`"),
        ("def (ToString & A).toString(self: Show) -> String = \"\"", "is for any type with that. Write the type of the trait"),
        ("def f(x: Show) -> String = x.show()\ndef g(b: B) -> B =\n    let h = f[B]\n    b", "takes 0 type arguments"),
        ("def f(*xs: Show) -> i32 = 1", "`for T: tuple ToString`"),
        ("def f(x: given Show) -> i32 = 1\ndef g(b: B) -> i32 = f(b)", "`b` is only borrowed here"),
    ] {
        rejects(&with(source), message);
    }
}

#[test]
fn a_dyn_is_any_type_with_a_trait() {
    let with = |code: &str| format!("def trait Show for T: type = {{show: (T) -> String}}\ndef trait Grow for T: Show = {{grow: (mut T) -> ()}}\ndef type A = {{n: i32}}\ndef type B without copy = {{v: Vec[i32]}}\ndef (Show & A).show(self: A) -> String = \"\"\ndef (Show & B).show(self: B) -> String = \"\"\ndef (Grow & A).grow(self: mut A) -> () = self.n += 1\n{}", code);
    for source in [
        "def f(x: dyn Show) -> String = x.show()\ndef g() -> String = f(A(n = 1).dyn) + f(B(v = []).dyn)",
        "def f(b: bool) -> Vec[dyn Show] = [A(n = 1).dyn, if b: A(n = 2).dyn else: B(v = []).dyn]",
        // It has the trait itself, and the one that this asks for.
        "def f(x: Show) -> String = x.show()\ndef g(x: dyn Show, y: dyn Grow) -> String = f(x) + f(y) + y.show()",
        "def f(x: mut dyn Grow) -> () = x.mut.grow()",
        "def f(n: i32) -> dyn Iterate[i32] = range(0, n).map(fn(x) => x * 2).dyn\ndef g() -> Vec[i32] = collect(f(1).filter(fn(x) => x > 1))",
        "def f(x: T) -> dyn Show for T: Show = x.share.dyn",
        "def f() -> Result[dyn Show, String] = Ok(A(n = 1).dyn)",
        "def type C without copy = {x: dyn Show, other: Option[dyn Show]}\ndef f(a: A) -> C = {x = a.dyn, other = None}",
        "def (ToString & dyn Show).toString(self: dyn Show) -> String = self.show()\ndef f(x: dyn Show) -> () = print(x)",
        "def all: Vec[dyn Show] = [A(n = 1).dyn]",
    ] {
        accepts(&with(source));
    }
    for (source, message) in [
        ("def f(x: dyn Show) -> i32 = 1\ndef g() -> i32 = f(A(n = 1))", "expected `dyn Show`, found `A`. Write `.dyn` after the value"),
        ("def f() -> dyn Show = 1.dyn", "`i32` does not implement `Show`"),
        ("def f() -> () =\n    let x = A(n = 1).dyn", "nothing says which trait this `.dyn` is for"),
        ("def f() -> i32 = 1.dyn", "Leave out the `.dyn`"),
        ("def f(x: given dyn Show) -> dyn Show = x.give.dyn", "this is a `dyn Show` already"),
        ("def f(x: dyn Show) -> dyn Show = x", "`x` is only borrowed here"),
        ("def f(x: dyn Grow) -> () = x.mut.grow()", "`x` can only be read here"),
        ("def f(b: B) -> dyn Show = b.dyn", "`b`"),
        ("def f() -> () =\n    let b = B(v = [])\n    let x: dyn Show = b.give.dyn\n    print(b.v)", "was moved"),
        ("def f(x: dyn A) -> () = ()", "`A` is no trait"),
        ("def f(x: dyn (Show & Grow)) -> () = ()", "a `dyn` is for a single trait"),
        ("def f(x: A | dyn Show) -> () = ()", "only types with a name can be in an `A | B`"),
        ("def f(x: dyn Equal) -> () = ()", "`equals` needs two values of the same type"),
        ("def f() -> () =\n    let x: dyn Add = 1.dyn", "there is no `dyn Add`"),
        ("def f(x: Vec[dyn CollectionMut[i32, i32]]) -> () = ()", "`changeAt` gives something that can be changed"),
        ("def trait New for T: type = {new: () -> T}\ndef f(x: dyn New) -> () = ()", "`new` has no value of the type as its first parameter"),
        ("def trait Same for T: type = {same: (T) -> T}\ndef f(x: dyn Same) -> () = ()", "`same` gives a value of the type"),
        // What it borrows is not forgotten.
        ("def f() -> dyn Iterate[i32] =\n    let v = [1]\n    v.items().map(fn(x) => 1).dyn", "borrows from `v`"),
        ("def f(v: mut Vec[A]) -> () =\n    let it: dyn Iterate[ref A] = v.items().dyn\n    v.mut.push(A(n = 1))\n    for x in it.give: print(x.n)", "`v` cannot be changed while it is borrowed"),
        ("def f(v: mut Vec[i32]) -> () =\n    let it: dyn Iterate[i32] = v.items().map(fn(x) => 1).dyn\n    v.mut.push(1)\n    for x in it.give: print(x)", "`v` cannot be changed while it is borrowed"),
    ] {
        rejects(&with(source), message);
    }
}

#[test]
fn generators() {
    let with = |code: &str| format!("def type Tree without copy = {{n: i32, kids: Vec[Tree]}}\n{}", code);
    for source in [
        "def f(n: i32) -> Iterate[i32] =\n    let i = 0\n    while i < n:\n        yield i\n        i += 1\ndef g() -> Vec[i32] =\n    for x in f(3): print(x)\n    collect(f(3).map(fn(x) => x + 1))",
        "def f(b: bool) -> Iterate[f64] =\n    if b: return\n    yield 1\n    yield if b: 2.5 else: 3",
        "def f(t: Tree) -> Iterate[i32] = match t.n:\n    | 0 => ()\n    | n => yield n",
        // The values can borrow from what was lent to the function.
        "def f(t: Tree) -> Iterate[ref Tree] =\n    let next = [t.ref]\n    while let Some(t) = next.mut.pop():\n        for kid in t.kids: next.mut.push(kid)\n        yield t",
        "def Tree.each(self: Tree) -> Iterate[ref Tree] = for x in self.kids: yield x",
        "def f(v: given Vec[Tree]) -> Iterate[Tree] = for x in v.give: yield x.give",
        "def f(v: Vec[T]) -> Iterate[T] for T: type = for x in v: yield x.share",
        "def f(it: given Iterate[String]) -> Iterate[String] = for x in it.give: yield x + \"!\"",
        // Its own variables can be borrowed while it waits.
        "def f() -> Iterate[i32] =\n    let v = [1]\n    for x in v: yield x\n    let it = v.items()\n    while let Some(x) = it.mut.next(): yield x",
        // Changes are fine, if nothing needs them after the `yield`.
        "def f() -> Iterate[i32] =\n    let v = [[1]]\n    let w = v[0].mut\n    w.mut.push(1)\n    yield 1\n    for x in v.mut: x.mut.push(2)\n    yield v[0][0]",
        "def f() -> Iterate[i32] =\n    let n = 0\n    [1].each(fn(x) => n += x)\n    yield n",
        "def f(a: Option[i32], r: Result[i32, String]) -> Iterate[Result[i32, String]] =\n    yield Ok(a? + r?)\n    yield r.share",
        "def f(a: Option[i32]) -> Iterate[i32] =\n    let x = a?\n    yield x\n    const for x in (1, 2): yield x",
        // A `?` in there leaves the other function.
        "def f(v: Vec[Option[i32]]) -> Iterate[Option[i32]] =\n    for x in v.map(fn(x) => Some(x? + 1)): yield x",
        "def f(t: Tree) -> Iterate[i32] =\n    yield t.n\n    for kid in t.kids:\n        let inner: dyn Iterate[i32] = f(kid).dyn\n        for x in inner.give: yield x",
        "def f() -> Iterate[i32] = yield 1\ndef g() -> () =\n    let _ = f()",
    ] {
        accepts(&with(source));
    }
    for (source, message) in [
        ("def f() -> i32 = yield 1", "its result has to be an iterator"),
        ("def f() -> dyn Iterate[i32] = yield 1", "Leave that out, and write it where the function is called"),
        ("def f() -> Iterate[i32] & {n: i32} = yield 1", "nothing else is known about that"),
        ("def test \"a\" = yield 1", "its result has to be an iterator"),
        ("def f() -> Iterate[i32] = yield \"a\"", "expected `i32`, found `String`"),
        ("def f() -> Iterate[i32] =\n    yield 1\n    2", "expected no value, found an integer"),
        ("def f() -> Iterate[i32] =\n    yield 1\n    return 2", "Write `yield` for the last one too"),
        ("def f(v: Vec[i32]) -> Iterate[i32] =\n    v.each(fn(x) => yield x)\n    yield 1", "a function without a name cannot give a value of the one around it"),
        ("def x: i32 = const: yield 1", "not for what the compiler computes"),
        ("def f() -> Iterate[i32] =\n    yield const:\n        yield 1\n        2", "not for what the compiler computes"),
        // It goes on when the caller has its variables back, and can be somewhere else then.
        ("def f(v: mut Vec[i32]) -> Iterate[i32] = yield 1", "`v` cannot be `mut`"),
        ("def f(g: mut () -> ()) -> Iterate[i32] = yield 1", "`g` cannot be `mut`"),
        ("def f() -> Iterate[i32] =\n    let v = [1]\n    for x in v.mut:\n        yield x\n        x += 1", "cannot keep a way to change `v`"),
        ("def f() -> Iterate[i32] =\n    let v = [[1]]\n    let w = v[0].mut\n    yield 1\n    w.mut.push(1)", "cannot keep a way to change `v[...]`"),
        ("def f() -> Iterate[i32] =\n    let o = Some([1])\n    match o.mut:\n        | Some(v) =>\n            yield 1\n            v.mut.push(1)\n        | None => ()", "cannot keep a way to change `o`"),
        ("def f() -> Iterate[i32] =\n    let n = 0\n    let g = fn() => n += 1\n    yield 1\n    g()", "cannot keep a way to change `n`"),
        ("def f() -> Iterate[i32] =\n    let v = [1]\n    let w = v.ref\n    yield 1\n    v.mut.push(2)\n    print(w)", "`v` cannot be changed while it is borrowed"),
        // What it gives is used when its own variables may be gone.
        ("def f() -> Iterate[ref Vec[i32]] =\n    let v = [[1]]\n    for x in v: yield x", "this borrows from `v`"),
        ("def f(v: given Vec[Tree]) -> Iterate[ref Tree] = for x in v: yield x", "this borrows from `v`"),
        ("def f(v: Vec[Tree]) -> Iterate[Tree] = for x in v: yield x", "`x` is only borrowed here"),
        ("def f() -> Iterate[Vec[i32]] =\n    let v = [1]\n    yield v", "`v` gets a new owner here"),
        ("def f() -> Iterate[Vec[i32]] =\n    let v = [1]\n    while true: yield v.give", "`v` is used after it was moved"),
        ("def f(v: Vec[i32]) -> Iterate[i32] = for x in v: yield x\ndef g() -> () =\n    let v = [1]\n    let it = f(v)\n    v.mut.push(1)\n    print(it.give.count())", "`v` cannot be changed while it is borrowed"),
        ("def f(r: Result[i32, String]) -> Iterate[i32] = yield r?", "gives the error as the last value of this iterator, but its values are `i32`"),
        ("def f(r: Result[i32, String]) -> Iterate[Result[i32, i32]] = yield Ok(r?)", "this fails with `String`"),
        ("def f(n: i32) -> Iterate[i32] = for x in f(n - 1): yield x", "would contain itself"),
        ("def f() -> Iterate[i32] = for x in g(): yield x\ndef g() -> Iterate[i32] = f().map(fn(x) => x)", "the type that `f` gives would contain itself"),
        ("def f() -> Iterate[i32] = yield 1\ndef g() -> () = f()", "`f` only gives a result, and nothing is done with that"),
        // The same for every function that gives an iterator.
        ("def f() -> Iterate[i32] = range(0, 1)\ndef g() -> () = f()", "`f` only gives a result, and nothing is done with that"),
    ] {
        rejects(&with(source), message);
    }
}

#[test]
fn a_result_can_hide_its_type() {
    let with = |code: &str| format!("def trait Show for T: type = {{show: (T) -> String}}\ndef trait Grow for T: Show = {{grow: (mut T) -> ()}}\ndef type A = {{n: i32}}\ndef type B without copy = {{v: Vec[i32]}}\ndef (Show & A).show(self: A) -> String = \"\"\ndef (Show & B).show(self: B) -> String = \"\"\ndef (Grow & A).grow(self: mut A) -> () = self.n += 1\n{}", code);
    for source in [
        "def f() -> Show = A(n = 1)\ndef g() -> String = f().show()",
        // All of these have the same type.
        "def f(n: i32) -> Show =\n    if n > 1: return A(n = 1)\n    A(n = n)\ndef g() -> Vec[String] = [f(1), f(2)].map(fn(x) => x.show())",
        "def f(n: i32) -> Iterate[i32] = range(0, n).filter(fn(x) => x > 1)\ndef g() -> i32 =\n    let sum = 0\n    for x in f(3).give: sum += x\n    sum + f(4).map(fn(x) => x + 1).count()",
        // It also has what the trait asks for, and can be passed to everything that only asks for these.
        "def f() -> Grow = A(n = 1)\ndef g(x: Show) -> String = x.show()\ndef h() -> String = g(f()) + f().show()",
        "def f() -> Grow = A(n = 1)\ndef g() -> String =\n    let x = f()\n    x.mut.grow()\n    x.show()",
        "def f() -> Show = A(n = 1)\ndef g() -> Vec[dyn Show] = [f().dyn, B(v = []).dyn]",
        "def f() -> Show & {n: i32} = A(n = 1)\ndef g() -> i32 = f().n",
        "def f(x: given T) -> Show for T: Show = x\ndef g() -> String = f(f(B(v = []))).show()",
        "def f(a: given Show, b: Show) -> Show = a",
        "def f(v: Vec[A]) -> Iterate[ref A] = v.items()",
        "def A.more(self: A) -> Iterate[i32] = range(0, self.n)",
        // A type for the next round that is always as large
        "def type L without copy = {next: Option[dyn Show]}\ndef (Show & L).show(self: L) -> String = \"\"\ndef f(n: i32) -> Show = L(next = if n == 0: None else: Some(f(n - 1).dyn))",
    ] {
        accepts(&with(source));
    }
    for (source, message) in [
        ("def f(b: bool) -> Show = if b: A(n = 1) else: B(v = [])", "All values that this function gives need the same type"),
        ("def f(b: bool) -> Show =\n    if b: return A(n = 1)\n    B(v = [])", "The result can be `A | B`, or `dyn Show` if others can add more"),
        ("def f() -> Show = 1", "`i32` does not implement `Show`"),
        ("def f() -> Show = panic(\"\")", "nothing here says which type with `Show` this is"),
        // Nobody else knows more.
        ("def f() -> Show = A(n = 1)\ndef g() -> i32 = f().n", "`Show of f` has no field `n`"),
        ("def f() -> Show = A(n = 1)\ndef g() -> A = f()", "Nothing else is known about what `f` gives"),
        ("def f() -> Show = A(n = 1)\ndef g() -> () = f().mut.grow()", "grow"),
        ("def f(b: bool) -> Iterate[i32] = if b: range(0, 1) else: [1].items()", "The result can be `Range | Items[Vec[i32], i32]`, or `dyn Iterate[i32]`"),
        ("def f(b: bool) -> Iterate[i32] = if b: range(0, 1).filter(fn(x) => x > 1) else: [1].items().filter(fn(x) => x > 1)", "There are functions in them, which have types that nobody can write. Use `dyn Iterate[i32]`, or write `.dyn` after the functions"),
        ("def a() -> Show = A(n = 1)\ndef f(b: bool) -> Show = if b: a() else: A(n = 1)", "If the other function says which type it gives"),
        ("def f() -> Show = A(n = 1)\ndef g() -> Show = A(n = 1)\ndef h() -> i32 = [f(), g()].len()", "Each function gives a type of its own"),
        // It moves, also if it could be copied.
        ("def f() -> Show = A(n = 1)\ndef g() -> () =\n    let a = f()\n    let b = Some(a.give)\n    print(a.show())", "`a` is used after it was moved"),
        ("def f(x: B) -> Show = x", "`x` is only borrowed here"),
        // What it borrows is not forgotten.
        ("def f(v: Vec[i32]) -> Iterate[i32] = v.items().map(fn(x) => x + v[0])\ndef g(v: mut Vec[i32]) -> () =\n    let it = f(v)\n    v.mut.push(1)\n    for x in it.give: print(x)", "`v` cannot be changed while it is borrowed"),
        ("def f() -> Iterate[i32] =\n    let v = [1]\n    v.items().map(fn(x) => x + v[0])", "borrows from `v`"),
        ("def f(v: mut Vec[A]) -> Iterate[ref A] = v.items()", "`f` cannot give something that borrows from `v`"),
        // Types without an end
        ("def f() -> Show = f()", "would contain itself"),
        ("def type W for T: type = {x: T}\ndef (Show & W[T]).show(self: W[T]) -> String for T: Show = self.x.show()\ndef f() -> Show = W(x = g())\ndef g() -> Show = W(x = f())", "the type that `f` gives would contain itself"),
        // A part of the result
        ("def f() -> Option[Show] = None", "nothing here says which type with `Show` this is"),
        ("def f(b: bool) -> Option[Show] = if b: Some(A(n = 1)) else: Some(B(v = []))", "This part can be `A | B`, or `dyn Show` if others can add more"),
        ("def f(v: Vec[i32]) -> Option[Iterate[i32]] = Some(v.items())\ndef g(v: mut Vec[i32]) -> () =\n    let it = f(v)\n    v.mut.push(1)\n    let _ = it", "`v` cannot be changed while it is borrowed"),
        ("def f() -> Option[Show] = f()", "would contain itself"),
        // Not where somebody else says the type
        ("def f(x: A) -> ref[x] Show = x", "always a value of its own"),
        ("def trait Make for T: type = {make: (T) -> A}\ndef (Make & B).make(self: B) -> Show = A(n = 1)", "has the type that its trait says"),
        ("def f(*values: T) -> Show for T: tuple Show = A(n = 1)", "any number of arguments"),
        ("def test \"a\" -> Show = A(n = 1)", "a test gives nothing, or a `Result`"),
    ] {
        rejects(&with(source), message);
    }
}

#[test]
fn a_method_of_a_trait_can_hide_its_result() {
    let with = |code: &str| format!("def trait Lines for T: type = {{lines: (T) -> Iterate[String]}}\ndef trait Grow for T: type = {{grow: (mut T) -> ()}}\ndef type Bag without copy = {{items: Vec[String]}}\ndef (Lines & Bag).lines(self: Bag) -> Iterate[String] = self.items.items().map(fn(x) => x + \"!\")\ndef (Grow & Bag).grow(self: mut Bag) -> () = self.items = []\n{}", code);
    for source in [
        "def f(x: Lines) -> () = for line in x.lines(): print(line)\ndef g(b: Bag) -> () = f(b)",
        "def f(x: T) -> i32 for T: Lines = x.lines().count()\ndef g(b: Bag) -> i32 = f(b) + b.lines().count()",
        // A type with a name, and a generator
        "def type One without copy = {n: i32}\ndef (Iterate[String] & One).next(self: mut One) -> Option[String] = None\ndef (Lines & i32).lines(self: i32) -> One = {n = self}\ndef f() -> i32 = 1.lines().n",
        "def (Lines & i32).lines(self: i32) -> Iterate[String] = yield self.toString()",
        "def type W for T: type = {x: T}\ndef (Lines & W[T]).lines(self: W[T]) -> Iterate[String] for T: Lines = self.x.lines()\ndef f(b: Bag) -> i32 = W(x = W(x = b.share)).lines().count()",
        "def type W for T: type = {x: T}\nopen Lines & W[T] for T: Lines\ndef lines(self: W[T]) -> Iterate[String] = self.x.lines()\nclose Lines & W[T]",
        "def f() -> Lines = Bag(items = [])\ndef g() -> i32 = f().lines().count()",
        "def f(a: Lines, b: Lines) -> Iterate[(String, String)] = a.lines().zip(b.lines())",
        // Nothing borrows here any more.
        "def f(x: mut T) -> () for T: Lines & Grow =\n    let all = collect(x.lines())\n    x.mut.grow()\n    print(all)",
        "def trait Make for T: type = {make: (T) -> (i32) -> i32}\ndef (Make & i32).make(self: i32) -> (i32) -> i32 = fn(x) => x + self\ndef f(x: Make) -> Vec[i32] = [1].map(x.make())",
        "def trait Rows for T: type = {rows: (T) -> Iterate[Iterate[i32]]}\ndef (Rows & i32).rows(self: i32) -> Iterate[Iterate[i32]] = range(0, self).map(fn(x) => range(0, x).filter(fn(y) => y > 1))",
        "def f() -> Iterate[Iterate[i32]] = range(0, 3).map(fn(x) => range(0, x))",
        // What is already the same for all needs nothing else.
        "def trait Node for T: type = {next: (T) -> Option[dyn Node]}\ndef f(x: dyn Node) -> () = ()",
    ] {
        accepts(&with(source));
    }
    for (source, message) in [
        // Generic code knows that it can be borrowed.
        ("def f(x: mut T) -> () for T: Lines & Grow =\n    let it = x.lines()\n    x.mut.grow()\n    for line in it.give: print(line)", "`x` cannot be changed while it is borrowed"),
        ("def f(x: mut T) -> () for T: Lines & Grow =\n    let it = Some(x.lines())\n    x.mut.grow()\n    let _ = it", "`x` cannot be changed while it is borrowed"),
        ("def f(b: mut Bag) -> () =\n    let it = b.lines()\n    b.mut.grow()\n    for line in it.give: print(line)", "`b` cannot be changed while it is borrowed"),
        ("def f(x: given T) -> Iterate[String] for T: Lines = x.lines()", "this borrows from `x`, which ends with the function"),
        ("def f(x: T) -> Iterate[String] for T: Lines =\n    let own = x.share\n    own.lines()", "this borrows from `own`, which ends with the function"),
        // It has to be what the trait says.
        ("def (Lines & i32).lines(self: i32) -> bool = true", "`bool` does not implement `Iterate[String]` (needed by `Lines`)"),
        ("def (Lines & i32).lines(self: i32) -> Iterate[i32] = range(0, 1)", "does not implement `Iterate[String]`, only `Iterate[i32]`"),
        ("def trait Load for T: type = {load: (T) -> Result[Iterate[i32], String]}\ndef (Load & i32).load(self: i32) -> i32 = 1", "`load` must have the type `(i32) -> Result[Iterate[i32], String]`"),
        ("def (Lines & Bag).lines(self: given Bag) -> Iterate[String] = yield \"\"", "already defined"),
        ("open Lines & Bag\ndef lines(self: Bag) -> Iterate[String] = yield \"\"\nclose Lines & Bag", "already defined"),
        ("def f(x: Lines) -> () = ()\ndef g() -> () = f(Some(1))", "`Option[i32]` does not implement `Lines`"),
        // Two types are never the same.
        ("def f(a: Lines, b: Lines) -> i32 = [a.lines(), b.lines()].len()", "expected"),
        // Nobody knows which type it is there.
        ("def f(x: dyn Lines) -> () = ()", "there is no `dyn Lines`, because `lines` gives another type for each implementation"),
        ("def f(x: Lines) -> () = ()\ndef (Lines & i32).lines(self: i32) -> Iterate[String] = yield \"\"\ndef g(x: i32 | Bag) -> () = f(x)", "Use a `match`, and call this in each arm"),
        ("def type Holder = {x: Lines}", "`Lines` is a trait, and cannot be a type here"),
        ("def Lines.lines(self: T) -> Iterate[String] for T: type = yield \"\"", "gives another type for each implementation, and a trait cannot offer such a method yet"),
        // Types without an end
        ("def type Tree without copy = {kids: Vec[Tree]}\ndef (Lines & Tree).lines(self: Tree) -> Iterate[String] =\n    for kid in self.kids:\n        for x in kid.lines(): yield x", "would contain itself"),
        ("def through(x: Lines) -> Iterate[String] = x.lines().map(fn(x) => x)\ndef (Lines & i32).lines(self: i32) -> Iterate[String] = through(self)", "would contain itself"),
    ] {
        rejects(&with(source), message);
    }
}

#[test]
fn what_a_method_hides_can_depend_on_the_call() {
    let with = |code: &str| format!("def trait Seq for S: type, T: type = {{all: (S) -> Iterate[T], map: (S, (T) -> U) -> Iterate[U] for U: type, grow: (mut S) -> ()}}\ndef type Bag without copy = {{items: Vec[i32]}}\ndef (Seq[i32] & Bag).all(self: Bag) -> Iterate[i32] = self.items.items()\ndef (Seq[i32] & Bag).map(self: Bag, f: (i32) -> U) -> Iterate[U] for U: type = self.items.items().map(f)\ndef (Seq[i32] & Bag).grow(self: mut Bag) -> () = self.items.mut.push(1)\n{}", code);
    for source in [
        "def f(s: Seq[i32]) -> (Vec[String], Vec[bool]) = (collect(s.map(fn(x) => x.toString())), collect(s.map(fn(x) => x > 1)))\ndef g(b: Bag) -> i32 = collect(b.map(fn(x) => (x, x))).len()",
        "def f(s: T, by: i32) -> Iterate[i32] for T: Seq[i32] = s.map(fn(x) => x * by).filter(fn(x) => x > 1)",
        "def type W for T: type = {x: T}\nopen Seq[i32] & W[T] for T: Seq[i32]\ndef all(self: W[T]) -> Iterate[i32] = self.x.all()\ndef map(self: W[T], f: (i32) -> U) -> Iterate[U] for U: type = self.x.map(f)\ndef grow(self: mut W[T]) -> () = self.x.mut.grow()\nclose Seq[i32] & W[T]",
        // Such a trait is a bound everywhere.
        "def type Holder for T: Seq[i32] = {x: T}\ndef f(h: Holder[Bag]) -> i32 = h.x.all().count()",
        "def trait More for T: Seq[i32] = {more: (T) -> i32}\ndef f(x: More) -> i32 = x.all().count() + x.more()",
        "def f(b: Bag & Seq[i32]) -> i32 = b.all().count()",
        "def trait Offers for T: type = {it: (T) -> Iterate[i32], twice: (T) -> i32}\ndef Offers.twice(self: T) -> i32 for T: type = self.it().count() * 2\ndef (Offers & Bag).it(self: Bag) -> Iterate[i32] = self.items.items()\ndef Offers & Bag\ndef f(b: Bag) -> i32 = b.twice()",
        // Each kid is a `Node` too.
        "def trait Node for T: type = {kids: (T) -> Iterate[Node]}\ndef type Dir without copy = {dirs: Vec[Dir]}\ndef (Node & Dir).kids(self: Dir) -> Iterate[Dir] = self.dirs.items().shared()\ndef count(n: Node) -> i32 = n.kids().map(fn(k) => count(k)).fold(1, fn(a, b) => a + b)",
        "def trait Make for T: type = {make: (T, U) -> (i32) -> U for U: type}\ndef (Make & i32).make(self: i32, x: U) -> (i32) -> U for U: type = fn(_) => x.share\ndef f(m: Make) -> Vec[bool] = [1].map(m.make(true))",
        // A type with a name can say what the inner one is.
        "def trait Rows for T: type = {rows: (T) -> Iterate[Iterate[i32]]}\ndef type Two without copy = {n: i32}\ndef (Iterate[Range] & Two).next(self: mut Two) -> Option[Range] = None\ndef (Rows & i32).rows(self: i32) -> Two = {n = 1}",
    ] {
        accepts(&with(source));
    }
    for (source, message) in [
        ("def f(s: mut T) -> () for T: Seq[i32] =\n    let it = s.map(fn(x) => x + 1)\n    s.mut.grow()\n    for x in it.give: print(x)", "`s` cannot be changed while it is borrowed"),
        ("def f(s: Seq[i32], v: mut Vec[i32]) -> () =\n    let it = s.map(fn(x) => x + v.len())\n    v.mut.push(1)\n    for x in it.give: print(x)", "`v` cannot be changed while it is borrowed"),
        ("def f(s: given Seq[i32]) -> Iterate[i32] = s.map(fn(x) => x + 1)", "this borrows from `s`, which ends with the function"),
        ("def f(s: Seq[i32]) -> i32 = [s.map(fn(x) => x), s.map(fn(x) => x)].len()", "Each function has a type of its own"),
        ("def f(s: Seq[i32]) -> i32 = [s.map(fn(x) => x), s.all()].len()", "expected"),
        ("def trait Map2 for S: type = {map2: (S, (i32) -> U) -> Iterate[U] for U: type}\ndef (Map2 & i32).map2(self: i32, f: (i32) -> U) -> Iterate[i32] for U: type = range(0, self)", "does not implement `Iterate[U]`, only `Iterate[i32]`"),
        // Each call leads to the other, for other types.
        ("def through(s: Seq[i32]) -> Iterate[i32] = s.map(fn(x) => x)\ndef type X = {n: i32}\ndef (Seq[i32] & X).all(self: X) -> Iterate[i32] = range(0, 1)\ndef (Seq[i32] & X).map(self: X, f: (i32) -> U) -> Iterate[U] for U: type = through(self).map(f)\ndef (Seq[i32] & X).grow(self: mut X) -> () = ()", "the type that `map` gives would contain itself"),
        ("def trait Nums for T: type = {nums: (T) -> Iterate[i32]}\ndef type W for T: type = {x: T}\ndef (Nums & W[T]).nums(self: W[T]) -> Iterate[i32] for T: Nums = W(x = W(x = self.x.share)).nums()", "the type that `nums` gives would contain itself"),
    ] {
        rejects(&with(source), message);
    }
}

#[test]
fn what_a_function_lends_to_another_stays_borrowed() {
    let with = |code: &str| format!("def type Tree without copy = {{name: String, kids: Vec[Tree]}}\ndef type Box without copy = {{tree: Tree}}\ndef look(self: Box, f: (ref Tree) -> U) -> U for U: type = f(self.tree)\ndef trait Look for T: type = {{see: (T, (ref Tree) -> U) -> U for U: type, grow: (mut T) -> ()}}\ndef (Look & Box).see(self: Box, f: (ref Tree) -> U) -> U for U: type = f(self.tree)\ndef (Look & Box).grow(self: mut Box) -> () = self.tree.name = \"\"\n{}", code);
    for (source, message) in [
        ("def f(b: mut Box) -> () =\n    let t = look(b, fn(t) => t)\n    b.tree.name = \"\"\n    print(t.name)", "`b.tree.name` cannot be changed while it is borrowed"),
        ("def f(b: mut Box) -> () =\n    for k in look(b, fn(t) => t.kids.items()).give: b.tree.kids.mut.push(k.share)", "`b.tree.kids` cannot be changed while it is borrowed"),
        ("def f(b: given Box) -> () =\n    let t = look(b, fn(t) => Some(t))\n    let _ = b.give\n    let _ = t", "`b` cannot be moved while it is borrowed"),
        ("def f(b: mut Box) -> () =\n    let t = b.see(fn(t) => t)\n    b.mut.grow()\n    print(t.name)", "`b` cannot be changed while it is borrowed"),
        ("def f(b: mut T) -> () for T: Look =\n    let t = b.see(fn(t) => t)\n    b.mut.grow()\n    print(t.name)", "`b` cannot be changed while it is borrowed"),
    ] {
        rejects(&with(source), message);
    }
    for source in [
        // These have nothing of it.
        "def f(b: mut Box) -> () =\n    let n = look(b, fn(t) => t.kids.len())\n    b.tree.name = \"\"\n    print(n)",
        "def f(b: mut T) -> () for T: Look =\n    let t = b.see(fn(t) => t.share)\n    b.mut.grow()\n    print(t.name)",
        "def f(b: mut Box) -> () =\n    print(look(b, fn(t) => t).name)\n    b.tree.name = \"\"",
    ] {
        accepts(&with(source));
    }
}

#[test]
fn a_type_parameter_can_stand_for_a_reference() {
    let with = |code: &str| format!("def trait Lent for T: type, I: type = {{lent: (ref T) -> I, grow: (mut T) -> ()}}\ndef trait Walk for T: type, Item: type = {{all: (T) -> Iterate[Item], change: (mut T) -> ()}}\ndef trait Plain for T: type, I: type = {{plain: (T) -> I, more: (mut T) -> ()}}\n{}", code);
    for (source, message) in [
        ("def f(x: mut T) -> () for T: Lent[I], I: Iterate[String] =\n    let it = x.lent()\n    x.mut.grow()\n    for s in it.give: print(s)", "`x` cannot be changed while it is borrowed"),
        // Also what comes out of it
        ("def f(x: mut T) -> () for T: Lent[I], I: Iterate[S], S: ToString =\n    let first = x.lent().first()\n    x.mut.grow()\n    if let Some(s) = first: print(s)", "`x` cannot be changed while it is borrowed"),
        ("def f(x: mut T) -> () for T: Walk[S], S: ToString =\n    let first = x.all().first()\n    x.mut.change()\n    if let Some(s) = first: print(s)", "`x` cannot be changed while it is borrowed"),
        // For all of an implementation
        ("def type W for T: type = {x: T}\nopen Plain[i32] & W[T] for T: Lent[I], I: Iterate[String]\ndef plain(self: W[T]) -> i32 = self.x.lent().count()\ndef more(self: mut W[T]) -> () =\n    let it = self.x.lent()\n    self.x.mut.grow()\n    print(it.give.count())", "`self.x` cannot be changed while it is borrowed"),
        ("def f(x: mut T) -> Vec[S] for T: Walk[S], S: type = collect(x.all())", "`S` can be a reference, such as one to an item"),
        ("def f(x: given T) -> I for T: Lent[I], I: type = x.lent()", "this borrows from `x`, which ends with the function"),
    ] {
        rejects(&with(source), message);
    }
    for source in [
        "def f(x: T) -> I for T: Lent[I], I: type = x.lent()",
        "def f(x: mut T) -> i32 for T: Lent[I], I: Iterate[String] =\n    let n = x.lent().count()\n    x.mut.grow()\n    n",
        "def f(x: mut T) -> Vec[String] for T: Walk[String] =\n    let all = collect(x.all())\n    x.mut.change()\n    all",
        // The trait says that this has nothing of the value itself.
        "def f(x: mut T) -> I for T: Plain[I], I: type =\n    let y = x.plain()\n    x.mut.more()\n    y",
        "def f(x: mut T) -> Option[S] for T: Iterate[S], S: type =\n    let y = x.mut.next()\n    let _ = x.mut.next()\n    y",
    ] {
        accepts(&with(source));
    }
}

#[test]
fn a_pattern_at_the_end_is_no_value() {
    rejects("def f(x: (i32, i32)) -> String =\n    let (n, _) = x", "expected a value of type `String` at the end of this block");
    rejects("def f(x: Option[i32]) -> String =\n    let Some(n) = x else: return \"\"", "expected a value of type `String` at the end of this block");
    rejects("def f(x: {a: i32}) -> i32 =\n    let {b} = x", "no field `b`");
    accepts("def f(x: (i32, i32)) -> () =\n    let (n, _) = x");
}

#[test]
fn a_method_of_a_trait_can_have_type_parameters() {
    let with = |code: &str| format!("def trait Put for T: type = {{put: (T, U) -> U for U: type, name: (T) -> String}}\ndef type A = {{n: i32}}\ndef (Put & A).put(self: A, x: U) -> U for U: type = x.share\ndef (Put & A).name(self: A) -> String = \"\"\n{}", code);
    for source in [
        "def f(p: Put) -> (i32, String) = (p.put(1), p.put(\"a\"))\ndef g() -> (i32, String) = f(A(n = 1))",
        "def f(a: A) -> Vec[i32] = a.put([1])",
        // The expected type can say it.
        "def trait Make for T: type = {make: (T) -> Vec[U] for U: type}\ndef (Make & A).make(self: A) -> Vec[U] for U: type = []\ndef f(m: Make) -> i32 =\n    let v: Vec[String] = m.make()\n    v.len()",
        // The implementation has others, in any order
        "def type W for T: type = {x: T}\ndef (Put & W[T]).put(self: W[T], x: V) -> V for V: type, T: Put = self.x.put(x)\ndef (Put & W[T]).name(self: W[T]) -> String for T: Put = self.x.name()\ndef f() -> bool = W(x = W(x = A(n = 1))).put(true)",
        "def type W for T: type = {x: T}\nopen Put & W[T] for T: Put\ndef put(self: W[T], x: U) -> U for U: type = self.x.put(x)\ndef name(self: W[T]) -> String = \"\"\nclose Put & W[T]",
        "def f(x: A | i32) -> bool = x.put(true)\ndef (Put & i32).put(self: i32, x: U) -> U for U: type = x.share\ndef (Put & i32).name(self: i32) -> String = \"\"",
        "def trait Go for T: type = {go: (T, (i32) -> U) -> U for U: type, each: (T, mut (i32) -> ()) -> (), all: (T, Iterate[i32]) -> i32}\ndef (Go & A).go(self: A, f: (i32) -> U) -> U for U: type = f(self.n)\ndef (Go & A).each(self: A, f: mut (i32) -> ()) -> () = f(self.n)\ndef (Go & A).all(self: A, it: Iterate[i32]) -> i32 = it.share.count()\ndef f(g: Go) -> String =\n    let n = 0\n    g.each(fn(x) => n += x)\n    g.go(fn(x) => x.toString()) + g.all(range(0, n)).toString()",
        // The same one as written in the trait, and one that asks for less
        "def trait All for T: type = {all: (T, Iterate[i32]) -> i32}\ndef (All & A).all(self: A, it: I) -> i32 for I: Iterate[i32] = it.share.count()",
        "def trait Less for T: type = {less: (T, U) -> String for U: ToString & Equal}\ndef (Less & A).less(self: A, x: U) -> String for U: ToString = x.toString()",
        "def trait Size for T: type = {size: (T, Array[i32, N]) -> i32 for N: size}\ndef (Size & A).size(self: A, a: Array[i32, M]) -> i32 for M: size = M\ndef f(s: Size) -> i32 = s.size([1, 2])",
        // Next to one whose result is only known by a trait
        "def trait Both for T: type = {put: (T, U) -> (T, U) for U: type, all: (T) -> Iterate[i32]}\ndef (Both & A).put(self: A, x: U) -> (A, U) for U: type = (self, x.share)\ndef (Both & A).all(self: A) -> Iterate[i32] = range(0, self.n).filter(fn(x) => x > 1)\ndef f(b: T) -> (T, i32) for T: Both = b.put(b.all().count())",
        // A comma can also come before the next member.
        "def trait Two for T: type = {a: (T, U, V) -> U for U: type, V: Equal, b: (T) -> i32}\ndef f(t: Two) -> i32 = t.a(1, \"\") + t.b()",
    ] {
        accepts(&with(source));
    }
    for (source, message) in [
        // Nothing else is known about the type.
        ("def type B = {n: i32}\ndef (Put & B).put(self: B, x: U) -> U for U: type = x.nothing()\ndef (Put & B).name(self: B) -> String = \"\"", "`U` has no method `nothing`"),
        ("def type B = {n: i32}\ndef (Put & B).put(self: B, x: U) -> U for U: type = x\ndef (Put & B).name(self: B) -> String = \"\"", "`x` is only borrowed here"),
        ("def type B = {n: i32}\ndef (Put & B).put(self: B, x: U) -> U for U: ToString = x.share\ndef (Put & B).name(self: B) -> String = \"\"", "`put` asks for more than the trait: `U` does not implement `ToString`"),
        ("def type B = {n: i32}\ndef (Put & B).put(self: B, x: i32) -> i32 = x\ndef (Put & B).name(self: B) -> String = \"\"", "`put` is for any `U` in the trait, and has to be that here too"),
        ("def type B = {n: i32}\ndef (Put & B).put(self: B, x: U) -> U for U: type = x.share\ndef (Put & B).name(self: B, x: U) -> String for U: type = \"\"", "the trait does not say that `name` is for more than one type"),
        ("def type B = {n: i32}\ndef (Put & B).put(self: B, x: U, y: V) -> U for U: type, V: type = x.share\ndef (Put & B).name(self: B) -> String = \"\"", "`put` has 2 type parameters of its own, but 1 in the trait"),
        ("def type B = {n: i32}\ndef (Put & B).put(self: B, x: U) -> i32 for U: type = 1\ndef (Put & B).name(self: B) -> String = \"\"", "`put` must have the type `(B, U) -> U`"),
        ("def trait Shown for T: type = {shown: (T, U) -> String for U: ToString}\ndef type B = {n: i32}\ndef f(s: Shown) -> String = s.shown(B(n = 1))", "`B` does not implement `ToString`"),
        ("def trait Shown for T: type = {shown: (T, U) -> String for U: ToString}\ndef (Shown & A).shown(self: A, x: U) -> String for U: ToString = x.toString()\ndef type B = {n: i32}\ndef f(a: A) -> String = a.shown(B(n = 1))", "`B` does not implement `ToString`"),
        ("def trait Make for T: type = {make: (T) -> Vec[U] for U: type}\ndef f(m: Make) -> i32 = m.make().len()", "cannot tell what `U` of `make` is here"),
        ("def f(p: dyn Put) -> () = ()", "there is no `dyn Put`, because `put` is for any type that the call says"),
        ("def Put.put(self: T, x: U) -> U for T: type, U: type = x.share", "a trait cannot offer such a method yet"),
        ("def trait D for T: type = {d: (T, U) -> U for T: type, U: type}", "type parameter `T` is repeated"),
        ("def trait One for T: type = {one: (T, U, Iterate[i32]) -> U for U: ToString}\ndef f(p: One) -> () = ()\ndef g() -> () = f(A(n = 1))", "Write `def (One & A).one(a: A, b: U, c: Iterate[i32]) -> U for U: ToString = ...`"),
    ] {
        rejects(&with(source), message);
    }
}

#[test]
fn one_of_several_types_has_their_traits() {
    let with = |code: &str| format!("def trait Grow for T: type = {{grow: (mut T) -> ()}}\ndef trait Turn for T: type, To: type = {{turn: (given T) -> To}}\ndef type A = {{n: i32}}\ndef type B without copy = {{v: Vec[i32]}}\ndef type C = {{c: i32}}\ndef (Grow & A).grow(self: mut A) -> () = self.n += 1\ndef (Grow & B).grow(self: mut B) -> () = self.v.mut.push(1)\ndef (Turn[i32] & A).turn(self: given A) -> i32 = 1\ndef (Turn[String] & A).turn(self: given A) -> String = \"\"\ndef (Turn[String] & B).turn(self: given B) -> String = \"\"\ndef (Turn[i32] & C).turn(self: given C) -> i32 = 1\n{}", code);
    for source in [
        // Also if a method changes the value, or takes it over
        "def f(x: mut A | B) -> () = x.mut.grow()",
        "def f(x: mut Grow) -> () = x.mut.grow()\ndef g(x: mut A | B) -> () = f(x.mut)",
        "def f(x: given A | B) -> dyn Grow = x.dyn",
        // `B` says which one of `A` is meant, in any order.
        "def f(x: given A | B) -> String = x.give.turn()",
        "def type Z without copy = {v: Vec[i32]}\ndef (Turn[String] & Z).turn(self: given Z) -> String = \"\"\ndef f(x: given A | Z) -> String =\n    let y = x.give.turn()\n    y",
        "def f(x: given A | C) -> i32 = x.give.turn()",
        "def f(x: given Filtered[Range, i32, dyn (i32) -> bool] | Mapped[Range, i32, i32, dyn (i32) -> i32]) -> i32 =\n    let sum = 0\n    for y in x.share: sum += y\n    sum + x.give.map(fn(y) => y + 1).count()",
    ] {
        accepts(&with(source));
    }
    for (source, message) in [
        ("def f(x: A | B) -> () = x.mut.grow()", "`x` can only be read here"),
        ("def f(x: mut A | C) -> () = x.mut.grow()", "`A | C` has no method `grow`"),
        // They need the same arguments.
        ("def f(x: given B | C) -> String = x.give.turn()", "`B | C` has no method `turn`"),
        ("def f(x: given A | B) -> i32 = x.give.turn()", "expected `i32`, found `String`"),
        ("def f(x: given Filtered[Range, i32, dyn (i32) -> bool] | Mapped[Range, i32, i64, dyn (i32) -> i64]) -> () =\n    for y in x.give: print(y)", "cannot loop over"),
        ("def f(x: A | B) -> String = x.turn()", "`x` is only borrowed here"),
        // Two values can have different types.
        ("def f(x: i32 | String) -> bool = x == x", "`==` cannot be applied"),
        ("def f(v: mut Vec[i32]) -> () =\n    let x: Items[Vec[i32], i32] | Filtered[Range, i32, dyn (i32) -> bool] = v.items()\n    v.mut.push(1)\n    for y in x.give: print(y)", "`v` cannot be changed while it is borrowed"),
    ] {
        rejects(&with(source), message);
    }
}
