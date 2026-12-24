# Moves inside of results, patterns for literals, and `if` and `match` as values
def type Tree = {n: i32, kids: Vec[Tree]}
def type Pair = {items: Vec[i32], other: Vec[i32]}
def type Age = i32
def type Loud = {name: String, cleanup: Cleanup}
def loud(name: String) -> Loud = {name = name, cleanup = onRelease(fn() => print("  clean " + name))}

# In the parts of a result, variables move by themselves
def built(n: i32) -> Result[(Vec[i32], i32), String] =
    let rows: given Vec[i32] = []
    for i in range(0, n): rows.mut.push(i)
    if n == 9: return Err("nine")
    # The length is taken before the move
    Ok((rows, n))
def counted(rows: given Vec[i32]) -> (i32, Vec[i32]) = (rows.len(), rows)
def parts(p: given Pair) -> Pair = {items = p.other, other = p.items}
def nested(a: given Vec[i32], b: given Tree) -> Option[(Vec[Vec[i32]], Result[Tree, i32])] = Some(([a, [1]], Ok(b)))
def either(flag: bool, a: given Vec[i32]) -> Option[Vec[i32]] =
    if flag: Some(a)
    else: None
def guarded(flag: bool) -> Option[Loud] =
    let l = loud("moved")
    let other = loud("other")
    if flag: Some(l)
    else: None

def name_of(n: i32) -> String = match n:
    | 0 => "none"
    | 1 => "one"
    | -1 => "minus one"
    | 1000000 => "many"
    | n => "n" + n.toString()
def answer(text: String) -> Option[bool] = match text.trim():
    | "yes" => Some(true)
    | "no" => Some(false)
    | "" => None
    | "\"quoted\"\n" => Some(true)
    | _ => None
def both_(a: bool, b: Option[bool]) -> i32 = match (a, b):
    | (true, Some(true)) => 1
    | (false, Some(x)) => if x: 2 else: 3
    | (_, None) => 4
    | (true, Some(false)) => 5
def kind(c: char) -> i32 = match c:
    | 'a' => 1
    | 'ö' => 2
    | _ => 3
def age(a: Age) -> String = match a:
    | 18 => "just"
    | _ => "other"
def mixed(x: i32 | String | bool) -> String = match x:
    | 1 => "the number"
    | "1" => "the text"
    | true => "yes"
    | rest => rest.toString()
def sizes(x: u8, y: i64) -> i32 = match (x, y):
    | (255, -9223372036854775808) => 1
    | (0, 9223372036854775807) => 2
    | _ => 3
def grow(x: mut Option[i32]) -> () = match x.mut:
    | Some(0) => ()
    | Some(n) => n = n * 2
    | None => ()

def add(a: i32, b: i32, c: i32) -> i32 = a * 100 + b * 10 + c
def show(v: Vec[i32]) -> String = v.toString()
def values(n: i32) -> Result[i32, String] =
    # Also in the middle of an expression, and with a `?` or `return` in it
    let x = 1 + (if n > 5: n else: 0) * 2
    let y = add(1, if n == 7: return Err("seven") else: 2, match n:
        | 3 => Err("three")?
        | _ => 3)
    Ok(x + y)
def order() -> i32 =
    let x = 1
    # The first argument is what `x` was before
    add(x, match x:
        | _ =>
            x = 5
            x, x)

def main() -> () =
    print((built(3), built(9)))
    print((counted([1, 2]), parts(Pair(items = [1], other = [2, 3])).items))
    match nested([5], {n = 1, kids = []}):
    | Some((v, Ok(t))) => print((v.share, t.n))
    | _ => print("?")
    print((either(true, [1]), either(false, [1])))
    match guarded(true):
    | Some(l) => print("got " + l.name)
    | None => ()
    print(guarded(false).isNone())
    print([0, 1, -1, 1000000, 7].map(fn(n) => name_of(n)))
    print(["yes", " no ", "", "\"quoted\"", "x"].map(fn(t) => answer(t)))
    print([both_(true, Some(true)), both_(false, Some(true)), both_(false, Some(false)), both_(true, None), both_(true, Some(false))])
    print((kind('a'), kind('ö'), kind('b')))
    print((age(18), age(3)))
    let all: Vec[i32 | String | bool] = [1, "1", true, 2, "2", false]
    print(all.map(fn(x) => mixed(x)))
    print((sizes(255, -9223372036854775808), sizes(0, 9223372036854775807), sizes(1, 1)))
    let o: given Option[i32] = Some(4)
    grow(o.mut)
    print(o)
    print([values(1), values(6), values(7), values(3)])
    let v: given Vec[i32] = [1, 2]
    print(show(if v.len() > 1: v else: [0]) + (if v.isEmpty(): "" else: "!"))
    let list = [if v.len() == 2: "two" else: "?", match v.first():
        | Some(1) => "starts with 1"
        | _ => "other"]
    print(list)
    print(order())
