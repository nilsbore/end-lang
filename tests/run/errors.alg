# `?` returns from the function if something failed, also in the middle of an expression
# exit: 1
# stderr: error: line 3: not a number
def type NotFound = {path: String, message: String}
def type BadNumber = {line: i32, message: String}
def type Tree = {n: i32, kids: Vec[Tree]}
def type Loud = {name: String, cleanup: Cleanup}
def loud(name: String) -> Loud = {name = name, cleanup = onRelease(fn() => print("  clean " + name))}

def load(ok: bool) -> Result[String, NotFound] =
    if ok: Ok("12") else: Err({path = "a.txt", message = "nothing at a.txt"})
def number(text: String) -> Result[i32, BadNumber] =
    match text.toInt():
    | Some(n) => Ok(i32(n))
    | None => Err({line = 3, message = "not a number"})
# Both errors become what the function promises, which is what they have in common
def both_of(ok: bool, more: String) -> Result[i32, {message: String}] =
    Ok(number(load(ok)?)? + number(more)?)

def tree(n: i32) -> Result[Tree, String] =
    if n > 3: return Err("too big: " + n.toString())
    Ok({n = n, kids = [{n = n, kids = []}]})
def add(a: given Tree, b: Tree, c: given Tree) -> i32 = a.n + b.n + c.n + a.kids.len()
# The values that are there already are released when a later one fails
def middle(a: i32, b: i32, c: i32) -> Result[i32, String] =
    let own = tree(1)?
    let list = [tree(a)?, own.share, tree(b)?]
    Ok(add(tree(a)?, own, tree(c)?) + list.len())

def first_len(v: Vec[String]) -> Option[i32] = Some(v.first()?.len())
def in_loop(v: Vec[String]) -> Result[i32, BadNumber] =
    let sum = 0
    for x in v:
        let guard = loud(x)
        sum = sum + number(x)?
    Ok(sum)
def in_closure(v: Vec[String]) -> Vec[Result[i32, BadNumber]] = v.map(fn(x) => Ok(number(x)? * 2))
def changes(r: Result[i32, String]) -> Result[i32, String] =
    let v: given Vec[i32] = [1]
    v.mut.push(r.share?)
    v[0] = r.share? + 1
    Ok(v[0] + v.len())
def helpers() -> Result[i32, String] =
    let a = "7".toInt().okOr("none")?
    let b = number("x").or(5)
    let c = number("8").ok().or(0)
    let d = number("y").mapErr(fn(e) => e.message + "!")
    print((a, b, c))
    print((number("4").map(fn(x) => x * 2).or(0), number("z").isErr()))
    d
def main() -> Result[(), {message: String}] =
    print([both_of(true, "3").or(0), both_of(true, "4").or(0)])
    match both_of(false, "3"):
    | Ok(n) => print(n)
    | Err(e) => print(e.message)
    for (a, b, c) in [(1, 2, 3), (4, 1, 1), (1, 5, 1), (1, 1, 6)]: print(middle(a, b, c))
    print((first_len(["abc"]), first_len([])))
    print(in_loop(["1", "2"]).or(-1))
    print(in_loop(["1", "x", "2"]).or(-1))
    print(in_closure(["1", "b"]).map(fn(r) => r.or(-1)))
    print((changes(Ok(5)), changes(Err("no"))))
    print(helpers())
    let last = loud("main")
    number("q").mapErr(fn(e) => {message = "line " + e.line.toString() + ": " + e.message})?
    print("not reached")
    Ok(())
