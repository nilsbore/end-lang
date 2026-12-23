# `A | B` is a value of one of these types
def type NotFound = {path: String, message: String}
def type BadNumber = {line: i32, message: String}
def type Timeout = {seconds: f64, message: String, tries: Vec[i32]}
def type Person = {name: String}
def type Employee = Person^{salary: i32}
def type Tree = {n: i32, kids: Vec[Tree]}
def type Loud = {name: String, cleanup: Cleanup}
def loud(name: String) -> Loud = {name = name, cleanup = onRelease(fn() => print("  clean " + name))}
def type ReadError = NotFound | BadNumber
def type AnyError = ReadError | Timeout
def type Item = {what: String | i32, more: Option[Tree | String]}

def load(n: i32) -> Result[String, NotFound] =
    if n > 0: Ok(n.toString()) else: Err({path = "a", message = "no a"})
def number(text: String) -> Result[i32, BadNumber] =
    if text == "3": Err({line = 3, message = "three"}) else: Ok(text.len())
def slow(n: i32) -> Result[i32, Timeout] =
    if n == 4: Err({seconds = 1.5, message = "slow", tries = [1, 2]}) else: Ok(n)

# The errors of both become one of the two
def read(n: i32) -> Result[i32, ReadError] = Ok(number(load(n)?)?)
# And a smaller set fits into a larger one, in any order
def all(n: i32) -> Result[i32, Timeout | BadNumber | NotFound] = Ok(read(n)? + slow(n)?)
# Handle one of them here, and pass on what is left
def without_missing(n: i32) -> Result[i32, Timeout | BadNumber] = match all(n):
    | Ok(x) => Ok(x)
    | Err(NotFound(e)) => Ok(-(e.path.len()))
    | Err(rest) => Err(rest.give)
def only_slow(n: i32) -> Result[i32, Timeout] = match all(n):
    | Ok(x) => Ok(x)
    | Err(NotFound) => Ok(0)
    | Err(BadNumber(x)) => Ok(x.line)
    | Err(rest) => Err(rest.give)
def what_they_share(n: i32) -> Result[i32, {message: String}] = Ok(all(n)?)

def show(x: i32 | String | bool) -> String = match x:
    | i32(n) => "number " + n.toString()
    | String(s) => "text " + s
    | rest => "bool " + rest.toString()
def name_of(x: Person | String) -> String = match x:
    | Person(p) => p.name
    | String(s) => s
def sum(t: Tree | i32) -> i32 = match t:
    | i32(n) => n
    | Tree(t) => t.kids.fold(t.n, fn(a, kid) => a + sum(kid.share))
def grow(x: mut Tree | i32) -> () = match x.mut:
    | i32(n) => n = n + 1
    | Tree(t) => t.kids.mut.push({n = 10, kids = []})
def describe(e: AnyError) -> String = match e:
    | Timeout(t) => e.message + " after " + t.seconds.toString() + " " + t.tries.toString()
    | rest => "(" + rest.message + ")"
def item(i: Item) -> String =
    let more = match i.more:
        | None => "nothing"
        | Some(Tree(t)) => "a tree of " + t.kids.len().toString()
        | Some(text) => text
    match i.what:
    | String(s) => s + more
    | i32(n) => n.toString() + more

def main() -> () =
    for n in range(0, 5):
        match all(n):
        | Ok(x) => print(x)
        | Err(e) => print(describe(e))
    print(collect(range(0, 5)).map(fn(n) => match without_missing(n):
        | Ok(x) => x.toString()
        | Err(e) => e.message))
    print(collect(range(0, 5)).map(fn(n) => match only_slow(n):
        | Ok(x) => x.toString()
        | Err(e) => e.tries.toString()))
    print(collect(range(0, 5)).map(fn(n) => match what_they_share(n):
        | Ok(x) => x.toString()
        | Err(e) => e.message))
    let values: Vec[i32 | String | bool] = [1, "a", true, 2]
    print(values.map(fn(x) => show(x)))
    print(show(5) + show("x") + show(false))
    # An `Employee` is a `Person`
    print(name_of({name = "al"}) + name_of(Employee(name = "bo", salary = 1)) + name_of("cy"))
    let t: given Tree | i32 = {n = 1, kids = [{n = 2, kids = []}]}
    let before = t.share
    grow(t.mut)
    print((sum(t), sum(before)))
    t = 5
    grow(t.mut)
    print(sum(t))
    print(item({what = 1, more = None}) + item({what = "x", more = Some("y")}) + item({what = 2, more = Some({n = 1, kids = []})}))
    let v: given Vec[Loud | i32] = [loud("a"), 1, loud("b")]
    v[0] = 7
    v.mut.pop()
    print("popped")
    match v[0]:
    | Loud(l) => print(l.name)
    | i32(n) => print(n)
    let task = spawn(fn() => read(3))
    match task.wait():
    | Err(BadNumber(e)) => print(e.line)
    | _ => print("other")
