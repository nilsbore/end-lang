def type Tree = {n: i32, children: Vec[Tree]}
def type Person = {name: String, age: i32}
def type Op = (i32) -> i32
def type Button = {label: String, press: (String) -> String}

def adder(n: i32) -> (i32) -> i32 = fn(x) => x + n
def compose(f: (B) -> C, g: (A) -> B) -> (A) -> C for A: type, B: type, C: type = fn(x) => f(g(x))
def twice(f: (T) -> T, x: T) -> T for T: type = f(f(x))
def always(x: String) -> () -> String = fn() => x
def leaf(n: i32) -> Tree = {n = n, children = []}
def owned(t: given Tree) -> i32 = t.n
def double(x: i32) -> i32 = x * 2
def shout: (String) -> String = fn(s) => s + "!"
def tables: Vec[(i32) -> i32] = [double, fn(x) => x + 1, adder(100)]
def reader(v: Vec[Tree]) -> (i32) -> i32 = fn(i) => v[i].n

def main() -> () =
    let v = [3, 1, 2]
    let n = 10
    let word = "a" + "b"
    print(v.map(fn(x) => x + n))
    print(v.map(fn x => word + x.toString()))
    print(v.map(adder(7)))
    print(compose(shout, fn(x: i32) => x.toString())(5))
    print(twice(fn(s) => s + word, "<"))
    print(always(word + "c")())
    for f in tables: print(f(1))

    # Blocks, `return` and types that are written
    let sign = fn(x: i32) -> String =>
        if x < 0: return "negative"
        let half = x / 2
        half.toString()
    print(sign(-1) + sign(9))
    print(v.fold("", fn(text, x) =>
        let next = x * 2
        text + next.toString()))
    print(v.map(fn(x) =>
        if x == 1: "one"
        else: "many"
    ))

    # Patterns
    let pairs = [("x", 2), ("y", 1)]
    print(pairs.map(fn((name, times)) => name + times.toString()))
    pairs.mut.sortBy(fn((_, times)) => times)
    print(pairs)

    # Functions inside functions, which capture through each other
    let nested = fn(a: i32) => fn(b: i32) => fn(c: i32) => a * 100 + b * 10 + c + n
    print(nested(1)(2)(3))
    print(v.map(fn(x) => v.map(fn(y) => x * y).fold(0, fn(a, b) => a + b)))

    # Trees are borrowed, and can be changed once the function is not used any more
    let tree: given Tree = {n = 1, children = [leaf(2), leaf(3)]}
    let sum = fn(extra: i32) => tree.children.fold(tree.n + extra, fn(total, child) => total + child.n)
    print(sum(10))
    tree.children[0].n = 50
    print(tree.children.map(fn(t) => t.n))
    print(reader(tree.children)(1))
    print(tree.children.map(owned))
    let other = tree.share
    let of_shared = fn() => other.n
    tree.n = 7
    print(of_shared() + tree.n)

    # In types
    let op = Op(double)
    print(op(4))
    let suffix = "?" + word
    let button = Button(label = "ok", press = fn(who) => who + suffix)
    print((button.press)(button.label))
    let maybe: Option[(i32) -> i32] = Some(adder(1))
    match maybe:
    | Some(f) => print(f(1))
    | None => print("none")

    let people = [Person(name = "Bo", age = 40), Person(name = "Al", age = 30)]
    people.mut.sortBy(fn(p) => p.age)
    print(people.map(fn(p) => p.name))
    print(people.any(fn(p) => p.age > 35) && !people.all(fn(p) => p.age > 35))
    print(Some(3).map(fn(x) => f64(x) * 1.5))

    # A long chain is released without overflowing the stack
    let chain: given (i32) -> i32 = fn(x) => x
    for i in range(0, 100000):
        let inner = chain
        let first = i == 0
        chain = fn(x) => if first: inner(x)
        else: x
    print(chain(1))
