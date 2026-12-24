# Functions without a name that change variables around them
def type Tree = {n: i32, kids: Vec[Tree]}
def type Stats = {items: Vec[i32], seen: Vec[String], count: i32, step: i32}

def Stats.record(self: mut Stats) -> () =
    # Only the fields that are used are borrowed
    self.items.each(fn(x) =>
        self.seen.mut.push(x.toString())
        self.count = self.count + self.step)

def Tree.visit(self: Tree, f: mut (Tree) -> ()) -> () =
    f(self)
    for kid in self.kids: kid.visit(f)

def twice(f: mut () -> i32) -> i32 = f() * 100 + f()
def both(f: mut (i32) -> (), g: mut (i32) -> ()) -> () =
    f(1)
    g(2)
    f(3)
def plain(x: i32) -> () = print("plain " + x.toString())
def choose(first: bool, out: mut Vec[String]) -> () =
    let n = 0
    let f = if first: fn(s: String) =>
        n = n + 1
        out.mut.push(s + n.toString())
    else: fn(s: String) =>
        out.mut.push("no " + s)
    f("a")
    f("b")
def inside(f: mut (i32) -> i32) -> i32 =
    let total = 0
    [1, 2, 3].each(fn(x) =>
        total = total + f(x))
    total
def refs(trees: Vec[Tree], f: mut (ref Tree) -> ()) -> () =
    for t in trees: f(t.ref)
def firsts(trees: Vec[Tree], found: mut Vec[ref Tree]) -> () =
    refs(trees, fn(t) =>
        if t.n > 1: found.mut.push(t))

def main() -> () =
    let total = 0
    let words: given Vec[String] = []
    let v = [3, 1, 2]
    v.each(fn(x) =>
        total = total + x
        words.mut.push("w" + x.toString()))
    print((total, words.share))
    v.each(plain)

    let s = Stats(items = [5, 6], seen = [], count = 0, step = 10)
    s.mut.record()
    print((s.count, s.seen.share))

    let next = fn() -> i32 =>
        total = total + 1
        total
    print(next() + next())
    print(twice(next))
    print(total)
    let f = fn(x: i32) -> i32 =>
        total = total + x
        total
    print(f(f(f(1))))

    let a = "a"
    let b: given Vec[i32] = []
    both(fn(x) =>
        a = a + x.toString()
    , fn(x) => b.mut.push(x))
    print((a, b.share))
    both(plain, fn(x) => plain(x * total))
    let out: given Vec[String] = []
    choose(true, out.mut)
    choose(false, out.mut)
    print(out)

    let calls = 0
    print(inside(fn(x) =>
        calls = calls + 1
        x * calls))
    print(calls)
    print(v.map(fn(x) =>
        calls = calls + x
        calls))
    v.mut.sortBy(fn(x) =>
        calls = calls + 1
        -x)
    print((v.share, calls > 9))

    let tree: Tree = {n = 1, kids = [{n = 2, kids = [{n = 3, kids = []}]}, {n = 4, kids = []}]}
    let sum = 0
    let names: given Vec[i32] = []
    tree.visit(fn(t) =>
        sum = sum * 10 + t.n
        t.kids.each(fn(kid) => names.mut.push(kid.n)))
    print((sum, names.share))
    let found: given Vec[ref Tree] = []
    firsts(tree.kids, found.mut)
    print(found.map(fn(t) => t.n))

    # Changes to a tree that has other owners stay with this one
    let copy = tree.share
    let grow = fn() =>
        tree.kids[0].n = tree.kids[0].n + 1
        tree.kids.mut.push({n = 9, kids = []})
    grow()
    grow()
    print(((tree.kids.len(), tree.kids[0].n), (copy.kids.len(), copy.kids[0].n)))

    for i in range(0, 3):
        let line = ""
        let add = fn(x: i32) =>
            line = line + (x * i).toString()
        v.each(add)
        add(7)
        print(line)
    # What it only reads is copied when it is made
    let k = 1
    let show = fn() =>
        total = 0
        print(k)
    k = 2
    show()
    print(k)
    # A variable that has the function, under another name
    let again = show
    again()
    print(total)
    let grid = [[1, 2], [3]]
    let bump = fn(i: i32) =>
        grid[i][0] = grid[i][0] * 10
    [0, 1, 1].each(bump)
    print(grid)
    let o = Some([1])
    match o.mut:
    | Some(inner) => v.each(fn(x) => inner.mut.push(x))
    | None => ()
    print(o)
