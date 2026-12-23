# Functions whose parameters can be changed, and what uses them
def type Tree = {n: i32, kids: Vec[Tree]}
def type Account = {name: String, amount: i64}
def leaf(n: i32) -> Tree = {n = n, kids = []}
def twice(x: mut T, f: (mut T) -> ()) -> () for T: type =
    f(x.mut)
    f(x.mut)
def add_kid(t: mut Tree) -> () = t.kids.mut.push(leaf(t.kids.len()))
def bump(n: mut i32) -> () =
    n = n + 1
def named(x: mut {n: i32}) -> () =
    x.n = x.n * 2
def move_all(from_: mut Vec[i32], to: mut Vec[i32]) -> i32 =
    let n = from_.len()
    to.mut.append(replace(from_.mut, []))
    n
def with(v: given Vec[i32], w: given Vec[i32], f: (mut Vec[i32], mut Vec[i32]) -> i32) -> (Vec[i32], Vec[i32], i32) =
    let n = f(v.mut, w.mut)
    (v.give, w.give, n)
def steps: Vec[(mut i32) -> ()] = [bump, fn(x) => x = x * 10, fn(x) => bump(x.mut)]
def run(f: mut (mut String, i32) -> i32) -> i32 =
    let text = "t"
    let n = f(text.mut, 1) + f(text.mut, 2)
    print(text)
    n

def main() -> () =
    let n = 1
    twice(n.mut, bump)
    twice(n.mut, fn(x) => x = x * 2)
    for step in steps: step(n.mut)
    print(n)
    let t: given Tree = leaf(5)
    let copy = t.share
    twice(t.mut, add_kid)
    twice(t.mut, fn(tree) => tree.n = tree.n + tree.kids.len())
    twice(t.kids[1].mut, named)
    twice(t.mut, named)
    print(((t.n, t.kids.len()), (t.kids[1].n, copy.kids.len())))
    print(with([1, 2], [3], move_all))
    print(with([1, 2], [3], fn(a, b) =>
        a.mut.push(b[0])
        b[0] = 9
        a.len()))
    let calls = 0
    print(run(fn(text, i) =>
        calls = calls + 1
        text = text + i.toString()
        text.len() * calls))
    print(calls)

    # On several threads
    let numbers = collect(range(0, 1000))
    let before = numbers.share
    numbers.mut.parallelEach(fn(x) => x = x * 2)
    print(numbers.fold(0, fn(a, b) => a + b) - before.fold(0, fn(a, b) => a + b))
    let trees: given Vec[Tree] = before.map(leaf)
    let old = trees.share
    trees.mut.parallelEach(fn(tree) =>
        tree.kids = [leaf(tree.n), leaf(1)]
        tree.kids[0].n = 7
        tree.n = tree.kids.len())
    print((trees[999].n, (trees[3].kids[0].n, old[999].n)))
    let words: given Vec[String] = before.map(fn(i) => i.toString())
    words.mut.parallelEach(fn(w) => w = "w" + w)
    print(words.slice(8, 11))
    let empty: given Vec[i32] = []
    empty.mut.parallelEach(bump)
    print(empty)

    # A mutex
    let counts = Mutex.new(Map[String, i32].new())
    let log = Mutex.new([0])
    before.parallelMap(fn(i) =>
        counts.change(fn(map) =>
            let times = map.mut.at("k" + (i % 3).toString(), 0)
            times = times + 1)
        if i % 100 == 0: log.change(fn(v) => v.mut.push(i)))
    let total = counts.get()
    print((total["k0"], (total["k1"], total["k2"])))
    let sorted: given Vec[i32] = log.get()
    sorted.mut.sort()
    print(sorted)
    let account = Mutex.new(Account(name = "a", amount = 100))
    let same = account
    let tasks = before.slice(0, 50).map(fn(i) => spawn(fn() =>
        same.change(fn(a) =>
            if a.amount < 7: return false
            a.amount = a.amount - 7
            true)))
    let paid = tasks.fold(0, fn(sum, task) => if task.wait(): sum + 1
    else: sum)
    print((paid, account.get().amount))
