export def type Tree = {n: i32}
export def eat(t: given Tree) -> i32 = t.n
export def make(a: i32) -> (i32) -> i32 = fn(b) => a * b
export def ops: Vec[(i32) -> i32] = [make(2), fn(x) => x - 1]
export def twice(f: (T) -> T, x: T) -> T for T: type =
    let g = fn(y: T) => f(f(y))
    g(x)
