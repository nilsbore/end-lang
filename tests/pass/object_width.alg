# known-failure: the current type checker rejects extra fields
def type P = {x: i32, y: i32, z: i32}
def g(p: {x: i32, y: i32}) -> i32 = p.x
def f(p: P) -> i32 = g(p)
