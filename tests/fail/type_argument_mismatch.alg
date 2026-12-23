# known-failure: the current type checker accepts this
# error: 4: i32
def type Point for T: type = {x: T, y: T}
def g(p: Point[f64]) -> i32 = p.x
