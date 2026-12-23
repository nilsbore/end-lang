# known-failure: the current type checker accepts this
# error: 4: 2 arguments
def g(a: i32, b: i32) -> i32 = a
def f() -> i32 = g(1, 2, 3)
