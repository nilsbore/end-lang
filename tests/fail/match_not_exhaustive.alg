# known-failure: the current type checker accepts this
# error: 7: Green
def type Color =
    | Red
    | Green
def f(c: Color) -> i32 =
    match c:
    | Red => 1
