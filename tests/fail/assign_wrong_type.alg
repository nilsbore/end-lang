# known-failure: the current type checker accepts this
# error: 5: i32
def f() -> i32 =
    let a = 2
    a = "str"
    a
