# known-failure: the current type checker does not support return
def f(a: i32) -> i32 =
    let b = a
    return b
