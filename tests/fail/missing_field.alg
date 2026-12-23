# known-failure: the current type checker rejects this without naming the field
# error: 5: height
def type P = {width: i32, height: i32}
def f() -> i32 =
    let p: P = {width=1}
    1
