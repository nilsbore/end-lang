# known-failure: the current type checker rejects this with an unrelated message
# error: 4: nothere
def type A = {x: i32}
def f(a: A) -> i32 = a.nothere(1)
