# known-failure: the current type checker accepts this
# error: 4: bogus
def type P = {x: i32}
def f() -> P = P(x="no", bogus=1)
