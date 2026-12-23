# error: Metres
def type Metres = {x: i32}
def type Feet = {x: i32}
def g(a: Metres) -> i32 = a.x
def f(b: Feet) -> i32 = g(b)
