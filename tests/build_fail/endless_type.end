# error: 3: infinitely many types
def type Box for T: type = {v: T}
def f(x: T, n: i32) -> i32 for T: type =
    if n == 0: 0
    else: f(Box(v = x.give), n - 1)
def main() -> i32 = f(1, 3)
