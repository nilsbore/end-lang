# error: 2: infinitely many types
def f(x: T, n: i32) -> i32 for T: type =
    if n == 0: 0
    else: f((x.share, x.give), n - 1)
def main() -> i32 = f(1, 3)
