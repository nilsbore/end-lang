# exit: 101
# stderr: tests/run/panic_overflow.alg:5:13: integer overflow
def f(x: i32) -> i32 =
    print("before")
    let y = x + 1
    y
def main() -> i32 = f(2147483647)
