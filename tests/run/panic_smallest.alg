# exit: 101
# stderr: tests/run/panic_smallest.alg:5:13: integer overflow
def f(x: i32) -> i32 =
    print("before")
    let y = (-2147483647 - 1) % x
    y
def main() -> i32 = f(-1)
