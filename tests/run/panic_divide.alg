# exit: 101
# stderr: tests/run/panic_divide.alg:5:13: division by zero
def f(x: i32) -> i32 =
    print("before")
    let y = 10 / x
    y
def main() -> i32 = f(0)
