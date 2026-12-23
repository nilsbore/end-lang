# exit: 101
# stderr: tests/run/panic_convert_nan.alg:5:11: the value does not fit in `i32`
def main() -> () =
    print("before")
    print(i32(0.0 / 0.0))
