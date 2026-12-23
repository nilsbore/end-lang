# exit: 101
# stderr: tests/run/panic_convert_float.alg:5:11: the value does not fit in `i64`
def main() -> () =
    print("before")
    print(i64(9223372036854775808.0))
