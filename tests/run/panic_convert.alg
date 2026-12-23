# exit: 101
# stderr: tests/run/panic_convert.alg:6:11: the value does not fit in `u8`
def main() -> () =
    print("before")
    let x = 256
    print(u8(x))
