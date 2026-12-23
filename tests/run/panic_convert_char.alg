# exit: 101
# stderr: tests/run/panic_convert_char.alg:6:11: the value does not fit in `char`
def main() -> () =
    print("before")
    let x = 55296
    print(char(x))
