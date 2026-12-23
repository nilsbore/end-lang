# exit: 101
# stderr: tests/run/panic_message.alg:6:15: no: 5
def main() -> () =
    print("before")
    let x = 5
    if x > 4: panic("no: " + x.toString())
    print("after")
