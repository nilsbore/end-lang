# exit: 101
# stderr: tests/run/panic_in_task.alg:7:15: index 5 is outside of the 2 elements
def main() -> () =
    print("before")
    let task = spawn(fn() =>
        let v = [1, 2]
        print(v[v.len() + 3]))
    task.wait()
    print("after")
