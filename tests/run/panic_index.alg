# exit: 101
# stderr: tests/run/panic_index.alg:6:11: index 3 is outside of the 3 elements
def main() -> () =
    print("before")
    let v = [1, 2, 3]
    print(v[v.len()])
