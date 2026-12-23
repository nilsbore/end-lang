# exit: 101
# stderr: tests/run/panic_negative_index.alg:7:5: index -1 is outside
def main() -> () =
    print("before")
    let v = [1, 2, 3]
    let i = 0
    v[i - 1] = 5
