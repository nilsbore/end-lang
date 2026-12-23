# error: 4: `Array[i64, 1000000]` needs 8000000 bytes, but an `Array` can have at most 1048576. Use a `Vec`
# Variables are on the stack.

def main() -> () =
    let a: Array[i64, 1000000] = Array.filled(0)
    print(a[5])
