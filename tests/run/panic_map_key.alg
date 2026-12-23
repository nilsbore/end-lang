# exit: 101
# stderr: tests/run/panic_map_key.alg:7:11: there is no such key in this Map with 1 entries
def main() -> () =
    print("before")
    let m: given Map[String, i32] = Map.new()
    m["a"] = 1
    print(m["b"])
