# Elements that may not be there
def main() -> () =
    let words = ["a", "b"]
    print((words.get(0), words.get(1), words.get(2)))
    print(words.get(-1).isNone())
    let rows: given Vec[Vec[i32]] = [[1, 2], [3]]
    match rows.get(1):
    | Some(row) => print(row.len())
    | None => print("none")
    rows.mut.push([])
    print(rows.get(2))
    print([words.first(), words.last(), words.get(7)])
    print(words.first().map(fn(word) => word + "!").or("nothing"))
    print(rows.first().map(fn(row) => row.len()).or(0))
