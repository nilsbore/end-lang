def type Box for Q: type =
    | Empty
    | Full(Q)
def f(b: Box[i32]) -> i32 =
    match b:
    | Empty => 0
    | Full(v) => v + 1
