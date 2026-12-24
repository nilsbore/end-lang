# error: 2: contains infinitely many other types
def type Odd for T: type = | Stop | More(T, Odd[(T, T)])
def main() -> i32 =
    let x = More(1, Stop)
    match x:
    | Stop => 0
    | More(n, _) => n
