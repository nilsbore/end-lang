def type Option for T: type = | None | Some(T)
def type Result for T: type, E: type = | Ok(T) | Err(E)
def type Shape =
    | Dot
    | Circle(f64)
    | Box(f64, f64)
    | Named(String, Option[u8], bool)
def type Point = {x: i8, y: i64}

def describe(s: Shape) -> String = match s:
    | Dot => "dot"
    | Circle(r) => "circle " + r.toString()
    | Box(w, h) => "box " + (w * h).toString()
    | Named(name, Some(n), flag) => name + n.toString() + flag.toString()
    | Named(name, None, _) => name

def half(x: i32) -> Result[i32, String] =
    if x % 2 == 0: Ok(x / 2)
    else: Err(x.toString() + " is odd")

def show(r: Result[i32, String]) -> String = match r:
    | Ok(n) => "ok " + n.toString()
    | Err(e) => "error: " + e

def count(x: Option[Option[i32]]) -> i32 =
    match x:
    | None => 0
    | Some(None) => 1
    | Some(Some(n)) => n

def or(x: given Option[T], y: T) -> T for T: type = match x:
    | Some(z) => z
    | None => y

def main() -> () =
    print(describe(Dot))
    print(describe(Circle(1.5)))
    print(describe(Box(2.0, 3.5)))
    print(describe(Named("a", Some(255), true)))
    print(describe(Named("b", None, false)))
    print(show(half(10)) + ", " + show(half(7)))
    print(count(None) + count(Some(None)) * 10 + count(Some(Some(5))) * 100)
    print(or(Some(3), 4) + or(None, 5))
    print(or(None, "text"))
    print(or(None, Point(x = 1, y = 1000000000000)).y)
    print(or(Some({x = 7, y = 8}), Point(x = 1, y = 2)).x)
    let state = Some(3)
    let steps = 0
    let going = true
    while going:
        match state:
        | None => going = false
        | Some(n) =>
            steps = steps + n
            if n == 0: state = None
            else: state = Some(n - 1)
    print(steps)
