def answer: i32 = 42
def twice: i32 = double(answer)
def double(x: i32) -> i32 =
    print("computed once")
    x * 2
def type P = {x: i32, y: f64}
def origin: P = {x = twice, y = 0.5}
def greeting: String = "hello " + "world"
def f: (i32) -> i32 = double
def nothing: () = print("nothing")

def main() -> i32 =
    print("start")
    print(origin.x + twice)
    print(greeting + greeting)
    nothing
    nothing
    origin.x - 84
