# A `Result` can be passed on where one with more errors, or fewer fields, is expected
def type A = {message: String, list: Vec[i32]}
def type B = {message: String, b: i32}
def type P = {name: String, items: Vec[i32]}

def a(n: i32) -> Result[P, A] =
    if n == 0: Err({message = "a", list = [1]})
    else: Ok({name = "p", items = [n]})
def wider(n: i32) -> Result[P, A | B] = a(n)
def common(n: i32) -> Result[{name: String}, {message: String}] = wider(n)
def either(n: i32) -> Result[P, B | A] =
    if n < 2: return a(n)
    if n == 2: Err(B(message = "b", b = 2)) else: a(n)
def show(r: Result[{name: String}, {message: String}]) -> String = match r:
    | Ok(p) => p.name
    | Err(e) => e.message
def keep(r: Result[P, A]) -> Result[P, A | B] = r.share

def main() -> () =
    print((show(a(0)), show(wider(1)), show(common(0))))
    print((show(either(0)), show(either(2)), show(either(3))))
    let r = a(5)
    let w: Result[P, A | B] = r.share
    match (r.give, w.give):
    | (Ok(x), Ok(y)) => print(x.items.len() + y.items.len())
    | _ => print("?")
    print(show(keep(a(0))))
    let all: Vec[Result[P, A | B]] = [a(0), either(2), a(1)]
    print(all.map(fn(r) => show(r.share)))
