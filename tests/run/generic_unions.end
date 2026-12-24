# `E | Timeout` in generic code, where `E` can be anything
def type Timeout = {tries: i32}
def type A = {name: String, list: Vec[i32]}
def type B = {code: i32}
def type Event for E: type = {what: E | Timeout, at: i32}
def ToString^Timeout.toString(self: Timeout) -> String = "timeout " + self.tries.toString()
def ToString^A.toString(self: A) -> String = "A " + self.name + self.list.toString()
def ToString^B.toString(self: B) -> String = "B " + self.code.toString()

# Fails with what `f` fails with, or a `Timeout`
def retry(times: i32, f: mut (i32) -> Option[Result[T, E]]) -> Result[T, E | Timeout] for T: type, E: type =
    for i in range(0, times):
        match f(i):
        | Some(Ok(x)) => return Ok(x.give)
        | Some(Err(e)) => return Err(e.give)
        | None => ()
    Err(Timeout(tries = times))

# Takes the `Timeout` out again
def patient(r: given Result[T, E | Timeout], other: T) -> Result[T, E] for T: type, E: type = match r.give:
    | Ok(x) => Ok(x.give)
    | Err(Timeout) => Ok(other.give)
    | Err(rest) => Err(rest.give)
# The other way around: `E` first
def mine(x: given E | Timeout) -> Option[E] for E: type = match x.give:
    | E(e) => Some(e.give)
    | Timeout(t) => None
def widen(x: given E | Timeout) -> E | Timeout | String for E: type = x.give
def more(x: T, stop: bool) -> T | bool | i32 for T: type =
    if stop: return true
    x.give
def show(x: E | Timeout) -> String for E: ToString = "<" + x.toString() + ">"
def event(x: E) -> Event[E] for E: type = {what = x.give, at = 1}
def two(x: A | B, y: Option[A | B]) -> () = print((x.toString(), y.share))

def a_or(n: i32) -> Option[Result[String, A]] =
    if n == 0: None elif n == 1: Some(Err({name = "a", list = [n]})) else: Some(Ok("done"))
def slow(n: i32) -> Option[Result[i32, Timeout | B]] =
    if n == 0: Some(Err(Timeout(tries = 100))) else: Some(Err(B(code = 1)))

def main() -> () =
    print((retry(1, a_or), retry(3, a_or), retry(1, fn(i) => a_or(5))))
    # `E` contains a `Timeout` already, or is one
    let same: Result[i32, B | Timeout] = retry(1, slow)
    print(same)
    let only = retry(1, fn(i) -> Option[Result[i32, Timeout]] => Some(Err(Timeout(tries = 7))))
    match only:
    | Ok(_) => ()
    | Err(t) => print(t.tries)
    print((patient(retry(1, a_or), "other"), patient(retry(2, a_or), "other")))
    print(patient(same.share, 5))
    print((mine(widen2()), mine(only_timeout())))
    let wide: B | Timeout | String = widen(widen2())
    print(wide)
    # `T` is one of the others, several types, or without a name
    print((more(5, false), more(5, true), more("x", false)))
    print(more(B(code = 4), false))
    print((show(widen2()), show(only_timeout())))
    match more((1, "t"), false):
    | bool(b) => print(b)
    | i32(i) => print(i)
    | rest => print(rest)
    match more([1, 2], false):
    | Vec(v) => print(v)
    | _ => print("?")
    let e: given Event[A | B] = event(A(name = "e", list = [1, 2]))
    let before = e.share
    e.what = Timeout(tries = 3)
    print((e.what.share, before.what.share, e.at))
    two(A(name = "q", list = []), Some(B(code = 2)))
def widen2() -> B | Timeout = B(code = 9)
def only_timeout() -> B | Timeout = Timeout(tries = 2)
