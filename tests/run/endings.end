# Functions without a result can end with a call, and branches with a `ref` do not make the others one
def type P = {name: String, n: i32}
def add(v: mut Vec[i32]) -> i32 =
    v.mut.push(1)
    v.len()
def last(v: mut Vec[i32]) -> () = v.mut.pop()
def block(v: mut Vec[i32], b: bool) -> () =
    if b: add(v.mut)
    else: last(v.mut)
def arms(v: mut Vec[i32], n: i32) -> () = match n:
    | 0 => ()
    | 1 => add(v.mut)
    | _ => v.mut.clear()
def tried(v: mut Vec[i32]) -> Option[()] =
    let f = fn() -> () => v.len()
    f()
    Some(())
def each(v: Vec[i32], f: mut (i32) -> ()) -> () =
    for x in v: f(x)
def pick(m: given Map[String, P], key: String) -> P =
    let found = match m.get(key):
        | Some(p) => p
        | None => P(name = "new", n = 0)
    # It is a copy, so the map can be changed
    m[key] = P(name = "other", n = found.n + 1)
    let other = if found.n > 1: m[key] else: {name = "small", n = 1}
    m.mut.clear()
    P(name = found.name + other.name, n = found.n)

def main() -> () =
    let v: given Vec[i32] = [1, 2]
    block(v.mut, true)
    block(v.mut, false)
    arms(v.mut, 1)
    print((v.share, tried(v.mut)))
    let seen: given Set[i32] = Set.new()
    each(v, fn(x) => seen.mut.add(x))
    print(seen)
    let m = toMap([("a", P(name = "a", n = 5))])
    print((pick(m.share, "a").name, pick(m.share, "b").name))
    arms(v.mut, 2)
    add(v.mut)
