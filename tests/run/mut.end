def type P = {n: i32, name: String}
def type Q = {p: P, count: i32}
def trait Reset for T: type = {reset: (mut T) -> ()}

def bump(p: mut P) -> () =
    p.n = p.n + 1
def bump_twice(p: mut P) -> i32 =
    bump(p.mut)
    bump(p.mut)
    p.n
def replace(p: mut P) -> () =
    p = {n = 100, name = "new"}
def add_to(x: mut i32, y: i32) -> () =
    x = x + y
def P.rename(self: mut P, name: String) -> () =
    self.name = name
def set(x: mut T, y: T) -> () for T: type =
    x = y.give
def last(a: i32, b: i32, p: mut P) -> i32 =
    p.n = 0
    a + b
open Reset^P
def reset(p: mut P) -> () =
    p.n = 0
close Reset^P
def reset_all(x: mut T) -> () for T: Reset = x.mut.reset()
def rename(x: mut {name: String}, name: String) -> () =
    x.name = x.name + name
def type Dog = {age: i32, name: String, owner: P}
def grown(p: given P) -> P =
    p.n = p.n * 2
    p

def main() -> () =
    let p: P = {n = 1, name = "p"}
    bump(p.mut)
    print(p.n)
    print(bump_twice(p.mut))
    let q: Q = {p = p, count = 5}
    bump(q.p.mut)
    add_to(q.count.mut, 10)
    print(q.p.n * 100 + q.count)
    print(p.n)
    q.p.mut.rename("inner")
    print(q.p.name + p.name)
    # Arguments are evaluated before the call changes anything
    print(last(p.n, p.n, p.mut))
    print(p.n)
    replace(p.mut)
    print(p.name + p.n.toString())
    reset_all(p.mut)
    print(p.n)
    set(p.mut, q.p)
    print(p.name)
    print(grown(p).n + p.n)
    let dog: Dog = {age = 3, name = "rex", owner = p}
    rename(dog.mut, "!")
    rename(dog.owner.mut, "?")
    print(dog.name + dog.owner.name + dog.owner.n.toString())
