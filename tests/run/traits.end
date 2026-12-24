# Traits with arguments, and loops over types of the program
def type Countdown = {left_: i32}
def Iterate[i32]^Countdown.next(self: mut Countdown) -> Option[i32] =
    if self.left_ == 0: return None
    self.left_ = self.left_ - 1
    Some(self.left_ + 1)

# An iterator around another one, whose values it does not name
def type Every for I: type = {values: I, step: i32}
open Iterate[T]^Every[I] for I: Iterate[T], T: type
def next(self: mut Every[I]) -> Option[T] =
    let result = self.values.mut.next()
    for _ in range(1, self.step): self.values.mut.next()
    result
close Iterate[T]^Every[I]

def type Mapped for A: type, B: type, I: type = {values: I, f: (A) -> B}
def Iterate[B]^Mapped[A, B, I].next(self: mut Mapped[A, B, I]) -> Option[B] for A: type, B: type, I: Iterate[A] =
    match self.values.mut.next():
    | Some(x) => Some((self.f)(x))
    | None => None

# A tree gives its values in order. The iterator keeps the trees that are still to come
def type Tree = {n: i32, left: Option[Tree], right: Option[Tree]}
def type Walk = {waiting: Vec[Tree]}
def leaf(n: i32) -> Tree = {n = n, left = None, right = None}
def Walk.go(self: mut Walk, tree: Option[Tree]) -> () =
    match tree:
    | None => ()
    | Some(t) =>
        self.waiting.mut.push(t.share)
        self.mut.go(t.left)
def Tree.walk(self: Tree) -> Walk =
    let walk = Walk(waiting = [])
    walk.mut.go(Some(self.share))
    walk
def Iterate[Tree]^Walk.next(self: mut Walk) -> Option[Tree] = match self.waiting.mut.pop():
    | None => None
    | Some(t) =>
        self.mut.go(t.right)
        Some(t.give)

def total(values: given I) -> i32 for I: Iterate[i32] =
    let sum = 0
    for x in values.give: sum = sum + x
    sum
def each(values: given I, f: (T) -> ()) -> () for I: Iterate[T], T: type =
    for x in values.give: f(x)
def firstOf(values: mut I) -> Option[T] for I: Iterate[T], T: type = values.mut.next()

# One trait, implemented several times
def trait Multiply for A: type, B: type, C: type = {multiply: (A, B) -> C}
def type Vec2 = {x: f64, y: f64}
def Multiply[f64, Vec2]^Vec2.multiply(a: Vec2, b: f64) -> Vec2 = {x = a.x * b, y = a.y * b}
def Multiply[Vec2, f64]^Vec2.multiply(a: Vec2, b: Vec2) -> f64 = a.x * b.x + a.y * b.y
def Multiply[Vec2, Vec2]^f64.multiply(a: f64, b: Vec2) -> Vec2 = b * a
def square(x: T) -> R for T: Multiply[T, R], R: type = x * x
def scaled(x: T, by: S) -> T for T: Multiply[S, T], S: type = x * by

def trait Into for A: type, B: type = {into: (A) -> B}
def Into[String]^Vec2.into(a: Vec2) -> String = "(" + a.x.toString() + " " + a.y.toString() + ")"
def Into[f64]^Vec2.into(a: Vec2) -> f64 = a.x + a.y
def text(a: T) -> String for T: Into[String] = a.into()
def number(a: T) -> f64 for T: Into[f64]^Into[String] = a.into()

# A trait that needs another with arguments
def trait Sized for C: Iterate[E], E: type = {size: (C) -> E}
def Sized[i32]^Countdown.size(c: Countdown) -> i32 = c.left_
def both(c: given C) -> E for C: Sized[E], E: type =
    let size = c.size()
    match c.mut.next():
    | Some(x) => x
    | None => size

def main() -> () =
    for x in Countdown(left_ = 3): print(x)
    let c = Countdown(left_ = 5)
    for x in c.mut: print(x)
    print(c.left_)
    let d = Countdown(left_ = 2)
    for x in d: print(x)
    print(d.left_)
    print(collect(Every(values = Countdown(left_ = 10), step = 3)))
    print(total(Every(values = [1, 2, 3, 4].items(), step = 2)))
    print(total(range(0, 5)) + total(Countdown(left_ = 3)))
    each(Countdown(left_ = 2), fn(x) => print(x + 100))
    print(collect(Mapped(values = range(0, 3), f = fn(x: i32) => "n" + x.toString())))
    let tree: Tree = {n = 2, left = Some(leaf(1)), right = Some({n = 4, left = Some(leaf(3)), right = None})}
    for t in tree.walk(): print(t.n)
    let walk: given Walk = tree.walk()
    print(firstOf(walk.mut).map(fn(t) => t.n))
    for t in walk.give: print(t.n)

    let v = Vec2(x = 1, y = 2)
    print((v * 2.0).y)
    print(v * v)
    print((0.5 * v).x + (v * 3).x)
    print(square(v))
    print(scaled(v, 4.0).y)
    print(text(v))
    print(number(v))
    print(both(Countdown(left_ = 7)))
    for (i, word) in [(1, "one"), (2, "two")].items(): print(word + i.toString())
    for x in Countdown(left_ = 100):
        if x == 98: return
        print(x)
