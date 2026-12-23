def trait Show for T: type = {show: (T) -> String}
def trait Add for T: type = {add: (T, T) -> T}
def trait Zero for T: type = {zero: () -> T}
def trait Loud for T: Show = {shout: (T) -> String}
def type Option for T: type = | None | Some(T)
def type V = {x: i32, y: i32}
def type Named = V^{name: String}

open Show^V
def show(v: V) -> String = "(" + v.x.toString() + ", " + v.y.toString() + ")"
close Show^V

open Show^i32
def show(n: i32) -> String = n.toString()
close Show^i32

open Show^Option[T] for T: Show
def show(o: Option[T]) -> String = match o:
    | None => "none"
    | Some(x) => "some " + x.show()
close Show^Option[T]

open Loud^T for T: Show
def shout(x: T) -> String = x.show() + "!"
close Loud^T

def Add^V.add(a: V, b: V) -> V = {x = a.x + b.x, y = a.y + b.y}
def Zero^V.zero() -> V = {x = 0, y = 0}
def V.scaled(self: V, by: i32) -> V = {x = self.x * by, y = self.y * by}
def V.unit() -> V = {x = 1, y = 1}

open ToString^V
def toString(v: V) -> String = v.show()
close ToString^V

def sum(a: T, b: T, c: T) -> T for T: Add^Zero = a + b + c + T.zero()
def label(x: T) -> String for T: Show^{name: String} = x.name + ": " + x.show()
def loud(x: T) -> String for T: Loud = x.shout() + x.show()
def twice(f: (T) -> T, x: T) -> T for T: type = f(f(x))
def double(x: i32) -> i32 = x * 2
def same(x: T) -> T for T: type = x
def type Op = {name: String, run: (i32) -> i32}

def main() -> () =
    let v = V(x = 1, y = 2)
    print(v)
    print(sum(v, v.scaled(3), V.unit()).show())
    print(Some(Some(v)).show())
    print(Some(7).shout())
    print(loud(v))
    let n: Named = {x = 5, y = 6, name = "n"}
    print(label(n))
    print(n.show() + n.scaled(2).show())
    print(twice(double, 5))
    print(twice(same, "id"))
    let op: Op = {name = "double", run = double}
    print(op.name + " " + op.run(21).toString())
    let f = if v.x > 0: double
    else: same
    print(f(4))
