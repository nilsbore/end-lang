# An `A | B` implements a trait if all of its types do
# exit: 1
# stderr: error: none: No such file or directory
def type A = {name: String, list: Vec[i32]}
def type B = {name: String}
def type C = {n: i32}
def trait Shape for T: type = {area: (T, i32) -> i32, describe: (T, mut String, given Vec[i32]) -> String}
def ToString^A.toString(self: A) -> String = "A " + self.name
def ToString^B.toString(self: B) -> String = "B " + self.name
def ToString^C.toString(self: C) -> String = "with n " + self.n.toString()
open Shape^A
def area(self: A, k: i32) -> i32 = self.list.len() * k
def describe(self: A, log: mut String, v: given Vec[i32]) -> String =
    log = log + "a"
    self.name + v.len().toString()
close Shape^A
open Shape^i32
def area(self: i32, k: i32) -> i32 = self + k
def describe(self: i32, log: mut String, v: given Vec[i32]) -> String =
    log = log + "i"
    v.mut.push(1)
    v.toString()
close Shape^i32
def total(v: Vec[T]) -> i32 for T: Shape = v.fold(0, fn(sum, x) => sum + x.area(2))
def show(x: T) -> String for T: ToString = "<" + x.toString() + ">"

def main() -> Result[(), FileError] =
    let values: Vec[A | B | i32 | String] = [A(name = "x", list = [1]), B(name = "y"), 5, "text"]
    print(values)
    print(values.map(fn(x) => show(x.share)))
    let c: C | bool = C(n = 3)
    print(c)
    let shapes: Vec[i32 | A] = [3, A(name = "z", list = [1, 2, 3])]
    print(total(shapes))
    let log = ""
    for shape in shapes: print(shape.describe(log.mut, [7]))
    print(log)
    let nested: (Option[i32 | String], Result[A | B, String | bool]) = (Some(1), Err(true))
    print(nested)
    match readFile("none"):
    | Err(e) => print(e)
    | Ok(_) => ()
    print(readFile("none"))
    print(readFile("none")?)
    Ok(())
