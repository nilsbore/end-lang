export def type Shape = | Square(i32) | Line
export def type Range = {start: i32, end: i32, step: i32}
export def trait Loud for T: type = {shout: (T) -> String}
export def unit: Shape = Square(helper())
def helper() -> i32 = 10
def area(s: Shape) -> i32 = match s:
    | Square(n) => n * n
    | Line => 0
export def total(a: Shape, b: Shape) -> i32 = area(a) + area(b)
export def loud(x: T) -> String for T: Loud = quiet(x.give) + "!"
def quiet(x: T) -> String for T: Loud = x.shout()
open Loud^Shape
def shout(s: Shape) -> String = "SHAPE " + area(s).toString()
close Loud^Shape
