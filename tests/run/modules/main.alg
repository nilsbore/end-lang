# exit: 7
from shapes import Shape, unit, total, loud, Range, Loud
from even import is_even

def type Mine = {x: i32}
open Loud^Mine
def shout(m: Mine) -> String = "MINE"
close Loud^Mine

# Same name as a private function of another module
def helper() -> i32 = 1

def main() -> i32 =
    print(total(Square(3), unit))
    print(loud(Mine(x = 1)) + loud(unit))
    let r: Range = {start = 1, end = 2, step = 3}
    print(r.step)
    print(is_even(10))
    for i in range(0, 2): print(i)
    helper() + 6
