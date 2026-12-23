# error: 3: `List` contains itself
def type List = | End | Item(i32, List)
def f(x: List) -> i32 = 1
def main() -> i32 = f(End)
