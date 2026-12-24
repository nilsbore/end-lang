def type List for T: type = | End | Item(T, List[T])

def count_down(n: i32) -> List[i32] =
    if n == 0: End
    else: Item(n, count_down(n - 1))

def sum(list: List[i32]) -> i32 = match list:
    | End => 0
    | Item(first, rest) => first + sum(rest)

def reverse(list: given List[T]) -> List[T] for T: type =
    let result: List[T] = End
    let going = true
    while going:
        match list.give:
        | End =>
            list = End
            going = false
        | Item(first, rest) =>
            result = Item(first.give, result.give)
            list = rest.give
    result

def join(list: List[String]) -> String = match list:
    | End => "."
    | Item(first, rest) => first + ", " + join(rest)

def build(n: i32) -> List[String] =
    let list: List[String] = End
    for i in range(0, n):
        list = Item("item " + i.toString(), list.give)
    list

def map(list: List[T], f: (T) -> U) -> List[U] for T: type, U: type = match list:
    | End => End
    | Item(first, rest) => Item(f(first), map(rest, f))

def shout(x: String) -> String = x + "!"
def length(x: String) -> i32 = 1
def same(x: T) -> T for T: type = x

def main() -> () =
    let list = count_down(5)
    print(sum(list))
    print(sum(reverse(list.share)) + sum(list))
    print(join(reverse(build(3))))
    print(join(map(build(3), shout)))
    print(join(map(build(2), same)))
    print(sum(map(build(10), length)))
    # Long enough to overflow the stack if it were released recursively
    let long: List[i32] = End
    for i in range(0, 300000):
        long = Item(i, long.give)
    let copy = long.share
    long = End
    match copy:
    | End => print("empty")
    | Item(first, _) => print(first)
