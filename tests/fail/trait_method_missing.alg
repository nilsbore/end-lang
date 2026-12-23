# known-failure: the current type checker accepts this
# error: 7: show
def type A = {x: i32}
def trait Show for T: type = {
    show: (T) -> i32,
}
open Show^A
close Show^A
