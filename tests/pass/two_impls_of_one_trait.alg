# known-failure: the current type checker keeps all methods in one namespace
def type A = {x: i32}
def type B = {s: String}
def trait Get for T: type = {
    get: (T) -> i32,
}
open Get^A
def get(a: A) -> i32 = a.x
close Get^A
open Get^B
def get(b: B) -> i32 = 7
close Get^B
def f(a: A) -> i32 = a.get()
def h(b: B) -> i32 = b.get()
