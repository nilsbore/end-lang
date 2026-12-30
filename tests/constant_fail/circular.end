# error: 3: the value of `a` depends on itself
# error: 5: the value of `b` depends on itself
def a: i32 = f()
def f() -> i32 = b + 1
def b: i32 = a
def c: i32 = 1 + b
def main() -> i32 = c
