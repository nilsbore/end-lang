# exit: 4
def collatz(n: i64) -> i32 =
    let steps = 0
    while n != 1:
        if n % 2 == 0:
            n = n / 2
        else:
            n = 3 * n + 1
        steps = steps + 1
    steps

def sign(x: i32) -> String =
    if x < 0:
        return "negative"
    elif x == 0:
        return "zero"
    "positive"

def fib(n: i32) -> i32 =
    if n < 2: n
    else: fib(n - 1) + fib(n - 2)

def noisy(name: String, value: bool) -> bool =
    print(name)
    value

def first_square_above(limit: i32) -> i32 =
    for i in range(0, 1000):
        if i * i > limit:
            return i * i
    -1

def main() -> i32 =
    print(collatz(27))
    print(sign(-5) + " " + sign(0) + " " + sign(5))
    print(fib(20))
    # Only evaluates what is needed
    print(noisy("a", false) && noisy("b", true))
    print(noisy("c", true) || noisy("d", false))
    print(first_square_above(50))
    let total = 0
    for i in range(0, 4):
        for j in range(i, 4):
            total = total + i * j
            j = 100  # does not affect the loop
    print(total)
    for i in range(3, 3):
        print("never")
    let x = 1
    let y =
        let x = 10
        x + 1
    print(x + y)
    let w = if x > 5: "big"
    else: "small"
    print(w)
    if total == 25: return 4
    5
