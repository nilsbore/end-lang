# Lines that start with an operator, and what the library has for texts, lists and time
def type P = {n: i32, v: Vec[i32]}
def P.more(self: P, k: i32) -> P = {n = self.n + k, v = self.v.share}

def long(a: i32, b: i32)
    -> i32 = a
    + b * 2
    # A comment in between

    - 1

def check(a: bool, b: bool) -> bool =
    let first = a
        && b
        || !a
        && !b
    first
        == true

def main() -> () =
    print((long(1, 2), check(true, true), check(true, false)))
    let p = P(n = 1, v = [3, 1, 2])
        .more(2)
        .more(3)
    print(p.n)
    let texts = p.v
        .filter(fn(x) => x > 1)
        .map(fn(x) =>
            let y = x * 2
                + 1
            y.toString()
                + "!")
    print(texts)
    let minus = 5
    -minus
    if minus > 1: print("a"
        + "b")
    print(("Göran Ölund, ñandú ΣΩ Жук ß ǆ".toUpper(), "ÉCOLE İ ΑΒΓ ЖУК".toLower()))
    print(('é'.toUpper(), 'Ж'.toLower(), "".toUpper()))
    print(("a-b--c".replace("-", ", "), "aaa".replace("aa", "b"), "x".replace("y", "z")))
    print(("ab".repeat(3), "-".repeat(0), "-".repeat(-1)))
    print(([1, 2, 3].zip(["a", "b"]), [[1], [], [2, 3]].flatten()))
    let start = seconds()
    let sum = range(0, 1000)
    print(seconds() - start >= 0.0 && seconds() - start < 60.0)
