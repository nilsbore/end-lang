# A trait can have more type parameters. Any type that implements Iterate works with for
def type Countdown = {n: i32}

def Iterate[i32]^Countdown.next(self: mut Countdown) -> Option[i32] =
    if self.n == 0: return None
    self.n = self.n - 1
    Some(self.n + 1)

def largest(values: given I) -> Option[T] for I: Iterate[T], T: Order =
    let result: given Option[T] = None
    for x in values.give:
        result = match result.give:
            | None => Some(x.give)
            | Some(y) => Some(max(x.give, y.give))
    result

def main() -> () =
    for x in Countdown(n = 3): print(x)
    print(largest(Countdown(n = 5)))
    print(largest(["b", "c", "a"].items()))
