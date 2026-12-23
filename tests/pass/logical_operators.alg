# known-failure: the current type checker does not support logical operators
def f(a: bool, b: bool) -> bool = a && b || !a
