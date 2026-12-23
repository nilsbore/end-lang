# known-failure: the current type checker rejects modules that import each other
from even import is_even
def f() -> bool = is_even(4)
