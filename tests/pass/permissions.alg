# known-failure: the current type checker does not support permissions
def type P = {name: String}
def give(p: given P) -> given P = p.give
def pick(a: P, b: P) -> ref[a, b] P = a
def rename(p: mut P) -> () =
    p.name = "new"
def f(p: given P) -> () =
    rename(p.mut)
