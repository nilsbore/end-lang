def type Option for T: type = | None | Some(T)
def type Tree = {n: i32, next: Option[Tree]}
def type Pair = (i32, String)

def swap(p: (T, U)) -> (U, T) for T: type, U: type =
    let (a, b) = p
    (b.share, a.share)
def divide(a: i32, b: i32) -> (i32, i32) = (a / b, a % b)
def chain(n: i32) -> Tree = {n = n, next = if_more(n)}
def if_more(n: i32) -> Option[Tree] =
    if n > 1: Some(chain(n - 1))
    else: None
def length(t: Tree) -> i32 = match t.next:
    | None => 1
    | Some(u) => 1 + length(u)
def both(a: Option[i32], b: Option[i32]) -> String = match (a, b):
    | (Some(x), Some(y)) => (x + y).toString()
    | (None, None) => "none"
    | (Some(x), _) => "left " + x.toString()
    | (_, Some(y)) => "right " + y.toString()

def main() -> () =
    let (q, r) = divide(17, 5)
    print(q * 10 + r)
    let (s, n) = swap((q, "text" + "!"))
    print(s + n.toString())
    let p: Pair = (7, "seven")
    let (_, name) = p
    print(name)
    print(both(Some(1), Some(2)) + both(None, None) + both(Some(3), None) + both(None, Some(4)))
    let trees = (chain(3), (chain(2), "x"))
    let (first, (second, _)) = trees
    print(length(first) * 10 + length(second))
    let (a, (b, label)) = trees.mut
    a.n = 100
    b.next = None
    label = label + "y"
    let (a, (b, label)) = trees.give
    print(a.n + length(b))
    print(label)
    let (one, tree) = swap((a.give, 1))
    print(one + length(tree))
