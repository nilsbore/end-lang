def type Option for T: type = | None | Some(T)
def type Tree = {key: i32, name: String, left: Option[Tree], right: Option[Tree]}
def type List for T: type = | End | Item(T, List[T])
def type View = {tree: ref Tree, label: String}
def type Pair = {a: Tree, b: Tree}

def leaf(key: i32) -> Tree = {key = key, name = "n" + key.toString(), left = None, right = None}
def node(key: i32, left: given Tree, right: given Tree) -> Tree =
    {key = key, name = "n" + key.toString(), left = Some(left.give), right = Some(right.give)}
def bump(t: mut Tree) -> () =
    t.key = t.key + 100
def show(t: Tree) -> String =
    let left = match t.left:
        | None => ""
        | Some(l) => show(l) + "<"
    let right = match t.right:
        | None => ""
        | Some(r) => ">" + show(r)
    left + t.key.toString() + right

# Results that borrow
def bigger(a: Tree, b: Tree) -> ref[a, b] Tree =
    if a.key > b.key: a
    else: b
def leftmost(t: Tree) -> ref[t] Tree = match t.left:
    | None => t
    | Some(l) => leftmost(l)

# Results that can be changed
def second(p: mut Pair) -> mut[p] Tree = p.b.mut
def rightmost(t: mut Tree) -> mut[t] Tree =
    let is_last = match t.right:
        | None => true
        | Some(_) => false
    if is_last: return t.mut
    match t.right.mut:
    | None => t.mut
    | Some(r) => rightmost(r.mut)
def either(p: mut Pair, first: bool) -> mut[p] Tree =
    if first: p.a.mut
    else: second(p.mut)

# Patterns that change what they match
def rename(t: mut Tree, name: String) -> () =
    t.name = name
    match t.left.mut:
    | None => ()
    | Some(l) => rename(l.mut, name + "l")
    match t.right.mut:
    | None => ()
    | Some(r) => r.name = name + "r"
def add_to_all(list: mut List[i32], by: i32) -> () = match list.mut:
    | End => ()
    | Item(n, rest) =>
        n = n + by
        add_to_all(rest.mut, by)
def sum(list: List[i32]) -> i32 = match list:
    | End => 0
    | Item(n, rest) => n + sum(rest)

# Structs that hold borrows
def view(t: Tree, label: String) -> View = {tree = t, label = label}
def text(v: View) -> String = v.label + show(v.tree)
def inner(v: View) -> ref[v] Tree = v.tree
def keys(list: List[ref Tree]) -> String = match list:
    | End => ""
    | Item(t, rest) => t.key.toString() + "," + keys(rest)
def collect(t: Tree, into: given List[ref Tree]) -> List[ref Tree] =
    let list = match t.left:
        | None => into.give
        | Some(l) => collect(l, into.give)
    let with_this = Item(t.ref, list.give)
    match t.right:
    | None => with_this
    | Some(r) => collect(r, with_this.give)
def push(list: mut List[T], item: T) -> () for T: type =
    let old = list.share
    list = Item(item.give, old.give)

def main() -> () =
    let t = node(5, node(2, leaf(1), leaf(3)), leaf(8))
    let l = t.left
    let same = t
    print(show(same) + " " + leftmost(same).key.toString())
    match l:
    | None => print("none")
    | Some(l) => print(show(l))
    let big = bigger(t, leaf(3))
    print(big.key)

    # Changing `t` is fine once the borrows are not used any more
    let last = rightmost(t.mut)
    bump(last.mut)
    last.key = last.key + 1
    print(show(t))
    let copy = t.share
    bump(rightmost(t.mut))
    let part = t.right.mut
    match part.mut:
    | None => ()
    | Some(r) => r.left = Some(leaf(7))
    print(show(t) + " " + show(copy))
    rename(t.mut, "x")
    match t.left:
    | None => ()
    | Some(l) => match l.left:
        | None => ()
        | Some(l) => print(l.name)

    let p: Pair = {a = leaf(1), b = leaf(2)}
    bump(second(p.mut))
    let a = either(p.mut, true)
    a.name = "first"
    let b = either(p.mut, false)
    b.key = b.key * 2
    print(show(p.a) + p.a.name + show(p.b))
    let n: mut i32 = p.a.key.mut
    n = 42
    print(p.a.key)

    let numbers = Item(1, Item(2, End))
    let before = numbers.share
    add_to_all(numbers.mut, 10)
    print(sum(numbers) + sum(before))

    let v = view(t, "tree ")
    print(text(v) + inner(v).key.toString())
    print(keys(collect(t, End)))
    let refs: List[ref Tree] = End
    push(refs.mut, t.ref)
    push(refs.mut, p.a.ref)
    print(keys(refs))
    let owners: Option[shared Tree] = Some(t.share)
    let twice = (owners, owners)
    match owners:
    | None => ()
    | Some(s) => print(s.key)
