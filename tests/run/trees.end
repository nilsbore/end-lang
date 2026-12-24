def type Option for T: type = | None | Some(T)
def type Tree = {key: i32, name: String, left: Option[Tree], right: Option[Tree]}
def type Named = Tree^{owner: String}

def leaf(key: i32) -> Tree = {key = key, name = "n" + key.toString(), left = None, right = None}

def insert(tree: given Option[Tree], key: i32) -> Option[Tree] = match tree:
    | None => Some(leaf(key))
    | Some(node) =>
        if key < node.key: node.left = insert(node.left.give, key)
        elif key > node.key: node.right = insert(node.right.give, key)
        Some(node.give)

def show(tree: Option[Tree]) -> String = match tree:
    | None => "-"
    | Some(node) => "(" + show(node.left) + node.name + show(node.right) + ")"

def rename_all(tree: mut Tree, suffix: String) -> () =
    tree.name = tree.name + suffix

def depth(tree: Tree) -> i32 =
    let left = match tree.left:
        | None => 0
        | Some(node) => depth(node)
    let right = match tree.right:
        | None => 0
        | Some(node) => depth(node)
    1 + if_more(left, right)
def if_more(a: i32, b: i32) -> i32 =
    if a > b: a
    else: b

def key_of(x: {key: i32}) -> i32 = x.key
def left_of(tree: Tree) -> Option[Tree] = tree.left.share
def either(first: bool, a: Tree, b: Tree) -> ref[a, b] Tree =
    if first: a
    else: b

def main() -> () =
    let tree: Option[Tree] = None
    tree = insert(tree.give, 5)
    tree = insert(tree.give, 2)
    tree = insert(tree.give, 8)
    tree = insert(tree.give, 1)
    print(show(tree))
    # Two owners. Changing one leaves the other alone
    let old = tree.share
    tree = insert(tree.give, 9)
    print(show(old))
    print(show(tree))

    let a = leaf(1)
    a.left = Some(leaf(0))
    let b = a.share
    let c: given Tree = a.share
    c.name = "changed"
    rename_all(a.mut, "?")
    print(a.name + " " + b.name + " " + c.name)
    print(depth(a))
    print(key_of(a) + key_of(b))
    # Moving a field out, and putting another back
    let taken = a.left.give
    print(show(taken))
    a.left = taken.give
    a.right = Some(b.share)
    print(show(Some(a.share)))
    print(show(left_of(a)))
    print(either(false, a, c).name)

    # A type with more fields is converted into a tree of its own
    let named: Named = {key = 7, name = "seven", left = Some(leaf(6)), right = None, owner = "me"}
    print(depth(named).toString() + show(Some(named.share)) + named.owner)
    if key_of(named) == 7:
        let moved: Tree = named.give
        print(moved.name)
    else: print(named.name)
