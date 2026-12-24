def type Tree = {n: i32, children: Vec[Tree]}
def type Names = Vec[String]
def type Item = {name: String, price: f64}

def Item.show(self: Item) -> String = self.name + " " + self.price.toString()
def Order^Item.compare(a: Item, b: Item) -> i32 = a.price.compare(b.price)
def Equal^Item.equals(a: Item, b: Item) -> bool = a.name == b.name

def total(tree: Tree) -> i32 =
    let sum = tree.n
    for child in tree.children:
        sum = sum + total(child)
    sum
def deep(n: i32) -> Tree =
    if n == 0: {n = 1, children = []}
    else: {n = 1, children = [deep(n - 1), deep(n - 1)]}
def grow(tree: mut Tree) -> () =
    tree.n = tree.n + 1
    for child in tree.children.mut: grow(child.mut)
def longest(names: Vec[String]) -> String =
    let best = ""
    for name in names:
        if name.len() > best.len(): best = name
    best
def square(x: i32) -> i32 = x * x
def isEven(x: i32) -> bool = x % 2 == 0
def primes(limit: i32) -> Vec[i32] =
    let sieve: given Vec[bool] = []
    for _ in range(0, limit): sieve.mut.push(true)
    let found: given Vec[i32] = []
    for i in range(2, limit):
        if sieve[i]:
            found.mut.push(i)
            let j = i * i
            while j < limit:
                sieve[j] = false
                j = j + i
    found

def main() -> () =
    let v = [3, 1, 2]
    print(v)
    print(v[0] + v[v.len() - 1])
    v[1] = v[1] + 10
    v.mut.push(7)
    print(v)
    let w: given Vec[i32] = v.share
    w[0] = 100
    print((v[0], w[0]))
    print(w.mut.pop())
    print([1, 2, 3].map(square).filter(isEven))
    v.mut.sort()
    print(v)
    v.mut.reverse()
    v.mut.insert(1, 50)
    print(v.mut.remove(0))
    print(v)
    print(v.slice(1, 3))
    print(v.find(50).or(-1) + v.find(51).or(-1))
    print(primes(50))
    let empty: given Vec[String] = []
    print(empty.mut.pop())
    print(empty.first())

    let names: Names = ["b", "ccc", "aa"]
    print(longest(names) + names[0])
    let sorted: given Vec[String] = names.share
    sorted.mut.sort()
    print(sorted.toString() + names.toString())

    let items = [Item(name = "x", price = 2.5), Item(name = "y", price = 1.5)]
    items[1].price = 0.5
    items.mut.sort()
    for item in items: print(item.show())
    for item in items.mut: item.price = item.price * 2
    print(items[0].price + items[1].price)
    print(items.contains(Item(name = "y", price = 9.0)))
    print(items[0] == items[1] || items[0] < items[1])

    let tree = deep(4)
    let copy = tree.share
    grow(tree.mut)
    print(total(tree) * 100 + total(copy))
    tree.children[0].children = []
    print(total(tree))
    let old = replace(tree.children[1].mut, deep(0))
    print((total(old), total(tree)))
    let first = match tree.children.first():
        | None => 0
        | Some(child) => child.n
    print(first)

    let pairs = [(1, "one"), (2, "two")]
    for (n, word) in pairs: print(word + n.toString())
    for (n, word) in pairs.mut:
        n = n * 10
        word = word + "!"
    print(pairs)
    let grid = [[1, 2], [3, 4]]
    grid[1][0] = 30
    print(grid[1][0] + grid[0][1])
    print(grid)
    print(grid == [[1, 2], [30, 4]] && grid != [[1]])
    let big: given Vec[i64] = []
    for i in range(0, 100000): big.mut.push(i64(i) * i64(i))
    let sum = 0
    for x in big: sum = sum + x
    print(sum)
