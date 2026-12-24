# Sizes as type parameters, and arrays
def type tensor for T: type, M: size, N: size = {rows: Array[Array[T, N], M]}

def tensor[T, M, N].build(f: mut (i32, i32) -> T) -> tensor[T, M, N] for T: type, M: size, N: size =
    {rows = Array.build(fn(i) => Array.build(fn(j) => f(i, j)))}
def tensor[T, M, N].transposed(self: tensor[T, M, N]) -> tensor[T, N, M] for T: type, M: size, N: size =
    tensor.build(fn(i, j) => self.rows[j][i].share)
def mmul(a: tensor[f64, M, N], b: tensor[f64, N, L]) -> tensor[f64, M, L] for L: size, M: size, N: size =
    tensor.build(fn(i, j) =>
        let sum = 0.0
        for k in range(0, N): sum = sum + a.rows[i][k] * b.rows[k][j]
        sum)
def shape(t: tensor[T, M, N]) -> (i32, i32) for T: type, M: size, N: size = (M, N)
def identity() -> tensor[f64, N, N] for N: size = tensor.build(fn(i, j) => if i == j: 1.0
else: 0.0)
def ToString^tensor[T, M, N].toString(self: tensor[T, M, N]) -> String for T: ToString, M: size, N: size =
    self.rows.toString()

# A trait with a size, and an implementation for one size only
def trait Flat for A: type, T: type, N: size = {flat: (A) -> Array[T, N]}
def Flat[T, 4]^tensor[T, 2, 2].flat(a: tensor[T, 2, 2]) -> Array[T, 4] for T: type =
    [a.rows[0][0].share, a.rows[0][1].share, a.rows[1][0].share, a.rows[1][1].share]
def type Row = Array[i32, 3]
def type Tree = {n: i32, kids: Array[Option[Tree], 2]}
def leaf(n: i32) -> Tree = {n = n, kids = [None, None]}
def total(t: Tree) -> i32 =
    let sum = t.n
    for kid in t.kids:
        match kid:
        | Some(k) => sum = sum + total(k)
        | None => ()
    sum
def bump(a: mut Array[i32, N]) -> () for N: size =
    for x in a.mut: x = x + N
def sum(a: Array[i32, N]) -> i32 for N: size = a.fold(0, fn(x, y) => x + y)

def main() -> () =
    let a = tensor(rows = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]])
    print(shape(a))
    print(a.transposed())
    print(mmul(a, a.transposed()))
    print(mmul(a, identity()))
    print(tensor(rows = [["a", "b"], ["c", "d"]]).flat())

    let v: Array[i32, 4] = [1, 2, 3, 4]
    let w = v
    v[1] = 20
    bump(v.mut)
    print((v, w))
    print((sum(v), sum([1, 2])))
    print((v.len(), v == w))
    let i = 2
    print(v[i] + v[3])
    print(v.map(fn(x) => "n" + x.toString()))
    print(v.toVec())
    let some: Option[Array[i32, 2]] = [1, 2].toArray()
    let none: Option[Array[i32, 2]] = [1, 2, 3].toArray()
    print((some, none))
    let r: Row = [7, 8, 9]
    print(r[0] + r.len())

    # Elements on the heap
    let words: given Array[String, 3] = Array.filled("x" + "y")
    words[1] = words[1] + "z"
    let copy = words
    words[0] = "new"
    print((words, copy))
    let lists: given Array[Vec[i32], 2] = Array.filled([1])
    lists[0].mut.push(2)
    let shared_ = lists.share
    lists[1].mut.push(3)
    print((lists.give, shared_.give))
    let empty: Array[String, 0] = []
    print((empty, empty.len()))
    let t: given Tree = {n = 1, kids = [Some(leaf(2)), Some({n = 3, kids = [None, Some(leaf(4))]})]}
    let before = t.share
    t.kids[0] = None
    print((total(t), total(before)))
    for (n, name) in Array[(i32, String), 2].build(fn(i) => (i, "p" + i.toString())): print(name + n.toString())

    # Keys, functions and matching
    let m: given Map[Array[i32, 2], String] = Map.new()
    m[[1, 2]] = "first"
    m[[2, 1]] = "second"
    print(m[[2, 1]])
    let grid: given Array[Array[i32, 8], 8] = Array.filled(Array.filled(0))
    let mark = fn(x: i32) =>
        grid[x][7 - x] = x
    for x in range(0, 8): mark(x)
    print(grid[3][4] + grid[7][0])
