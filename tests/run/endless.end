# A `while true:` only ends together with its function, so nothing has to come after it
def type Tree = {value: i32, children: Vec[Tree]}

def next_square(n: i32) -> i32 =
    let k = 0
    while true:
        if k * k >= n: return k * k
        k = k + 1

def words(text: String) -> Result[Vec[String], String] =
    let (found, rest): (Vec[String], String) = ([], text)
    while true:
        match rest.splitOnce(" "):
        | Some((word, more)) =>
            if word.isEmpty(): return Err("two spaces")
            found.mut.push(word)
            rest = more
        | None =>
            found.mut.push(rest)
            return Ok(found)

def first_leaf(tree: Tree) -> ref Tree =
    let at = tree.ref
    while true:
        if at.children.isEmpty(): return at
        at = at.children[0].ref

# In only one of the branches
def choose(n: given i32) -> i32 =
    if n < 0: 0
    else:
        while true:
            n = n + 7
            if n % 5 == 0: return n

# What is kept until the end of the block stays during the loop
def kept(put: Sender[String]) -> i32 =
    let owned: given Vec[String] = ["kept"]
    let cleanup = onRelease(fn() => put.put("released"))
    let n = 0
    while true:
        n = n + 1
        put.put(n.toString())
        if n == 3: return owned.len()

def ticks() -> i32 =
    let (put, get) = channel()
    let clock = every(0.001, fn() => put.put(1))
    let n = 0
    while true:
        n = n + get.get().or(1000)
        if n >= 3: return n

def main() -> () =
    print((next_square(10), words("a b c"), words("a  b")))
    print(first_leaf(Tree(value = 1, children = [Tree(value = 2, children = [Tree(value = 3, children = [])])])).value)
    print((choose(-1), choose(1)))
    let (put, get) = channel()
    print(kept(put))
    for _ in range(0, 4): print(get.get())
    print(ticks())
    let find = fn(start: i32) -> i32 =>
        let n = start
        while true:
            if n % 11 == 0: return n
            n = n + 1
    print(find(23))
    # A task without a result
    let counter = Mutex.new(0)
    let task = spawn(fn() =>
        while true:
            counter.change(fn(n) => n = n + 1)
            if counter.get() > 5: return)
    task.wait()
    print(counter.get())
