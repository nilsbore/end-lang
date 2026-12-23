def type Tree = {n: i32, kids: Vec[Tree]}
def build(depth: i32) -> Tree =
    if depth == 0: {n = 1, kids = []}
    else: {n = 1, kids = [build(depth - 1), build(depth - 1)]}
def total(tree: Tree) -> i32 = tree.kids.fold(tree.n, fn(sum, kid) => sum + total(kid))
def parallel_total(tree: Tree, depth: i32) -> i32 =
    if depth == 0 || tree.kids.isEmpty(): return total(tree)
    let (a, b) = both(fn() => parallel_total(tree.kids[0], depth - 1), fn() => parallel_total(tree.kids[1], depth - 1))
    a + b + tree.n
def slow: Vec[i32] = range_vec(1000)
def slower: i32 = slow.fold(0, fn(a, b) => a + b)
def range_vec(n: i32) -> Vec[i32] = collect(range(0, n))
def is_prime(n: i32) -> bool =
    let i = 2
    while i * i <= n:
        if n % i == 0: return false
        i = i + 1
    n > 1

def main() -> () =
    # Tasks see what was there when they were made
    let data: given Vec[i32] = [1, 2, 3]
    let task = spawn(fn() => data.fold(0, fn(a, b) => a + b))
    data.mut.push(4)
    print((task.wait(), data.len()))
    print(task.wait() + 1)
    let words = spawn(fn() => ["a", "b" + "c"])
    let mine: given Vec[String] = words.wait()
    mine.mut.push("d")
    print((mine.give, words.wait()))

    # Results are in order, and texts and trees go between threads
    print(range_vec(20).parallelMap(fn(x) => x * x))
    print(range_vec(5000).parallelMap(fn(x) => "n" + x.toString()).fold(0, fn(a, b) => a + b.len()))
    let empty: Vec[i32] = []
    print(empty.parallelMap(fn(x) => x + 1))
    let tree = build(12)
    print((total(tree), parallel_total(tree, 6)))
    let trees = range_vec(9).parallelMap(fn(depth) => build(depth))
    print(trees.map(fn(t) => total(t)))
    print(both(fn() => "left", fn() => [1.5]))
    # Everybody needs the same constant first
    print(range_vec(64).parallelMap(fn(x) => slower + x).fold(0, fn(a, b) => a + b))
    # A task that nobody waits for still runs, and tasks can wait for tasks
    let first = spawn(fn() => 20)
    let second = spawn(fn() => first.wait() + 1)
    let third = spawn(fn() => first.wait() + second.wait())
    print(third.wait())

    # Channels
    let (send, receive) = channel()
    let producer = spawn(fn() =>
        for i in range(0, 5): send.put("message " + i.toString())
        5)
    for message in receive: print(message)
    print(producer.wait())
    print(receive.get())

    # Several workers take from one channel and put into another
    let (jobs, todo) = boundedChannel(4)
    let (results, done) = channel()
    for _ in range(0, 6):
        spawn(fn() =>
            for n in todo:
                if is_prime(n): results.put(n))
    spawn(fn() => jobs_into(jobs, 3000))
    let primes: given Vec[i32] = collect(done)
    primes.mut.sort()
    print((primes.len(), primes[primes.len() - 1]))

    # What is left in a channel is released, and nobody has to receive it
    let (unused, gone) = channel()
    unused.put([1, 2, 3])
    unused.put([4])
    print(unused.isOpen() && gone.get().isSome())
    let (nobody, dropped) = channel()
    print(first_only(dropped, nobody))
    # Every thread changes its own copy
    let shared_: Vec[Vec[String]] = range_vec(50).map(fn(i) => ["a" + i.toString(), "b"])
    let lengths = range_vec(2000).parallelMap(fn(i) =>
        let own: given Vec[Vec[String]] = shared_.share
        own[i % 50][0] = "changed"
        own[(i + 1) % 50].mut.push("x")
        own.fold(0, fn(sum, row) => sum + row.len()))
    print(lengths.fold(0, fn(a, b) => a + b))
    print(shared_[3])

def jobs_into(jobs: Sender[i32], n: i32) -> () =
    for i in range(0, n): jobs.put(i)
def first_only(receiver: Receiver[i32], sender: Sender[i32]) -> Option[i32] =
    let endless = spawn(fn() =>
        let i = 7
        while sender.isOpen() && i < 1000000:
            sender.put(i)
            i = i + 1)
    receiver.get()
