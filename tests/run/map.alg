def type Tree = {n: i32, kids: Vec[Tree]}
def type Point = {x: i32, y: i32}
def Equal^Point.equals(a: Point, b: Point) -> bool = a.x == b.x && a.y == b.y
def Hash^Point.hash(p: Point) -> u64 = (p.x, p.y).hash()
# As bad as it can be, but still right
def type Bad = {n: i32}
def Equal^Bad.equals(a: Bad, b: Bad) -> bool = a.n == b.n
def Hash^Bad.hash(b: Bad) -> u64 = 7

def main() -> () =
    let ages: given Map[String, i32] = Map.new()
    ages.mut.set("Bo", 40)
    ages.mut.set("Al", 30)
    ages.mut.set("Bo", 41)
    print(ages)
    print((ages.len(), ages.contains("Al"), ages.contains("Cy")))
    print((ages.get("Bo"), ages.get("Cy")))
    ages["Cy"] = 5
    ages["Al"] = ages["Al"] + 1
    for (name, age) in ages: print(name + " " + age.toString())
    for (_, age) in ages.mut: age = age * 2
    print(ages["Al"] + ages["Cy"])
    print((ages.mut.remove("Bo"), ages.mut.remove("Bo")))
    print(ages)

    # Values that are not copied
    let groups: given Map[i32, Vec[String]] = Map.new()
    for word in ["a", "bb", "cc", "d", "eee"]: groups.mut.at(word.len(), []).push(word)
    print(groups)
    groups[2].mut.push("ff")
    groups[1][0] = "z"
    let twos = groups[2].share
    groups[2] = []
    print((twos.give, groups.give))

    # All kinds of keys
    let grid: given Map[(i32, i32), String] = Map.new()
    let (x, y) = (1, 2)
    grid[(x, y)] = "a"
    grid[(y, x)] = "b"
    print(grid[(x, y)] + grid[(2, 1)])
    let points = toMap([(Point(x = 1, y = 2), 1), (Point(x = 2, y = 1), 2)])
    print(points[Point(x = 2, y = 1)])
    print((toMap([([1, 2], 'a'), ([2], 'b')])[[2]], toMap([(Some(1), true), (None, false)]).get(None)))
    let bad: given Map[Bad, i32] = Map.new()
    for i in range(0, 50): bad[Bad(n = i)] = i
    for i in range(0, 50):
        if i % 3 != 0: bad.mut.remove(Bad(n = i))
    let sum = 0
    for (key, value) in bad: sum = sum + key.n + value
    print((bad.len(), sum))
    let trees: given Map[String, Tree] = Map.new()
    trees["x"] = {n = 1, kids = []}
    let old = trees.share
    trees["x"].n = 2
    trees["x"].kids.mut.push({n = 3, kids = []})
    print((old["x"].n, trees["x"].n + trees["x"].kids[0].n))
    match trees.get("x"):
    | Some(tree) => print(tree.kids.len())
    | None => print("none")

    # Many entries, against what they must be
    let big: given Map[i64, i64] = Map.new()
    let n: i64 = 1
    let found = 0
    for i in range(0, 60000):
        n = (n * 1103515245 + 12345) % 2147483648
        let key = n % 9000 - 4500
        if n / 9000 % 3 == 0: big.mut.remove(key)
        else: big[key] = key * 2
    for (key, value) in big:
        if value == key * 2 && big[key] == value: found = found + 1
    let present = 0
    for i in range(-4500, 4500):
        if big.contains(i64(i)): present = present + 1
    print(found == big.len() && present == found && found > 4000)

    print(toMap([(1, 2), (3, 4)]) == toMap([(3, 4), (1, 2)]) && toMap([(1, 2)]) != toMap([(1, 3)]))
    let seen: given Set[String] = Set.new()
    for word in "the cat and the dog and the end".split(" "):
        if !seen.mut.add(word): print("again " + word)
    print(seen)
    for word in seen: print(word)
    print((seen.mut.remove("cat"), seen.contains("cat")))
    print(toSet([3, 1, 3]) == toSet([1, 3]))
    let total = 0
    ages.values().each(fn(age) =>
        total = total + age)
    print(total)
