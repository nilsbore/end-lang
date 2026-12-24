# exit: 7
def type Entry = {word: String, notes: (String, String)}
def type Shape = | Dot | Label(String, i32) | Pair(Entry, Entry)

def repeat(text: String, n: i32) -> String =
    let result = ""
    for i in range(0, n):
        result = result + text
    result

def pick(first: bool, a: String, b: String) -> String =
    if first: return a
    b

def entry(word: String) -> Entry = {word = word, notes = (word + "1", word + "2")}

def describe(shape: Shape) -> String = match shape:
    | Dot => "dot"
    | Label(text, n) => repeat(text, n)
    | Pair(a, b) => a.word + b.word

def change(entry: mut Entry, word: String) -> String =
    let old = entry.word
    entry.word = word
    entry.word = entry.word + entry.word
    old

def rebind(text: String) -> String =
    let before = text
    text = text + "!"
    text = text + "!"
    before + text

def make() -> (String) -> String = rebind
def greeting: String = "con" + "stant"
def words: Entry = entry("w")

def main() -> i32 =
    print(repeat("ab", 3))
    print(pick(true, "x" + "y", "z") + pick(false, "x", "y" + "z"))
    let e = entry("e")
    let f = e
    print(change(e.mut, "new" + "er"))
    print(e.word + f.word)
    print(describe(Dot) + describe(Label("hi" + "", 2)) + describe(Pair(e, f)))
    let shape = Label("s" + "s", 1)
    for i in range(0, 3):
        shape = match shape:
            | Label(text, n) => Label(text + i.toString(), n)
            | other => other
    print(describe(shape))
    print(rebind("a" + "b"))
    print(make()("c" + "d"))
    print(greeting + greeting + words.word)
    let unused = "never" + " read"
    let flag = "a" + "b" < "a" + "c" && repeat("x", 2) == "xx"
    if flag: return 7
    print("not reached")
    0
