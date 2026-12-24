# What is cleaned up when nobody has it any more, at the end of a block
def type Temp = {path: String, size: i32, cleanup: Cleanup}
def Temp.new(path: String) -> Temp =
    print("open " + path)
    {path = path, size = 0, cleanup = onRelease(fn() => print("  remove " + path))}
def type Report = {title: String, parts: Vec[Temp]}
def type Tree = {n: i32, kids: Vec[Tree], c: Cleanup}
def look(t: Temp) -> () = print("look " + t.path)
def pass_on(t: given Temp) -> Temp = t
def take(t: given Temp) -> () = print("take " + t.path)
def early(stop: bool) -> i32 =
    let t = Temp.new("early")
    let path = t.path
    if stop: return path.len()
    let u = Temp.new("late")
    print("go on")
    path.len() + 1
def result_uses() -> i32 =
    let t = Temp.new("r")
    match Some(t.path):
    | Some(p) =>
        print("still " + p)
        p.len()
    | None => 0
def made(ok: bool) -> Option[Temp] = if ok: Some(Temp.new("made"))
else: None

def main() -> () =
    print("1 the end of the block, not the last use")
    if true:
        let guard = Temp.new("guard")
        let c = Temp.new("c")
        let path = c.path
        print("still need " + path)
    print("2 copies, one of them changed")
    if true:
        let d = Temp.new("d")
        let e = d
        d.size = 5
        look(e)
        print(d.size + e.size)
    print("3 in other types")
    if true:
        let v: given Vec[Temp] = [Temp.new("x"), Temp.new("y")]
        v.mut.pop()
        print("popped")
        let m: given Map[i32, Temp] = Map.new()
        m[1] = Temp.new("m1")
        m[1] = Temp.new("m2")
        print("replaced")
        let report = Report(title = "t", parts = v.share)
        print(report.parts.len())
    print("4 replaced and given away")
    if true:
        let r: given Temp = Temp.new("r1")
        r = Temp.new("r2")
        print("other")
        let g: given Temp = Temp.new("g")
        take(g.give)
        print("after take")
        let back = pass_on(Temp.new("back"))
        print("have " + back.path)
    print("5 leaving early")
    print(early(true))
    print(early(false))
    print(result_uses())
    print("6 loops and patterns")
    for i in range(0, 2):
        let t = Temp.new("l" + i.toString())
        if i == 1: look(t)
    for t in [Temp.new("f1"), Temp.new("f2")]: print("in " + t.path.len().toString())
    match made(true):
    | Some(t) =>
        let n = t.path.len()
        print(n)
    | None => ()
    let (a, b) = (Temp.new("a"), 1)
    print(b)
    print("7 trees, functions and tasks")
    if true:
        let t: Tree = {n = 1, kids = [{n = 2, kids = [], c = onRelease(fn() => print("  kid"))}], c = onRelease(fn() => print("  root"))}
        let count = fn() => t.kids.len()
        print(count())
        let f = Temp.new("task")
        spawn(fn() => look(f)).wait()
        print("after")
    print("8 the end")
