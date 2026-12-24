# args: one two=2
# stdin: 12\n  x y  \nlast
# exit: 5
# stderr: to the error output
def main() -> i32 =
    let text = "héllo, wörld"
    print(text.len())
    let letters: given Vec[char] = text.chars().toVec()
    letters[0] = 'H'
    letters.mut.reverse()
    print(fromChars(letters))
    print("a,b,,c".split(","))
    print(join("a b c".split(" "), "-") + "|" + "  x ".trim() + "|")
    print("abc".contains("bc") && "abc".startsWith("ab") && !"abc".contains("d") && "".isEmpty())
    print(("-42".toInt(), "4x".toInt(), "9223372036854775808".toInt()))
    print(("-9223372036854775808".toInt(), "".toInt(), "1.5e3".toFloat()))
    print(("0x10".toFloat(), " 1".toFloat()))
    print(args())
    match readLine():
    | None => print("nothing")
    | Some(line) => print(line.toInt().or(0) + 1)
    let count = 0
    let going = true
    while going:
        match readLine():
        | None => going = false
        | Some(line) =>
            count = count + 1
            print("<" + line + ">")
    print(count)
    match readFile("/does/not/exist"):
    | Err(NotFound(e)) => print(e.message)
    | _ => print("?")
    match writeFile("/does/not/exist", ""):
    | Err(NotFound(e)) => print(e.path)
    | _ => print("?")
    # Numbers
    print((i32(3.99), i64(-3.99), f64(7) / 2))
    print((u8(200), i8(-128)))
    print((u32('a'), char(8364), f32(0.1)))
    print(i64(3000000000))
    print(f64(i64(1) * 9007199254740993))
    print((floor(-1.5), ceil(1.2), pow(2.0, 10.0)))
    print((min(3, 2), max("a", "b"), min(1.5, 2.5)))
    printError("to the error output")
    exit(5)
    1
