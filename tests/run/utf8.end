# Texts are UTF-8: lengths and positions are bytes, and never in the middle of a character
# exit: 101
# stderr: 0 to 2 is not a part of this text with 7 bytes, or cuts a character
def words(text: String) -> Vec[String] =
    # A small scanner, with a cursor that looks ahead
    let found: given Vec[String] = []
    let chars = text.chars()
    let going = true
    while going:
        match chars.peek():
        | None => going = false
        | Some(c) =>
            if c.isAlphabetic():
                let start = chars.offset()
                while chars.peek().map(fn(c) => c.isAlphanumeric()).or(false): chars.mut.next()
                found.mut.push(text.slice(start, chars.offset()))
            else: chars.mut.next()
    found

def main() -> () =
    let text = "Grüße"
    print((text.len(), text.chars().count(), text.bytes()))
    for (at, c) in text.charIndices(): print(at.toString() + " " + c.toString() + " " + c.utf8Len().toString())
    print(words("Ünïcode, naïve42 中文; 9x Σίσυφος!"))
    print((text.find("ß"), text.find("x")))
    print((text.slice(4, 6), text.get(3, 4)))
    print(("STRASSE", "straße".toUpper(), "ΣΊΣΥΦΟΣ".toLower()))
    print("\u{3000}\tmid dle\u{a0}\n".trim() + "|")
    print(("a=b=c".splitOnce("="), "x".splitOnce("=")))
    print("one\r\ntwo\n\nthree\n".lines())
    print((fromUtf8([72, 195, 169]), fromUtf8([72, 195]), fromUtf8Lossy([72, 255, 105])))
    print((toChar(233), toChar(55296), "\x41\u{42}"))
    print((text.chars().filter(fn(c) => !c.isAscii()), text.chars().rest(), text.chars().toVec().len()))
    # One picture, made of five characters of Unicode
    print(("👩‍👩‍👧".len(), "👩‍👩‍👧".chars().count(), "👩‍👩‍👧".graphemes().count()))
    for (at, part) in "e\u{301}🇸🇪👩‍👩‍👧क्षि각\r\n!".graphemeIndices(): print(at.toString() + " " + part.trim() + " " + part.chars().count().toString())
    # What a text field does for a backspace
    let typed = "hi 👋🏽".graphemes()
    typed.mut.nextBack()
    print("[" + typed.rest() + "]")
    print(text.slice(0, 2))
    print(text.chars().map(fn(c) => c).len())
    # Stops the program
    print("éaéé".slice(0, 2) + "é".slice(0, 2) + "übrig".slice(0, 2).toUpper())
    let bad = "aéaéa"
    print(bad.slice(0, 2))
