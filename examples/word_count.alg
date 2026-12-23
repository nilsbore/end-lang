# Counts the words in the files that are given as arguments, or in the input if there are none.
#
#     alg-lang run examples/word_count.alg -- PLAN.md

def type Count = {word: String, times: i32}

# Most frequent first, then by the alphabet
def Order^Count.compare(a: Count, b: Count) -> i32 =
    if a.times != b.times: b.times.compare(a.times)
    else: a.word.compare(b.word)

def add_line(counts: mut Vec[Count], line: String) -> () =
    for word in line.split(" "):
        let word = word.trim()
        if !word.isEmpty(): add_word(counts.mut, word)

def add_word(counts: mut Vec[Count], word: String) -> () =
    for count in counts.mut:
        if count.word == word:
            count.times = count.times + 1
            return
    counts.mut.push({word = word, times = 1})

def add_input(counts: mut Vec[Count]) -> () =
    let going = true
    while going:
        match readLine():
        | None => going = false
        | Some(line) => add_line(counts.mut, line)

def add_file(counts: mut Vec[Count], path: String) -> () = match readFile(path):
    | Ok(text) =>
        for line in text.split("\n"): add_line(counts.mut, line)
    | Err(reason) =>
        printError(path + ": " + reason)
        exit(1)

def main() -> () =
    let counts: given Vec[Count] = []
    let paths = args()
    if paths.isEmpty(): add_input(counts.mut)
    for path in paths: add_file(counts.mut, path)
    counts.mut.sort()
    for count in counts.slice(0, min(10, counts.len())):
        print(count.times.toString() + " " + count.word)
