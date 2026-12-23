# Counts words in files on several threads. Without arguments, it uses its own source.
#
#     alg-lang run examples/pipeline.alg -- PLAN.md CLAUDE.md

def count_words(text: String) -> Map[String, i32] =
    let counts: given Map[String, i32] = Map.new()
    for line in text.split("\n"):
        for word in line.split(" "):
            if !word.isEmpty():
                let times = counts.mut.at(word, 0)
                times = times + 1
    counts

# Files go into one channel, and counts come out of another. Each worker takes the next file when it is done
def worker(files: Receiver[String], results: Sender[(String, Map[String, i32])]) -> () =
    for path in files:
        match readFile(path):
        | Ok(text) => results.put((path, count_words(text)))
        | Err(reason) => printError(path + ": " + reason)

def main() -> () =
    let (put_file, files) = channel()
    let (put_result, results) = channel()
    for _ in range(0, threads()): spawn(fn() => worker(files, put_result))
    let paths = if args().isEmpty(): ["examples/pipeline.alg"]
    else: args()
    for path in paths: put_file.put(path)

    # Ends when all workers are done, because nobody can send anything after that
    let total = 0
    for (path, counts) in results:
        total = total + counts.values().fold(0, fn(a, b) => a + b)
    print(total.toString() + " words")

    # The simpler way, when there is nothing to do in between
    let sizes = paths.parallelMap(fn(path) => readFile(path).toString().len())
    print(sizes.len())
