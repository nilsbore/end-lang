# Copies the lines of a file that contain a word to another file, without reading all of it at once.
#
#     alg-lang run examples/log_lines.alg -- word from.txt to.txt

def copy_lines(word: String, source: String, target: String) -> Result[i32, String] =
    # Both files are closed at the end of this function, whichever way it ends
    let input = match File.open(source):
        | Ok(file) => file
        | Err(reason) => return Err(source + ": " + reason)
    let output = match File.create(target):
        | Ok(file) => file
        | Err(reason) => return Err(target + ": " + reason)
    let count = 0
    for line in input:
        if line.contains(word):
            output.write(line + "\n")
            count = count + 1
    # Only needed to find out if everything was written
    match output.close():
    | Ok(_) => Ok(count)
    | Err(reason) => Err(target + ": " + reason)

def main() -> i32 =
    let words = args()
    if words.len() != 3:
        printError("usage: log_lines word from.txt to.txt")
        return 2
    match copy_lines(words[0], words[1], words[2]):
    | Ok(count) =>
        print(count.toString() + " lines")
        0
    | Err(reason) =>
        printError(reason)
        1
