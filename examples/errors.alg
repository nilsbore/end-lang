# Adds up the numbers in files, and tells different errors apart.
#
#     alg-lang run examples/errors.alg -- a.txt b.txt

def type BadNumber = {path: String, line: i32, text: String, message: String}
def type TooLarge = {message: String}

# A name for several types. The first is one as well, for `NotFound | NoPermission | NotText | IoError`
def type SumError = FileError | BadNumber | TooLarge

def number(path: String, line: i32, text: String) -> Result[i64, BadNumber] = match text.trim().toInt():
    | Some(n) => Ok(n)
    | None =>
        let message = path + ":" + line.toString() + ": `" + text + "` is not a number"
        Err({path = path, line = line, text = text, message = message})

# Each `?` returns another type of error, and all of them fit into the result
def sum(path: String) -> Result[i64, SumError] =
    let total = i64(0)
    let line = 0
    for text in readFile(path)?.trim().split("\n"):
        line = line + 1
        total = total + number(path, line, text)?
        if total > 1000000: return Err(TooLarge(message = path + ": the sum is too large"))
    Ok(total)

# A file that is not there counts as 0. What is left in `rest` cannot be a `NotFound` any more
def sum_if_there(path: String) -> Result[i64, NoPermission | IoError | NotText | BadNumber | TooLarge] = match sum(path):
    | Ok(total) => Ok(total)
    | Err(NotFound) => Ok(0)
    | Err(rest) => Err(rest)

# All of the types have a `message`, so nothing here needs to know which one it is
def main() -> Result[(), {message: String}] =
    let total = i64(0)
    for path in args(): total = total + sum_if_there(path)?
    print(total)
    Ok(())
