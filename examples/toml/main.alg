# Checks TOML files, and shows or tidies up what is in them. The parser is `parse.alg`.
#
#     alg-lang run examples/toml -- check a.toml b.toml     # says what is wrong and where
#     alg-lang run examples/toml -- json a.toml             # as JSON, with a type for each value
#     alg-lang run examples/toml -- format a.toml           # writes it again
#     alg-lang run examples/toml -- show a.toml title       # what is at a key, such as `servers.alpha.ip`
from value import Value, Part, Missing, WrongType
from parse import parseToml, TomlError
from write import toToml, toTaggedJson

def type Usage = {message: String}

# An error, and the file that it is in
def type InFile = {path: String, error: TomlError}
def ToString^InFile.toString(self: InFile) -> String = self.path + ": " + self.error.toString()
def ToString^Usage.toString(self: Usage) -> String = self.message

def load(path: String) -> Result[Value, FileError | InFile] =
    parseToml(readFile(path)?).mapErr(fn(error) => InFile(path = path, error = error))

def main() -> Result[(), FileError | InFile | Usage | Missing | WrongType] =
    let usage = Usage(message = "usage: toml check FILES, toml json FILE, toml format FILE, or toml show FILE KEY")
    let words = args()
    match (words.get(0), words.len()):
    | (Some("check"), _) =>
        for path in words.slice(1, words.len()):
            load(path)?
            print(path + ": fine")
    | (Some("json"), 2) => print(toTaggedJson(load(words[1])?))
    | (Some("format"), 2) => print(toToml(load(words[1])?).trimEnd())
    | (Some("show"), 3) =>
        let part = load(words[1])?.root()
        for key in words[2].split("."): part = part.get(key)?
        print(toTaggedJson(part.value))
    | _ => return Err(usage)
    Ok(())
