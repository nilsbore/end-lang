# Settings of a program, from a document. This is how the parser is meant to be used.
from value import Value, Part, Missing, WrongType

export def type Server = {name: String, host: String, port: i32, timeout: f64, tags: Vec[String]}

export def type OutOfRange = {path: String, message: String}
def ToString^OutOfRange.toString(self: OutOfRange) -> String = self.message

export def type ConfigError = Missing | WrongType | OutOfRange

# From a list such as `[[server]]`. Only the host is needed.
export def servers(document: Value) -> Result[Vec[Server], ConfigError] =
    let result: given Vec[Server] = []
    for part in document.root().get("server")?.list()?: result.mut.push(server(part)?)
    Ok(result)

def server(part: Part) -> Result[Server, ConfigError] =
    let host = part.get("host")?.text()?
    let name = match part.find("name")?:
        | Some(name) => name.text()?
        | None => host
    let port = match part.find("port")?:
        | Some(port) => port_number(port)?
        | None => 80
    let timeout = match part.find("timeout")?:
        | Some(timeout) => timeout.number()?
        | None => 30.0
    let tags: given Vec[String] = []
    match part.find("tags")?:
    | Some(list) =>
        for tag in list.list()?: tags.mut.push(tag.text()?)
    | None => ()
    Ok({name = name, host = host, port = port, timeout = timeout, tags = tags})

def port_number(part: Part) -> Result[i32, WrongType | OutOfRange] =
    let n = part.integer()?
    if n < 1 || n > 65535: return Err(OutOfRange(path = part.path, message = part.path + " should be from 1 to 65535"))
    Ok(i32(n))
