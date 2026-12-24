# Reads the settings of a program, with the package in `examples/toml`.
#
#     alg-lang run examples/settings -- a.toml
from toml import parseToml, TomlError
from config import servers, ConfigError

def type Usage = {message: String}
def ToString^Usage.toString(self: Usage) -> String = self.message

def main() -> Result[(), FileError | TomlError | Usage | ConfigError] =
    let path = args().get(0).okOr(Usage(message = "expected the path of a TOML file"))?
    for server in servers(parseToml(readFile(path)?)?)?:
        print(server.name + ": " + server.host + ":" + server.port.toString() + " " + server.tags.toString())
    Ok(())
