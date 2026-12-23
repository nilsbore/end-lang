from errors import AnyError
from disk import open_it, DiskError

# This has a type with the same name as another module
def type NotFound = {id: i32}

def work(n: i32) -> Result[String, AnyError] =
    if n == 3: return Err(DiskError(sector = 9, message = "disk"))
    Ok(open_it(n)?)

def lookup(n: i32) -> NotFound | DiskError = if n == 0: NotFound(id = 1)
else: DiskError(sector = 2, message = "s")

def main() -> () =
    for n in range(0, 4):
        match work(n):
        | Ok(text) => print(text)
        # Patterns find the types without an import
        | Err(Denied(e)) => print("denied " + e.user)
        | Err(DiskError(e)) => print(e.sector)
        | Err(rest) => print(rest.path + rest.message)
    for n in range(0, 2):
        match lookup(n):
        | NotFound(x) => print(x.id)
        | DiskError(d) => print(d.message)
