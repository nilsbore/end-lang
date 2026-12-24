from errors import FileError, NotFound, Denied
export def type DiskError = {sector: i32, message: String}
export def open_it(n: i32) -> Result[String, FileError] =
    if n == 0: return Err(NotFound(path = "p", message = "none"))
    if n == 1: return Err(Denied(user = "u", message = "no"))
    Ok("fine")
