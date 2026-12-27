from disk import DiskError
export def type NotFound = {path: String, message: String}
export def type Denied = {user: String, message: String}
# A name for several types, which can use names of other modules
export def type FileError = NotFound | Denied
# Fails with `Denied` too
export def allowed(r: given Result[T, E], user: String) -> Result[T, E | Denied] for T: type, E: type =
    if user != "root": return Err(Denied(user = user, message = "not allowed"))
    Ok(r.give?)
export def type AnyError = FileError | DiskError
