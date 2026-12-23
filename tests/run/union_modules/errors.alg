from disk import DiskError
export def type NotFound = {path: String, message: String}
export def type Denied = {user: String, message: String}
# A name for several types, which can use names of other modules
export def type FileError = NotFound | Denied
export def type AnyError = FileError | DiskError
