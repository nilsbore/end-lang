# Names that every module can use without importing them.
# A module's own definitions and imports take precedence over these.
# The compiler supplies the bodies that are `builtin`.

export def trait ToString for T: type = {
    toString: (T) -> String,
}

open ToString^bool
def toString(value: bool) -> String = builtin
close ToString^bool

open ToString^char
def toString(value: char) -> String = builtin
close ToString^char

open ToString^String
def toString(value: String) -> String = builtin
close ToString^String

open ToString^i8
def toString(value: i8) -> String = builtin
close ToString^i8

open ToString^i16
def toString(value: i16) -> String = builtin
close ToString^i16

open ToString^i32
def toString(value: i32) -> String = builtin
close ToString^i32

open ToString^i64
def toString(value: i64) -> String = builtin
close ToString^i64

open ToString^u8
def toString(value: u8) -> String = builtin
close ToString^u8

open ToString^u16
def toString(value: u16) -> String = builtin
close ToString^u16

open ToString^u32
def toString(value: u32) -> String = builtin
close ToString^u32

open ToString^u64
def toString(value: u64) -> String = builtin
close ToString^u64

open ToString^f32
def toString(value: f32) -> String = builtin
close ToString^f32

open ToString^f64
def toString(value: f64) -> String = builtin
close ToString^f64

# `a == b` and `a != b` for types that are not built in call this.
export def trait Equal for T: type = {
    equals: (T, T) -> bool,
}

# `a < b` and the like. The result is negative, zero or positive.
export def trait Order for T: type = {
    compare: (T, T) -> i32,
}

def Equal^bool.equals(a: bool, b: bool) -> bool = a == b
def Equal^char.equals(a: char, b: char) -> bool = a == b
def Equal^String.equals(a: String, b: String) -> bool = a == b
def Equal^i8.equals(a: i8, b: i8) -> bool = a == b
def Equal^i16.equals(a: i16, b: i16) -> bool = a == b
def Equal^i32.equals(a: i32, b: i32) -> bool = a == b
def Equal^i64.equals(a: i64, b: i64) -> bool = a == b
def Equal^u8.equals(a: u8, b: u8) -> bool = a == b
def Equal^u16.equals(a: u16, b: u16) -> bool = a == b
def Equal^u32.equals(a: u32, b: u32) -> bool = a == b
def Equal^u64.equals(a: u64, b: u64) -> bool = a == b
def Equal^f32.equals(a: f32, b: f32) -> bool = a == b
def Equal^f64.equals(a: f64, b: f64) -> bool = a == b

def Order^char.compare(a: char, b: char) -> i32 =
    if a < b: -1
    elif a == b: 0
    else: 1
def Order^String.compare(a: String, b: String) -> i32 =
    if a < b: -1
    elif a == b: 0
    else: 1
def Order^i8.compare(a: i8, b: i8) -> i32 =
    if a < b: -1
    elif a == b: 0
    else: 1
def Order^i16.compare(a: i16, b: i16) -> i32 =
    if a < b: -1
    elif a == b: 0
    else: 1
def Order^i32.compare(a: i32, b: i32) -> i32 =
    if a < b: -1
    elif a == b: 0
    else: 1
def Order^i64.compare(a: i64, b: i64) -> i32 =
    if a < b: -1
    elif a == b: 0
    else: 1
def Order^u8.compare(a: u8, b: u8) -> i32 =
    if a < b: -1
    elif a == b: 0
    else: 1
def Order^u16.compare(a: u16, b: u16) -> i32 =
    if a < b: -1
    elif a == b: 0
    else: 1
def Order^u32.compare(a: u32, b: u32) -> i32 =
    if a < b: -1
    elif a == b: 0
    else: 1
def Order^u64.compare(a: u64, b: u64) -> i32 =
    if a < b: -1
    elif a == b: 0
    else: 1
def Order^f32.compare(a: f32, b: f32) -> i32 =
    if a < b: -1
    elif a == b: 0
    else: 1
def Order^f64.compare(a: f64, b: f64) -> i32 =
    if a < b: -1
    elif a == b: 0
    else: 1

# Printing and stopping

export def print(value: ref T) -> () for T: ToString = printLine(value.toString())

export def printError(value: ref T) -> () for T: ToString = printErrorLine(value.toString())

def printLine(line: String) -> () = builtin
def printErrorLine(line: String) -> () = builtin

# Stop the program because of a mistake in it.
export def panic(message: String) -> () = builtin

# End the program. Zero means that all is well.
export def exit(code: i32) -> () = builtin

# Does nothing.
export def pass: () = ()

# Numbers

export def sqrt(x: f64) -> f64 = builtin
export def floor(x: f64) -> f64 = builtin
export def ceil(x: f64) -> f64 = builtin
export def sin(x: f64) -> f64 = builtin
export def cos(x: f64) -> f64 = builtin
export def exp(x: f64) -> f64 = builtin
export def log(x: f64) -> f64 = builtin
export def pow(x: f64, y: f64) -> f64 = builtin

export def min(a: T, b: T) -> T for T: Order = if b < a: b
else: a
export def max(a: T, b: T) -> T for T: Order = if b > a: b
else: a

# The numbers from `start` up to, but not including, `end`.
export def type Range = {start: i32, end: i32}

export def range(start: i32, end: i32) -> Range = {start = start, end = end}

# Implement this to loop over a type with `for`. Each call gives the next value, and `None` after the last.
export def trait Iterate for T: type, Item: type = {
    next: (mut T) -> Option[Item],
}

def Iterate[i32]^Range.next(self: mut Range) -> Option[i32] =
    if self.start >= self.end: return None
    let value = self.start
    self.start = value + 1
    Some(value)

# Everything that an iterator still gives.
export def collect(values: given I) -> Vec[T] for I: Iterate[T], T: type =
    let result: given Vec[T] = []
    for value in values.give: result.mut.push(value.give)
    result

# Values that may not be there

export def type Option for T: type = | None | Some(T)

export def type Result for T: type, E: type = | Ok(T) | Err(E)

export def Option[T].isSome(self: Option[T]) -> bool for T: type = match self:
    | None => false
    | Some(_) => true

export def Option[T].isNone(self: Option[T]) -> bool for T: type = !self.isSome()

# The value, or `other` if there is none.
export def Option[T].or(self: given Option[T], other: T) -> T for T: type = match self:
    | None => other
    | Some(value) => value

export def Option[T].map(self: Option[T], f: mut (T) -> U) -> Option[U] for T: type, U: type = match self:
    | None => None
    | Some(value) => Some(f(value))

# To say what is wrong if there is no value, as in `line.toInt().okOr("not a number")?`.
export def Option[T].okOr(self: given Option[T], error: E) -> Result[T, E] for T: type, E: type = match self:
    | None => Err(error.give)
    | Some(value) => Ok(value.give)

export def Result[T, E].isOk(self: Result[T, E]) -> bool for T: type, E: type = match self:
    | Ok(_) => true
    | Err(_) => false

export def Result[T, E].isErr(self: Result[T, E]) -> bool for T: type, E: type = !self.isOk()

# The value, or `other` if it failed.
export def Result[T, E].or(self: given Result[T, E], other: T) -> T for T: type, E: type = match self:
    | Ok(value) => value
    | Err(_) => other

# The value without the error.
export def Result[T, E].ok(self: given Result[T, E]) -> Option[T] for T: type, E: type = match self:
    | Ok(value) => Some(value.give)
    | Err(_) => None

export def Result[T, E].map(self: given Result[T, E], f: mut (T) -> U) -> Result[U, E] for T: type, E: type, U: type =
    match self:
    | Ok(value) => Ok(f(value))
    | Err(error) => Err(error.give)

# Change the error, for example to say what the program was doing.
export def Result[T, E].mapErr(self: given Result[T, E], f: mut (E) -> F) -> Result[T, F] for T: type, E: type, F: type =
    match self:
    | Ok(value) => Ok(value.give)
    | Err(error) => Err(f(error))

# What happens when `main` gives a `Result`.
def endWithText(result: given Result[(), E]) -> i32 for E: ToString = match result:
    | Ok(_) => 0
    | Err(error) => failMain(error.toString())

def endWithMessage(result: given Result[(), E]) -> i32 for E: Message = match result:
    | Ok(_) => 0
    | Err(error) => failMain(error.messageText())

# A trait, because an `A | B` does not have the field in the same place as other types.
def trait Message for T: type = {messageText: (T) -> String}
def Message^{message: String}.messageText(error: {message: String}) -> String = error.message

def failMain(message: String) -> i32 =
    printErrorLine("error: " + message)
    1

def ToString^Option[T].toString(self: Option[T]) -> String for T: ToString = match self:
    | None => "None"
    | Some(value) => "Some(" + value.toString() + ")"

def Equal^Option[T].equals(a: Option[T], b: Option[T]) -> bool for T: Equal = match (a.ref, b.ref):
    | (None, None) => true
    | (Some(x), Some(y)) => x == y
    | _ => false

def ToString^Result[T, E].toString(self: Result[T, E]) -> String for T: ToString, E: ToString = match self:
    | Ok(value) => "Ok(" + value.toString() + ")"
    | Err(error) => "Err(" + error.toString() + ")"

def ToString^().toString(self: ()) -> String = "()"

def ToString^(A, B).toString(self: (A, B)) -> String for A: ToString, B: ToString =
    let (a, b) = self
    "(" + a.toString() + ", " + b.toString() + ")"

def ToString^(A, B, C).toString(self: (A, B, C)) -> String for A: ToString, B: ToString, C: ToString =
    let (a, b, c) = self
    "(" + a.toString() + ", " + b.toString() + ", " + c.toString() + ")"

def Equal^(A, B).equals(a: (A, B), b: (A, B)) -> bool for A: Equal, B: Equal =
    let (a1, a2) = a
    let (b1, b2) = b
    a1 == b1 && a2 == b2

def Equal^(A, B, C).equals(a: (A, B, C), b: (A, B, C)) -> bool for A: Equal, B: Equal, C: Equal =
    let (a1, a2, a3) = a
    let (b1, b2, b3) = b
    a1 == b1 && a2 == b2 && a3 == b3

def Order^(A, B, C).compare(a: (A, B, C), b: (A, B, C)) -> i32 for A: Order, B: Order, C: Order =
    let (a1, a2, a3) = a
    let (b1, b2, b3) = b
    let first = a1.compare(b1)
    if first != 0: return first
    let second = a2.compare(b2)
    if second != 0: second
    else: a3.compare(b3)

def Order^(A, B).compare(a: (A, B), b: (A, B)) -> i32 for A: Order, B: Order =
    let (a1, a2) = a
    let (b1, b2) = b
    let first = a1.compare(b1)
    if first != 0: first
    else: a2.compare(b2)

# Change a variable, and get what was in it before.
export def replace(place: mut T, value: T) -> T for T: type =
    let old = place.share
    place = value.give
    old

# Vec. The compiler knows this type: `[a, b]` makes one, `v[i]` is an element, and `for` loops over it.

export def type Vec for T: type = pass

export def Vec[T].new() -> Vec[T] for T: type = []

export def Vec[T].len(self: Vec[T]) -> i32 for T: type = builtin

# An iterator, for functions that take any of them.
export def Vec[T].items(self: Vec[T]) -> Items[T] for T: type = {vec = self.share, at = 0}

export def type Items for T: type = {private vec: Vec[T], private at: i32}

def Iterate[T]^Items[T].next(self: mut Items[T]) -> Option[T] for T: type =
    if self.at >= self.vec.len(): return None
    self.at = self.at + 1
    Some(self.vec[self.at - 1].share)

export def Vec[T].isEmpty(self: Vec[T]) -> bool for T: type = self.len() == 0

export def Vec[T].push(self: mut Vec[T], item: T) -> () for T: type = builtin

export def Vec[T].swap(self: mut Vec[T], i: i32, j: i32) -> () for T: type = builtin

# There must be one.
def Vec[T].takeLast(self: mut Vec[T]) -> T for T: type = builtin

export def Vec[T].pop(self: mut Vec[T]) -> Option[T] for T: type =
    if self.isEmpty(): None
    else: Some(self.mut.takeLast())

# The element at this position, or `None` if there is none. `vec[index]` stops the program then.
export def Vec[T].get(self: Vec[T], index: i32) -> Option[ref T] for T: type =
    if index < 0 || index >= self.len(): None
    else: Some(self[index].ref)

export def Vec[T].first(self: Vec[T]) -> Option[ref T] for T: type =
    if self.isEmpty(): None
    else: Some(self[0].ref)

export def Vec[T].last(self: Vec[T]) -> Option[ref T] for T: type =
    if self.isEmpty(): None
    else: Some(self[self.len() - 1].ref)

export def Vec[T].insert(self: mut Vec[T], index: i32, item: T) -> () for T: type =
    if index < 0 || index > self.len(): panic("cannot insert at index " + index.toString())
    self.mut.push(item.give)
    let i = self.len() - 1
    while i > index:
        self.mut.swap(i, i - 1)
        i = i - 1

export def Vec[T].remove(self: mut Vec[T], index: i32) -> T for T: type =
    if index < 0 || index >= self.len(): panic("cannot remove index " + index.toString())
    for i in range(index, self.len() - 1): self.mut.swap(i, i + 1)
    self.mut.takeLast()

export def Vec[T].clear(self: mut Vec[T]) -> () for T: type =
    self = []

export def Vec[T].extend(self: mut Vec[T], other: Vec[T]) -> () for T: type =
    for item in other: self.mut.push(item.share)

# Like `extend`, but moves the elements.
export def Vec[T].append(self: mut Vec[T], other: given Vec[T]) -> () for T: type =
    other.mut.reverse()
    while !other.isEmpty(): self.mut.push(other.mut.takeLast())

# The elements from `start` up to, but not including, `end`.
export def Vec[T].slice(self: Vec[T], start: i32, end: i32) -> Vec[T] for T: type =
    let result: given Vec[T] = []
    for i in range(start, end): result.mut.push(self[i].share)
    result

export def Vec[T].reverse(self: mut Vec[T]) -> () for T: type =
    for i in range(0, self.len() / 2): self.mut.swap(i, self.len() - 1 - i)

# Call a function for every element, as in `v.each(fn(x) => print(x))`.
export def Vec[T].each(self: Vec[T], f: mut (T) -> ()) -> () for T: type =
    for item in self: f(item)

export def Vec[T].map(self: Vec[T], f: mut (T) -> U) -> Vec[U] for T: type, U: type =
    let result: given Vec[U] = []
    for item in self: result.mut.push(f(item))
    result

# Pairs of the elements at the same position, as many as the shorter one has.
export def Vec[T].zip(self: Vec[T], other: Vec[U]) -> Vec[(T, U)] for T: type, U: type =
    let result: given Vec[(T, U)] = []
    for i in range(0, min(self.len(), other.len())): result.mut.push((self[i].share, other[i].share))
    result

# The elements of all elements, one after the other.
export def Vec[Vec[T]].flatten(self: Vec[Vec[T]]) -> Vec[T] for T: type =
    let result: given Vec[T] = []
    for part in self: result.mut.extend(part)
    result

export def Vec[T].filter(self: Vec[T], keep: mut (T) -> bool) -> Vec[T] for T: type =
    let result: given Vec[T] = []
    for item in self:
        if keep(item): result.mut.push(item.share)
    result

# Combine all elements, as in `v.fold(0, fn(sum, x) => sum + x)`.
export def Vec[T].fold(self: Vec[T], start: U, f: mut (U, T) -> U) -> U for T: type, U: type =
    let result: given U = start.give
    for item in self: result = f(result, item)
    result

export def Vec[T].any(self: Vec[T], test: mut (T) -> bool) -> bool for T: type =
    for item in self:
        if test(item): return true
    false

export def Vec[T].all(self: Vec[T], test: mut (T) -> bool) -> bool for T: type =
    for item in self:
        if !test(item): return false
    true

# The position of the first element that equals this one.
export def Vec[T].find(self: Vec[T], item: ref T) -> Option[i32] for T: Equal =
    for i in range(0, self.len()):
        if self[i] == item: return Some(i)
    None

export def Vec[T].contains(self: Vec[T], item: ref T) -> bool for T: Equal = self.find(item).isSome()

# Smallest first. Equal elements can change their order.
export def Vec[T].sort(self: mut Vec[T]) -> () for T: Order = self.mut.sortWith(fn(a, b) => a.compare(b))

# By a key, as in `people.mut.sortBy(fn(p) => p.age)`.
export def Vec[T].sortBy(self: mut Vec[T], key: mut (T) -> K) -> () for T: type, K: Order =
    self.mut.sortWith(fn(a, b) => key(a).compare(key(b)))

# `compare` gives a negative number if the first comes before the second, and a positive one if after.
export def Vec[T].sortWith(self: mut Vec[T], compare: mut (T, T) -> i32) -> () for T: type =
    let start = self.len() / 2
    while start > 0:
        start = start - 1
        siftDown(self.mut, start, self.len(), compare)
    let end = self.len()
    while end > 1:
        end = end - 1
        self.mut.swap(0, end)
        siftDown(self.mut, 0, end, compare)

# Part of sorting: move an element down until it is larger than the ones below it.
def siftDown(heap: mut Vec[T], start: i32, end: i32, compare: mut (T, T) -> i32) -> () for T: type =
    let root = start
    while 2 * root + 1 < end:
        let child = 2 * root + 1
        if child + 1 < end && compare(heap[child], heap[child + 1]) < 0: child = child + 1
        if compare(heap[root], heap[child]) >= 0: return
        heap.mut.swap(root, child)
        root = child

def ToString^Vec[T].toString(self: Vec[T]) -> String for T: ToString =
    let parts: given Vec[String] = []
    for item in self: parts.mut.push(item.toString())
    "[" + join(parts, ", ") + "]"

def Equal^Vec[T].equals(a: Vec[T], b: Vec[T]) -> bool for T: Equal =
    if a.len() != b.len(): return false
    for i in range(0, a.len()):
        if a[i] != b[i]: return false
    true

# Array: so many elements that the type says how many. It is as large as they are, and needs no space on
# the heap. A literal like `[1, 2, 3]` is an `Array[i32, 3]` where one is expected.

export def type Array for T: type, N: size = pass

# With the same value everywhere.
export def Array[T, N].filled(value: ref T) -> Array[T, N] for T: type, N: size = builtin

# Only if N is 0.
def noElements() -> Array[T, N] for T: type, N: size = builtin

# With what a function gives for each index.
export def Array[T, N].build(f: mut (i32) -> T) -> Array[T, N] for T: type, N: size =
    if N == 0: return noElements[T, N]()
    let result: given Array[T, N] = Array[T, N].filled(f(0))
    for i in range(1, N): result[i] = f(i)
    result

export def Array[T, N].len(self: Array[T, N]) -> i32 for T: type, N: size = N

export def Array[T, N].map(self: Array[T, N], f: mut (T) -> U) -> Array[U, N] for T: type, N: size, U: type =
    if N == 0: return noElements[U, N]()
    let result: given Array[U, N] = Array[U, N].filled(f(self[0]))
    for i in range(1, N): result[i] = f(self[i])
    result

export def Array[T, N].each(self: Array[T, N], f: mut (T) -> ()) -> () for T: type, N: size =
    for item in self: f(item)

export def Array[T, N].fold(self: Array[T, N], start: U, f: mut (U, T) -> U) -> U for T: type, N: size, U: type =
    let result: given U = start.give
    for item in self: result = f(result, item)
    result

export def Array[T, N].toVec(self: Array[T, N]) -> Vec[T] for T: type, N: size =
    let result: given Vec[T] = []
    for item in self: result.mut.push(item.share)
    result

# `None` if the number of elements is another one.
export def Vec[T].toArray(self: Vec[T]) -> Option[Array[T, N]] for T: type, N: size =
    if self.len() != N: return None
    Some(Array[T, N].build(fn(i) => self[i].share))

def ToString^Array[T, N].toString(self: Array[T, N]) -> String for T: ToString, N: size =
    let parts: given Vec[String] = []
    for item in self: parts.mut.push(item.toString())
    "[" + join(parts, ", ") + "]"

def Equal^Array[T, N].equals(a: Array[T, N], b: Array[T, N]) -> bool for T: Equal, N: size =
    for i in range(0, N):
        if a[i] != b[i]: return false
    true

# Hash maps

# A number that is the same for equal values, and mostly differs for others. For a type with fields,
# use the hash of a tuple: `(p.x, p.y).hash()`.
export def trait Hash for T: Equal = {
    hash: (T) -> u64,
}

def Hash^bool.hash(x: bool) -> u64 = builtin
def Hash^char.hash(x: char) -> u64 = builtin
def Hash^String.hash(x: String) -> u64 = builtin
def Hash^i8.hash(x: i8) -> u64 = builtin
def Hash^i16.hash(x: i16) -> u64 = builtin
def Hash^i32.hash(x: i32) -> u64 = builtin
def Hash^i64.hash(x: i64) -> u64 = builtin
def Hash^u8.hash(x: u8) -> u64 = builtin
def Hash^u16.hash(x: u16) -> u64 = builtin
def Hash^u32.hash(x: u32) -> u64 = builtin
def Hash^u64.hash(x: u64) -> u64 = builtin

def Hash^(A, B).hash(x: (A, B)) -> u64 for A: Hash, B: Hash =
    let (a, b) = x
    combinedHash(a.hash(), b.hash())

def Hash^(A, B, C).hash(x: (A, B, C)) -> u64 for A: Hash, B: Hash, C: Hash =
    let (a, b, c) = x
    combinedHash(combinedHash(a.hash(), b.hash()), c.hash())

def Hash^Vec[T].hash(x: Vec[T]) -> u64 for T: Hash =
    let result = x.len().hash()
    for item in x: result = combinedHash(result, item.hash())
    result

def Hash^Array[T, N].hash(x: Array[T, N]) -> u64 for T: Hash, N: size =
    let result: u64 = 0
    for item in x: result = combinedHash(result, item.hash())
    result

def Hash^Option[T].hash(x: Option[T]) -> u64 for T: Hash = match x:
    | None => 0
    | Some(value) => combinedHash(1, value.hash())

def combinedHash(a: u64, b: u64) -> u64 = builtin

# Where to start looking for a hash in a table of this size.
def firstSlot(hash: u64, size: i32) -> i32 = builtin

# Finds values by their key. `map[key]` is the value of a key, which must be there, and `map[key] = value` adds
# or replaces one. `for (key, value) in map` loops in the order in which they were added, but removing one puts
# the last one in its place.
#
# `slots` is a table that is never full. A slot has the position of a key, or -1. Each key is in the
# first slot for its hash, or in one of those that follow without a gap.
export def type Map for K: type, V: type = {
    private allKeys: Vec[K],
    private allValues: Vec[V],
    private hashes: Vec[u64],
    private slots: Vec[i32],
}

export def Map[K, V].new() -> Map[K, V] for K: type, V: type = {allKeys = [], allValues = [], hashes = [], slots = []}

export def toMap(entries: Vec[(K, V)]) -> Map[K, V] for K: Hash, V: type =
    let result: given Map[K, V] = Map[K, V].new()
    for (key, value) in entries: result.mut.set(key.share, value.share)
    result

export def Map[K, V].len(self: Map[K, V]) -> i32 for K: type, V: type = self.allKeys.len()

export def Map[K, V].isEmpty(self: Map[K, V]) -> bool for K: type, V: type = self.allKeys.isEmpty()

export def Map[K, V].contains(self: Map[K, V], key: ref K) -> bool for K: Hash, V: type = self.slotOf(key, key.hash()) >= 0

export def Map[K, V].get(self: Map[K, V], key: ref K) -> Option[ref[self] V] for K: Hash, V: type =
    let slot = self.slotOf(key, key.hash())
    if slot < 0: None
    else: Some(self.allValues[self.slots[slot]].ref)

# Add a value, or replace the one that has this key.
export def Map[K, V].set(self: mut Map[K, V], key: K, value: V) -> () for K: Hash, V: type =
    let hash = key.hash()
    let slot = self.slotOf(key, hash)
    if slot < 0: self.mut.add(key.give, value.give, hash)
    else:
        self.allValues[self.slots[slot]] = value.give

# The value of a key, which can be changed. If there is none, it is added first:
# `groups.mut.at(name, []).push(item)`.
export def Map[K, V].at(self: mut Map[K, V], key: K, initial: V) -> mut[self] V for K: Hash, V: type =
    let hash = key.hash()
    let slot = self.slotOf(key, hash)
    let position = if slot < 0: self.len()
    else: self.slots[slot]
    if slot < 0: self.mut.add(key.give, initial.give, hash)
    self.allValues[position].mut

# In the order of a loop.
export def Map[K, V].keys(self: Map[K, V]) -> ref[self] Vec[K] for K: type, V: type = self.allKeys

export def Map[K, V].values(self: Map[K, V]) -> ref[self] Vec[V] for K: type, V: type = self.allValues

# Take out the value of a key.
export def Map[K, V].remove(self: mut Map[K, V], key: ref K) -> Option[V] for K: Hash, V: type =
    let slot = self.slotOf(key, key.hash())
    if slot < 0: return None
    let position = self.slots[slot]
    self.mut.empty(slot)
    let last = self.len() - 1
    if position != last:
        let other = firstSlot(self.hashes[last], self.slots.len())
        while self.slots[other] != last: other = nextSlot(other, self.slots.len())
        self.slots[other] = position
        self.allKeys.mut.swap(position, last)
        self.allValues.mut.swap(position, last)
        self.hashes.mut.swap(position, last)
    self.hashes.mut.pop()
    self.allKeys.mut.pop()
    self.allValues.mut.pop()

export def Map[K, V].clear(self: mut Map[K, V]) -> () for K: type, V: type =
    self.allKeys = []
    self.allValues = []
    self.hashes = []
    self.slots = []

# What `map[key]` uses. The compiler knows that this number stands for a key that is not there.
def Map[K, V].positionOf(self: Map[K, V], key: ref K) -> i32 for K: Hash, V: type =
    let slot = self.slotOf(key, key.hash())
    if slot < 0: -2147483648
    else: self.slots[slot]

# What a loop uses.
def Map[K, V].positions(self: Map[K, V]) -> Range for K: type, V: type = range(0, self.len())

def nextSlot(slot: i32, size: i32) -> i32 = if slot + 1 == size: 0
else: slot + 1

# The slot of a key, or -1.
def Map[K, V].slotOf(self: Map[K, V], key: ref K, hash: u64) -> i32 for K: Hash, V: type =
    if self.slots.isEmpty(): return -1
    let slot = firstSlot(hash, self.slots.len())
    while self.slots[slot] >= 0:
        let position = self.slots[slot]
        if self.hashes[position] == hash:
            if self.allKeys[position] == key: return slot
        slot = nextSlot(slot, self.slots.len())
    -1

# Add an entry whose key is not there yet.
def Map[K, V].add(self: mut Map[K, V], key: K, value: V, hash: u64) -> () for K: type, V: type =
    # At least a quarter of the slots stays empty.
    let size = self.slots.len()
    if self.len() >= size / 4 * 3:
        self.slots = []
        for _ in range(0, max(8, size * 2)): self.slots.mut.push(-1)
        for position in range(0, self.len()): self.mut.place(position, self.hashes[position])
    self.mut.place(self.len(), hash)
    self.allKeys.mut.push(key.give)
    self.allValues.mut.push(value.give)
    self.hashes.mut.push(hash)

def Map[K, V].place(self: mut Map[K, V], position: i32, hash: u64) -> () for K: type, V: type =
    let slot = firstSlot(hash, self.slots.len())
    while self.slots[slot] >= 0: slot = nextSlot(slot, self.slots.len())
    self.slots[slot] = position

# Empty a slot, and move later ones up that could not be found behind the gap.
def Map[K, V].empty(self: mut Map[K, V], slot: i32) -> () for K: type, V: type =
    let size = self.slots.len()
    let gap = slot
    let next = nextSlot(slot, size)
    while self.slots[next] >= 0:
        let first = firstSlot(self.hashes[self.slots[next]], size)
        # How far each is behind the first slot, around the end of the table.
        if (gap - first + size) % size < (next - first + size) % size:
            self.slots[gap] = self.slots[next]
            gap = next
        next = nextSlot(next, size)
    self.slots[gap] = -1

def ToString^Map[K, V].toString(self: Map[K, V]) -> String for K: ToString, V: ToString =
    let parts: given Vec[String] = []
    for (key, value) in self: parts.mut.push(key.toString() + ": " + value.toString())
    "{" + join(parts, ", ") + "}"

# The order does not matter.
def Equal^Map[K, V].equals(a: Map[K, V], b: Map[K, V]) -> bool for K: Hash, V: Equal =
    if a.len() != b.len(): return false
    for (key, value) in a:
        match b.get(key):
        | None => return false
        | Some(other) =>
            if value != other: return false
    true

# Every value once. `for item in set` loops like a `Map` does.
export def type Set for T: type = {private map: Map[T, ()]}

export def Set[T].new() -> Set[T] for T: type = {map = Map[T, ()].new()}

export def toSet(items: Vec[T]) -> Set[T] for T: Hash =
    let result: given Set[T] = Set[T].new()
    for item in items: result.mut.add(item.share)
    result

export def Set[T].len(self: Set[T]) -> i32 for T: type = self.map.len()

export def Set[T].isEmpty(self: Set[T]) -> bool for T: type = self.map.isEmpty()

export def Set[T].contains(self: Set[T], item: ref T) -> bool for T: Hash = self.map.contains(item)

# Whether it was not there before.
export def Set[T].add(self: mut Set[T], item: T) -> bool for T: Hash =
    if self.map.contains(item): return false
    self.map.mut.set(item.give, ())
    true

# Whether it was there.
export def Set[T].remove(self: mut Set[T], item: ref T) -> bool for T: Hash = self.map.mut.remove(item).isSome()

def ToString^Set[T].toString(self: Set[T]) -> String for T: ToString =
    let parts: given Vec[String] = []
    for item in self: parts.mut.push(item.toString())
    "{" + join(parts, ", ") + "}"

def Equal^Set[T].equals(a: Set[T], b: Set[T]) -> bool for T: Hash = a.len() == b.len() && a.map.allKeys.all(fn(item) => b.contains(item))

# Threads

# Do something at the same time as other things. The task sees everything as it was when it was made. The
# program waits for all tasks before it ends.
export def spawn(work: given () -> T) -> Task[T] for T: type = startTask[T](fn() => [work()])

export def type Task for T: type = pass

def startTask(work: given () -> Vec[T]) -> Task[T] for T: type = builtin

# What the task gives, once it is done. This can be asked for several times.
export def Task[T].wait(self: Task[T]) -> T for T: type =
    let result: given Vec[T] = taskResult(self)
    result.mut.takeLast()

def taskResult(task: Task[T]) -> Vec[T] for T: type = builtin

# Call both functions, at the same time if there is a thread for it.
export def both(f: given () -> A, g: given () -> B) -> (A, B) for A: type, B: type =
    let second = spawn(g)
    let first = f()
    (first.give, second.wait())

# Like `map`, on several threads. The results are in the same order.
export def Vec[T].parallelMap(self: Vec[T], f: (T) -> U) -> Vec[U] for T: type, U: type =
    # Several parts for each thread, since some may take longer than others.
    let size = self.len() / (threads() * 8) + 1
    let parts: given Vec[Task[Vec[U]]] = []
    let start = 0
    while start < self.len():
        let first = start
        let end = min(start + size, self.len())
        parts.mut.push(spawn(fn() =>
            let results: given Vec[U] = []
            for i in range(first, end): results.mut.push(f(self[i]))
            results))
        start = end
    let result: given Vec[U] = []
    for part in parts.give: result.mut.append(part.wait())
    result

# Changes every element, on several threads.
export def Vec[T].parallelEach(self: mut Vec[T], f: (mut T) -> ()) -> () for T: type =
    # From here on, nobody else can see the elements, and each thread gets others.
    ownElements(self.mut)
    let size = self.len() / (threads() * 8) + 1
    let parts: given Vec[Task[()]] = []
    let start = 0
    while start < self.len():
        let first = start
        let end = min(start + size, self.len())
        parts.mut.push(spawn(fn() => changeElements(self, first, end, f)))
        start = end
    for part in parts: part.wait()

def ownElements(vec: mut Vec[T]) -> () for T: type = builtin
def changeElements(vec: Vec[T], first: i32, end: i32, f: (mut T) -> ()) -> () for T: type = builtin

# How many threads work at the same time. That is the number of cores, or `END_THREADS`.
export def threads() -> i32 = threadCount()
def threadCount() -> i32 = builtin

# Connects tasks. What is put into the sender comes out of the receiver, in the same order. Both can be
# copied. `for x in receiver` ends when nobody has the sender any more.
export def channel() -> (Sender[T], Receiver[T]) for T: type = openChannel(0)

# With at most this many values on the way. Whoever puts in more waits.
export def boundedChannel(limit: i32) -> (Sender[T], Receiver[T]) for T: type =
    if limit < 1: panic("a channel needs room for at least one value")
    openChannel(limit)

export def type Sender for T: type = pass

export def type Receiver for T: type = pass

def openChannel(limit: i32) -> (Sender[T], Receiver[T]) for T: type =
    let receiver: Receiver[T] = newReceiver(limit)
    (senderOf(receiver), receiver)

def newReceiver(limit: i32) -> Receiver[T] for T: type = builtin
def senderOf(receiver: Receiver[T]) -> Sender[T] for T: type = builtin

# If nobody has the receiver any more, this does nothing.
export def Sender[T].put(self: Sender[T], value: T) -> () for T: type = channelPut(self, [value.give])

# Whether somebody can still receive something.
export def Sender[T].isOpen(self: Sender[T]) -> bool for T: type = channelIsOpen(self)

# The next value. Waits for one, or gives `None` if there will not be any more.
export def Receiver[T].get(self: Receiver[T]) -> Option[T] for T: type =
    let value: given Vec[T] = channelGet(self)
    value.mut.pop()

# There was no value in time.
export def type TimedOut = {message: String}
def ToString^TimedOut.toString(self: TimedOut) -> String = self.message

# There is nobody who could send something, and nothing is left.
export def type Closed = {message: String}
def ToString^Closed.toString(self: Closed) -> String = self.message

# Like `get`, but does not wait longer than this.
export def Receiver[T].getWithin(self: Receiver[T], seconds: f64) -> Result[T, TimedOut | Closed] for T: type =
    let value: given Vec[T] = channelGetWithin(self, seconds)
    if hasTimedOut(value): return Err(TimedOut(message = "nothing came within " + seconds.toString() + " seconds"))
    value.mut.pop().okOr(Closed(message = "nobody can send anything"))
def channelGetWithin(receiver: Receiver[T], seconds: f64) -> Vec[T] for T: type = builtin
def hasTimedOut(value: Vec[T]) -> bool for T: type = builtin

def Iterate[T]^Receiver[T].next(self: mut Receiver[T]) -> Option[T] for T: type = self.get()

# A value that several tasks can change, one after the other. All copies of a mutex mean the same one.
export def type Mutex for T: type = {private value: Receiver[T], private back: Sender[T]}

export def Mutex[T].new(value: given T) -> Mutex[T] for T: type =
    let (back, taken) = boundedChannel(1)
    back.put(value.give)
    {value = taken, back = back}

# Waits until nobody else uses the value, and lets the function change it. What the function gives is the
# result, which cannot borrow from the value.
export def Mutex[T].change(self: Mutex[T], f: mut (mut T) -> U) -> U for T: type, U: type =
    # Whoever takes the value out of the channel is the only one that has it.
    let taken: given Vec[T] = channelGet(self.value)
    let result = f(taken[0].mut)
    channelPut(self.back, taken.give)
    result

# The value as it is now.
export def Mutex[T].get(self: Mutex[T]) -> T for T: type = self.change(fn(value) => value.share)

def channelPut(sender: Sender[T], value: given Vec[T]) -> () for T: type = builtin
def channelIsOpen(sender: Sender[T]) -> bool for T: type = builtin
def channelGet(receiver: Receiver[T]) -> Vec[T] for T: type = builtin

# Text
#
# A `String` is always valid UTF-8, and a `char` is always a character of Unicode. Lengths and positions of texts
# are in bytes, so they take no time to find. A position in the middle of a character is an error.

# The number of bytes. For characters, there is `text.chars().count()`.
export def String.len(self: String) -> i32 = textLength(self)
def textLength(text: String) -> i32 = builtin

export def String.isEmpty(self: String) -> bool = self == ""

# To go through the characters, as in `for c in text.chars()`.
export def String.chars(self: String) -> Chars = {text = self, at = 0, end = self.len()}

# The characters with their positions.
export def String.charIndices(self: String) -> CharIndices = {chars = self.chars()}

# To go through what people see as characters. Those can be several characters of Unicode, such as a letter with an
# accent of its own, a flag, or a family of emojis. So each is a text.
export def String.graphemes(self: String) -> Graphemes = {text = self, at = 0, end = self.len()}

export def String.graphemeIndices(self: String) -> GraphemeIndices = {graphemes = self.graphemes()}

export def String.bytes(self: String) -> Vec[u8] = builtin

# Whether a character starts or the text ends at this position.
export def String.isCharBoundary(self: String, at: i32) -> bool = builtin

# The part from `start` up to, but not including, `end`, which are positions in bytes.
export def String.slice(self: String, start: i32, end: i32) -> String = match self.get(start, end):
    | Some(part) => part
    | None =>
        let positions = start.toString() + " to " + end.toString()
        panic(positions + " is not a part of this text with " + self.len().toString() + " bytes, or cuts a character")
        ""

# Like `slice`, or `None` if there is no such part.
export def String.get(self: String, start: i32, end: i32) -> Option[String] =
    if start <= end && self.isCharBoundary(start) && self.isCharBoundary(end): Some(sliceText(self, start, end))
    else: None
def sliceText(text: String, start: i32, end: i32) -> String = builtin

# The position of the first place where `part` is.
export def String.find(self: String, part: String) -> Option[i32] = position(findText(self, part))

export def String.findLast(self: String, part: String) -> Option[i32] = position(findLastText(self, part))

def position(at: i32) -> Option[i32] = if at < 0: None
else: Some(at)
def findText(text: String, part: String) -> i32 = builtin
def findLastText(text: String, part: String) -> i32 = builtin

export def String.contains(self: String, part: String) -> bool = containsText(self, part)
def containsText(text: String, part: String) -> bool = builtin

export def String.startsWith(self: String, part: String) -> bool = builtin
export def String.endsWith(self: String, part: String) -> bool = builtin

# What comes after `prefix`, if the text starts with it.
export def String.stripPrefix(self: String, prefix: String) -> Option[String] =
    if self.startsWith(prefix): Some(sliceText(self, prefix.len(), self.len()))
    else: None

export def String.stripSuffix(self: String, suffix: String) -> Option[String] =
    if self.endsWith(suffix): Some(sliceText(self, 0, self.len() - suffix.len()))
    else: None

export def String.split(self: String, separator: String) -> Vec[String] = splitAt(self, separator)
def splitAt(text: String, separator: String) -> Vec[String] = builtin

# What is before and after the first `separator`.
export def String.splitOnce(self: String, separator: String) -> Option[(String, String)] =
    let at = self.find(separator)?
    Some((sliceText(self, 0, at), sliceText(self, at + separator.len(), self.len())))

# The lines without their line breaks. One at the end of the text does not start another line.
export def String.lines(self: String) -> Vec[String] =
    let lines: given Vec[String] = self.split("\n")
    if lines[lines.len() - 1].isEmpty(): lines.mut.pop()
    lines.map(fn(line) => line.stripSuffix("\r").or(line))

# With `other` in every place where `part` is.
export def String.replace(self: String, part: String, other: String) -> String =
    if part.isEmpty(): panic("an empty text cannot be replaced")
    joined(splitAt(self, part), other)

export def String.repeat(self: String, times: i32) -> String = joined(collect(range(0, times)).map(fn(_) => self), "")

# In all scripts that have them. The text can get longer, as with `ß`, which becomes `SS`.
export def String.toUpper(self: String) -> String = upperText(self)
export def String.toLower(self: String) -> String = lowerText(self)
def upperText(text: String) -> String = builtin
def lowerText(text: String) -> String = builtin

# Without white space at the start and end, which includes line breaks, and all that Unicode has.
export def String.trim(self: String) -> String = trimmed(self, true, true)
export def String.trimStart(self: String) -> String = trimmed(self, true, false)
export def String.trimEnd(self: String) -> String = trimmed(self, false, true)
def trimmed(text: String, start: bool, end: bool) -> String = builtin

export def fromChars(chars: Vec[char]) -> String = builtin

# The bytes from `validUpTo` on are not UTF-8.
export def type NotUtf8 = {validUpTo: i32, message: String}
def ToString^NotUtf8.toString(self: NotUtf8) -> String = self.message

export def fromUtf8(bytes: Vec[u8]) -> Result[String, NotUtf8] =
    let valid = validBytes(bytes)
    if valid == bytes.len(): return Ok(textOf(bytes))
    Err({validUpTo = valid, message = "not valid UTF-8 at position " + valid.toString()})
def validBytes(bytes: Vec[u8]) -> i32 = builtin
def textOf(bytes: Vec[u8]) -> String = builtin

# With `\u{fffd}` for everything that is not valid.
export def fromUtf8Lossy(bytes: Vec[u8]) -> String = builtin

# Goes through the characters of a text, from both ends if needed.
export def type Chars = {private text: String, private at: i32, private end: i32}

def Iterate[char]^Chars.next(self: mut Chars) -> Option[char] =
    let c = self.peek()?
    self.at = self.at + c.utf8Len()
    Some(c)

# The last character that is left, which is not given again.
export def Chars.nextBack(self: mut Chars) -> Option[char] =
    if self.at >= self.end: return None
    self.end = self.end - 1
    while !self.text.isCharBoundary(self.end): self.end = self.end - 1
    Some(charAt(self.text, self.end))

# The next character, which stays the next one.
export def Chars.peek(self: Chars) -> Option[char] =
    if self.at >= self.end: None
    else: Some(charAt(self.text, self.at))
def charAt(text: String, at: i32) -> char = builtin

# The position of the next character in the text.
export def Chars.offset(self: Chars) -> i32 = self.at

# The part of the text that is left.
export def Chars.rest(self: Chars) -> String = sliceText(self.text, self.at, self.end)

export def Chars.count(self: Chars) -> i32 = self.fold(0, fn(count, _) => count + 1)
export def Chars.toVec(self: Chars) -> Vec[char] = collect(self)

export def Chars.fold(self: Chars, start: U, f: mut (U, char) -> U) -> U for U: type =
    let result = start.give
    for c in self: result = f(result.give, c)
    result

export def Chars.map(self: Chars, f: mut (char) -> U) -> Vec[U] for U: type =
    let result: given Vec[U] = []
    for c in self: result.mut.push(f(c))
    result

export def Chars.filter(self: Chars, keep: mut (char) -> bool) -> Vec[char] =
    let result: given Vec[char] = []
    for c in self:
        if keep(c): result.mut.push(c)
    result

export def Chars.any(self: Chars, test: mut (char) -> bool) -> bool =
    for c in self:
        if test(c): return true
    false

export def Chars.all(self: Chars, test: mut (char) -> bool) -> bool = !self.any(fn(c) => !test(c))

export def type CharIndices = {private chars: Chars}
def Iterate[(i32, char)]^CharIndices.next(self: mut CharIndices) -> Option[(i32, char)] =
    let at = self.chars.offset()
    Some((at, self.chars.mut.next()?))

# Goes through a text like `Chars`.
export def type Graphemes = {private text: String, private at: i32, private end: i32}

def Iterate[String]^Graphemes.next(self: mut Graphemes) -> Option[String] =
    let found = self.peek()?
    self.at = self.at + found.len()
    Some(found)

# The last one that is left, which is not given again.
export def Graphemes.nextBack(self: mut Graphemes) -> Option[String] =
    if self.at >= self.end: return None
    let (start, end) = (graphemeStart(self.text, self.at, self.end), self.end)
    self.end = start
    Some(sliceText(self.text, start, end))

export def Graphemes.peek(self: Graphemes) -> Option[String] =
    if self.at >= self.end: None
    else: Some(sliceText(self.text, self.at, graphemeEnd(self.text, self.at, self.end)))
def graphemeEnd(text: String, at: i32, end: i32) -> i32 = builtin
def graphemeStart(text: String, start: i32, end: i32) -> i32 = builtin

export def Graphemes.offset(self: Graphemes) -> i32 = self.at
export def Graphemes.rest(self: Graphemes) -> String = sliceText(self.text, self.at, self.end)
export def Graphemes.toVec(self: Graphemes) -> Vec[String] = collect(self)

export def Graphemes.count(self: Graphemes) -> i32 =
    let (at, count) = (self.at, 0)
    while at < self.end:
        at = graphemeEnd(self.text, at, self.end)
        count = count + 1
    count

export def type GraphemeIndices = {private graphemes: Graphemes}
def Iterate[(i32, String)]^GraphemeIndices.next(self: mut GraphemeIndices) -> Option[(i32, String)] =
    let at = self.graphemes.offset()
    Some((at, self.graphemes.mut.next()?))

# Characters. What they are is as in Unicode, for all scripts.
export def char.isAlphabetic(self: char) -> bool = builtin
export def char.isNumeric(self: char) -> bool = builtin
export def char.isAlphanumeric(self: char) -> bool = self.isAlphabetic() || self.isNumeric()
export def char.isWhitespace(self: char) -> bool = builtin
export def char.isUppercase(self: char) -> bool = builtin
export def char.isLowercase(self: char) -> bool = builtin
export def char.isControl(self: char) -> bool = self < ' ' || self >= '\u{7f}' && self < '\u{a0}'
# Only 0 to 9, which `toInt` can read.
export def char.isDigit(self: char) -> bool = self >= '0' && self <= '9'
export def char.isAscii(self: char) -> bool = self < '\u{80}'

# The number of bytes in a text.
export def char.utf8Len(self: char) -> i32 =
    if self < '\u{80}': 1
    elif self < '\u{800}': 2
    elif self < '\u{10000}': 3
    else: 4

# The same if it would become several characters. The functions of `String` do that.
export def char.toUpper(self: char) -> char = upperCase(self)
export def char.toLower(self: char) -> char = lowerCase(self)
def upperCase(c: char) -> char = builtin
def lowerCase(c: char) -> char = builtin

# The character with this number, if there is one. `char(code)` stops the program if not.
export def toChar(code: u32) -> Option[char] =
    if code > 1114111 || code >= 55296 && code < 57344: None
    else: Some(char(code))

export def join(parts: Vec[String], separator: String) -> String = joined(parts, separator)
def joined(parts: Vec[String], separator: String) -> String = builtin

export def String.toInt(self: String) -> Option[i64] =
    let (ok, value) = tryToInt(self)
    if ok: Some(value)
    else: None
def tryToInt(text: String) -> (bool, i64) = builtin

export def String.toFloat(self: String) -> Option[f64] =
    let (ok, value) = tryToFloat(self)
    if ok: Some(value)
    else: None
def tryToFloat(text: String) -> (bool, f64) = builtin

# Input and output

# The next line of the input without its line break, or `None` at the end.
export def readLine() -> Option[String] =
    let (ok, line) = tryReadLine()
    if ok: Some(line)
    else: None
def tryReadLine() -> (bool, String) = builtin

# What can go wrong with a file. The message starts with the path, so it can be shown as it is.

# There is no such file, or the directory for a new one is missing.
export def type NotFound = {path: String, message: String}

export def type NoPermission = {path: String, message: String}

# A file was read that is not valid UTF-8.
export def type NotText = {path: String, message: String}

# Everything else, such as a full disk.
export def type IoError = {path: String, message: String}

def ToString^NotFound.toString(self: NotFound) -> String = self.message
def ToString^NoPermission.toString(self: NoPermission) -> String = self.message
def ToString^NotText.toString(self: NotText) -> String = self.message
def ToString^IoError.toString(self: IoError) -> String = self.message

# All of them. Most functions only have some of these.
export def type FileError = NotFound | NoPermission | NotText | IoError

def type AccessError = NotFound | NoPermission | IoError

# The numbers are those of `problem` in `runtime.c`. 0 means that it worked, and 3 is `NotText`.
def fileError(problem: i32, path: String, reason: String) -> AccessError =
    let message = path + ": " + reason
    if problem == 1: NotFound(path = path, message = message)
    elif problem == 2: NoPermission(path = path, message = message)
    else: IoError(path = path, message = message)

def notText(path: String, reason: String) -> NotText = {path = path, message = path + ": " + reason}

def fileResult(problem: i32, path: String, reason: String) -> Result[(), AccessError] =
    if problem == 0: Ok(())
    else: Err(fileError(problem, path, reason))

# The whole text of a file.
export def readFile(path: String) -> Result[String, FileError] =
    let (problem, text) = tryReadFile(path)
    if problem == 0: Ok(text)
    elif problem == 3: Err(notText(path, text))
    else: Err(fileError(problem, path, text))
def tryReadFile(path: String) -> (i32, String) = builtin

# A file that does not have to be a text.
export def readBytes(path: String) -> Result[Vec[u8], AccessError] =
    let (problem, bytes, reason) = tryReadBytes(path)
    if problem == 0: Ok(bytes)
    else: Err(fileError(problem, path, reason))
def tryReadBytes(path: String) -> (i32, Vec[u8], String) = builtin

export def writeBytes(path: String, bytes: Vec[u8]) -> Result[(), AccessError] =
    let (problem, reason) = tryWriteBytes(path, bytes)
    fileResult(problem, path, reason)
def tryWriteBytes(path: String, bytes: Vec[u8]) -> (i32, String) = builtin

# Replaces the file if there is one.
export def writeFile(path: String, text: String) -> Result[(), AccessError] =
    let (problem, reason) = tryWriteFile(path, text)
    fileResult(problem, path, reason)
def tryWriteFile(path: String, text: String) -> (i32, String) = builtin

export def removeFile(path: String) -> Result[(), AccessError] =
    let (problem, reason) = tryRemoveFile(path)
    fileResult(problem, path, reason)
def tryRemoveFile(path: String) -> (i32, String) = builtin

# The names of the files and directories in a directory, in the order of the alphabet.
export def listDirectory(path: String) -> Result[Vec[String], AccessError] =
    let (problem, names, reason) = tryListDirectory(path)
    if problem != 0: return Err(fileError(problem, path, reason))
    let sorted: given Vec[String] = names.share
    sorted.mut.sort()
    Ok(sorted)
def tryListDirectory(path: String) -> (i32, Vec[String], String) = builtin

# Also makes the directories around it, if they are not there. If it exists already, nothing happens.
export def makeDirectory(path: String) -> Result[(), AccessError] =
    let (problem, reason) = tryMakeDirectory(path)
    fileResult(problem, path, reason)
def tryMakeDirectory(path: String) -> (i32, String) = builtin

# An open file, for reading or writing it bit by bit. It is closed when nobody has it any more. All copies
# mean the same file, and using it after `close` stops the program.
export def type File = {path: String, private number: i64, private cleanup: Cleanup}

# To read it.
export def File.open(path: String) -> Result[File, AccessError] = openFile(path, 0)

# To write it. Replaces the file if there is one.
export def File.create(path: String) -> Result[File, AccessError] = openFile(path, 1)

# To write more at its end.
export def File.append(path: String) -> Result[File, AccessError] = openFile(path, 2)

def openFile(path: String, mode: i32) -> Result[File, AccessError] =
    let (problem, number, reason) = tryOpen(path, mode)
    if problem != 0: return Err(fileError(problem, path, reason))
    Ok({path = path, number = number, cleanup = onRelease(fn() => fileRelease(number))})

# The next line without its line break, or `None` at the end. `for line in file` reads all of them. It
# also ends if the file cannot be read, or is not valid UTF-8, which `close` tells.
export def File.readLine(self: File) -> Option[String] =
    let (ok, line) = fileLine(self.number)
    if ok: Some(line)
    else: None

def Iterate[String]^File.next(self: mut File) -> Option[String] = self.readLine()

# Whether it worked is only known after `close`.
export def File.write(self: File, text: String) -> () = fileWrite(self.number, text)

# Close it now, and tell if anything went wrong since it was opened. If nobody does this, problems are
# printed to the error output.
export def File.close(self: File) -> Result[(), IoError | NotText] =
    let (problem, reason) = fileClose(self.number)
    if problem == 0: Ok(())
    elif problem == 3: Err(notText(self.path, reason))
    else: Err(IoError(path = self.path, message = self.path + ": " + reason))

def tryOpen(path: String, mode: i32) -> (i32, i64, String) = builtin
def fileLine(number: i64) -> (bool, String) = builtin
def fileWrite(number: i64, text: String) -> () = builtin
def fileClose(number: i64) -> (i32, String) = builtin
def fileRelease(number: i64) -> () = builtin

# Calls a function when nobody has this any more, at the end of the block of the last variable with it.
# Put it into a type to clean up after its values, wherever they are copied to:
#
#     {path = path, cleanup = onRelease(fn() => removeFile(path))}
#
# That does not happen after a `panic` or `exit`.
export def onRelease(work: given () -> T) -> Cleanup for T: type = cleanupWith(fn() =>
    work()
    ())

export def type Cleanup = pass

def cleanupWith(work: given () -> ()) -> Cleanup = builtin

# A clock to measure how long something takes, as in `seconds() - start`. It does not say what time it is.
export def seconds() -> f64 = builtin

# Does nothing for this time. Other tasks can use the thread.
export def sleep(seconds: f64) -> () = builtin

# Calls a function once, after this time. If nobody has the result any more before that, it is not called.
export def after(seconds: f64, f: given () -> T) -> Cleanup for T: type = timer(seconds, 0.0, fn() -> () => f())

# Calls a function again and again, with this time between the starts, as long as somebody has the result. It never
# runs twice at the same time. If it takes too long, some calls are left out.
export def every(seconds: f64, f: given () -> T) -> Cleanup for T: type =
    if !(seconds > 0.0): panic("the time between two calls must be more than 0")
    timer(seconds, seconds, fn() -> () => f())

def timer(first: f64, period: f64, f: given () -> ()) -> Cleanup =
    let timer = startTimer(first, period, f)
    onRelease(fn() => stopTimer(timer))

def type Timer = pass
def startTimer(first: f64, period: f64, f: given () -> ()) -> Timer = builtin
def stopTimer(timer: Timer) -> () = builtin

# What was written after the name of the program when it was started.
export def args() -> Vec[String] = builtin
