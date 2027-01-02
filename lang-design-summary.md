# Programming Language Design Summary

End combines structural types with names, and traits that can be added to a type later. Programs are compiled to native code, and need no
garbage collector: values have owners, and the compiler checks what is borrowed.

This describes the language as it is. `PLAN.md` has the decisions with their reasons, and what is not done yet. A test checks all examples
in here that are marked as `python`.

## Core Type System Philosophy

### Structural Typing with Nominal Classes
- A type is a set of facts: the names it carries, its fields, and its traits. A value fits where all facts that are asked for are there
- A name in a signature asks for that name. A type that only has the same fields does not fit
- A function that only needs fields asks for them, and takes every type that has them

```python
def type Named = {name: String}
def type Person = Named & {age: i32}

def title(x: Named) -> String = "Dear " + x.name
def shout(x: {name: String}) -> String = x.name.toUpper()

def main() -> () =
    let ada = Person(name = "Ada", age = 36)
    # A `Person` is a `Named`, and also has a name
    print(title(ada) + ", " + shout(ada))
    # This has no name of a type, so `title` does not take it
    print(shout({name = "x"}))
```

### Intersection Types via `&` Operator
- `&` puts facts together: `Named & {age: i32}` has the name `Named` and one more field, and `i32 & Add` is an `i32` that has the trait `Add`
- The result can be used as each of its parts: `Person <: Named` and `Person <: {age: i32}`
- Traits can be chained as bounds: `for T: Add & Print & Order`
- It binds tighter than `|`: `A | B & C` is an `A`, or something that is both a `B` and a `C`
- A method of an intersection has parentheses around it, as in `def (Show & i32).show(self: i32) -> String`, so that `.show` does not
  seem to belong to `i32` alone
- A type has the traits of what it is based on. If `Named` has `Show`, so does `Person`
- **It does not get the traits of its fields.** If `i32` has `Add`, a `{x: i32}` has not. Generic code can use the `Add` of the field. The
  first design wanted this to happen by itself, but nobody can say what `Person + Person` means

## Type Definitions

### Basic Type Definitions
```python
def type Address = {
    street: String,
    city: String,
}

def type Vec3 for T: type = {
    x: T,
    y: T,
    z: T,
}

# Other modules do not see this field, and cannot make such a value
export def type Account = {owner: String, private balance: i64}
export def Account.new(owner: String) -> Account = {owner, balance = 0}
```

```python
# A field with a default can be left out, here and in a document that `FromToml` or `FromJson` reads
def type Server without copy = {host: String, port: u16 = 80, tags: Vec[String] = []}
def local() -> Server = Server(host = "localhost")
def label(text: String, mark: String = "!") -> String = text + mark
def labels() -> Vec[String] = [label("a"), label("a", "?"), label("a", mark = "."), label(**{text = "a"})]
```

`def type A = B` is always a new type, which can be used as a `B`, but not the other way around.

The compiler computes defaults, once, like constants. With `lazy`, the program does it when it first uses them, also once. That is needed for type parameters, as in `lazy items: Vec[T] = []`, where each type has
a value of its own. Only a type with a name can have them, and they are not part of what others ask for: `{port: u16}` means the same everywhere.

### Spreading Fields
`**value` stands for all fields that are needed, in a call or a new value. So a record can get more fields without copying each by hand, and
nothing is overwritten: a field that is there twice is an error.

```python
def type Order = {id: i32, item: String, count: i32}
def type Priced = Order & {price: i64}

def withPrice(order: Order, price: i64) -> Priced = {**order, price}
def worth(price: i64, count: i32) -> i64 = price * i64(count)

def main() -> () =
    let order = Order(id = 1, item = "pen", count = 3)
    print(worth(**withPrice(order, 150)))
```

### Fields by Their Names
In braces, `{name}` is short for `{name = name}`, and `{tags.give}` for `{tags = tags.give}`. In a pattern, the same braces take a value apart. A
pattern only asks for the fields that it lists, so it works for all types that have them, and for what all types in an `A | B` have.

```python
def type Address = {city: String, code: i32}
def type Person = {name: String, age: i32, address: Address}

def make(name: String, age: i32) -> Person = {name, age, address = {city = "Kiel", code = 24103}}

def about(person: Person) -> String = match person:
    | {age = 0, name} => name + " is a baby"
    | {name, address = {city}} => name + " lives in " + city

def main() -> () =
    let {name = who, age} = make("Ada", 36)
    print(who + age.toString())
    for {name} in [make("Bo", 0), make("Cy", 7)]: print(about(make(name, 0)))
```

If a new or moved value has a `Cleanup` that the pattern does not mention, it would be released at once. So that has to be written, as `cleanup = _`.
The same goes for using only a part of it, as in `temporaryDirectory()?.path`, or as a type without the `Cleanup`: keep it in a variable first.
A method can be called on a new value, as in `File.open(p)?.readLine()`, unless its result borrows from it, as with `-> ref[self] Path`.
Who writes a type with a `Cleanup` says with `ref[self]` which results are only good as long as the value is there. That is also for texts and
numbers, where nothing else can tell: a copied path is still a text after its file was removed. A method that makes a function only says `-> () -> String`:
what that can use stays borrowed anyway. With `ref[self]`, it would be a function that was there before.
A function only keeps the fields that it uses. If it needs the `Cleanup` to wait for it, it has to use the whole value, such as by calling a method:
`fn() => self.read()` keeps `self`, and `fn() => self.path` only a path.

### Sum Types (Algebraic Data Types)
```python
def type Shape =
    | Point
    | Circle(f64)
    | Rectangle(f64, f64)

def area(shape: Shape) -> f64 = match shape:
    | Point => 0.0
    | Circle(r) => 3.14159 * r * r
    | Rectangle(w, h) => w * h
```

### One of Several Types
`A | B` is a value of one of these types. It needs no definition, and `match` takes it apart. It is mostly used for errors.

```python
def type TooLong = {message: String, by: i32}
def type Empty = {message: String}

def check(text: String) -> Result[String, TooLong | Empty] =
    if text.isEmpty(): Err(Empty(message = "nothing there"))
    elif text.len() > 5: Err(TooLong(message = "too long", by = text.len() - 5))
    else: Ok(text)

def main() -> () = match check("abcdefgh"):
    | Ok(text) => print(text)
    | Err(TooLong(e)) => print("remove " + e.by.toString())
    # What is left can only be an `Empty`
    | Err(e) => print(e.message)
```

A name for several types is of use in a pattern too: `| Err(StoreError(e)) => ...` is for all of them, and `e` is one of these.

It has the traits that all of them have, also if a method changes the value, as in `Iterate[i32]`. So a function can choose between two iterators:

```python
def numbers(up: bool) -> Range | Skipping[Range] = if up: range(0, 9) else: range(0, 9).skip(5)

def main() -> () = print(collect(numbers(true)))
```

### Tuples and Sizes
`(1, "a")` has the type `(i32, String)`. An `Array[T, N]` has a size that is a part of its type, and functions can have sizes as parameters.
They can be computed, as in `def rest(a: Array[T, N + 1]) -> Array[T, N]`, which cannot be called with an empty array. There is no `-` for parameters, since every size
that a type can say has to exist.

A constant can be a size too, also one that the compiler has to compute first. The type then has its value.
What computes it can use other constants, but no types whose sizes have to be computed too:

```python
def names: Vec[String] = ["x", "y", "z"]
def width: i32 = names.len()
def padded(a: Array[i32, N]) -> Array[i32, N + width] for N: size = a + Array.filled(0)

def main() -> () =
    let five: Array[i32, 5] = padded([1, 2])
    print(five.toVec())
```

Sizes of arguments decide those of results, as in `beside(a: Matrix[M, A], b: Matrix[M, B]) -> Matrix[M, A + B]`:

```python
def dot(a: Array[f64, N], b: Array[f64, N]) -> f64 for N: size =
    let sum = 0.0
    for i in range(0, N): sum = sum + a[i] * b[i]
    sum

def main() -> () =
    let (x, y): (Array[f64, 2], Array[f64, 2]) = ([1.0, 2.0], [3.0, 4.0])
    print(dot(x, y))
```

## Traits System

### Trait Definition
- A trait lists functions. The first type parameter is the type that has the trait
- A trait can ask for another one, and can have more type parameters. These can have defaults, as in `def trait Scale for T: type, By: type = f64 = {scale: (T, By) -> T}`, so `Scale & Vec2` means `Scale[f64] & Vec2`. The same goes for types
- It has no functions with a body

```python
def trait Show for T: type = {
    show: (T) -> String,
}

# Everything with `Loud` has `Show` too
def trait Loud for T: Show = {
    loud: (T) -> String,
}

# A type can implement this several times, for other units
def trait Into for A: type, B: type = {
    into: (A) -> B,
}

def (Show & i32).show(self: i32) -> String = self.toString()
def (Loud & i32).loud(self: i32) -> String = self.show() + "!"
def (Into[f64] & i32).into(self: i32) -> f64 = f64(self)

def twice(x: Loud) -> String = x.show() + x.loud()  # any type with `Loud`

def main() -> () = print(twice(1))
```

### Operators
`a + b` is for everything with the trait `Add` of the library. The others are `Subtract`, `Multiply`, `Divide`, `Remainder`, `Equal` and `Order`, `Negate` for `-a`, and `Index` for `a[key]`. Only the trait counts, and no other function with the same name. Numbers have them too.

```python
def type Vec2 = {x: f64, y: f64}
def (Add & Vec2).add(self: Vec2, other: Vec2) -> Vec2 = {x = self.x + other.x, y = self.y + other.y}
# The other side can have another type, here in `v * 2.0` and `2.0 * v`
def (Multiply[f64] & Vec2).multiply(self: Vec2, by: f64) -> Vec2 = {x = self.x * by, y = self.y * by}
def (Multiply[Vec2, Vec2] & f64).multiply(self: f64, other: Vec2) -> Vec2 = other * self

def sum(all: Vec[T], zero: T) -> T for T: Add = all.fold(zero.share, fn(a, b) => a + b)

# `v += w` changes `v` where it is, with the trait `AddInPlace`. This takes what it offers: `self = self + other`
def AddInPlace & Vec2
def twice(v: mut Vec2) -> () = v += v

def main() -> () = print(sum([1, 2], 0), (2.0 * Vec2(x = 1.0, y = 2.0)).y)
```

### Trait Implementation
- It is always written, for one type and one trait. Nothing gets a trait because it happens to have the right functions
- It can come later than the type, also in another module. It has to be in the module of the trait, that of the type, or that of a type that is an argument of the trait, so that
  there cannot be two that nobody knows about
- It holds everywhere, also for modules that do not import it
- `def Equal & Color` without a body compares all parts, and `def MustUse & Change` is enough for traits without functions

## Open/Close Blocks

A method can be written alone, or in a block that says what the functions in it belong to. Both mean the same.

```python
def type Money = {cents: i64}

# One method
def Money.isDebt(self: Money) -> bool = self.cents < 0

# Several
open Money
def euros(self: Money) -> i64 = self.cents / 100
def new(euros: i64) -> Money = {cents = euros * 100}
close Money

# The functions of a trait
open Order & Money
def compare(a: Money, b: Money) -> i32 = a.cents.compare(b.cents)
close Order & Money

def Equal & Money
def main() -> () = print((Money.new(3).euros(), Money.new(1) < Money.new(2)))
```

## Generic Programming

- `x: Show` is for any type that has the trait, and short for `x: T` with `for T: Show`. So `a: Show, b: Show` can be two types. Also `x: {id: i32} & Show` and `it: given Iterate[i32]`. Only the type of a parameter can be a trait
- `def evens(n: i32) -> Iterate[i32] = range(0, n).filter(fn(x) => x % 2 == 0)` gives a type that only the function knows. Others know the trait, and nothing else. It is on the stack, and as fast as if the type was written. All values that a function gives need the same type
- Both can be a part of another type: `def flat(it: given Iterate[T], f: (T) -> Iterate[U]) -> Iterate[U]`, or `def walk(directory: Path) -> Result[Iterate[Path], NotFound]`. Each of them is a single type, so the values of a `Vec[Show]` all have the same one. For different ones, it is a `Vec[dyn Show]`
- A method of a trait can have such a result: `def trait Numbers for T: type = {numbers: (T) -> Iterate[i32]}`. Each implementation has a type of its own for it, and generic code with `x: Numbers` only knows the `Iterate[i32]`. Then there is no `dyn Numbers`, as nobody would know how large the result is.
- A method of a trait can have type parameters of its own, which each call decides: `def trait Visit for T: type = {visit: (T, U) -> U for U: type}`. Those after the first start with a capital letter, as the next method comes after a comma too. An implementation can ask for less than the trait, but not for more. Such a trait has no `dyn`. What it gives can depend on them: `map: (given S, (T) -> U) -> Iterate[U] for U: type`.
- `dyn Show` is a value of any type with the trait, on the heap, which `x.dyn` makes: `let all: Vec[dyn Show] = [1.dyn, "a".dyn]`. It is for types that nobody knows there, such as those that others add. If all of them are known, an `A | B` is faster, and for a parameter or result, `Show` is enough. It has the methods of the trait, and nobody finds out which type is in there.
  There is none for traits such as `Equal`, which need two values of the same type
- `for T: type` is any type, `for T: Order` one with this trait, and `for T: {name: String}` one with this field
- `for N: size` is a number that is known when the program is compiled
- A generic function is checked once, with what its bounds say. The compiler then makes a version for each type that it is used with

```python
def largest(items: Vec[T]) -> Option[ref T] for T: Order =
    if items.isEmpty(): return None
    let best = 0
    for i in range(1, items.len()): if items[i] > items[best]: best = i
    Some(items[best].ref)

def rename(x: mut T, name: String) -> () for T: {name: String} =
    x.name = name
```

## Ownership and Borrowing

Every variable behaves like a value of its own, and only `mut` shows what somebody else changes. Where something is borrowed instead of copied, and
that would make a difference, the program is rejected.

Every value has an owner, and is released after its last use. The model comes from Dada: everything is written with words, and no types have
lifetimes with names of their own.

- Numbers, texts, and types that only contain those are copied without a word
- Lists, maps, trees, and what contains them move. The compiler asks what is meant: `x.give` hands `x` over, and `x.share` makes another owner
- A share is the same value, and independent from then on. It costs nothing until one of them is changed, which then gets a copy
- A parameter only borrows, also in generic code. `mut` can change what belongs to the caller, and `given` takes it over
- While something is borrowed, it cannot be changed. What a result is borrowed from is a part of the signature, as in `ref[self] T`

```python
def total(v: Vec[i32]) -> i32 = v.fold(0, fn(a, b) => a + b)
def add(v: mut Vec[i32], n: i32) -> () = v.mut.push(n)
def closed(v: given Vec[i32]) -> Vec[i32] =
    v.mut.push(0)
    v
def firstOf(v: Vec[Vec[i32]]) -> ref[v] Vec[i32] = v[0]

def main() -> () =
    let numbers = [1, 2]
    add(numbers.mut, 3)
    let before = numbers.share
    add(numbers.mut, 4)
    print((total(before), total(numbers)))
    # `numbers` cannot be used after this
    print(closed(numbers.give))
    print(firstOf([[1], [2]]))
```

- `without copy` in the definition of a type says that its values move, although they could be copied. A random generator is one, since a
  copy would give the same numbers again
- **A `ref T` is a value that belongs to somebody else.** It can be read, but not changed, and the original cannot be changed or moved until the `ref` is used for the last time. So it is no pointer: nobody can ever see a
  change through it. That also means that a change never copies something behind your back, because somebody else still needs the old value. You get such a copy only where you write `.share`
- **Where a `ref` is written, there is one**, also for a type that is always copied. That goes for the result of a function as in `-> ref[x] Person`, and for one in another type. `f(p).share` or `let own: Person = f(p)` gives one of your own. As a value, such a function has the type `(Person) -> ref Person`
- A `ref` of a record is not the record itself. `people.first()` gives an `Option[ref Person]`, and `people.first().shared()` one with a person of its own.
  `people[0]` has no `ref`, so it is a copy if a `Person` is always copied. Numbers and texts have nothing in them that could be changed, so a `ref` of one is the same
- `x.share` is another owner of all of `x`, and what is borrowed in it stays borrowed. `x.shared()` is for an `Option`, a `Result` or an iterator with a `ref` in it
- Different fields can be changed at the same time, as in `swap(p.left.mut, p.right.mut)`, or with `let a = p.left.mut` and `let b = p.right.mut`. The same field twice is an error, and
  so are two elements of a `Vec`
- `q = [7]` gives the variable another value. After `let q = v`, that leaves `v` as it is. After `let q = v.mut`, `q` stands for `v`, so it changes `v`. The same goes
  for parameters: without `mut`, one can get another value for the function itself. Its fields cannot change, since that looks like a change of what the
  caller has. `let p = p` makes a copy for that
- `onRelease(fn() => ...)` calls a function when nobody has a value any more, for files and the like
- There is no code that turns these checks off

### Functions Without a Name
`fn(x) => x + n` can use the variables around it, be stored and returned. Each has a type of its own. So `f: (i32) -> i32` takes any type that can be called like this, as `x: Show` takes any with a trait.
The program calls it directly, and has nothing on the heap, also for `words.items().map(fn(w) => w.len())` or a function that is returned. `dyn (i32) -> i32` is for a list or field with different ones:

```python
def adder(n: i32) -> (i32) -> i32 = fn(x) => x + n             # one type, which only `adder` knows
def twice(f: (i32) -> i32) -> (i32) -> i32 = fn(x) => f(f(x))  # any function

def type Button = {label: String, action: dyn () -> String}  # on the heap
def button(label: String, action: () -> String) -> Button = {label, action.dyn}

def main() -> () =
    let all: Vec[dyn (i32) -> i32] = [adder(1).dyn, (fn(x) => x * 2).dyn]
    print(twice(adder(3))(1), all.map(fn(f) => f(5)), button("ok", fn() => "done").label)
```

One that changes a variable is for a parameter with the type `mut (A) -> B`. It can only be called and passed on, so nothing else can happen to the variable in the meantime.

A function with a name can be a value too. It can ask for less than it gets: `people.map(title)` works if `title` only needs a `{name: String}`.
It only borrows what it gets. If `eat` takes a `given Tree`, that is `trees.map(fn(tree) => eat(tree.share))`, so that every share is written.

## Collections and Iterators

A **collection** has places, and stays: a list, a map, a tree. An **iterator** gives its items one after the other and is used up then:
a file, the characters of a text, what `items()` of a collection gives. All of this is written in the language itself, and types of a
program can do the same as those of the library.

### Four Words Decide What a Loop Does

Values have an owner, and a value like a list is not copied without a word. The same words mean the same in loops as elsewhere:

| | A collection `c` | An iterator `it` |
|---|---|---|
| `for x in c` | reads: `x` is borrowed | an error, since it has to say what happens to `it` |
| `for x in c.mut` | `x` can be changed, and `c` stays | moves an iterator of the caller forward, who can go on with it |
| `for x in c.give` | takes `c` apart: `x` belongs to the loop | uses up `it` |
| `for x in c.share` | goes through a second owner of the same value | goes through the items, and `it` stays where it is |

Without `.mut`, `x` is a variable of its own, as in `line = line.trim()`. If nothing uses it after it was changed, that is an error, because
it would have no effect. The same goes for the variables of a `match`, and for the fields of a copy, as in `let p = people[0]`.
To change what is in `x`, there is `match x.mut`, and `if let Some(y) = x.mut`.
A parameter without `mut` can also get another value, but only if the function uses it after that.

Iterators that do not change themselves need no word. A file is one, since the system knows how far it was read: `for line in file`.

A loop without a `break` always uses up an iterator, so one over an own iterator has to say `.give`. A second loop over it is an error then, and does not
do nothing silently. With a `break`, `.mut` leaves the rest for later.

### Traits for Collections

| Trait | Members | What it is for |
|---|---|---|
| `Collection[Item, Place]` | `nextPlace`, `itemAt` | `for x in c`, and `c.items()` |
| `CollectionMut[Item, Place]` | `changeAt` | `for x in c.mut` |
| `CollectionGive[I]` | `taken` | `for x in c.give` |
| `Index[Key, Item]` | `elementAt` | `c[key]` |
| `IndexMut[Key, Item]` | `changeElementAt` | `c[key] = x`, `c[key] += x`, `c[key].name = x` and `c[key].mut` |
| `CollectionFrom[Item]` | `empty`, `addItem` | `gather(items)` and `c.mut.addAll(items)` |

A place says where an item is. It can be of any type: a position, two of them for a grid, the path to a node of a tree. `nextPlace` gives the
first one for `None`, and `None` after the last. A loop has one item at a time, which is borrowed directly from the collection. So what
a loop finds can be returned, and nothing has to be trusted for changing items.

```python
def type Grid without copy = {rows: Vec[Vec[String]]}

open Collection[String, (i32, i32)] & Grid
def nextPlace(self: Grid, place: given Option[(i32, i32)]) -> Option[(i32, i32)] =
    let (y, x) = match place:
        | Some((y, x)) => (y, x + 1)
        | None => (0, 0)
    while y < self.rows.len():
        if x < self.rows[y].len(): return Some((y, x))
        y = y + 1
        x = 0
    None
def itemAt(self: Grid, place: (i32, i32)) -> ref[self] String =
    let (y, x) = place
    self.rows[y][x]
close Collection[String, (i32, i32)] & Grid

def (CollectionMut[String, (i32, i32)] & Grid).changeAt(self: mut Grid, place: (i32, i32)) -> mut[self] String =
    let (y, x) = place
    self.rows[y][x].mut

# An index is a trait of its own, since its key can be something else, as in a `Map`. Here, it takes what the trait offers: the places of a loop
def Index[(i32, i32), String] & Grid
def IndexMut[(i32, i32), String] & Grid

def main() -> () =
    let grid: Grid = {rows = [["a", "b"], ["c"]]}
    for cell in grid.mut: cell = cell + "!"
    for cell in grid: print(cell)
    grid[(1, 0)] += grid[(0, 1)]
    print(grid.items().join(" "))
```

A type around another collection passes the calls on:

```python
def type Bag without copy = {private things: Vec[String]}

open Collection[String, i32] & Bag
def nextPlace(self: Bag, place: given Option[i32]) -> Option[i32] = self.things.nextPlace(place.give)
def itemAt(self: Bag, place: i32) -> ref[self] String = self.things.itemAt(place)
close Collection[String, i32] & Bag

def (CollectionGive[Taken[String]] & Bag).taken(self: given Bag) -> Taken[String] = self.things.give.taken()

open CollectionFrom[String] & Bag
def empty() -> Bag = {things = []}
def addItem(self: mut Bag, item: given String) -> () = self.things.mut.push(item.give)
close CollectionFrom[String] & Bag

def main() -> () =
    let bag: Bag = gather("a b c".split(" ").items())
    bag.mut.addAll(["d"].items())
    for thing in bag.give: print(thing)
```

`Vec`, `Array`, `Map` and `Set` implement these traits as well. Exceptions:

- The items of a `Set` cannot be changed, since their value decides where they are
- `for (key, value) in map.mut` changes the values of a `Map`. A pair with a part that can be changed is not a type, so generic code gets
  `map.mut.valuesMut()`, whose items are the values
- An `Array` has a fixed size, so nothing can be added to it

### Iterators

```python
def type Countdown without copy = {left: i32}

def (Iterate[i32] & Countdown).next(self: mut Countdown) -> Option[i32] =
    if self.left == 0: return None
    self.left = self.left - 1
    Some(self.left + 1)

# The caller can go on with the iterator
def firstEven(items: mut I) -> Option[i32] for I: Iterate[i32] =
    for n in items.mut: if n % 2 == 0: return Some(n)
    None

def main() -> () =
    let count = Countdown(left = 5)
    print((firstEven(count.mut), firstEven(count.mut)))
    let words = ["one", "three", "five"]
    let long: Map[String, i32] = gather(words.items().filter(fn(word) => word.len() > 3).map(fn(word) => (word, word.len())))
    print(long)
```

- `map`, `filter`, `take`, `skip`, `enumerate` and `zip` give another iterator. They do nothing until somebody asks for the items, so no
  list is made in between. It is an error to do nothing with their result
- `fold`, `any`, `all`, `count`, `first`, `max`, `min` and `join` go through the items right away
- `items()` only borrows. `people.items().shared()` gives a share of each item, and `people.first().shared()` one of the first
- `collect(items)` makes a `Vec`, and `gather(items)` the collection that is expected
- For items that can be an error, `gatherOk(items)` gives a collection of all values, or the first error. `gatherAll(items)` gives all errors instead
- Functions that take any iterator ask for `for I: Iterate[T], T: type`. They are called with `c.items()`, which says that `c` is only read
- `map` and so on are methods of every iterator, also of those of a program. The library implements them once, for all of them

`Iterate` is defined `for T: type without copy`. With a copy, a function would move only that forward, and nobody would notice. That is checked
where the trait is implemented. Iterators that never change themselves can still be copied, such as the receiver of a channel.

### Generators

```python
def type Folder without copy = {name: String, folders: Vec[Folder]}

# In the order in which somebody would read them
def all(folder: Folder) -> Iterate[ref Folder] =
    let next = [folder.ref]
    while let Some(folder) = next.mut.pop():
        for i in range(0, folder.folders.len()): next.mut.push(folder.folders[folder.folders.len() - 1 - i].ref)
        yield folder

def numbers(lines: given Iterate[String]) -> Iterate[Result[i64, String]] =
    for line in lines.give:
        if line.isEmpty(): return
        yield Ok(line.toInt().okOr("`" + line + "` is no number")?)

def main() -> () =
    let folder = Folder(name = "a", folders = [Folder(name = "b", folders = []), Folder(name = "c", folders = [])])
    for x in all(folder): print(x.name)
    print(all(folder).map(fn(x) => x.name).join(" "))
    print(gatherOk(numbers(["1", "2", "", "x"].items())).map(fn(all: Vec[i64]) => all.len()))
```

- A function with a `yield` gives an `Iterate[T]`, and is an iterator like all others. It starts when somebody asks for the first value, stops after each `yield`, and is done at its end or a `return`
- Its variables are in the iterator, which is on the stack. `it.share` goes on by itself from the same place, and a `Cleanup` happens when the function gets to the end of its block, or nobody has the iterator any more
- `x?` gives the error as the last value, if the values are a `Result`. Without a value in an `Option`, it is done
- It can borrow from its parameters, and its values can too. But it goes on when the call is over. So it has no `mut` parameters, and no `x.mut` is kept until after a `yield`: `for x in v.mut` with a `yield` in it is an error
- One that calls itself needs the heap, as in `let inner: dyn Iterate[i32] = walk(kid).dyn`. A list of what comes next is several times as fast, as above

### What a Trait Says About Borrowing

```python
def trait Shelf for C: type, Item: type = {
    # Borrowed from the shelf, and not from the name
    find: (shelf: C, name: String) -> ref[shelf] Item,
    # Not borrowed from the shelf, but it can be from what that refers to
    best: (C) -> Option[Item],
}
```

What a method gives is only borrowed from an argument if the trait says so, with `ref[name]`, or with a parameter that is a `ref`. Generic
code relies on that, and implementations are checked for it. So the items of an iterator can be kept while it moves on.

### Why Like This

- **Places, and no iterators that change something.** An iterator with a changeable reference to the list would need `mut` inside of types.
  Every type can be shared, and sharing such a reference would give two ways to change the same item
- **No body that becomes a function.** A collection could call the body of the loop, as in Go. That is faster for trees, but code that looks like
  a part of a function would run in another one. `tree.each(fn(node) => ...)` does it visibly
- **No conversion without a word.** A collection does not turn into an iterator on its own, so `items()`, `taken()` and `chars()` are written

## Errors

A function that can fail gives a `Result[T, E]`. `?` takes the value out, or returns the error. The error converts to what the function fails with:
to a type with more alternatives, or to one that only asks for a field.

```python
def type BadNumber = {message: String, text: String}

def number(text: String) -> Result[i64, BadNumber] = text.toInt().okOr({message = "`" + text + "` is no number", text = text})

def sum(file: Path) -> Result[i64, FileError | BadNumber] =
    let total = i64(0)
    for line in readFile(file)?.lines(): total = total + number(line)?
    Ok(total)

# Here, all that matters is the message
def main() -> Result[(), {message: String}] =
    match sum(path("numbers.txt")):
    | Err(NotFound) => print("there is no such file")
    | Err(e) => return Err(e)
    | Ok(n) => print(n)
    Ok(())
```

- It is an error to do nothing with a `Result`. `let _ = f()` says that it does not matter
- `r.orPanic()` stops the program if there is an error. It is for what can only fail if the program itself is wrong
- A mistake in the program, such as an index that is too large or a number that overflows, stops it with the place of the mistake

## Module System

- A file is a module, and a directory with a `mod.end` too. `math/geometry.end` is `math.geometry`
- Only what is marked with `export` can be used by others
- A package is a directory with a `dacapo.toml`, which names other packages that it needs
- `dacapo doc` makes pages from the comments above what a package exports

```
from math.geometry import area, Shape
export from shapes import Circle

export def type Number = {value: i32}
```

All types at the boundaries of functions are written. So a module can be checked without looking into the bodies of others, and all of them are
compiled at the same time. They can also import each other.

## C Libraries
A module can have a C file next to it. `def f(...) -> T = c` is a function in there, and `def type Handle without copy = c` something that only C can
use, and that it releases when nobody has it any more:

```
# sqlite/raw.end                                              # sqlite/raw.c
def type Connection without copy = c
def lastRow(database: Connection) -> i64 = c                  int64_t raw_lastRow(raw_Connection *database) { ... }
```

C can also call a function that it gets as an argument, as long as its own one runs, as in `def each(db: Connection, f: mut dyn (i32) -> bool) -> () = c`.
With `given`, it can keep the function and call it later, as for `def onClick(button: Widget, f: given dyn () -> ()) -> () = c`.

The language itself has no pointers and no `unsafe`: whatever could go wrong with memory is in the C files. `clang` checks them against a header that the
compiler makes from the End module. Packages use the source of the C library, so that it can be compiled for every system. Their `dacapo.toml`
says that there is C code, and can have an address and a checksum for it, as in `examples/sqlite`, which is a package with all of SQLite.

## The Library
What every program can use needs no import: lists, maps, texts, files, tasks and time. Everything else is in modules that are only checked
and compiled if somebody imports them:

- **Data:** `std.json`, `std.toml`, `std.csv`, `std.encoding`, `std.compress`, `std.hash`, `std.regex`
- **The network:** `std.net`, `std.tls`, `std.url`, `std.http`, `std.websocket`, `std.server`, `std.https`
- **The computer:** `std.files`, `std.process`, `std.cli`, and `std.log` for messages with levels and fields
- **The rest:** `std.date`, `std.math`, `std.random`, and `std.cycles` for data that refers to itself, with a `Pool` and `Weak`

```python
from std.regex import regex, BadRegex

def main() -> Result[(), BadRegex] =
    let date = regex(r"(?<year>\d{4})-(?<month>\d\d)")?
    for found in date.findAll("from 2024-03 to 2025-04").give:
        print(found.named("month").or("") + "/" + found.named("year").or(""))
    Ok(())
```

It tries to make mistakes impossible instead of warning of them. `copyFile` does not replace anything, an answer such as 404 is an error, every
connection of `std.tls` is checked, what others compressed has a limit, and no pattern can take forever.

## Control Flow

- `if`/`elif`/`else` and `match` are values, and so are loops with a `break x`
- Conditions are put together with `and`, `or` and `not`, which only evaluate what they need. As in Python, `not` takes a whole comparison:
  `not a == b` is `not (a == b)`, and `not a and b` is `(not a) and b`. After a dot they are names, as in `option.or(0)`
- `0xff`, `0b101` and `0o755` are whole numbers too. Their bits have methods and no operators: `a.bitAnd(b)`, `bitOr`, `bitXor`, `bitNot()`, `shiftLeft(3)` and `shiftRight(3)`
- If the result of `+`, `-` or `*` does not fit, the program stops. Where that is no mistake, `a.wrappingAdd(b)` leaves out the bits that have no place, `a.checkedAdd(b)` is an `Option`, and `a.saturatingAdd(b)` gives the nearest number that fits.
  The same goes for `Subtract` and `Multiply`
- A variable can be assigned to, and so can what a call gives as a `mut[...]`, and a field or element of these: `people.mut.at(id).name = "Ada"`. If a call gives a value of its own, that is an error, since nobody would see the change
- `match` has to cover all cases. Patterns can be nested, and can be numbers and texts. `| 1 | 2 =>` is for both, `| Left(t) | Right(_, t) =>` needs the same variables in each, and `| n if n > 2 =>` has a condition, which can only read. If that is
  false, the next arm is tried
- `if let` and `while let` are for a single pattern, also together with other conditions. The `else` of a `let` has to leave the function. Without an `else`, a
  pattern cannot ignore a value that must be used, such as a `Result`. `.ok()` and `.err()` say which half does not matter
- `let` makes a variable, which can be changed with `=`. `return` ends the function from everywhere
- `break` stops the closest loop, and `continue` goes on with its next round. The `else` of a loop is for when nothing stopped it
- With `break x`, a loop has a value. Then it needs an `else`, unless it is a `while true:`

```python
def describe(n: i32, unit: String) -> String = match (n, unit):
    | (0, _) => "nothing"
    | (1, "day") => "a day"
    | _ => n.toString() + " " + unit + (if n == 1: "" else: "s")

def size(n: i32) -> String = match n:
    | 0 | 1 => "small"
    | n if n < 0 => f"{-n} too few"
    | _ => "large"

def total(lines: Vec[String]) -> Result[i64, String] =
    let Some(title) = lines.first() else: return Err("there are no lines")
    let sum: i64 = 0
    for line in lines[1..]:
        if let Some((_, amount)) = line.splitOnce(": ") and let Some(n) = amount.toInt(): sum = sum + n
        else: return Err(title + " has a line without a number")
    Ok(sum)

def firstOver(words: Vec[String], limit: i32) -> String =
    let found = for word in words:
        if word.len() > limit: break word
    else: "none"
    "longer than " + limit.toString() + ": " + found

def main() -> () =
    print(firstOver(["a", "tea"], 2))
    let left = 3
    while left > 0:
        print(describe(left, "day"))
        left = left - 1
    if let Some(e) = total(["Costs", "tea"]).err(): print(e)
    while let Some(line) = readLine() and line != "end": print(line)
```

`list[a..b]` is a part of a list, without a copy. `list[a..]` goes up to the end, and `list[..b]` starts at the first element. Its type is `Slice[T]`. It borrows the list, like `list[i]`:

```python
def sum(all: Slice[i32]) -> i32 =  # takes a whole `Vec` too
    if all.len() < 2: return all.first().or(0)
    let half = all.len() / 2
    sum(all[..half]) + sum(all[half..])

def latest(names: given Vec[String]) -> Slice[String] = names[1..]  # moves the whole list, like `return names`

def main() -> () =
    let list = [1, 2, 3, 4]
    let kept = list[2..].share  # another owner of the list, independent from then on
    list.mut.push(5)
    print(sum(list), kept, list[1..3].toVec())  # `toVec` makes a list of its own
```

A `Slice` has all methods that only read a list. It cannot grow, but `list[a..b].mut` changes that part of the list: as in `list[2..].mut.sort()`, for a parameter that is a `mut Slice[T]`, and in `for x in list[..2].mut: x = 0`. A part that is not there stops the program.

`text[a..b]` is a `String`, with positions in bytes. Parts with more than 64 bytes are no copies either, which keeps the whole text in the memory. `part.copied()` does not.


### Texts With Values in Them

```python
def summary(files: Vec[String], size: f64) -> String =
    let count = files.len()
    f"{count} file{(if count == 1: "" else: "s")} with {size:.1} MB: {files.items().join(", ")}"

def row(name: String, count: i32, price: f64) -> String = f"{name:<20}{count:>6}{price:>10.2}"
```

With an `f` in front, there can be any expression between `{` and `}`. It is code like everywhere else, needs `ToString`, and becomes a text before the next one is
looked at. `{{` and `}}` are braces. Without the `f`, braces mean nothing.

After a `:`, there can be a format: `<20` and `>6` are for columns, `.2` for digits after the point, and `02` for zeros in front of a whole number. There are no others, since a
method such as `moment.text(Local)` says more.

```python
def page(title: String) -> String = f"""
    <h1>{title}</h1>
      <p>This is indented by two spaces.</p>
    """

def number: String = r"\d+(\.\d+)?"
```

`"""` is for several lines. How far the last one is indented is left out of all of them, so a text can be indented like the code around it. With an `r`, a text has no
escapes, and `rf` is for both.

## Constants

```python
def day: i32 = 60 * 60 * 24
def primes: Vec[i32] = collect(range(2, 100)).filter(isPrime)
def isPrime(n: i32) -> bool = range(2, n).all(fn(d) => n % d != 0)
def lazy start: Instant = Instant.now()
```

- The compiler computes them, with whatever functions they need. So a table costs nothing when the program runs
- If that would stop the program, such as with an overflow or a wrong pattern for `regex`, it is an error of the compiler
- `const` does the same for a part of a function: `(const regex("[0-9]+").orPanic()).isIn(text)`. It takes everything after it, and cannot use variables or type parameters
- `const for x in (1, "a"): print(x)` goes through a tuple, whose values can have different types. The body is there once for each of them. It also goes through lists that the compiler can compute, and then a
  `const` in the body can use the item. Two tuples go together as in `const for (x, y) in a.zip(b): ...`
- `const let n = 0` is a variable that only the compiler has, and `const n = n + 1` changes it. `const if c: ... else: ...` is decided by the compiler, and a `const` in the other branch is not computed. So
  `const if T.fields.len() > 20: const panic("...")` refuses some types
- `def (Show & T).show(self: T) -> String for T: tuple Show` is for all tuples, and goes through their values with `const for x in self`. `f(*pair)` gives each value of a tuple to a parameter
- In all brackets, a `const for` stands for several values: `f(const for x in pair: x + 1)`, `(const for x in pair: x.toString())` and `[const for field in T.fields: field.name]`. `*pair` is short for `const for x in pair: x`, and
  `**order` for one over the fields that are needed
- `def printAll(*values: T) -> () for T: tuple ToString` takes any number of arguments, which are a tuple in there. `def json(**fields: T) -> Json for T: fields ToJson` takes any with names, as in `json(name = "Ada", age = 36)`,
  which are a record
- A trait can offer something to types that ask for it. After `def ToJson.toJson(self: T) -> Json for T: fields ToJson = ...`, a type with fields only needs `def ToJson & Person`. In there, `const for field in T.fields` goes
  through all fields, with `field.name` and `field.of(self)`. The library offers `ToString`, `Equal`, `Order` and `Hash` like that
- `for T: variants ToJson` is the same for enums. In a `match`, `const for variant in T.variants:` makes the arm after it one for each variant, and in `| variant(*values) => ...`, all values are a tuple. For an enum that is known, that
  works everywhere, and so does `| Rect(*sides)`
- `T(const for field: F in T.fields: field = F.fromJson(...)?)` makes a value from all of its fields, where `F` is the type of each. For a variant, that is `variant(const for value: V in variant.values: ...)`. So
  `def FromJson & Person` is enough to read a type from JSON, and `FromToml` from TOML
- It is also an error if only a running program can compute it, because it needs a file, the time or a `Mutex`, or if it takes too much work. With `lazy`, the program does
  that when it first uses the constant. What needs a `lazy` constant has to be `lazy` too

## Threads

`spawn(fn() => ...)` runs a function on another thread, and `task.wait()` gives its result. Only functions that change nothing around them can do that, which
their type says. So there are no data races, and no type needs a mark for being sent. Channels pass values on, and a `Mutex` is for
something that several tasks change.

```python
def main() -> () =
    let numbers = collect(range(0, 1000))
    let half = spawn(fn() => numbers[..500].fold(0, fn(a, b) => a + b))
    print(numbers[500..].fold(half.wait(), fn(a, b) => a + b))
```

## Key Design Principles

### Say What Happens
Nothing that costs or changes something happens without a word: `.mut` where a function changes a variable, `.give` where it is gone, `?` where a
function can end. What is the same for everybody needs no word, such as reading.

### Explicit Implementation Required
A type has a trait because somebody wrote it. That prevents accidents, and tells why it is so.

### Retroactive Implementation
Types can get new abilities after their definition, also those of others.

### Structural Subtyping with Nominal Anchoring
Names say what a value means, and fields what it has. A function asks for what it needs.

### Mistakes Are Found When the Program Is Compiled
The library is made so that it is hard to use wrongly: a path is not a text, a duration has a unit, and a result has to be looked at. But not every
number needs a type of its own.

## How It Is Implemented

- **Types** are kept as sets of facts, and not as trees of `&`. So order and nesting do not matter
- **Checking goes both ways:** an expected type is passed down, and one that is found is passed up. Types are only inferred inside of bodies
- **Implementations** are found by trait and type. Two that overlap are an error
- **Generic functions** are compiled once for each type that they are used with. There are no tables of functions at run time
- **Memory** is counted: lists, texts and trees know how many owners they have. The borrow checker makes most counting unnecessary, and allows to
  change a value in place if there is one owner
- The compiler writes LLVM code for each module, and `clang` turns it into native code, for Linux, macOS and Windows

## Questions That Were Open

1. **Can variables be changed?** Yes, all that own their value. `.mut` lets a function change them
2. **What if several traits have a method with the same name?** A field comes first, then a method of the type, then one of a trait. If several still fit, it
   is an error
3. **Is there a `Self` type?** No. The first type parameter of the trait stands for it, and has a name like the others
4. **How are conflicting implementations prevented?** They have to be in the module of the trait, the type or an argument of the trait, and may not overlap
5. **How far does inference reach?** To the end of the function. Signatures are always written
6. **How is memory managed?** With owners, borrowing and counts. See above
7. **What about effects?** Only one is a part of the type: whether a function changes something around it

What is still open is in `PLAN.md`: C++ libraries, and `mut` inside of other types, among others.

## Unique Contributions

1. **Names and structure in one type system:** a function decides for each parameter whether the name matters or only the fields
2. **Errors that fit together:** an error can be used as every type that asks for less, so functions with different errors need no conversions
3. **Owners without lifetimes to name, and every type can be shared:** generic code never has to ask for the permission to copy
4. **Loops that say what they do** with a collection, by the same words as everywhere else
5. **Open/close blocks** for methods, for traits and for types of others
