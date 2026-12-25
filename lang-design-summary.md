# Programming Language Design Summary

## Core Type System Philosophy

### Structural Typing with Nominal Classes
- Types are compared by structure, but the nominal class is also part of the type identity
- Enables both duck typing flexibility and nominal type safety
- Types can be refined through intersection using the `^` operator

### Intersection Types via `^` Operator
- `^` creates intersection types: `i32^Add` means "a type that is both i32 AND has Add trait"
- Creates subtyping relationships: `i32^Add <: i32` and `i32^Add <: Add`
- Can chain multiple traits: `i32^Add^Print^Compare`
- **Key insight**: Implementing `i32^Add` automatically implements Add for all structural types containing i32 fields

## Type Definitions

### Basic Type Definitions
```python
def type Person = {
    name: String,
    address: String,
    age: u8,
}

def type Vec3 for T: type = {
    x: T,
    y: T,
    z: T,
}
```

### Sum Types (Algebraic Data Types)
```python
def type Option for T: type =
    | None
    | Some(T)
```

## Traits System

### Trait Definition
- Traits define structural requirements (members and methods)
- Traits can extend other traits
- Implementation must be explicit via open/close blocks

```python
def trait Print for T: type = {
    print: (T) -> str,
}

def trait ScreenPrint for T: Print = {
    screen_print: (T) -> (),
}
```

### Trait Implementation
- Uses open/close blocks to add implementations
- Can implement traits for existing types retroactively
- Implementations propagate through structural composition

```python
open Add^i32
def add(a: i32, b: i32) -> i32 = a + b
close Add^i32
# Now i32^Add exists as a type
```

## Open/Close Blocks

### Dual Purpose
1. **Type Extension**: Add methods and trait implementations to types
2. **Namespacing**: Create and manage namespaces

### Syntax Variations
```python
# Direct method syntax (syntactic sugar)
def Person.changeAddress(self: Person, address: String) -> ()

# Equivalent open/close syntax
open Person
def changeAddress(self: Person, address: String) -> ()
close Person

# Trait implementation
open Add^Vec[T] for T: Add
def add(a: Vec[T], b: Vec[T]) -> Vec[T] = ...
close Add^Vec[T]
```

## Generic Programming

### Type Parameters
- `for T: type` - generic type parameter
- `for T: Add` - bounded type parameter (T must have Add trait)
- `for M: size, N: size` - size parameters for arrays/tensors

### Generic Functions
```python
def times(a: T, b: T) -> T for T: type = a * b
def mmul(a: tensor[T, M, N], b: tensor[T, N, L]) -> tensor[T, M, L] 
    for T: type, L: size, M: size, N: size
```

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

Iterators that do not change themselves need no word. A file is one, since the system knows how far it was read: `for line in file`.

There is no `break`. A loop ends when nothing is left, or with the function. So a loop always uses up an iterator, and one over an own
iterator has to say `.give`. A second loop over it is an error then, and does not do nothing silently.

### Traits for Collections

| Trait | Members | What it is for |
|---|---|---|
| `Collection[Item, Place]` | `nextPlace`, `itemAt` | `for x in c`, and `c.items()` |
| `CollectionMut[Item, Place]` | `changeAt` | `for x in c.mut` |
| `CollectionGive[I]` | `taken` | `for x in c.give` |
| `CollectionFrom[Item]` | `empty`, `addItem` | `gather(items)` and `c.mut.addAll(items)` |

A place says where an item is. It can be of any type: a position, two of them for a grid, the path to a node of a tree. `nextPlace` gives the
first one for `None`, and `None` after the last. A loop has one item at a time, which is borrowed directly from the collection. So what
a loop finds can be returned, and nothing has to be trusted for changing items.

```python
def type Grid without copy = {rows: Vec[Vec[String]]}

open Collection[String, (i32, i32)]^Grid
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
close Collection[String, (i32, i32)]^Grid

def CollectionMut[String, (i32, i32)]^Grid.changeAt(self: mut Grid, place: (i32, i32)) -> mut[self] String =
    let (y, x) = place
    self.rows[y][x].mut

def main() -> () =
    let grid: given Grid = {rows = [["a", "b"], ["c"]]}
    for cell in grid.mut: cell = cell + "!"
    for cell in grid: print(cell)
    print(grid.items().join(" "))
```

A type around another collection passes the calls on:

```python
def type Bag without copy = {private things: Vec[String]}

open Collection[String, i32]^Bag
def nextPlace(self: Bag, place: given Option[i32]) -> Option[i32] = self.things.nextPlace(place.give)
def itemAt(self: Bag, place: i32) -> ref[self] String = self.things.itemAt(place)
close Collection[String, i32]^Bag

def CollectionGive[Taken[String]]^Bag.taken(self: given Bag) -> Taken[String] = self.things.give.taken()

open CollectionFrom[String]^Bag
def empty() -> Bag = {things = []}
def addItem(self: mut Bag, item: given String) -> () = self.things.mut.push(item.give)
close CollectionFrom[String]^Bag

def main() -> () =
    let bag: given Bag = gather("a b c".split(" ").items())
    bag.mut.addAll(["d"].items())
    for thing in bag.give: print(thing)
```

`Vec`, `Array`, `Map` and `Set` implement these traits as well. Exceptions:

- The items of a `Set` cannot be changed, since their value decides where they are
- `for (key, value) in map.mut` changes the values of a `Map`, but generic code cannot. A pair with a part that can be changed is not a type
- An `Array` has a fixed size, so nothing can be added to it

### Iterators

```python
def type Countdown without copy = {left: i32}

def Iterate[i32]^Countdown.next(self: mut Countdown) -> Option[i32] =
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
- `collect(items)` makes a `Vec`, and `gather(items)` the collection that is expected. `gatherOk(items)` is for items that can be an error. It
  gives a collection of all values, or the first error
- Functions that take any iterator ask for `for I: Iterate[T], T: type`. They are called with `c.items()`, which says that `c` is only read
- `map` and so on are methods of every iterator, also of those of a program. The library implements them once, for all of them

`Iterate` is defined `for T: type without copy`. With a copy, a function would move only that forward, and nobody would notice. That is checked
where the trait is implemented. Iterators that never change themselves can still be copied, such as the receiver of a channel.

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

## Module System

### Namespace Hierarchy
- Files are automatic namespaces (like Python modules)
- Folder hierarchy creates nested namespaces
- `#import file` imports modules
- `open NameSpace` enters a namespace scope
- Close statements or EOF ends the scope

## Control Flow

### Pattern Matching
```python
def isEmpty(v: Option[i32]) -> bool = 
    match v:
    | None => False
    | Some(val) => True
```

### Standard Control Structures
- `if`/`elif`/`else` chains
- `while` loops
- `for` loops with `range()` and `zip()`
- `let` bindings for variables
- Assignment with `=`

## Key Design Principles

### Compositional Type Propagation
When a base type implements a trait, structural types containing that base type can automatically leverage that implementation. This enables powerful composition without boilerplate.

### Explicit Implementation Required
Unlike pure structural typing, trait satisfaction must be explicitly declared through open/close blocks. This provides intentionality and prevents accidental interface satisfaction.

### Retroactive Implementation
Types can gain new capabilities after definition through open/close blocks, similar to extension methods but more powerful as they modify the type itself.

### Structural Subtyping with Nominal Anchoring
The type system combines the flexibility of structural typing with the intentionality of nominal typing, allowing for both safe refactoring and flexible composition.

## Implementation Considerations

### Type Inference
- Complex due to intersection types and structural subtyping
- Requires careful handling of type propagation through structures
- Consider existing research on MLstruct for structural subtyping

### Method Resolution
- Need clear rules for resolving methods when types have multiple traits
- Consider precedence rules or explicit disambiguation syntax
- Handle diamond problem in trait hierarchies

### Type System Foundation
Recommended hybrid approach combining:
1. **MLstruct** - for core structural subtyping
2. **DOT Calculus** - for intersection types (`^` operator)
3. **Modular Type Classes** - for trait system and retroactive implementation
4. **Row Polymorphism** - for extensible records

### Compilation Strategy
- Track both structural and nominal type information
- Maintain trait implementation tables for dispatch
- Consider monomorphization vs. vtable approaches for generics
- Optimize for common patterns (e.g., numeric types with arithmetic traits)

## Open Questions for Design

1. **Mutability Model**: Are `let` bindings immutable by default? Is there a `var` or `mut` keyword?
2. **Method Resolution**: How to handle ambiguous method names from multiple traits?
3. **Self Type**: Is there a `Self` type for traits, or always explicit type names?
4. **Trait Coherence**: Rules for preventing conflicting implementations?
5. **Type Inference Scope**: How far does type inference reach? Full program or function-local?
6. **Memory Management**: Garbage collection, reference counting, or manual?
7. **Async/Effects**: How do effects, async operations, or capabilities fit into the type system?

## Unique Contributions

1. **Intersection types with structural propagation**: The insight that `i32^Add` provides Add to all structural types containing i32
2. **Open/close blocks for retroactive implementation**: Clean syntax for extending types post-definition
3. **Unified namespace and type extension mechanism**: Dual use of open/close for both purposes
4. **Nominal anchoring in structural system**: Maintaining type names while using structural comparison