# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project Overview

This is **end-lang**, an experimental programming language that combines structural typing with nominal classes, featuring intersection types via the `&` operator. The language draws inspiration from Python syntax, OCaml's type system, Rust's traits, and MLscript's structural subtyping.

## Language Design Principles

- **Structural typing with nominal anchoring**: Types are compared structurally but retain nominal identity
- **Intersection types**: The `&` operator creates intersections like `i32 & Add` (a type that is both i32 AND has the Add trait)
- **Retroactive trait implementation**: Types can gain new capabilities after definition through open/close blocks
- **Strict names**: A type name in a signature asks for that name. A function that only needs fields asks for them: `p: {name: String}`
- **No automatic trait propagation**: Generic code can use a field's trait implementation, but the containing type does not implement the trait itself
- **Full type annotations at function boundaries**: All function parameters and return types must be explicitly annotated - no type inference across function boundaries
- **Complete type information at module boundaries**: All top-level definitions have explicit types, so modules can be checked independently
- **Tuples look the same everywhere**: `(a, b)` is a tuple as a value, as a type and in a pattern. `[a, b]` is a `Vec`

## Programs

- `endc` is the compiler (`src/bin/endc.rs`): `endc hello.end` makes `hello`. It takes a file or a directory with modules
- `dacapo` is the tool for packages (`src/bin/dacapo.rs`): `new`, `add`, `check`, `build`, `run`, `debug`, `test`, `doc`, `format` and `lsp`. It takes files too
- Both are thin, and share everything in `src/lib.rs`. `dacapo` does not start `endc`
- Neither is called `end`, because that is a reserved word in zsh and fish

## Architecture Overview

### Core Components

1. **Lexer** (`src/lexer.rs`): Hand-written and indentation-aware
   - Emits `Newline`, `Indent` and `Dedent` tokens, except inside brackets and after an operator or comma
   - A line that starts with an operator, `.` or the `for` of a signature continues the one before, if it is indented more
   - A `=>` at the end of a line starts a block also inside brackets. It ends at the `,` or bracket after it
   - Spans count characters, not bytes
   - `src/lexer/text.rs` has everything about texts. For one with several lines, `find_lines` first finds its end and checks how far each line is indented. So a token can have several lines, which `columns` in `parser.rs` and `written` in `format.rs`
     have to know. The formatter moves such lines together with the one where the text starts
   - `f"a{b}"` is a `TextStart`, a `TextPart`, a `Hole`, the tokens of `b`, a `HoleEnd` and a `TextEnd`. So names in there have their places, like all others. `closing` in `lsp.rs` and
     the two grammars in `editors` have to know such texts too

2. **Parser** (`src/parser.rs`): Hand-written recursive descent. `parse_program(source)` is the only entry point
   - An error abandons its definition and parsing resumes at the next one
   - There is no partial tree: a program with syntax errors is never type checked

3. **AST** (`src/ast.rs`): Abstract Syntax Tree definitions
   - Contains all language constructs: expressions, statements, types, traits
   - Uses spanned types for error reporting

4. **Type checker** (`src/checker/`): Takes parsed modules, returns a typed tree or errors with locations
   - `mod.rs` runs the steps, `names.rs` and `interface.rs` collect definitions, `body.rs` checks function bodies
   - `infer.rs` holds the type relations: `unify`, `coerce`, `facts`, and finding trait implementations
   - `types.rs` defines resolved types and interfaces, `typed.rs` the typed tree
   - `sizes.rs` has the values of constants that are sizes. If one is not in the text, `check_all` computes it with bodies that are checked early, and resolves all signatures
     once more. Until then, `Ty::Error` stands for a size that is not known yet, and everything with one is left out (`early_body`)
   - `offers.rs` gives types what they take from a trait, and writes it out for the fields of each
   - `constants.rs` makes a constant without a name from each `const` in a function, once all bodies are checked
   - `captures.rs` finds out what functions without a name use, and which of it they change
   - `permissions.rs` checks who owns values: moves, borrowed parameters, `mut` arguments
   - `borrows.rs` checks that nothing changes while it is borrowed. Memory safety does not depend on it, since `src/mir/check.rs` looks at the result. But if it misses something, a program sees old values, or the compiler stops with an error of its own
   - `declarations.rs` checks signatures, and if implementations are complete. `patterns.rs` finds what a `match` does not cover
   - `foreign.rs` has the border to C, and `index.rs` what editors want to know
   - `tests.rs` has the tests, and `ported_tests.rs` those of an older type checker
   - `verify.rs` re-checks every typed tree in debug builds
   - `prelude.end` is the library that every module can use. Mostly written in End, except what is `builtin`

5. **Code generation**: Takes the typed tree, returns LLVM IR as text, one file per module
   - `src/lower.rs` turns bodies into the control-flow graphs of `src/ir.rs`. These are still generic
   - `src/release.rs` decides where variables release what they hold, and turns last uses into moves
   - `src/generator.rs` splits a function with a `yield` into one that makes its state, and a `next`
   - `src/codegen/build.rs` makes the last form of each function, once for all types that it is used with. Everything that happens to memory is a statement there
   - `src/mir` has that form. `check.rs` makes sure that it cannot use memory wrongly, and nothing else becomes a program. `MIR.md` explains it, with the rules and what is proven
   - `src/codegen/emit.rs` writes the LLVM code of a module, with every version of a generic function it uses. It decides nothing about memory
   - `src/codegen/layout.rs` decides sizes and offsets, `src/codegen/runtime.c` has strings, printing and panics
   - `src/codegen/system.h` says what differs between systems, `posix.c` and `windows.c` do it
   - `src/codegen/constants.rs` computes constants while compiling, and writes the file `-constants` with all of them. Of the library, only those that somebody calls. The code of a `lazy` one is in there too, so what only that needs
     is found while writing (`missing`), and then everything is written again. `run.rs` runs the last form of functions for that,
     `natives.rs` has what `builtin` functions do there, `numbers.rs` arithmetic and `characters.rs` the tables of `unicode.c`. A new `builtin` belongs into `natives.rs`, or into the list of
     those that are not possible, and one that changes has to be changed there too
   - `src/codegen/debug.rs` has what debuggers know: lines, variables and types, as metadata of LLVM. See Debuggers below
   - `src/link.rs` runs `clang` on all modules in parallel and links them

6. **Module loading** (`src/module_system.rs`): Finds files and names their modules

   - `src/library.rs` adds the modules of the library that are imported, such as `std.random`. They are in `src/library`, and part of the
     compiler. In there they are called `std/random`, like a module of a package
   - `src/native.rs` reads `[c]` of `dacapo.toml`, and says which C files are compiled and how
   - `src/packages.rs` reads `dacapo.toml`, chooses versions, runs `git` and writes `dacapo.lock`. Modules of a dependency are called
     `toml/parse`, those of the program itself `parse`. `Imports` has what each package can import

7. **Diagnostics** (`src/diagnostics.rs`): Spans, and errors, which `ariadne` draws
   - `src/hints.rs` finds names that look alike, and knows what people write in other languages

8. **Tests** (`src/testing.rs`): Runs them and shows what went wrong

9. **Language server** (`src/lsp.rs`): `dacapo lsp` for editors. It checks the whole program again after each change
   - `src/checker/index.rs`: if `Names::is_indexing` is set, the checker notes what every name refers to, also in programs with
     mistakes. New places where names are looked up in `body.rs` need a `refers`, or renaming misses them
   - For completion, the program is checked with a marker at the cursor, and `suggest_members` or `suggest_names` sees it
   - With a syntax error anywhere, only those are shown. `parse_partly` gives the definitions without one
   - `editors/vscode` is an extension for Visual Studio Code, with the grammar for colors
   - `editors/tree-sitter-end` is the grammar for Helix and Neovim. `src/scanner.c` makes lines and blocks like the lexer. New syntax needs a rule
     in `grammar.js`, a case in `test/corpus`, and `npm run generate`, since `src/parser.c` is in the repository
   - Its `queries/indents.scm` works on the tree from before the Enter, so a body that is being written has to be in it. The scanner makes
     an empty block for that. Helix indents from what a block belongs to, such as the `if`, and not from the block itself

10. **Formatter** (`src/format.rs`): `dacapo format` changes indentation, spaces and empty lines, but never where a line ends. It
    works on tokens, and refuses a result with other tokens or comments, or that means something else (`shape`). New syntax may need a rule in `has_space`

11. **Pages about a program** (`src/doc.rs`): `dacapo doc` writes HTML with everything that others can use. See Comments below
    - Code is shown as it is written. What a name in it leads to comes from `checker::index`, as for editors
    - `Docs::plan` decides which pages there are. Everything has one home, and other pages link to that

12. **Threads** (`src/parallel.rs`): Runs independent work in parallel, keeping results in order

12. **Changes** (`src/changes.rs`): Finds out what a build can take from an earlier one, by keys in the cache
   - `program_key` stands for all inputs. If it is known, the finished program is only copied, before anything is parsed
   - `module_keys` has one for each module: its own text, and what others can see of all modules. That is every token, except for the bodies of
     functions that are not generic. If it is known, its bodies are not checked, and it is not compiled
   - Modules that nothing imports, starting at `main` and the tests, are checked but not compiled (`used`)
   - The values of constants depend on bodies in any module. So they are in a file of their own, `-constants`, with a key of its own (`constants_key` in `lib.rs`). Modules only have
     those that depend on what everybody sees (`Program::plain` and `is_inlined`)
   - What a module is compiled to must not depend on anything else, or programs are wrong after a change. `build.rs` puts a hash of `src` into the keys,
     so another compiler never uses them. New options that change the code belong into the settings in `compile` of `lib.rs`

### Key Language Features

- **Type definitions**: `def type Person = { name: String, age: u8 }`
- **Generic types**: `def type Vec3 for T: type = { x: T, y: T, z: T }`
- **Sum types**: `def type Option for T: type = | None | Some(T)`
- **Traits**: `def trait Print for T: type = { print: (T) -> String }`, and then `def f(x: Print) -> ()` for any type that has it, or `for T: Print`
- **Traits with arguments**: `def trait Iterate for T: type, Item: type = ...`, implemented as `Iterate[i32] & Countdown`
- **Defaults of type parameters**: `def trait Add for T: type, Other: type = T, Sum: type = T = {add: (T, Other) -> Sum}`, and then `Add & Vec2` and `for T: Add`, or `Add[Duration] & Instant`. Also for types, as in `def type Pair for A: type, B: type = A = ...`. They only count where a type is written, and not where the values say what it is
- **Trait implementation**: Open/close blocks for retroactive implementation, or one method at a time as `def (Show & Box).show(self: Box) -> String`, with parentheses around an intersection
- **Intersection types**: `i32 & Add` creates a subtype of both i32 and Add. `A | B & C` is an `A`, or both a `B` and a `C`
- **One of several types**: `NotFound | BadNumber`, taken apart with `match`
- **Method syntax sugar**: `def Person.method(self: Person) -> ()` equivalent to open/close blocks
- **Constants**: `def primes: Vec[i32] = collect(range(2, 100)).filter(isPrime)` is computed by the compiler, and `def lazy start: Instant = Instant.now()` by the program
- **Tuples**: `(1, "a")` has the type `(i32, String)`, and `let (n, s) = pair` takes it apart
- **Module system**: Export-at-definition with `export def`, Python-style imports with `from module import item`
- **Cross-module type checking**: Full intersection type system works across module boundaries

### Traits as Types

```python
def draw(shape: Show) -> String = shape.show()                  # any type with `Show`, which is known where it is called
def odds(n: i32) -> Iterate[i32] = range(0, n).filter(fn(x) => x % 2 == 1)      # one type, which only this function knows

let shapes: Vec[dyn Show] = [Circle(2).dyn, Square(3).dyn]      # different types that nobody knows here, each on the heap
for shape in shapes: print(draw(shape))
```

- `x: Show` is for every type with the trait, and as fast as `x: T` with `for T: Show`. `a: Show, b: Show` can be two types
- `-> Show` gives a value on the stack, as fast as if the type was written. Whoever calls it only knows the trait, so the function can change the type later. All of its values need the same type, each such function has one of its own, and a value always moves
- What it gives can borrow from all arguments, like a function does
- A method of a trait can have such a result too, as in `def trait Numbers for T: type = {numbers: (T) -> Iterate[i32]}`. Each implementation has a type of its own for it, on the stack: a generator, a chain with functions in it, or one with
  a name, as in `def (Numbers & Bag).numbers(self: Bag) -> Odds`. Generic code with `x: Numbers` only knows the `Iterate[i32]`. Such a trait is only possible as a bound of a function or implementation, and as a result. There is no `dyn Numbers`, no bound of a type or of another trait, nothing
  that it offers, and an `A | B` does not have it. If one of these is needed, the trait says `dyn Iterate[i32]`
- A method of a trait can have type parameters of its own, which each call decides: `def trait Visit for T: type = {visit: (T, U) -> U for U: type, name: (T) -> String}`. All but the first start with a capital letter, since the next member also comes after a comma. `x: Show` and `f: (A) -> B` work as
  parameters there too. An implementation has the same, as in `def (Visit & Box[T]).visit(self: Box[T], x: U) -> U for T: Visit, U: type`, and can ask for less than the trait, but not for more. There is no `dyn` of such a trait, it cannot offer such a method yet, and the result of one cannot be an `Iterate[U]` yet, only a `dyn Iterate[U]`
- Both also work inside of another type: `f: (T) -> Iterate[U]`, `all: Vec[Show]`, `-> Result[Iterate[Path], AccessError]` and `-> (i32) -> Iterate[i32]`. Each `Show` is one type, so a `Vec[Show]` has values of the same one, and a `Vec[dyn Show]` is for different ones.
  A result with an error still has to say somewhere what the iterator is. Not possible in a field, in an `A | B` or `dyn`, and in what another function gets, as in `f: (Show) -> i32`, since nothing says who chooses it
- `dyn` is for when nothing else works: a list or field for types that others can add, such as the views of an interface, or plugins. Before that, think of a parameter `x: Show`, a result `-> Show`, and an `A | B` if all types are known, which needs no heap and is faster.
  Types with functions in them, such as a `Filtered[Range, i32, F]`, can only be written with a `dyn (i32) -> bool` there. So two different ones are a `dyn Iterate[i32]`
- `x.dyn` makes the value, and then puts it on the heap. Something has to say for which trait, such as the type of a variable, parameter or result. It is always written, also where a `dyn Show` is expected
- A `dyn Show` is a type like all others. It has the trait, and those that it asks for, but nobody finds out which type is inside. It moves, and a `.share` is independent
- There is none for a trait whose methods do not have the type only as their first parameter, such as `Equal` and `Add`, or that give a `mut` of something in it

### Tuples

```python
def divide(a: i32, b: i32) -> (i32, i32) = (a / b, a % b)

def main() -> () =
    let (quotient, rest) = divide(17, 5)
```

- `(a)` is only `a`. A tuple with one value is `(a,)`, and `()` is the one without values
- `f(a, b)` passes two arguments, and `f((a, b))` passes one tuple. The same goes for variants and function types
- Tuples can be printed, compared, sorted and used as keys, if all of their values can. If it is not clear what each value is, a type with names is better
- `f(*pair)` gives each value of a tuple to a parameter, as `**order` does with fields. It works for functions, methods and variants, with other arguments before and after it. `*pair.give` moves the values,
  and `*pair.share` shares them. `(*pair, 1)` and `[*pair, 3]` have its values too, see Several Values in Brackets
- An implementation can be for all tuples, whose values all have something. `for T: tuple type` is for any tuple:

```python
def (Order & T).compare(a: T, b: T) -> i32 for T: tuple Order =
    const for (x, y) in a.zip(b):
        let order = x.compare(y)
        if order != 0: return order
    0
```

- In there, `const for` goes through the values, also with `a.mut`, but not with `a.give` yet. `tuple` is only possible for the type that a trait is implemented for, and for any number of arguments, see below
- Patterns can be nested, as in `| Some((a, _)) =>`. In a `let`, a pattern must match every value
- `let (a, b) = pair` borrows the parts, `pair.give` moves them, and with `pair.mut` they can be changed

### Matching and Choosing Values

```python
def describe(n: i32, unit: String) -> String = match (n, unit):
    | (0, _) => "nothing"
    | (1, "day") => "a day"
    | _ => n.toString() + " " + unit + (if n == 1: "" else: "s")
```

- Patterns can be numbers, texts, characters, `true` and `false`, but no numbers with a decimal point. Something has to cover
  all other values, which the compiler checks
- `| 1 | 2 => ...` is for both, also inside of others as in `Some(1 | 2)`, and in lines of their own
- `| Left(t) | Right(_, t) => ...` needs the same variables with the same types in each. Then the program has the arm once for each, and nested ones multiply, up to 64. That is only possible in a `match`, `if let` and `while let`. With a condition, each pattern is tried
  until one fits and the condition is true
- `| Some(x) if x > 1 => ...` has a condition, which can be as long as that of an `if`, also with a `let`. If it is false, the next arm is tried. So such an arm covers nothing for sure. The condition can only read variables, but the arm itself can move or change
  what it found, as with `match x.give` and `match x.mut`
- Inside of brackets, there are no blocks, but an arm or `else` still belongs to the `match` or `if` above it whose column fits
- `if` and `match` are values inside of brackets, such as arguments, elements and `(...)`. Elsewhere in an expression, they
  need parentheses

### Parts of a List

```python
def sum(all: Slice[i32]) -> i32 = all.fold(0, fn(a, b) => a + b)

sum(list)                    # a `Vec` fits too
sum(list[2..5])              # also `list[2..]`, `list[..5]` and `list[..]`. Nothing is copied
let kept = list[2..].share   # another owner of the whole list. Changes to `list` are not seen by `kept`
let tail = list[2..].give    # moves the whole list. `return list[2..]` does that by itself
let own = list[2..].toVec()  # the only one that copies
```

- `list[a..b]` is a `Slice[T]`, and has the rules of `list[i]`: it borrows `list`. `.share` and `.give` are about the whole list, whose elements all stay as long as the slice does
- Functions that only read a list take a `Slice`. Those that keep it or change its length take a `Vec`. A slice only becomes a `Vec` with `.toVec()`
- A part that is not there stops the program, also if `a` is larger than `b`. For at most ten, write `list[..min(10, list.len())]`
- `list[2..5].mut.sort()` changes that part where it is, and so do `change(list[2..5].mut)`, for a `mut Slice[T]`, `for x in list[2..5].mut: x = 0` and `list[2..5][0] = 1`. `sort`, `sortBy`, `sortWith`, `swap`, `reverse` and `parallelEach` are for both
- `list[2..5].mut` is only an argument, and not the value of a `let`. What a function gets as a `mut Slice[T]` has a fixed length, so it cannot become another list: `part = [1]` is an error there, and so is passing it to a `mut T` such as that of `replace`
- `text[a..b]` is a `String`, with positions in bytes. It is no copy if it is long, see Texts

### Changing Variables

```python
count += 1
people[find(name)].age += 1        # calls `find` once
ages["Ada"] += 1                   # stops the program if there is no such key, like `ages["Ada"]`
text += "!"
```

- `a += b` adds to what is in `a`, where it is. There are `-=`, `*=`, `/=` and `%=` too. Everything after it counts as one value: `a -= b - c` is `a = a - (b - c)`. For which types it works is in Operators below
- It is a line of its own, and gives no value. There is no `++`
- If something else has the old value too, such as a `.share`, that stays as it is

### Patterns as Conditions

```python
def first(words: Vec[String]) -> Result[i64, String] =
    let Some(word) = words.first() else: return Err("no words")
    if let Some(n) = word.toInt() and n > 0: Ok(n)
    else: Err("`" + word + "` is no positive number")

while let Some(line) = readLine(): print(line)
```

- `if let`, `elif let` and `while let` are for one pattern, where a `match` would have an arm `| _ => ()`. With `and`, there can be more patterns and
  conditions, which can use the variables of those before. If one of them fails, the `else` comes next. An `or` needs parentheses
- The `else` of a `let` has to leave the function. The variables belong to the rest of the block, like those of every other `let`
- `if let` moves, borrows and changes like a `match`: `= x`, `= x.give` and `= x.mut`
- Without an `else`, nothing happens to a value that does not fit. So that is an error for every type with `MustUse`, such as a `Result`. `.ok()` and `.err()` say which
  half does not matter: `if let Some(e) = save().err(): print(e)`

### Leaving Loops

```python
def position(words: Vec[String], wanted: String) -> Option[i32] =
    for (i, word) in words.items().enumerate():
        if word == wanted: break Some(i)
    else: None

let line = while true:
    let Some(line) = readLine() else: break ""
    if line.isEmpty(): continue
    break line
```

- `break` stops the closest loop, and `continue` goes on with its next round. There are no labels, so use `return` to leave several loops
- The `else` of a loop is for when no `break` stopped it. In there, a `break` is for the loop around this one
- `break x` gives the loop a value. Then every `break` needs one, and an `else` too, unless the loop is a `while true:`. The types have to fit like those of an `if`
- The `else` belongs to a loop at the start of its line, or after `=`, `return` or `break`, also if there is an `if` in the same line as the loop. After
  `if c: for x in v: ...`, it belongs to the `if`
- They cannot leave a function without a name. So they do not work in `v.each(fn(x) => ...)`
- Variables of the loop end at a `break`, and what has a `Cleanup` is released. They move out by themselves, as in `break line` or `break Some(line)`

### Generators

```python
def evens(v: Vec[i32]) -> Iterate[i32] =
    for x in v: if x % 2 == 0: yield x

for x in evens([1, 2, 3, 4]): print(x)
```

- A function with a `yield` gives an `Iterate[T]`, with `map`, `filter` and so on. It starts at the first `next()`, and is done at its end or a `return`. All of it is on the stack
- `x?` gives the error as the last value if those are a `Result`, and ends it without a value in an `Option`
- No `mut` parameters, and no `mut` of anything that is still used after a `yield`. Its values can borrow from its parameters, but not from its own variables
- One that calls itself needs `let inner: dyn Iterate[i32] = walk(kid).dyn`. That allocates for each, so for large trees, keep a list of what comes next
- Whoever calls a function with `-> Iterate[T]` has to do something with the result

### Errors

```python
def type BadNumber = {line: i32, message: String}
def load(path: String) -> Result[String, NotFound] = ...
def parse(text: String) -> Result[i32, BadNumber] = ...

def total(path: String) -> Result[i32, {message: String}] =
    let text = load(path)?
    Ok(parse(text)? + 1)

def main() -> Result[(), {message: String}] =
    print(total("numbers.txt")?)
    Ok(())
```

- `x?` is the value of a `Result` or `Option`. Without one, the function returns the error or `None`. In a function without
  a name, it returns from that one
- The error becomes the type that the function fails with. Above, both have the field that it asks for
- A `Result` that is passed on converts in the same way, as in `def save() -> Result[(), FileError] = writeFile(path, text)`
- `r.orPanic()` stops the program if there is an error. It is for what can only fail if the program is wrong, such as `regex("[a-z]+").orPanic()`,
  and for tests. For an `Option`, it says what is missing: `words.first().orPanic("there is a word")`
- `r.mapErr(fn(e) => ...)?` changes the error, `option.okOr(error)?` adds one, and `r.ok()?` leaves it out
- A `Result` that nothing is done with is an error. `let _ = f()` says that it does not matter
- `r.context("settings.toml")?` puts what it is about in front of the message, and makes it a `Problem`, which has nothing else
- If `main` returns an error, the program prints it to the error output and ends with code 1. It needs `ToString`, or a
  field `message: String`

### One of Several Types

```python
def type LoadError = NotFound | BadNumber          # a name for them

def total(path: String) -> Result[i32, LoadError] = Ok(parse(load(path)?)? + 1)

def total_or_zero(path: String) -> Result[i32, BadNumber] = match total(path):
    | Ok(n) => Ok(n)
    | Err(NotFound) => Ok(0)                       # or `NotFound(e)`, where `e` is a `NotFound`
    | Err(rest) => Err(rest)                       # `rest` is a `BadNumber`
```

- `A | B` is the same as `B | A`. An `A` can be used where it is expected, and so can an `A | B` where `A | B | C` is
- It works for all types with a name, and built-in ones such as `i32 | String`. In a pattern, `i32(n)` is for the `i32`
- A field that all of them have can be read, as in `e.message`. An `A | B` is also a `{message: String}` then
- A variable in a pattern has the types that the arms above leave over
- A name such as `LoadError` can be in a pattern too: `| Err(StoreError(e)) => ...` is for all types that it stands for, as far as they are possible there, and
  `e` is a `StoreError`
- It has to be written. `if b: 1 else: "a"` is an error, unless an `i32 | String` is expected
- A name such as `LoadError` only stands for the types. So it has no methods, and cannot contain itself. Use an enum for that
- It has a trait if all of the types do, with the same arguments, such as `ToString` or `Iterate[i32]`. Its methods find out which type it is, also if they change the value or take it over. Each needs exactly one value of the type, which comes first,
  so there is no `==`
- It cannot be the bound of a type parameter. For a bound such as `{message: String}` it can be the argument, if the fields are always copied
- It can contain a type parameter:

```python
def retry(times: i32, f: () -> Result[T, E]) -> Result[T, E | Timeout] for T: type, E: type = ...

def patient(r: given Result[T, E | Timeout], other: T) -> Result[T, E] for T: type, E: type = match r.give:
    | Ok(x) => Ok(x.give)
    | Err(Timeout) => Ok(other.give)
    | Err(rest) => Err(rest.give)                  # an `E`
```

- `E` can be any type, also an `A | B`, or one with a `Timeout` in it. Then a `Timeout` of `f` cannot be told apart from
  another, and the result is still only an `E | Timeout`. The first arm that fits is used

### Values That Move, and Values That Must Be Used

```python
def type Random without copy = {private state: i32}
def type Change = | Insert(String) | Delete(i32)
def MustUse & Change
export def String.replace(self: String, part: String, other: String) -> String & MustUse = ...
```

- `without copy` makes values move like a `Vec`. Without `.give` or `.share`, there never is a second one. It is for types where a
  copy would be a mistake, although they only contain numbers or texts
- What contains one moves too, and has to say it as well: `def type Game without copy = {random: Random}`. That includes types with
  a `Vec` or `Map` in them, and trees. So every definition tells if its values move. For `Option[T]` and other types with type
  parameters, it depends on what those stand for, and only the rest counts. Editors can add the words
- `MustUse` is a trait without methods. It is an error to call a function that gives a value of such a type, and do nothing with it.
  `-> String & MustUse` says that about one function. Whatever is done with its result makes it a `String`. `let _ = f()` says that it does not matter.
  An `if let` without an `else` cannot ignore such a value either. It does not look inside of other types, or at unused variables
- Both only add errors, and change nothing about how a program runs. In the library, `Vec` is `without copy`, `Result` is
  `MustUse`, and `Cleanup` both. The compiler has no list of such types
- `def trait Iterate for T: type without copy, ...` asks for it: a type whose implementation changes it (`mut self`) has to be `without copy`.
  Otherwise a function that got a copy would move only that one forward. Generic code does not have to say anything
- `without` and `copy` are ordinary names everywhere else
- Why one is a trait and the other is not: a value can always be used as one with fewer facts, so a trait has to be something that
  can be forgotten. `without copy` takes something away, so it belongs to the name of the type

### Traits Without a Body

```python
def type Color = | Red | Green | Mixed(i32, String)
def Equal & Color                                  # compares all parts
def Equal & Pair[T, U] for T: Equal, U: Equal
def MustUse & Change                               # there is nothing to write
```

- `def Trait & Type` says that a type has a trait. If that has methods, the type takes those that the trait offers, see below. No type has a trait without being told

### Operators

```python
def (Add & Vec2).add(self: Vec2, other: Vec2) -> Vec2 = {x = self.x + other.x, y = self.y + other.y}
def (Multiply[f64] & Vec2).multiply(self: Vec2, by: f64) -> Vec2 = ...            # v * 2.0
def (Multiply[Vec2, Vec2] & f64).multiply(self: f64, other: Vec2) -> Vec2 = ...   # 2.0 * v
def (Subtract[Instant, Duration] & Instant).subtract(...) -> Duration = ...       # the other side, and then the result
def sum(all: Vec[T], zero: T) -> T for T: Add = ...
```

- The traits are `Add`, `Subtract`, `Multiply`, `Divide` and `Remainder`, and `Equal` and `Order` for comparisons. Only these count: a method that is called `add` does not give a type a `+`
- Numbers have all of them, and a `String` has `Add`. Two numbers still need the same type
- `-a` needs `Negate`, as in `def (Negate & Vec2).negate(self: Vec2) -> Vec2 = ...`. Numbers without a sign do not have it

```python
def (Index[(i32, i32), T] & Grid[T]).elementAt(self: Grid[T], key: (i32, i32)) -> ref[self] T for T: type = ...               # grid[(y, x)]
def (IndexMut[(i32, i32), T] & Grid[T]).changeElementAt(self: mut Grid[T], key: (i32, i32)) -> mut[self] T for T: type = ...   # grid[(y, x)] = 1
def Index[i32, String] & Names                                                                     # takes the places of its `Collection`
```

- `a[key]` needs `Index`, and everything that changes an element needs `IndexMut`: `=`, `+=`, `a[key].name = x` and `a[key].mut`. A key can be of any type, and a type can have several kinds of them. `elementAt` can also give a value of its own, as in `-> i32`
- It has nothing to do with loops, since a `Map` has other places for these than keys. A type with a `Collection` can take both from it, if it says so
- `Vec`, `Slice`, `Array` and `Map` have `Index`, for generic code such as `def f(c: Index[i32, String])`, and `Vec` and `Array` have `IndexMut`. A `Map` does not, since `map[key] = value` adds a key

```python
count += 1
counts.mut.at(word, 0) += 1
text += "!"                        # grows where it is, if nothing else has it
def AddInPlace & Vec2              # takes `self = self + other`
def (AddInPlace[String] & Log).addInPlace(self: mut Log, line: String) -> () = self.lines.mut.push(line)
```

- `a += b` changes `a` where it is. That is the trait `AddInPlace`, and the others are `SubtractInPlace`, `MultiplyInPlace`, `DivideInPlace` and `RemainderInPlace`. A type with only an `Add` has no `+=`, until it takes what the trait offers
- `b` is computed first, and then added to what is in `a` at that time. Everything after the `+=` counts as one value. It is a line of its own, and gives no value. There is no `++`

### What a Trait Offers

```python
def trait ToJson for T: type = {toJson: (T) -> Json}

def ToJson.toJson(self: T) -> Json for T: fields ToJson =        # offered to types whose fields all have `ToJson`
    object([const for field in T.fields: (field.name, field.of(self).toJson())])

def ToJson & Person                                              # takes it

def ToString.toString(self: T) -> String for T: variants ToString = match self:
    const for variant in T.variants:                             # an arm for each variant
        | variant(*values) =>                                    # `values` is a tuple
            let text = variant.name
            const for x in values: text = text + " " + x.toString()
            text
```

- With `&`, a type has the trait. Without it, the trait only offers something to those that ask. For several methods, there is `open ToJson for T: ...` and `close ToJson`
- The library offers `ToString` (`Person(name = Ada, age = 36)`), `Equal`, `Order` and `Hash` to types with fields and to enums (`Circle(2)`), and `std.json` offers `ToJson`: `"Nothing"`,
  `{"Circle": 2}` or `{"Rect": [2, 3]}` for an enum. `FromJson` and `FromToml` of `std.toml` read the same. `Order` goes by the order of the definition
- Methods that are written for the type stay, and the others are taken. An offer can be for every type, as in `def Show.twice(self: T) -> String for T: type = self.show() + self.show()`. In there, `T` has the trait itself
- `fields X` is a bound for types with fields that all have `X`, or `fields type` for any. It belongs to what comes right after it: `Named & fields (Show & Equal)`. It is only possible in an offer, which can have all other bounds too
- `T.fields` is a `Vec[Field[T]]`, with `field.name` and `field.position`, in the order of the definition. `T.name` is the name of the type. For a type that is known, both work in every function: `Person.fields`
- `field.of(x)` is the value of that field in `x`. The compiler has to know which field it is, so this needs a `const for`. That can also go through a computed list, as in `const for field in visible(T.fields)`
- Mistakes in an offer are found where it is written, and what is wrong with a type at the line that asks. If two offers fit, that is an error too. Only the module of a trait can offer something for it
- Private fields of other modules are not in `fields`, and a type whose fields are hidden there cannot take an offer. In an offer, a `const` can use `T.fields` and `T.name`. For a type with type parameters, that only works if its
  value does not contain a `Field`, so no computed list of fields
- `variants X` is the same for enums, where all values in them have `X`. `T.variants` is a `Vec[Variant[T]]`, with `variant.name` and `variant.position`, also as `Color.variants`
- In a `match`, `const for variant in T.variants:` belongs to the one arm after it, whose pattern has a `variant(*values)`, or `variant(*_)`. If it is there twice, as in `(variant(*xs), variant(*ys))`, both are the same
  variant, and the `match` needs a `| _`. In the arm, `if let variant(*others) = b` is for the same one again
- For a type that is known, this works in every function. Arms before it can be for some of the variants. `| Rect(*sides)` is a tuple of all values of one variant there, also in an `if let`
- The values can only be read in something that a trait offers.

```python
def trait FromJson for T: type = {fromJson: (Part) -> Result[T, Missing | WrongType]}

def FromJson.fromJson(part: Part) -> Result[T, Missing | WrongType] for T: fields FromJson =
    Ok(T(const for field: F in T.fields: field = F.fromJson(part.get(field.name)?)?))      # an argument for each field

def FromJson.fromJson(part: Part) -> Result[T, Missing | WrongType] for T: variants FromJson =
    const for variant in T.variants:
        if variant.name == part.text()?: return Ok(variant(const for value: V in variant.values: V.fromJson(part)?))
    ...
```

- `T(const for field in T.fields: field = ...)` makes a value of a type whose fields nobody knows there. The `field` before the `=` stands for its name. For a tuple, that is `T(const for value in T.values: ...)`, and for
  a variant `variant(const for value in variant.values: ...)`, without names. It has to go through all of them
- `field: F` gives the type of the field a name, for `F.fromJson(part)` and `Vec[F]`. That works in every `const for` over fields, values or a tuple
- For types that are known, every call can have an argument like this, as in `P(const for field in P.fields: field = field.of(p).share)`

### Several Values in Brackets

```python
add(const for x in pair: x + 1)                             # an argument for each value
let both = (const for x in pair: x.toString(), *pair)       # a tuple with 4 values
let {name, age} = {const for f in Person.fields: f = f.of(p)}
def show(*values: T) -> String for T: tuple ToString = join([const for x in values: x.toString()], " ")
```

- In all brackets, a `const for` stands for the value of each round. `*pair` is short for `const for x in pair: x`, and `*pair.share` for `const for x in pair: x.share`
- `**order` is short for a loop over the fields, as in `const for f in Order.fields: f = f.of(order)`, but only those that are needed there. It is also possible for a type parameter with some fields
- The number of values has to be known for an argument, a tuple or an `Array`. A `Vec` can have any number, so a list also goes through `values`, `T.fields` and `T.variants` in generic code, or through everything that the compiler can compute
- Its elements have the same type all the same, so `[*values]` is an error. For a `Vec` of the program, there is `map`

### Values That the Compiler Computes

```python
def hasNumber(text: String) -> bool = (const regex("[0-9]+").orPanic()).isIn(text)

def square(at: i32) -> i32 =
    let table = const:
        let all: Vec[i32] = []
        for i in range(0, 100): all.mut.push(i * i)
        all
    table[at]
```

- `const` takes everything that comes after it, like `fn`, so it often needs parentheses. With a `:`, a block can follow
- It is like a constant with a name: it can call everything that needs no running program, its value can be shared and not changed, and if it stops, that is an error of the compiler
- It cannot use variables or type parameters, and `return` and `?` cannot leave it. It is always computed, also if the function never gets there

```python
def main() -> () =
    let row = (1, "a", 2.5)
    const for x in row: print(x)                              # the values can have different types
    const for (i, (x, y)) in row.zip((true, 'c', 0)).enumerate():
        print(i.toString() + x.toString() + y.toString())
    const for v in lists.mut: v.mut.push(1)                   # changes a tuple. `lists.give` moves what is in it
    const for name in ["b", "a"]: print(name + const name.toUpper())
```

- `const for` goes through something whose length the compiler knows: a tuple, where the body is there once for each value, or a list that it can compute. `break`, `continue`, `else`, `return` and
  `?` work as in every other loop
- `a.zip(b)` and `a.enumerate()` of tuples are only possible after the `in`, make no tuple, and need a pattern for both. In `(x, y)` after the `in`, variables are only borrowed
- What comes from a list or `enumerate()`, or stands in the head, can be used in a `const`. What is in a tuple of the program cannot
- What a list is made from cannot be a variable of the program. A normal `for` is for that

```python
def Show.show(self: T) -> String for T: fields Show =
    const if T.fields.len() > 20: const panic("this has too many fields")
    const let isFirst = true                                  # only the compiler has this variable
    let text = T.name + "("
    const for field in T.fields:
        const if field.name == "password": continue
        const if not isFirst: text = text + ", "
        const isFirst = false                                 # from here on, also in the next rounds
        text = text + field.of(self).show()
    text + ")"
```

- `const let n = 0` is a variable of the compiler, and `const n = n + 1` gives it another value from that line on. A `const` can use it, and in the program, it is only its value at this place of the text
- `const if` has a condition that the compiler knows. Both branches are checked, but a `const` in the other one is not computed. The same goes for what comes after a `const if c: continue`, `break` or `return`
- The compiler goes through the text once, and through each round of a `const for`. So a `const let` cannot change in a normal `if`, `match` or loop around which it was made, or in a function without a name. It cannot change in a loop over
  `values` of any length either
- In a list, `const if c: x` without an `else` leaves the element out: `[const for field in T.fields: const if field.name != "id": field.name]`
- Everything that starts with `const` in a `const:` or in the value of a `const` is the same as without it, since all of it runs in the compiler

### Spreading Fields

```python
def type Order = {id: i32, item: String, count: i32}
def type Priced = Order & {price: i64}

def withPrice(order: Order, price: i64) -> Priced = {**order, price}
def worth(price: i64, count: i32) -> i64 = price * i64(count)
def total(all: Vec[T]) -> i64 for T: {price: i64, count: i32} = all.fold(0, fn(sum, x) => sum + worth(**x))
```

- `**value` stands for all fields of a value that are needed there, by their names: in a call, in `Priced(...)` and in `{...}`. If nothing says
  what is needed, those are all fields
- Nothing is overwritten: a field that is there twice is an error. To change one, change a copy
- `**x.give` moves the fields, and `**x.share` shares them, if they are not always copied. Only those that are needed move
- For a type parameter, only the fields of its bound are there, and private fields of other modules never are
- For the values of a tuple, there is `*pair`. The arguments of a function value and the values of a variant have
  no names, so `**` is not for them

### Any Number of Arguments

```python
def printAll(*values: T) -> () for T: tuple ToString =
    const for x in values: print(x)

def json(**fields: T) -> Json for T: fields ToJson =
    object([const for field in T.fields: (field.name, field.of(fields).toJson())])

printAll(1, "a", *pair)
json(name = "Ada", **address)
```

- `*` is for positions and `**` for names, for whoever calls a function and for the function itself. `values` is a tuple in there, and `fields` a record. It has to be the last parameter
- Arguments fill the other parameters first, as in `words(", ", 1, 2)` or `words(1, 2, sep = ", ")`. `**record` only gives something to `**fields`, and never to another parameter
- Both can be without any arguments, as in `printAll()` and `json()`. Then `values` is a `()`, and `fields` a record without fields
- What is in a variable is only borrowed, unless the parameter is `given`, as in `*values: given T`
- A record without a name has no order, so `T.fields` goes by the alphabet. It has no `T.name` either
- `f(*values)` and `f(**fields)` pass all of it on, but nothing can be added to that in such a function
- If all arguments have the same type, a `Vec` is simpler, and `*values: String` is an error. Such a function is only a value where the number of arguments is known, as in `words.each(print)`, and never a method of a trait. The result can have the type `T`, but no tuple with other types

### Fields by Their Names

```python
def withPrice(order: Order, price: i64) -> Priced = {**order, price}      # price = price
let {name, age} = person
let {name = who, address = {city}} = person     # another variable, and nested

match event:
    | NotFound({path}) => ...
    | Moved({from_x = 0, to_x}) => ...          # a field with a certain value

for {shop, part} in batches: ...
people.map(fn({name, age}) => name + age.toString())
```

- `{name}` stands for `{name = name}`, and `{tags.give}` for `{tags = tags.give}`, also with `.share` and `.ref`. That is only for variables, and only in braces
- A pattern works for every value that has these fields: any type, a type parameter with such a bound, or an `A | B` if all types have them.
  Private fields of other modules are not there
- It borrows, moves and changes like one for a tuple: `= person`, `= person.give` and `= person.mut`
- If a value is new or moves, a `Cleanup` in it that the pattern does not list is an error, because it would be released right away. `cleanup = _` says that this is fine
- So is everything else that only keeps a part of such a value: `made().name`, a type without the `Cleanup`, or `**made()`. A variable keeps it: `let file = made()`
- Parameters of a `def` have a name and a type, and no patterns

### Defaults

```python
def type Server without copy = {
    host: String,
    port: u16 = 80,
    tags: Vec[String] = [],
}
def FromToml & Server                      # a missing `port` is 80

let server = Server(host = "a")
```

- A field with a default can be left out where a value is made. The compiler computes it, once, like a constant. So it cannot use other fields, files or the time
- `lazy` in front of it means the same as in `def lazy`: the program computes it once, when it first uses it. It is needed if there is a type parameter, as in `lazy items: Vec[T] = []`, since the compiler does not know the type. Then there is one
  value for each type. A constant that needs such a default has to be `lazy` too. `lazy at: Instant = Instant.now()` is always the same time, so use an `Option` for the time of each value
- Only a type with a name can have them. `def type Priced = Order & {price: i64 = 0}` also has those of `Order`, and can have others for the same fields
- With `for T: {price: i64}`, `Priced(**x)` is an error if `Priced` has a default for its `count`: `x` could have one, which nobody would notice. Add it to the bound, or write `count = 1`
- Parameters can have them too, as in `def cut(words: Vec[String], sep: String = ", ") -> String`, and come after those without. They are given by position or name. With `*values`, they stand before it, and
  only a name gives them something: `words(1, 2, sep = "; ")`. `rows.map(total)` works if all other parameters of `total` have a default. A `mut` parameter and methods of a trait cannot have one
- In something that a trait offers, `field.default` is an `Option` with the type of the field, and `field.hasDefault` can also be used in a `const`

### Private Fields

```python
# bank.end
export def type Account = {owner: String, private balance: i64}
export def Account.new(owner: String) -> Account = {owner, balance = 0}
export def Account.balance(self: Account) -> i64 = self.balance
```

- Other modules do not see a field that is marked `private`. They cannot read, change or ask for it, as with
  `{balance: i64}`, and only the module itself can make values of such a type
- In the same module, `private` makes no difference
- Inside its module, `x.balance` is the field, also if there is a method with the same name

### Sizes

```python
def type tensor for T: type, M: size, N: size = {rows: Array[Array[T, N], M]}
def same(a: Array[i32, N], b: Array[i32, N]) -> i32 for N: size = N

def main() -> () =
    let t = tensor(rows = [[1, 2, 3], [4, 5, 6]])  # tensor[i32, 2, 3]
```

- `N: size` is a type parameter that stands for a number. In a function it is an `i32`, as in `range(0, N)`
- `Array[T, N]` has N elements, which are part of the value. Where one is expected, `[a, b]` is an `Array[T, 2]`
- Sizes can be computed with `+` and `*`:

```python
def push(a: Array[T, N], x: T) -> Array[T, N + 1] for T: type, N: size = a.with(x)
def rest(a: Array[T, N + 1]) -> Array[T, N] for T: type, N: size = a.rest()     # never an empty one
def type Grid for T: type, W: size, H: size = {cells: Array[T, W * H]}
```

- Constants that are whole numbers can be sizes: `def width: i32 = names.len()`, and then `Array[i32, width]` or `Array[T, N + width]`. The type contains the number, so
  `Array[i32, width]` is an `Array[i32, 3]`. Only constants can, and no calls such as `Array[i32, f(3)]`, or `lazy` ones. What computes a size
  cannot have a type whose size has to be computed too, but can use the value of that constant
- There is no `-` for parameters, since there could be less than nothing. `width - 1` is fine, as the compiler knows it. A function that takes something away writes the larger size with a `+`, and then cannot be called
  with an array that may be too small
- `N + 1` and `1 + N` are the same. If a call needs `N + 1` elements and gets 4, `N` is 3. For `a.split()`, the expected type says where
- An `Array` has `with(x)`, `a + b`, `rest()`, `split()`, `flatten()`, and `first()` and `last()`, which are only there if it cannot be empty

### Functions Without a Name

```python
def adder(n: i32) -> (i32) -> i32 = fn(x) => x + n

def main() -> () =
    print([1, 2, 3].map(adder(10)))
    let sum = [1, 2, 3].fold(0, fn(total, x) =>
        let double = x * 2
        total + double)
```

- `fn x => ...` is short for `fn(x) => ...`. Types can be written, as in `fn(x: i32) -> i32 => ...`, and must be
  if nothing says what they are
- They can use the variables around them. Copyable values are copied when the function is made, and others are borrowed.
  Only the fields that are used count, such as `self.items`
- **Each has a type of its own,** which nobody can write. `f: (A) -> B` takes any type that can be called like this, as `x: Show` takes any with a trait, and `-> (A) -> B` gives one that only the function knows. So the program calls it
  directly, its value is only what it has captured, and nothing is on the heap. A parameter like that can also be kept: `fn(x) => f(f(x))`, or in a type with `for F: (A) -> B`, as iterators do
- **`dyn (A) -> B` is any function,** for a list or field of different ones. `f.dyn` and `(fn(x) => x + 1).dyn` make it, and put it on the heap. It is always written. Only the name of a function is one by itself, since that needs no heap:

```python
def type Button = {label: String, action: dyn () -> ()}
def button(label: String, action: () -> ()) -> Button = {label, action.dyn}       # whoever calls it writes no `dyn`
let all: Vec[dyn (i32) -> i32] = [(fn(x) => x + 1).dyn, adder(2).dyn, double]
```

- Everywhere else, `(A) -> B` is an error: in a field, a `Vec`, another function type, or after `let f:`
- A function that calls itself with an ever larger function needs a `dyn`, or there would be a version of it for each. One that is large and only calls its function a few times should take it as a parameter and pass on a `.dyn`, so that
  the program has it only once, as in `std.server`
- A function with a name, or in a variable, can be passed too, as in `rows.map(total)`. It can ask for less than a row has, and means `fn(row) => total(row)` then.
  One that takes a `Vec` or the like over, as in `def eat(t: given Tree)`, is `fn(t) => eat(t.share)`, since a function value only borrows
- They can be returned and stored, because they keep what they use. They cannot move it

One that changes a variable around it is for a parameter with the type `mut (A) -> B`:

```python
def twice(f: mut () -> ()) -> () =
    f()
    f()

def main() -> () =
    let total = 0
    twice(fn() =>
        total = total + 1)
```

- A `mut (A) -> B` parameter also takes functions that change nothing. An `(A) -> B` one does not take those that do
- It can be called, kept in a variable and passed on, as `f` without `.mut`. It cannot be copied, stored or returned
- `mut dyn (A) -> B` is the same without a version for each function, for C, for traits that need a `dyn`, and functions that call themselves. There, nobody writes `.dyn`, since it is only there for the call
- While it may still be called, nothing else can use what it changes, and it cannot be used twice at the same time
- Its result cannot borrow from what it changes. A parameter can only be kept if its type is a `ref`

A function type can also have `mut` parameters, as in `(mut T) -> ()`. They work like those of other functions:

```python
def twice(x: mut T, f: (mut T) -> ()) -> () for T: type =
    f(x.mut)
    f(x.mut)

def main() -> () =
    let n = 1
    twice(n.mut, fn(x) => x = x * 2)
```

- The result cannot borrow from a `mut` parameter. A function whose signature allows that cannot be used as a value

### Threads

```python
def main() -> () =
    let data: Vec[i32] = [1, 2, 3]
    let task = spawn(fn() => data.fold(0, fn(a, b) => a + b))
    data.mut.push(4)                                # the task still sees the old data
    print(task.wait())
    print(data.parallelMap(fn(x) => x * 2))         # in the same order
    let (put, get) = channel()
    spawn(fn() => data.each(fn(x) => put.put(x)))
    for x in get: print(x)                          # ends when nobody has `put` any more
```

- Only functions that change nothing outside can run on other threads, which their type `(A) -> B` says. So there are no
  data races, and every type can be sent
- `spawnWith(data.give, fn(own) => ...)` gives a value to the task, which can change it as `own` without copying it, and releases it.
  To give it away again in there, such as to close a file, pass it as an `Option` and take it out with `replace(own.mut, None)`
- `v.mut.parallelEach(fn(x) => x = x * 2)` changes the elements in place, on several threads
- `Mutex.new(value)` is for something that several tasks change. `m.change(fn(value) => ...)` is the only way to it, so
  it is always unlocked again, and nothing can keep a reference to it. `m.get()` is a copy. Only one task can use it at
  a time, so it is for tasks that do most of their work without it
- `both(f, g)` calls two functions at the same time. `boundedChannel(n)` makes senders wait when `n` values are on the way
- A `Task`, `Sender` or `Receiver` can be copied, and all copies mean the same one
- `sleep(milliseconds(5))` lets other tasks use the thread. `after(seconds(1), f)` calls a function later, and `every(seconds(1), f)` again and
  again, until nobody has the `Cleanup` that they give. So a timer in a variable stops at the end of the block, and one in a
  value with that. A function never runs twice at the same time, and timers do not keep a program from ending
- `receiver.getWithin(seconds(1))` is a `Result[T, TimedOut | Closed]`
- The program waits for all tasks before it ends. A `panic` in a task stops it. So does a state where all threads wait
- `END_THREADS` sets how many threads work at the same time, instead of the number of cores
- Handing something to another thread takes around a microsecond, up to 16 for a tiny task. Give tasks more to do

### Library

`src/checker/prelude.end` is short and readable, and lists everything. The main parts:

- `[a, b]` makes a `Vec`, `v[i]` is an element, and `for x in v` loops over them. `for x in v.mut` can change them
- `Vec`: `push`, `pop`, `insert`, `remove`, `len`, `get`, `first`, `last`, `map`, `filter`, `find`, `sort`,
  `sortBy`, `each`, `fold`, `any`, `all`, `zip`, `flatten`, ...
- `Slice[T]` is a part of a list, such as `list[2..5]`, and has everything that only reads one. See Parts of a List
- `Array[T, N]`: `Array.filled(x)`, `Array.build(fn(i) => ...)`, `map`, `fold`, `toVec`, and `v.toArray()`
- `Map[K, V]`: `m[key]`, `m[key] = value`, `get`, `at`, `contains`, `remove`, `keys()`, `values()`, and `for (key, value) in m`. `Map.new()`
  and `toMap(pairs)` make one. `m.mut.at(key, initial)` is a value that can be changed, and is added if it is not there
- `Set[T]`: `add`, `remove`, `contains`, `for x in set`, and `toSet(items)`
- `String`: `split`, `splitOnce`, `lines`, `trim`, `contains`, `startsWith`, `stripPrefix`, `replace`, `repeat`, `toUpper`,
  `toLower`, `padStart`, `padEnd`, `toInt`, `toFloat`, ..., and the functions `join`, `fromChars` and `toChar(code)`. See Texts below
- `readFile`, `writeFile`, `removeFile` and the functions of `File` fail with `NotFound`, `NoPermission`, `NotText` (it is not
  valid UTF-8) or `IoError` (everything else), or only some of them. `FileError` is a name for all four. Each has a `path`, and
  a `message` that starts with it
- A `Path` is not a text: `path("reports") / "may.csv"`, and `args().map(path)`. It has `name()`, `parent()`, `extension()`, `exists()`, `relativeTo(directory)`, ...
  A variable called `path` hides the function
- `listDirectory(path)` gives whole paths in order, and `makeDirectory(path)` also makes the ones around it. `removeDirectory(path)` is only for empty ones
- `File.open(path)` gives a `Result` with a `Reader`, and `File.create` and `File.append` one with a `Writer`. `for line in file` reads,
  `file.write(text)` writes, `readBytes(most)` and `writeBytes` are for what is no text, and `file.give.close()` tells if anything went wrong. Without it, a file is closed when nobody has it
  any more, problems are printed, and the program ends with code 1. `writeTo(path, fn(out) => ...)?` closes the file itself
- A `Duration` says its unit: `seconds(1.5)`, `milliseconds(20)`, `microseconds`, `minutes`, `hours`. It is never negative, and can be added, compared,
  multiplied and printed. `let start = Instant.now()` and `start.elapsed()` measure time
- `onRelease(fn() => ...)` gives a `Cleanup`, which calls the function when nobody has it any more. Put it into a type to
  clean up after its values, usually in a function like `TempFile.new`:
  `{path, cleanup = onRelease(fn() => removeFile(path))}`
- `Option` and `Result` with `or`, `map`, `ok`, `err`, `okOr`, `mapErr`, `isOk`, `isErr`, `isSome`, `isNone`, and `min` and `max`, `readLine`, `readFile`, `writeFile`, `removeFile`, `args`, `panic`, `exit`. `print(a, b)` and `printError(a, b)` take everything with `ToString`, and put a space between the values
- `sqrt`, `pow`, `exp`, `log`, `sin`, `cos`, `floor` and `ceil` need no import. More is in `std.math`
- `.share` is another owner of a whole value, and `.shared()` makes your own from something with a `ref` in it. A `.share` of an `Option[ref T]` is still borrowed.
  `Option`, `Result` and iterators have `shared()`
- `people.first().shared()` and `collect(people.items().shared())` make a `.share` of what is only borrowed, also `people.items().map(fn(p) => (p.share, 1))`.
  A `ref` of a record is never the record itself, even if it is always copied. So `f(p).share` is needed for one of your own if `f` gives a `ref[x] Person`
- `price.toFixed(2)` has exactly two digits after the point, `month.toDigits(2)` at least two, as in `07`, and `name.padEnd(20)` and `count.toString().padStart(9)` make columns
- `0xff`, `0b101` and `0o755` are whole numbers, also in patterns. For bits, there are methods and no operators: `a.bitAnd(b)`, `bitOr`, `bitXor`, `bitNot()`, `shiftLeft(n)` and `shiftRight(n)`. What `shiftLeft` moves
  out is gone without an overflow, `shiftRight` keeps the sign, and an `n` that is negative or not less than the number of bits stops the program
- `+`, `-` and `*` stop the program if the result of whole numbers does not fit. `a.wrappingAdd(b)` leaves out the bits that have no place, for hashes. `a.checkedAdd(b)` is an `Option`, for numbers from others, as in
  `count.checkedMultiply(size).okOr(TooLarge())?`. `a.saturatingAdd(b)` is the nearest number that fits. All three exist for `Add`, `Subtract` and `Multiply`
- `i32(x)`, `f64(x)`, `char(x)` and so on convert numbers. They stop the program if the value does not fit
- Implement `ToString` to print a type, `Equal` for `==`, and `Order` for `<` and `sort`. For types with fields, `def ToString & T` is enough. A key of a `Map` needs
  `Equal` and `Hash`, which can use the hash of a tuple: `(p.x, p.y).hash()`
- Implement `Collection[Item, Place]` for `for x in c`, with `nextPlace` and `itemAt`, and `CollectionMut` for `for x in c.mut`, with
  `changeAt`. A place can be of any type: a position, a path in a tree, or something that remembers where it was. A type around a
  `Vec` passes them on, as in `self.things.itemAt(place)`. `tests/run/collections.end` has some
- Implement `CollectionGive[I]` for `for x in c.give`, where every `x` belongs to the loop. Its `taken` gives an iterator that has the
  elements, such as `self.things.give.taken()`. Each is released after its turn, and what is left when the loop ends early
- `let words: Set[String] = gather(iterator)` makes the collection that is expected, and `c.mut.addAll(iterator)` adds to one. That works
  for all that implement `CollectionFrom[T]`, with `empty` and `addItem`: `Vec`, `Set`, `Map` from pairs, and own types. For items that
  can be an error, `gatherOk(iterator)?` gives all values, or the first error, and `gatherAll(iterator)` all errors, in a `Vec`
- Every iterator has `map`, `filter`, `take(n)`, `skip(n)`, `enumerate()` and `zip(other)`, which give another iterator. It does nothing until
  somebody asks for the items, so no list is made in between: `gather(words.items().map(fn(w) => (w, w.len())))`. The functions
  cannot change variables outside. `fold`, `any`, `all`, `count`, `first`, `max`, `min` and `join` go through it right away. `v.map(...)` of a `Vec` makes a `Vec`,
  but `text.chars().map(...)` is an iterator
- `Iterate[T]` is for what can only be read once, such as a file. Its `next()` gives a value or `None`. A loop without a `break`
  always uses up an iterator. So it needs `for x in it.give`, or `it.share` to go through the same items again. `it.mut` is for one that
  belongs to the caller, who can go on with it if the function returns early, and for a loop with a `break`. Functions take an `it: given Iterate[T]` with `for T: type`, and every collection has `items()` for them.
  `collect(it)` makes a `Vec`
- `Vec`, `Array`, `Map` and `Set` implement these traits like any other type. Loops over them are built in all the same, but not
  those with `.give`. Nobody can see that, except for `for (key, value) in map.mut`, which can change values. In generic code, a pair with a
  part that can be changed is not a type, so a `Map` is not a `CollectionMut`. Pass `map.mut.valuesMut()`, which is one, and nothing else

A definition of the program with the same name hides the one of the library.

Other parts have to be imported, so that programs without them do not need to check them. `src/library` has these modules:

- `from std.random import Random`: `Random.new()`, or `Random.seeded(1)` for the same numbers each time. `random.mut.within(range(1, 7))`,
  `fraction()`, `chance(0.5)`, `pick(items)`, `shuffle(items.mut)`. A `Random` moves. `random.share` would give the same numbers again,
  so use `random.mut.split()` for another task. `secretText(32)` is for passwords and tokens, since nobody can guess it

- `from std.process import command`: `command("git", ["status"]).output()?` gives what it writes, `run()?` shows it, and `capture()?` has
  everything without showing it, and `status()?` is the code. There is no shell. `inside(directory)`, `input(text)`, `variable(name, value)`, `within(seconds(5))`, and `file(path)` for an argument
  that is never an option. `environment("HOME")` reads a variable
- `from std.json import parseJson, object, ToJson`: `parseJson(text)?.root()` is a `Part`, with `get(key)?`, `find(key)?`, `text()?`, `integer()?`,
  `within(range(1, 65536))?`, `list()?`, `only(keys)?`,
  `optional("port", fn(p) => p.integer())?`, `listOf(fn(p) => p.text())?`, ... Errors say where they are. `object([("a", x.toJson())])` makes one, and `pretty()` is for
  people. A number is kept as it is written
  With `def FromJson & Person`, `Person.fromJson(json.root())?` reads all fields under their names, and `let port: u16 = part.read("port")?` only one. An `Option` and a field with a default can be left out, and other keys do not matter. `null` never means the default
- `from std.toml import parseToml, toToml`: the same `Part`, also with `date()?` and `moment()?`. `FromToml` is like `FromJson`, but there, other keys are errors, since somebody could have misspelled a setting
- `from std.cli import Cli, readArgs`: a function takes a `mut Cli` and gives the options, with `flag`, `option`, `number`, `choice`, `parsed`, `argument`,
  `rest` and `command`, `eachParsed` for an option that can be there several times, and `problem` for what else is wrong. `readArgs` shows the help, or all mistakes at once, and ends the program then
- `from std.date import Date, Moment, Zone`: a `Date` is a day, a `Moment` the same time everywhere. `today(Local)`, `Date.of(2024, 2, 29)`,
  `parseDate`, `plusMonths(1)`, `daysUntil`, `Moment.now().text(Local)`, `moment.earlier(hours(1))`. Everything between the two needs a `Zone`
- `from std.log import Log`: `Log.new()` writes lines to the error output, and `Log.file(path)?` to the end of a file, both with `least = Debug` for a level and `zone = Utc`. `log.info("saved", path = file, took = time)`,
  `debug`, `warning` and `error` take any fields with `ToString`, or none. `log.with(request = id)` has fields for all of its entries, `a.also(b)` writes to both, and `Log.to(fn(entry) => ...)` gives each `Entry` to a function, such as for JSON or tests.
  What strangers send belongs into a field, which is quoted, so that it cannot look like another field or line. Functions get a log as a parameter, and a program can have `def lazy log: Log = Log.new()`. `parseLevel(text)?` is for settings
- `from std.math import pi, round`: also `radians`, `degrees`, `clamp`, `modulo`, `gcd`, `power`, ..., and with it `x.abs()`, `[1, 2].sum()` and `mean()`.
  They take ordinary numbers. Too many types would be in the way there

- `from std.files import copyFile, moveFile, replaceFile, walk`: `copyFile(a, b)?` and `moveFile(a, b)?` fail with `Exists` if there is something, unlike
  `copyOver` and `moveOver`. `replaceFile(path, text)?` never leaves half a file. `fileInfo(path)?` has the `size`, when it was `modified`, and the `permissions`, which look like
  `rw-r--r--`. `setPermissions(path, p)?` and `setModified(path, moment)?` change these. `linkTarget(path)?` is `None` if it is no link.
  For a link that leads nowhere, `fileInfo` is an error, so ask `linkTarget` first where that matters.
  `for item in walk(directory)?.give` goes through a tree, and `temporaryDirectory()?` is one that is removed when nobody has it any more
- `from std.encoding import toBase64, fromBase64, toHex, fromHex, urlPart, toQuery, parseQuery`: `fromBase64(text)?` gives bytes
- `from std.hash import sha256, sha256File, signature, hashPassword, checkPassword`: a `Digest` prints as hexadecimal digits, and `parseDigest(text)?` reads them.
  `Sha256.new()` is for data that comes bit by bit. `signature(message, key)` is an HMAC
- `from std.csv import parseCsv, toCsv, csvRows`: `for row in parseCsv(text)?.rows`, with `row.text("name")?`, `row.integer("count")?` and errors with the line.
  `csvRows(File.open(path)?.give)?` does not keep all of it
- `from std.cycles import Pool, Id, Weak`: for data that refers to itself. A `Pool[T]` has values that know each other by an `Id[T]`: `let id = pool.mut.add(x)`,
  `pool.get(id)` is an `Option`, `let x = pool.mut.at(id)` can change it, `remove(id)`, `keepReachable(roots, links)`, `merge(other.give)`, and `for (id, x) in pool`. No two ids are the same, so one
  whose value is gone, or of another pool, gives `None`. `pool.share` is a snapshot. For values in a `Mutex`, `Weak.of(mutex)` does not keep it, and
  `weak.get()` is an `Option[Mutex[T]]`. Two values that have each other through a `Mutex` are never released otherwise
- `from std.regex import regex`: `regex(r"(?<year>\d{4})")?` has `find(text)`, `findAll(text)`, `fits(text)` for a whole text, `isIn`, `replaceAll` and `split`. A match
  has `text()`, `group(1)` and `named("year")`. The time is always in proportion to the text, so there are no `\1` and no looking ahead. `quoted(text)`
  is a text as a pattern
- `from std.net import connect, listen, Udp`: a `Connection` has `readLine()?`, `read()?`, `write(text)?`, `lines()` and `within(seconds(10))`, without which it
  waits forever. `connect(host, port, limit = seconds(5))` is about the time until it is there. `listener.serve(100, fn(connection) => ...)` answers each in a task, until `listener.stop()`
- `from std.tls import connectTls`: the same, encrypted. The other side always has to prove who it is. `connectTls(host, port, trust = Trust.only(pem)?)` is for own certificates, and
  `answerTls` for servers
- `from std.http import get, request`: `get(url)?.text()?`, or `request("POST", url)?.header(name, value).json(text).within(seconds(5)).send()?`. An answer such as 404
  is a `BadStatus`, and `sendAny` gives it anyway. `download(path)?` writes to a file, `receive(fn(bytes) => ...)?` and `receiveLines` give it bit by bit, and
  `upload(kind, path)` sends a file. `Client.new()` keeps connections for its next requests, also for several tasks, and uses HTTP/2 if the server knows it. Then
  all requests at the same time go through one connection. `connectWebSocket("wss://...")?` is the client for WebSockets
- `from std.server import startServer, route, routes, Response`: `routes([route("GET", "/users/{name}", fn(request) => Response.text(request.part("name")))])`. A `panic` in an
  answer stops the program, so what others send must not lead to one. Texts from others go through `escapeHtml` into a page.
  `Response.stream(kind, fn(out) => ...)` is written bit by bit, `Response.events` is for a page with `EventSource`, and `fileResponse` never has a large file in the memory.
  `webSocket(request, fn(socket) => ...)` answers with a WebSocket, which ends with the function. Pages of other sites are refused, unless the `origins` name them
- `from std.https import startSecureServer, Identity`: the same, encrypted and with HTTP/2. `startSecureServerRenewing` asks for the certificate for each connection, so that a new one can take its place. It is a module of its own, so that others do not need the library for TLS
- `from std.websocket import Message`: `for message in socket.messages()` gives a `Text(text)` or `Binary(bytes)`, and `socket.receive()?` also says what went wrong.
  `send(text)?`, `sendBytes(bytes)?`, `close()`. One task can receive while others send a `.share`. The other side is asked now and then if it is still there
- `from std.url import parseUrl`: `url.host`, `url.with("q", text)`, `url / "part"` and `url.resolve(link)?`. The parts stay as they are written
- `from std.compress import gzip, gunzip, gunzipFile, readZip, makeZip`: always with a limit for how large something can get.
  `readZip(bytes.give)?.extract(directory)?` never writes outside of the directory

`std.http2`, `std.hpack` and `std.headers` are only for the others. `Protocol` in `std.http2` has the rules without waiting for anything, so tests can give it any bytes. `Http2`
reads and writes: whoever waits for something reads for all, so a `Client` has no task that would keep the program from ending. Whoever reads never waits until something
is sent, since the other side can be waiting for this one to read (`flushLater`). The same goes for `std.tls` and the pings of `std.websocket`. What strangers send must never
lead to a `panic`, and everything that costs them nothing is counted (`annoy`).

What most people do not have to think about is a parameter with a default, such as a `limit`, and not a second function with another name. So everybody sees what the usual value is. A second function is for doing something else, such as `copyOver`
next to `copyFile`: `copyFile(a, b, true)` would hide that it replaces something. Do not give a default to what somebody could forget, such as the `args` of `command`.

They can have `builtin` functions, like the prelude, or a C file next to them, which is for more than a few lines of C. New modules go into `MODULES` in
`src/library.rs`, which also says if they have C code, and what would be the `[c]` of a package. So a large C library is only downloaded for programs
that import the module, and `tls.toml` and `compress.toml` name their versions. Those fix security problems, so look for newer ones now and then. No other module or package can be called `std`.

The library is meant to be hard to use wrongly. For something new, think about what somebody could mix up or forget, and let a type
prevent it: one of its own for a unit or a path, one for each state, private fields and a function that makes the value, `MustUse`, or a
function that calls yours and cleans up after it. But only where a mistake is likely and costs something: angles are plain numbers. If that is not possible, stop the program with a message, but never go on silently.
If a type has a `Cleanup`, and what a method gives is only good as long as the value is there, its result is a `ref[self]`, also for a text or number. Then
`make().name()` is an error, since the value would be gone. A function that a method gives has to use the whole value to keep it, as in `fn() => self.read()`,
since it only captures the fields that it uses.

### Tests

```python
def test "an empty text has no words" =
    assertEqual(words(""), [])

def test "settings are read" -> Result[(), FileError] =
    assert(readFile(path("settings.toml"))?.contains("port"))
    Ok(())

def test "an empty list has no first element" =
    shouldStop("index 0 is outside of the 0 elements")
    first([])
```

- They can be in every module, where they also see private functions, or in the directory `tests` of a package, for example as
  `tests/words.end`. Only `test` and `check` look at that directory. `build` and `run` leave out all tests
- `dacapo test` runs all of them, each in a process of its own, at the same time. So one can stop, end or block the program.
  Files are read from the directory of the package. `dacapo test -- words empty` only runs those with one of these in the name
- `assertEqual(found, expected)` needs `Equal` and `ToString`. `assert(condition)` shows the line
- After `shouldStop(message)`, the test has to stop the program with a message that has this in it
- Tests of a dependency are ignored

### Comments

```python
# Reads settings.                             # at the start of a file, with an empty line or an import after it: about the module
#
#     let port = Settings.of(text)?.port      # four more spaces: code
from std.toml import parseToml

# Fails with `BadSettings` if something is missing. See https://toml.io.
export def Settings.of(text: String) -> Result[Settings, BadSettings] = ...
```

- `dacapo doc` makes pages for a browser from these, in `target/doc`. The comment directly above a definition, variant or field belongs to it
- For a library, the pages have what `mod.end` exports, wherever that is defined. Otherwise, each module has a page with what it exports
- An empty line starts a new paragraph, and `- ` a list. Names between backticks are links, if they have an uppercase letter or a `(`
- Private fields and names, bodies and tests are left out. The program has to be right, as for `check`
- `dacapo doc --library -o DIR` is about the library, including what needs no import

### Texts

```python
let text = "Grüße"
text.len()                                    # 7, since it is in bytes, as in Rust
text.chars().count()                          # 5
for (at, c) in text.charIndices(): ...        # `at` is a position in bytes
text[4..6]                                    # "ß". `text[..3]` stops the program, since it cuts the `ü`
text.get(0, 3)                                # None
fromUtf8(bytes)?                              # `fromUtf8Lossy(bytes)` has `\u{fffd}` for what is wrong
```

- A `String` is always valid UTF-8, and a `char` is a Unicode scalar value. Everything that comes from outside is checked
- `f"{count} files, {price.toFixed(2)} EUR"` has values in it: any expression whose type has `ToString`, also with texts in it, as in `f"{ages["Ada"]}"`. `{{` and `}}` are braces. An `if` needs
  parentheses, as in `f"{n} file{(if n == 1: "" else: "s")}"`, since the first `:` outside of brackets starts a format. Without the `f`, braces mean nothing. It cannot be a pattern, or the name of a test
- `f"{name:<20}{count:>9}"` makes columns, with the value on the left or right. `{price:.2}` has two digits after the point, for an `f64` or `f32`, and `{month:02}` at least two digits, for a whole number. `{price:>8.2}` is both. These are all formats,
  and short for `padEnd`, `padStart`, `toFixed` and `toDigits`, which are for a width that is computed: `f"{cell.padEnd(width)}"`. A `-` is no digit, so `{-7:02}` is `-07`
- With an `r` in front, a text has no escapes, as in `regex(r"\d+\.\d+")`. `rf"\d{{{n}}}"` has values too. There is no `fr`
- `"""` is for several lines. The text starts in the next line, and how far the last `"""` is indented is left out of all lines, as in Swift. So there is no line break at the end, unless there is an empty line. In a
  single line, `r"""a"b"""` can have a `"`. `r`, `f` and `rf` work the same, but each value in braces ends in its line

```python
def page(title: String) -> String = f"""
    <h1>{title}</h1>
      <p>This is indented by two spaces.</p>
    """
```

- `text[a..b]`, `trim`, `split`, `lines`, `stripPrefix` and so on do not copy parts with more than 64 bytes. Such a part keeps the whole text in the memory. `part.copied()` has memory of its own, for the few lines of a large file that stay for long
- Positions are bytes, and `find` gives them, so they need no search. They must be at the boundary of a character
- `chars()` is a cursor and not a list: `peek`, `offset`, `rest` and `nextBack` make small scanners easy. `toVec()` makes a list. It moves,
  since a function that got a copy would not move yours forward. `chars.share` looks ahead
- `isAlphabetic` and so on, upper and lower case are those of Unicode, and of Rust. `"ß".toUpper()` is `"SS"`
- What people see as one character can be several, such as `é` with an accent of its own, a flag, or a family of emojis.
  `text.graphemes()` goes through those, as texts, and is a cursor like `chars()`. Use it for the width of a column, or a
  backspace. Two ways to write `é` are still not equal
- `readBytes` and `writeBytes` are for files that are not texts

## Module System Architecture

End-lang features a complete multi-module compilation system that supports the full intersection type system across module boundaries.

### Module Organization

**Directory Structure**:
```
examples/module_system/
├── main.end                    # Root module
├── math/
│   ├── mod.end                 # math module
│   ├── geometry/
│   │   └── mod.end            # math.geometry module
│   ├── statistics.end          # math.statistics module
│   └── utils/
│       ├── mod.end            # math.utils module
│       └── helpers.end        # math.utils.helpers module
└── graphics/
    └── mod.end                 # graphics module
```

### Packages

```toml
# dacapo.toml
name = "report"
version = "0.1.0"

[dependencies]
gui = { path = "../gui" }
toml = { git = "https://github.com/someone/end-toml", version = "1.2.0" }
```

```python
from toml import parseToml, Value       # the name on the left in [dependencies]

# mod.end of the package `toml`: all that others can import
export from value import Value, Part
export from parse import parseToml
```

- A package is a directory with a `dacapo.toml`. With `main.end` it is a program, with `mod.end` a library, and it can be both. Files and
  directories without a `dacapo.toml` still work, but have no dependencies
- Methods of a type come along with it, if they are exported. `export from` works in every module
- Versions are tags in the repository, `v1.2.0` or `1.2.0`. `version = "1.2.0"` means at least that, within 1.x (or 0.2.x for `0.2.0`).
  The highest that any package asks for is used, never a newer one. 1.x and 2.x together are an error
- `dacapo.lock` has the commits, and belongs into the repository of the program. With it, builds need no network once everything is in
  the cache, and a tag that was moved is an error. `dacapo add URL` gets the newest version
- A dependency cannot run anything while it is compiled. There is no registry, and there are no features or build scripts

### C Code

```python
# counter.end, with counter.c next to it
def type Handle without copy = c                       # something that only C can use and release
def make(name: String) -> Handle = c
def find(name: String) -> Option[Handle] = c           # NULL is `None`
def next(counter: Handle) -> i32 = c
def divide(a: i32, b: i32) -> {quotient: i32, rest: i32} = c
```

```c
#include "counter.end.h"    // made by the compiler, with `src/codegen/foreign.h` in front
#include "some_library.h"
counter_Handle *counter_make(const end_text *name) { return end_make_handle(some_new(end_c_text(name)), some_free); }
int32_t counter_next(counter_Handle *counter) { return some_next(end_pointer(counter)); }
void counter_divide(int32_t a, int32_t b, counter_divide_result *result) { ... }
```

- There is no `unsafe`, and there are no pointers. Everything that can go wrong with memory is in `.c` files. `clang` checks them against the
  header, and some warnings are errors there. `= c` is only for functions without a type, which are usually private. Without a C file, or with
  something called `c`, it is an ordinary name
- Numbers, `bool`, `char`, `String`, a `Vec` of numbers and handles can cross, and results can be a record of these. Arguments are only
  borrowed. Texts for C end with a zero, and `end_c_text` stops the program if there is another one inside
- A handle is released when nobody has it any more. A variable keeps it until the end of its block. `end_make_handle_in(whole, ...)` is for
  a part of something, which keeps that alive. While C runs with a handle, no other thread is in a function with the same one
- A package says that it has C code. It has the source, or says where it is. That is compiled for each system, always with `-O2`, and only again
  after changes:

```toml
[c]
sources = ["sqlite3.c"]             # besides those next to modules. From the package, or else from the download
include = ["include"]
define = { SQLITE_DQS = "0" }

[c.download]
url = "https://sqlite.org/2024/sqlite-amalgamation-3460000.zip"    # or a list, with others for when it cannot be reached
sha256 = "712a7d09..."              # without it, the error says what it is

[c.linux]                           # also macos and windows
pkg-config = ["gtk4"]               # installed libraries that `pkg-config` knows. `PKG_CONFIG` names another one
link = ["ssl"]                      # `libssl.so` of the computer. On macOS, there are `frameworks`
```

- A download is a `zip` or `tar` archive, and stays in the cache. `check` does not need it. The directory in it is also where headers are looked for.
  It is for released archives with finished C files, since nothing in there runs
- There are no other options for `clang`, and no build scripts. So a dependency still cannot run anything while it is compiled. Libraries that
  need `configure` have to bring what it makes
- `dacapo build --target=aarch64-linux-gnu` compiles for another system, if the C headers and libraries for it are installed. For Windows, see below
- C can call a function that it gets, such as `f` in `def each(db: Handle, f: mut dyn (i32) -> bool) -> () = c`, until its own one is done. For C, that
  is `bool raw_each_f(struct raw_each_f *f, int32_t value1)`. It can pass `f` through a library as the `void *` that comes with a callback.
  Such a function can use the same handles again, and gives a number, `bool`, `char` or nothing
- C can keep a function whose parameter is `given`, as in `def onClick(button: Widget, f: given dyn () -> ()) -> () = c`. `end_keep(&f->kept)` keeps it, and
  `end_drop(f)` lets go of it, which most libraries call themselves if they get it as the cleanup function. Any thread can call such a function, also
  one that C has started. As its type says, it changes nothing outside, except through a `Mutex` or a handle. While C keeps one, no deadlock is
  reported, because C could still call it
- A function that uses the handle which keeps it is never released, unless the library lets go of it when something is closed. `examples/gtk` does
- `end_make_handle_here` is for what only works on the thread that made it, such as windows. Using it on another one stops the program. If the last
  owner is on another thread, it is released on its own one, the next time that this calls C or is called
- A C function that waits for something outside calls `end_start_waiting()` before and `end_stop_waiting()` after that, so that other tasks can run
- There is no C++. For events, C can also put them into a queue, and End asks for the next one
- `examples/sqlite` is a package with all of SQLite, which its tests download from sqlite.org

### Windows

- Programs work on Windows 10 and later, and so do the compiler and `dacapo`. That needs `llvm-mingw` from https://github.com/mstorsjo/llvm-mingw/releases,
  with its `bin` in `PATH`, or `CLANG` with the path of its `clang`. Other kinds of `clang` need Visual Studio, for which there is nothing here
- On Linux, `--target=x86_64-w64-mingw32` makes them, with `gcc-mingw-w64-x86-64-posix`. `END_RUNNER` names what runs programs for another system in
  `dacapo run` and `dacapo test`, such as a script that calls `wine64`. Wine crashes with some variables of the environment, so use `env -i`
- Everything is the same as on other systems: UTF-8 everywhere, `\n` for line ends, `/` in paths. `path("C:\\a")` is `C:/a`, and `C:/` is a start like `/`
- `command("npm", [])` finds `npm.cmd` too. A `.bat` or `.cmd` file is run by `cmd`, for which nothing makes a `%`, `"` or line break safe. So such an argument
  is `NotStarted`. The current directory is not searched
- What stays different: a file that another program uses can be `NoPermission`, and links need rights that most users do not have. `sleep` can take up to 16 ms more
- Windows is asked for each connection if it trusts the certificate, because its list only has those that were needed before

### macOS

- It works with the `clang` of Apple. GitHub runs all tests on it, since there is no way to try it on Linux
- `posix.c` is for both systems. `shutdown` does nothing to a socket that listens there, and `sigaltstack` remembers what was disabled

### Debuggers

```bash
dacapo debug             # starts `gdb`, or `lldb` if there is no `gdb`. `END_DEBUGGER=lldb` names one
dacapo debug -- a b      # with arguments for the program
```

- `break main`, `break Box.show`, `break Vec.map` and `break shapes.end:12` all work, and so do `next`, `step`, `finish` and `backtrace`. If the program fails, it stops at the line that did it, with all variables
- Values look as in the program: `[Circle(Point(x = 1, y = 2), 0.5), Empty]`. `src/codegen/debugger.py` does that for both debuggers. `dacapo debug --script` says where it is, for editors
- A variable has no value any more after it moved or was released, which is usually after its last use. Then there is `<no value here>`, and never what is in that memory now
- Every program that is not optimized can be debugged. With `-g`, an optimized one can be too, and profilers such as `perf` know its lines. There, variables can have old values, or none
- The library is in the cache as files, so that `step` can go into it. It goes over calls through a `dyn` or an `A | B`, so set a breakpoint for those
- For tests, `dacapo test -o tests` only makes the program, and `gdb -x "$(dacapo debug --script)" --args tests 0` runs the first one

How it works:

- `src/debugger.rs` is `dacapo debug`, and `src/codegen/debug.rs` has what programs say about themselves
- Each `LocalDef` has the part of the text where its name counts (`scope`), from `lower.rs`. A loop can set its variables before its body, so the checker notes that they belong there (`belong_to` in `body.rs`). `ir::Block::span` is the place of a condition. Spans of statements are the lines, so a new kind of statement needs a good one
- `mir::check::values` says where each variable has a value. If it holds something that counts its owners, a second variable has its address, or that of `end_nowhere` in the runtime. So debuggers go by what the checker knows. Only programs without optimizations have these
- All of that is a part of what a module is compiled to. So a comment above a function can make its module new, and nothing may depend on lines in other modules, except for those of generic functions. Types have no lines for that reason
- To C, a `String` is a structure with a pointer `inside`. `print list.inside->elements[2]` works in both debuggers
- `gdb` needs `clang LLVM` at the start of the producer, and a pointer to the frame in each function, or it stops before parameters are there
- `clang` leaves out everything if one node is wrong, and only warns about that, which nobody sees. `llvm_accepts_it` in `tests/debugger.rs` does
- On macOS, `lldb` looks for lines in the object files, which the cache can have removed. Nobody has tried that, nor Windows

### Downloads

- `.github/workflows/release.yml` makes them for Linux, macOS and Windows, and tries each on other machines, as somebody who has just downloaded it
- A tag such as `v0.1.0` publishes them. `version` in `Cargo.toml` has to be the same. Changes to that file or to `.github/release` only try it out
- `README.md` says that there is no release yet. With the first one, it has to say where to get it
- The programs for Linux are built with a glibc of 2018. With musl, checking a program took ten times as long, because of how it allocates memory

### Export/Import Syntax

**Export-at-definition syntax**:
```rust
# math/mod.end
export def type Number = {value: i32}
export def add(x: Number, y: Number) -> Number = Number(value = x.value + y.value)
export def multiply(x: Number, y: Number) -> Number = Number(value = x.value * y.value)
```

**Python-style import syntax**:
```rust
# main.end
from math import Number, add, multiply, subtract
from graphics import Color, Shape, Drawable

def main() -> i32 =
    let num1 = Number(value = 10)
    let result = add(num1, multiply(num1, Number(value = 2)))
    result.value
```

### Steps

1. **Parse** each module, in parallel
2. **Names**: list what each module defines, in parallel (`names.rs`)
3. **Interfaces**: resolve signatures, types, traits and implementations, in parallel (`interface.rs`)
4. **Merge** the interfaces, serially: overlapping implementations, types defined as themselves
5. **Check** every signature and body against the merged interfaces, in parallel
6. **Generate** LLVM code for each module, in parallel
7. **Compile** each with `clang`, in parallel, and link

No step waits for another module's bodies, so modules can import each other, and definitions can be used
before they appear. The output does not depend on the number of threads.

### Rules

- A module sees its own names, its imports, then the prelude. Importing an enum also brings its variants
- Trait implementations apply everywhere, exported or not. Each must be in the module of the trait or the type, or of a type that is an argument of the trait, as in `Multiply[Vec2, Vec2] & f64`
- Methods without a trait must be in the module of their type, and are private unless exported

### Important Implementation Details

**Parser Features**:
- **Postfix chains**: `r.end.value`, `a.inc().inc()`, `v.mut.push(x.give)`
- **Definition words**: `open`, `close`, `from` and `import` can be names after a dot, as in `File.open(path)`
- **Permission words**: `mut`, `give`, `given`, `share` and `ref` are reserved, so they cannot be names. So is `dyn`
- **Import statement parsing**: Full AST support for `from module import item` syntax

**Testing**:
- `examples/module_system/` has 7 modules that parse and type check

## Development Commands

### Build and Run
```bash
cargo build                    # Build the project
cargo run -- check <path>      # Check a file, or all modules in a directory. `cargo run` is `dacapo`
cargo run -- run <path>        # Compile and run. Needs clang 15 or later
cargo run -- run <path> -- a b # Pass arguments to the program
cargo run -- debug <path>      # Start `gdb` or `lldb` with it
cargo run -- build -o x <path> # Compile to the executable x
cargo run -- build             # Compile the package here, to target/debug/NAME
cargo run -- build --release   # Optimize it, to target/release/NAME. Also for `run` and `test`
cargo run -- test <path>       # Run the tests of a file, directory or package
cargo run -- new NAME [--lib]  # Make a package
cargo run -- format [--check]  # Give all files the same layout, or list those that need it. The examples have to
cargo run -- doc               # Write pages about the package here, to target/doc. For others, `-o DIR` says where
cargo run -- doc --library -o DIR  # The same for the library
cargo run -- lsp               # The language server. `editors/vscode/README.md` says how to use it
cargo run -- run               # The package around the current directory
cargo run -- add <url | dir>   # Add a dependency to dacapo.toml, or use its newest version
cargo run -- build --emit-llvm=DIR <path>  # Also write the LLVM code
cargo run -- build --emit-mir=DIR <path>   # Also write the form before that, with every use of memory
cargo run -- build --target=NAME <path>    # For another system, such as aarch64-linux-gnu
cargo run -- run --sanitize=thread <path>  # Look for races, or with `address` for wrong use of memory
cargo run -- run --sanitize=promises <path>  # Check that the runtime counts right, and which function does not
cargo run -- check --threads=1 <p>         # Do not run anything in parallel
cargo run --bin endc -- <path>             # Only the compiler
cargo run --bin endc -- --parse-only <p>   # Stop after parsing
cargo run --bin endc -- --check --trace <p>  # Also print the syntax tree and the typed tree
```

### Module System Examples
```bash
# Single file mode
cargo run -- check examples/struct.end

# Module collection mode
cargo run -- check examples/module_system    # A program with 7 modules
```

### Testing
```bash
cargo test           # Run all tests
cargo check          # Fast syntax/type checking
```

Tests of the library are written in End, in `tests/library`, and those of packages in `examples/*/tests`. `cargo test` runs them
with `dacapo test`, in `packages_pass_their_tests`. A new example with tests has to be in `PACKAGES` of `tests/programs.rs`, or `all_packages_are_tested` fails. New tests of what a program computes belong there. The ones for the compiler
are in Rust, or programs with an expected output.

Whole programs are in `tests/pass` and `tests/fail`, run by `tests/programs.rs`:
- A `tests/fail` program lists its expected errors as `# error: line: text`
- A `tests/run` program must print its `.out` file, and end with the code in `# exit: N`
- `memory_is_released` runs the same programs under valgrind, if it is installed
- `tests/messages` has the drawn errors for each stage. Look at them after changing a message:
  `UPDATE_MESSAGES=1 cargo test --test programs messages` writes them again
- A `tests/constant_fail` program has constants that stop, or that only a running program could compute, which both `check` and `run` find
- `programs_do_the_same_without_compiling_them` runs those of `tests/run` with `dacapo run --interpret`, which is only for work on the compiler. `tests/random.rs` does that too, and
  `packages_pass_their_tests_without_compiling_them` runs tests written in End with `dacapo test --interpret`, which skips those that need files, threads, C or too much work. It shows if
  `run.rs` and `emit.rs` do not do the same. `tests/run/builtins.end` is for the functions that are written twice
- `dacapo test --interpret --copies` also says where a `Vec` or box was copied, because it had other owners when it was changed, and which of these copies nobody needed. `run` can do that too
- A `tests/build_fail` program passes the type checker, but cannot be compiled
- `# known-failure: reason` marks a program the compiler gets wrong today. Remove it when the bug is fixed
- `tests/random.rs` makes programs at random that borrow, move, share and change values, and compares what they print with a simple model. Every other function is a generator that gives with `yield` what it would have printed.
  The sanitizers of `clang` look for races and wrong use of memory in them, and for races in the programs of `tests/run` with threads.
  They need `libclang-rt-18-dev`, or whatever fits the version of `clang`. Without it, they are left out, which only `--nocapture` shows. It always makes the same 3 programs, so after a change to ownership,
  run more: `RANDOM_SEED=1000 RANDOM_PROGRAMS=50 cargo test --test random -- --nocapture`. A new way to borrow, move or change something
  belongs into `Maker::what`
- `what_the_compiler_decides_is_what_the_program_would` in `tests/random.rs` makes programs in which everything is known, and compares them with the same ones without `const`. After a change to `const let`, `if` or `for`, run
  more of them, with `RANDOM_PROGRAMS=200`
- `tests/windows.rs` runs the programs of `tests/run` and the tests of the library in Wine, if MinGW and Wine are installed, and `tests/windows/arguments.end`, which
  starts itself with all kinds of arguments. GitHub also runs all tests on Windows, which is stricter than Wine
- `nothing_is_missed...` in `src/changes.rs` changes each line of some programs, and compares what would come from the cache with what a whole build gives.
  `tests/changes` is for that. If modules can depend on each other in a new way, it belongs there
- `tests/lsp.rs` talks to the language server like an editor. It also renames everything in some examples
- `tests/packages.rs` makes packages and git repositories in a temporary directory. It also follows all links in the pages of `dacapo doc`
- `windows_work` runs the tests of `examples/gtk` and `examples/gui_gtk`, if `libgtk-4-dev` and `xvfb` are installed. They are not on GitHub
- `cargo test --test programs -- --nocapture` lists the known failures
- `src/mir/tests.rs` plants mistakes in the last form of some programs, which the checker has to find. A new kind of statement belongs into it
- `the_runtime_keeps_its_promises` checks every call of the runtime in many programs, with `--sanitize=promises` (`src/codegen/promises.c`). It fails if no program calls a new `builtin`. Those that keep
  something of their own, such as a channel, are in `KEEPING` in `emit.rs`. `tests/library/random_calls.end` calls functions with random values that have several owners, so a new one belongs there
- If a proof does not work because a rule is wrong, add the function that it accepts to `gaps_are_closed` there, and as a file to `tests/mir/wrong`, which `tests/proof.rs` checks
- `tests/debugger.rs` runs programs in `gdb` and `lldb`, if they are installed. `tests/debug/values.end` has a line for each kind of value and variable, with a comment where the debuggers stop.
  `nobody_sees_released_memory` looks at all variables after each step, while freed memory has something else in it. After a change to `release.rs` or `debug.rs`, let it go further, with `DEBUG_STEPS=5000`
- `tests/proof.rs` builds the proofs in `proof`, and lets the checker there look at some programs. That needs `lake` of Lean, in the version of `proof/lean-toolchain`
- `tests/mir/example.mir` is there to be read. `UPDATE_MESSAGES=1` writes it again too
- `benches/compare.py OLD NEW` compares two versions of the compiler: how long they take, and how fast the programs are

### Example Files
The `examples/` directory contains various language examples:
- `syntax_complete.end` - The reference for the language's syntax
- `syntax.end` - More syntax
- `word_count.end` - A small program that reads files
- `errors.end` - Different types of errors, also of the library, `?` and `A | B`
- `log_lines.end` - Reads and writes files line by line
- `pipeline.end` - Counts words of files on several threads, with channels
- `site/` - Makes a website from Markdown, with templates, a feed, a check for dead links, and a server whose pages load themselves again after
  each change. It uses more of the library than anything else here, and has functions that only ask for some fields of a page
- `backup/` - Makes backups, in a directory or on another computer with `serve`. The best example of handling errors: few kinds of them, by what to do
  about them, trying again only where that helps, and `tests/failures.end`, where everything fails at random and every backup still has to be whole
- `sales/` - A pipeline with 5 modules that cleans CSV files on several threads, with a bounded channel, workers, and
  results that do not depend on timing
- `gui/` - A package for interfaces in the style of SwiftUI: `State`, `Binding`, views that are described once, and a tree that
  stays and only updates what depends on a changed state. `refresh()` gives the changes as values, so it knows of no window. `todo/` is an app that
  uses it in the terminal
- `gui_gtk/` - Shows such views with `gtk/`. `todo_gtk/` is the same app in a window
- `toml.end` - A tool that checks TOML files and turns them into JSON, with `std.cli`, `std.toml` and `std.json`
- `settings/` - A package that reads its settings into types with `std.toml`
- `runner/` - Runs the tasks of a project in parallel, like `make`. The largest use of the library: settings, options, other programs,
  threads, a history in JSON, dates and statistics
- `shop.end` - The books of a shop. The best example of structural types: functions that only ask for the fields they need, for orders,
  refunds and purchases, and records that get more fields on their way
- `sqlite/` - A package for databases, which downloads the source of SQLite. `raw.end` and `raw.c` are the border to C, and `mod.end` makes it hard to use
  wrongly
- `gtk/` - A package for windows with the GTK 4 of the computer, and a small program. Its tests need a display
- `links.end` - Finds links of a page that lead nowhere, with `std.http` and `std.regex`
- `chat.end` - A chat in the browser with WebSockets, where a slow guest does not keep the others waiting
- `notes.end` - A small website with a form and JSON, with `std.server`
- `matrix.end` - Matrices with sizes that are checked
- `iterator.end` - A trait with several type parameters, and loops over an own type
- `simplified.end` - A sketch of an older syntax. Does not parse
- `types.end`, `struct.end`, `enum.end` - Type system examples
- `trait.end` - Trait definition and implementation examples
- `const.end`, `fn.end`, `fn_type.end`, `impl.end`, `object.end`, `complex_type.end` - One thing each, in a few lines
- `generic_*.end` - Generic programming examples
- `module_system/` - A program with 7 modules demonstrating:
  - Cross-module imports and exports
  - Complex type definitions and trait implementations
  - Chained member access and let statements in function bodies
  - Real-world module organization patterns

## Development Notes

### Type Annotation Requirements

End-lang enforces a clear distinction between **module boundaries** and **local scope** for type annotations:

#### **Module Boundaries (Required Type Annotations)**
- **Functions**: `def func(x: T, y: U) -> V` - all parameters and return types must be explicit
- **Constants**: `def name: T = value` - type must be explicitly declared. The compiler computes the value. If that stops, such as with a wrong pattern for `regex`, or is not possible, it is an
  error. `def lazy name: T = value` is for what needs a file, the time, a `Mutex` or much work. The program computes it when it first uses it. `lazy` is an ordinary name everywhere else
- **Type definitions**: `def type A = {fields...}` - structural definition required
- **Trait definitions**: `def trait T = {members...}` - all member types must be explicit

#### **Local Scope (Optional Type Annotations)**
- **Let bindings**: `let x = value` or `let x: T = value` - type inference allowed within functions
- **Local variables**: Type inference provides flexibility within function bodies

**Rationale**: Interfaces are known without looking at any body, while code inside functions stays light.

### How Types Work

A type is a set of facts: the names it carries and the fields it has. `def type Person = {name: String}` gives
values the name `Person` and a field `name`.

- **`coerce(from, to)`**: `from` must provide every fact of `to`. Used for arguments, results, fields and
  annotated variables. It adds a conversion that keeps only the needed fields
- **`unify(a, b)`**: the types must be the same. Used inside type arguments, tuples and function types, so
  `Option[Person]` is not an `Option[{name: String}]`
- **Checking is bidirectional**: `check` has an expected type, `expr` finds one and takes the expected type as a hint
- **Bounds are checked at the end of a body**, when all types are known
- **`Ty::Error`** stands in after a reported error and fits everything, so one mistake gives one message

Rules that are easy to miss:

- Integer literals can become any number type, also `f64`. Undecided ones become `i32` and `f64`
- `and`, `or` and `not` are words, and there are no `&&`, `||` and `!`. `not` takes a whole comparison, as in Python (`NOT` in `parser.rs`),
  so `a == not b` needs parentheses. After a dot, they are names, as in `option.or(0)` (`member_name`)
- `a + b` on types that are not built in calls the method of the trait `Add` of the prelude (`operator_call`), and no other method with that name. Built-in types never get there, but have the traits for generic code, where `operator` in `build.rs`
  makes the instruction of a call once the type is known. `n += 1` is an `Assign` with a `Binary` for numbers (`change_number`), and a call of `addInPlace` for everything else. A literal on the left becomes the type that has the operator, as in `2 * v`
- `a[key]` of a type of the program is a call of `elementAt` of the trait `Index` (`index_call` in `body.rs`). Where something changes, `place` goes through the text of a place, and makes a call of `changeElementAt` instead, which is what every call with a `mut` is. So
  nothing after `body.rs` knows about it. A new way to change something has to use `place` if `has_index`, and not `expr`
- The parser cannot tell `v[i]` from type arguments. A `QualifiedIdent` with one is an index if it names a variable
- All elements of a `Vec` count as the same place for borrows, because an index is only known when the program runs
- `dyn (A) -> B` is a `Ty::Func`. A function without a name has a `Ty::Own`, with the definition around it and a number. Everywhere else, `(A) -> B` is only a bound: `any_type_with` makes a type parameter from it, and `Param::is_function` says that it can be copied, which a `T` cannot.
  `Infer::function_shape` tells for all of these what they take and give. In a typed tree, `Callee::Value` has that too. In `body.rs`, `function_arg` decides what such a parameter is, as soon as it sees the argument
- Code that is written once for several types or shapes (offers, `*values`), or goes into a constant, has no types like that, since there would be several functions with the same number. There, a function without a name is a `Ty::Func`, without a `.dyn` (`BodyChecker::home`)
- `mut (A) -> B` is `Ty::Held(Hold::Mut, F)`. For one that changes something, `F` is its `Ty::Func`, so there is only one version of the function that gets it. For others it is their `Ty::Own`, which is the type of the parameter then (`Ty::held`). `Infer::solve` refuses a `Held(Hold::Mut, ...)`, so it is never a type argument
- A `mut` parameter in a function type is a `Ty::Held(Hold::MutParam, T)`, the only permission that `erased` keeps, because
  such a parameter is passed as a pointer. `Ty::as_param` takes it apart. In a closure it is the `permission` of the local
- A `ref` of a built-in value or a function is the type itself, so `ref String` is `String` (`Ty::held`). For a `ref T` where `T`
  is not known yet, `Infer::shallow` does that later. For a record it stays a `ref`, also if that is always copied. `PLAN.md` says why
- A `ref` in front of a result is not in `FuncDef::result`, but in `result_permission`. `given` in `types.rs` puts both together, for the type of a call and for the body. In `borrows.rs`, a call that gives something with a `ref` borrows
  its arguments, also if their type is always copied. As a value, such a function has the type `(A) -> ref B`
- If a generic function gives a `Result[T, E]`, its arguments decide `E` before the expected type does, so that it can convert
- Type arguments never convert, except those of a `Result`: `fit_result` takes it apart and makes a new one. It can cost a copy
  of the value, and does not work inside other types
- `src/checker/foreign.rs` has all about `= c`: what can cross, and the header for C. `FunctionWriter::foreign` in `emit.rs` calls such a
  function, and `ModuleWriter::bridge` makes what C calls for an argument that is a function. Its symbol comes from an `asm` label in the header, so that packages can have modules with the same name
- `Pattern::Several` is for a name of some types of an `A | B | C`. What is in it is a pattern for only those (`part`), which are read where they are
- `wrapped_function` in `body.rs` makes `fn(x) => f(x)` from `f`, if its type does not fit but calling it would. An `(A) -> B` fits a `(ref A) -> B`
  without that (`Infer::coerce_functions`)
- An error that a type is not known is left out if the same body has another one, or uses something that has (`has_hidden_error`)
- The values after `**order` are in `checked` already. What is not a variable is put into one before the call (`hoisted`). `check_ownership` changes errors about such fields, because nobody wrote them
- `check_left_out` in `permissions.rs` looks for a `Cleanup` that a pattern does not list, and `check_kept` does for fields and conversions. A method of a new
  value is fine, as in `File.open(p)?.readLine()`, unless its result can borrow from the value (`can_borrow_from`), as with
  `-> ref[self] Path`. Functions as results are left out, since they often only keep a share
- `Pattern::Fields` has the type that it is for, for `check_left_out`. In `patterns.rs`, all
  fields that an arm has are like a single variant, and next to the types of an `A | B`, those come first
- In `{name}`, a field and a variable have the same place. Renaming finds such places with `short_fields` in `lsp.rs`, and writes `{title = name}`
- `if let` becomes a `match` in the typed tree. With several conditions, it is an `ExprKind::Otherwise` with those in each other, and a `Leave` wherever one fails, so
  that there is only one `else`. A `while let` is a `while true:` in an `Otherwise`. `let ... else` is a `Destructure`
- A `match` with conditions becomes several in `with_conditions`, each in the `else` of the one before (`ExprKind::Otherwise`). So the value is looked at several times: `again` puts what is new, and every computed index, into a variable, whose name is `MATCHED`. An arm
  with a condition has its variables twice, first to read them for the condition, and then to take them as the arm needs it. The arms after it rely on the value being the same, which `arm_conditions` makes sure of
- `Pattern::Or` never has variables. So only `lower.rs` and `patterns.rs` do something with it. An arm such as `A(x) | B(x)` is checked once for each pattern (`Round::Joined`, from `spread_out`), like one for each variant, and `Steps` does the same for `if let` and `while let`.
  For editors, all of these variables are the first one (`same_names`)
- Only a loop with a `break` is an `ExprKind::Loop`, and only one with a `continue` has a `Round` around its body. All that leaves something early has to end the variables on
  the way: `Builder::end_since` in `borrows.rs`, and `Lowering::jump`, which also keeps a `Cleanup` until there
- `a += b` is in `assign_with`. For numbers, the other side goes into a variable first, and then every computed index (`same_place`), so that the place is only found once. All others call a method with a `mut`, which is looked up after the other side too. `const n += 1` is already `const n = n + 1` after the parser
- Calls of `bitAnd` and so on become a `BinaryOp` once a body is checked (`write_bits`), so they are single instructions. Their bodies in the prelude are never compiled into a call. The same goes for `wrappingAdd` and so on, and for `addOverflows` of the prelude, which `checkedAdd` and `saturatingAdd` are made from. How far a number is shifted stays an `i32` in the typed tree, and `Value::Count` converts it
- `f"{a} b"` calls `shownText` of the prelude for each value, and puts the results together with `+`, or with `joined` if there are more than three parts, whichever is faster. A format calls the methods of the library, also if the type has one with the same name (`with_digits` and `formatted`). After `body.rs`, nothing knows about such texts
- A function with a `yield` (`Func::has_yield`) is a generator. Its `typed::Body` has the type of its values in `yields`, and no `hidden`, and the body itself gives nothing. `BodyChecker::yielded` says if a `yield` or `?` belongs to it. In `borrows.rs`, a value leaves
  like a result, and at the `Event::Pause` after that, nobody may still need a `mut`.
- `src/generator.rs` makes two graphs from one with a `yield`, after `lower.rs`: the function itself, which makes a state, and in `Function::generator` the `next` that goes on with it (`Instance::Next`). The state is a tuple with a number for where to go on, and a slot for each variable
  that is still needed after some `yield`. `next` uses these where they are. So nothing after that knows about generators, and the checker of the last form finds mistakes in there. What was only borrowed becomes another owner if it is in a slot. To keep the state small, `decide_flags` takes out the variables that say if a loop goes on, `take_params` lets a loop use the slot of a parameter that it takes over, and `share_numbers` gives each `yield` that goes on at the same place the same number. The type stays a `Ty::Hidden` in code generation, and only `Program::slots` knows what is in it
- `x?` becomes a `let` and a `match` with a `return` in the typed tree. So a function can end in the middle of an expression
- While a body is checked, functions without a name capture whole variables. `captures.rs` then splits them into fields
- `Infer::seen_from` is for the code of a module: `facts` leaves out private fields of types of other modules. Every
  other `Infer` sees all fields, since layouts and copies need them. `private` is only a special word in front of a name
- `A | B` is a `Ty::Union`, sorted by the `head` of its types, so that equal ones look the same. `Resolver::expand` replaces
  the names of such types. In the typed tree, `A` becomes an `A | B` with `ExprKind::OneOf`. Everything names
  its types and never their positions, which can be others once type parameters are known
- A type parameter in an `A | B` can become several types or one of the others, so `Ty::union` puts types into order again
  whenever they are replaced. `Infer::unify_unions` finds out what such a parameter is: everything that has no other place
- While `Infer::in_place` is set, nothing converts to an `A | B` or from it. Bounds need that, since generic code reads the
  fields of an argument where its type has them
- A field of a `T` that is an `A | B` is found by `common_field` in `emit.rs`, when the program runs. `Infer::satisfies` only allows that for
  fields that are always copied
- How an `A | B` implements a trait is `Implementation::Each`, with the arguments of the trait, which `for_each` in `infer.rs` finds. The compiled program calls an `Instance::Choose` then
- Each `const f(x)` is one of `Body::fixed` while a body is checked, like a function without parameters that is called once, and `ExprKind::Fixed` refers to it. `constants::collect` puts all of them behind the other constants of their module,
  as `f const 1` (`ConstDef::is_nameless`), and there are only `ExprKind::Const` after that. `Names::consts` does not have them. A function with a `const` is always checked (`Func::has_const`), also if
  nothing in its module has changed, since the file `-constants` needs all of them
- A `const for` over a tuple is checked once for each value (`const_rounds` in `body.rs`), so several expressions and variables have the same place in the text. Whatever finds something by its
  place has to expect that, such as `Gives`. In `finish`, only the first error of a place stays, and `borrows.rs` only says that a change is useless if it is that in all rounds
- One over a list is a normal loop over a constant. What a module is compiled to can therefore not depend on what is in the list, which bodies of other modules decide. A `const` in the body that uses the item is
  a table with a value for each round (`number` and `table` in `body.rs`), and the program reads it at the position of the round. `Local::known` says how the compiler gets the value of a variable
- A `const let` never is in the program. Each value that it gets is a constant of its own (`new_version`), which others refer to, or they would contain all that came before. Where a list is gone through, `states_of` computes what it is
  at the start of each round, with a program that only has the lines with a `const` (`const_lines`)
- A `const if` is an `if` with a constant, since what a module is compiled to cannot depend on it. What is computed in a branch is an `Option`, which is `None` if the compiler does not get there (`guards`). `Left` is for a branch that
  leaves a round or loop: what comes after that depends on the condition too, and in `come_together`, the values of each `const let` do
- What a trait offers is an `ImplDef` with `offered_to`, which nothing finds as an implementation. `offers::add_functions` adds a function with a `Made` to each type that asks, after all others of its module. So
  `Names::funcs` has fewer than `Interface::funcs`, and `Env::written` says where the text is. The body is checked once, with a type parameter for the type of the field in each loop (`Local::part`), and
  `write_out` replaces these in the typed tree. As text, `x.f()` could mean something else once the type is known. `ExprKind::Fields`, `Variants`, `TypeName`, `PerField` and `Build` are gone after that
- The default of a field or parameter is a constant of its module that no name leads to, or a function if it is `lazy` and has type parameters (`FuncDef::is_lazy`), whose value is stored for each instance like that of a `lazy` constant, `Server.port default` (`ast::Default`, `is_default`), and `TypeDef::defaults` and `FuncDef::defaults` have them. `with_defaults` in `body.rs`
  adds what is missing in a call, before anything else looks at the arguments. `Infer::default` finds the nearest, and `record` adds what is missing.
  `ExprKind::Default` is `field.default` until something that a trait offers is written out
- What is written once for all tuples or records (`Env::any_shape`), such as with `*values: T`, is checked once, and stays like that in the typed tree. `Program::of_shape` makes the function for a certain number of values, or for certain
  names, when code generation needs it, with a type parameter for each value (`offers::for_shape`). An `Instance::Func` has the tuple or record as its argument, and the graph gets each value of it (`Program::shape_of`), as do the functions
  without a name in it, which have a `ClosureId::shape`. `with_rest` in `body.rs` puts the arguments of a call together, and `needed_params` finds out how many a value like `print` has.
  A `Field` of a tuple has the position as its name in the typed tree
- Over a computed list of fields, a `const for` is a normal loop, which looks at the position to find the body for this field
- What `numbers: (T) -> Iterate[i32]` of a trait gives is one more type parameter of the trait, after those that are written (`GenericParam::is_hidden`). The argument for it is the `Ty::Hidden` of the method, or the type that this has written (`decide_hidden` in `interface.rs`). In a bound such as
  `x: Numbers`, it is an implicit type parameter of the function (`add_hidden`). Since modules are resolved on their own, `Resolver::hiding` finds out for a trait of another one what it leaves open. `Param::is_hidden` makes such a value count as something that borrows (`Env::is_borrowing`), which generic code
  relies on. `find_borrowing_params` in `interface.rs` sets it for written ones too, if the trait says `(ref T) -> I`, and for what comes out of them. Nobody can write the arguments for what is hidden, so messages and symbols leave them out (`Env::written_args`), and so does `overlap`, since a type has only one implementation. In code generation, `Infer::compiled` replaces them by the real types when it looks for an implementation
- The type parameters of a method of a trait come after all of the trait, also in `TraitMember::params` and `result`, and after those of the implementation in its `FuncDef`. `split_generics` in `interface.rs` finds out which of a `for` belong to the implementation: those that its type mentions. `Callee::TraitMember` and
  `ir::Callee::Member` have the arguments for them in `args`. `implementation` in `declarations.rs` checks that nothing more is asked for, with what the trait says about them as all that is known
- A size is a `Ty::Size`, and `N` a `Ty::Param` whose parameter has `is_size`. Only `Resolver::arg` accepts them, so they
  never are the type of a value. `size` is only a special word as the bound of a type parameter
- `N + 2 * M` is a `Ty::Sum`, which only `Polynomial::size` makes, so that equal sizes look the same. `Infer::unify_sizes` solves equations with one unknown
  part, and others wait in `Infer::waiting` until more is known. A trait cannot be implemented for an `Array[T, N + 1]`
- An `Array` is copyable if its elements are. A loop over one borrows it all the same
- If the type of a result is or contains a type parameter without a bound, what it borrows can only come from the arguments
  whose types mention it, or a parameter that they share with those (`possible_origins` in `borrows.rs`). With `f: (ref Tree) -> U`, it can come from all of them, since `f` can give the `Tree` back (`lends_to_result`)
- `-> () -> i32` is a function that can use its arguments, so they stay borrowed while it is used. `-> ref[self] () -> i32` is a reference to one that was
  there before, such as `self.run`, and a copy of that is independent of `self` (`is_reference` in `borrows.rs`)
- What a function value gives can only be borrowed from the captured variables that `given` in `borrows.rs` finds, by looking
  at its body. The other loans of the function are `is_for_calls`. That mark is lost when it goes through another function
- `v[a..b]` is an `ast::Expr::Index` with a `Range`, which is only possible there. It becomes a call of `partOf`, `restOf` or `wholeOf` of the prelude, which give a `ref[self] Slice[T]`. In a compiled program, that is another owner of the list.
  For a new value and with `.give`, it is `givenPartOf` and so on, which own it (`slice_with` in `body.rs`). `fit` does the same with a `Vec` where a `Slice` is expected, and `find_method` finds the methods of a `Slice` for a `Vec`. So
  they are only written once, except for `len`, `isEmpty`, `get`, `first` and `last`, where counting an owner would cost too much. Where a function returns `v[a..]`, `is_slice_of` in `permissions.rs` makes the list move. `s[i]` is `s.whole[s.placeOf(i)]`
- `v[a..b].mut` is a call of `mutPartOf` or `mutRestOf` (`Expr::is_lent_part`), which is never there in a compiled program. `take_part` in `lower.rs` moves the list into a slice before the call, and back after it. So the list has one owner, and is not copied. Nobody
  can look at it in between, since it is borrowed. That only works for arguments, which `permissions.rs` makes sure of. Nothing else may take the place of such a slice, or the rest of the list would be gone (`is_others_part`). `v[a..b][i]` as a place is a call of `elementOfPart`
- `dyn Show` is a `Ty::Dyn`, and `x.dyn` an `ExprKind::Dyn`. To the checker of the last form, it is a handle that only the runtime looks into. In fact, it is the address of a `DynBox` of the prelude, with the address of a table and the value. `DynPart` in `emit.rs` has the functions behind it.
  Only `Make` and `Call` turn a handle into a box or the other way around, so they are all that has to be believed. `Env::dyn_methods` is the order of the table, and `Env::no_dyn` says which traits have none. In `borrows.rs` it is like a function value, which can hold what it borrowed
- The result of `def f() -> Show` is a `Ty::Hidden` with `f` and its type arguments. There can be several in a result, which `HiddenId::part` counts, and `FuncDef::hides` has what is known about each. The checker treats it like a type parameter with this bound, but as something that can have a `Cleanup`, and can borrow. The body is checked against an unknown type for each, and `typed::Body::hidden` has what they are (`Ty::with_hidden`).
  Only `Program::known` of the code generation looks at that, and everything there has to get its types from it, instead of from `subst`. So other modules depend on the body, and for `changes.rs` such a function is a generic one. `endless_results` finds types that would contain themselves, once all bodies are checked
- `m[key]` of a `Map` is `m.kept.allValues[m.positionOf(key)]` in the typed tree, and so has the rules of a `Vec`. A loop over a
  `Map` or `Set` goes through positions. `m[key] = value` calls `set`
- `ExprKind::Closure` has a `Body` with variables of its own. `children` does not go into it, `visit` does
- An arm for each variant is a `Pattern::Each` in something that a trait offers. The variable for the variant has two type parameters, first for a tuple with references to its values, and then for one with the values (`Local::part`). `Writer::arms` writes it out. For a type
  that is known, `match_` in `body.rs` checks the arm once for each variant (`rounds_of`)
- `with_several` in `body.rs` replaces `*pair`, `const for x in pair: ...` and `**order` in brackets by arguments that are checked already. In `const for x in pair: x`, `x` becomes `pair.0` where nothing changes it (`with_places`), so it is
  exactly what `*pair` is. `list_of_several` writes a list as a loop with `push`, since that needs no known number
- `T(const for ...)` is an `ExprKind::Build` in something that a trait offers. What one round gives is still there in the next one, so `borrows.rs` looks at two of them.
  `F` is in `BodyChecker::type_names`, and only another name for the type parameter or type
- `*values` in a pattern has a variable for each value, and a `let values = (a.ref, b.ref)` at the start of the arm (`all_values`). `Writer::arm` leaves that out where only one value after another is needed, since making
  a tuple costs something for texts
- Only calls know about the `& MustUse` of a result (`FuncDef::must_use`). `without_must_use` takes it off the type
- Arguments that are functions without a name are checked last, since the others can tell their parameter types
- The default of a type parameter is added where a type is resolved (`Resolver::fill`), so nothing after that knows if it was written. `default_types` looks it up in the module of the definition, as each module is resolved on its own. In `Add & Vec2`, the type that implements the trait is only known after all parts, so `SELF` stands for it until `for_self`. `GenericParam::default` is for errors, which leave such arguments out (`show_trait_of`), and for types that are written in expressions
- The first type parameter of a trait is the type that implements it. The others are its arguments, and a type can
  implement a trait several times with different ones. If only one implementation fits, it decides types that are not
  known yet. Otherwise the arguments of the call choose, then the expected type
- Implementations that only differ in `ref` count as the same, because compiled programs do not have it
- A method of an implementation can read a parameter that is `mut` in the trait, such as `Reader.next`, which only moves the file. Calls
  for a known type go by the implementation, and generic code by the trait. `FunctionWriter::call` passes the value then
- `items()`, `addAll`, `map` and so on are methods of all iterators or collections. Each is in a trait with one implementation for every
  `I` with `Iterate[T]`, so there cannot be a second one. A method of the type, or a trait of the program, is found first
- Changing an item of a loop, or a field of one, is an error if nothing uses the variable after that (`Event::Assigned` in `borrows.rs`), since
  only `for x in v.mut` changes what is in `v`. `Local::item` has the advice. The same goes for the variables of a `match`, and for fields of a
  copy such as `let p = people[0]` (`Local::copy_of`), and for parameters without `mut`, as in `def reset(n: i32) -> () = n = 0`. Those with a `Cleanup` are left out, as releasing one
  does something
- Changing a part that a plain `match x` found takes it out of `x`, which cannot be used after that. If a call without a result did that, such as
  `part.mut.push(1)`, and nothing uses the part later, it is an error too (`Event::Changed`, with `Local::part_of`). `match x.mut` changes `x`
- A function with a `given` parameter can only be a value if that is always copied, or a `ref` (`owning_function` in `permissions.rs`). Compiled programs call it
  through an `Instance::Borrowing`, which adds the owner. For others, `trees.map(eat)` would make shares without a word, so it is `trees.map(fn(t) => eat(t.share))`
- A loop over a call that gives a `mut`, such as `lent(bag.mut)`, changes what that lends. `gives_mut` finds out
- The values of a `Map` are in a `Values`, which `valuesMut` gives. So `m[key]` is `m.kept.allValues[...]`. Somebody can replace all of it with the values of
  another map. If there are too few then, using a key without a value stops the program
- A `for` over a type that implements `Collection` or `Iterate` becomes a `while` with a `match` in the typed tree
- A member of a trait can name its parameters, as in `itemAt: (c: C, place: P) -> ref[c] T`. Then implementations have to keep to it,
  and generic code relies on it. They can also give a value of their own instead of a `ref`, since all results count as owners
- An argument that is always copied, such as a number, cannot be borrowed by what a function stores, and a `mut` function can only leave what it gives
- The same goes for a function that gives a type with functions in it, but no `ref`, and has a `mut` parameter, such as `pop` of a `Vec[dyn () -> i32]`:
  the result is not borrowed from the `Vec` (`Inside::of_changed`)
- A copy of a value with functions in it only borrows what those functions captured, and not what it was copied from. `HeldLoan::is_captured` marks
  such loans, and whatever is not clear counts as captured (`Builder::captured`). Without a type, `let f = list.first().or(g)` is a reference, and no copy
- What a function without a name puts into what it changes, or has in its result, is found out from its body (`Gives` in `borrows.rs`)
- What a trait gives without a `ref`, as in `next: (mut T) -> Option[Item]`, is not borrowed from the `T` itself, but can be from what that
  refers to. With `(ref T)`, it can be from both. `Inside` in `borrows.rs` checks implementations for that, and calls rely on it. To
  the checker, what a parameter refers to is a loan that `is_outside`
- A `ref` of a tuple is the tuple itself if all of its parts are always copied, such as `(String, ref Tree)`
- Each module is compiled on its own. So that LLVM can inline small functions of the library, modules that call one have a copy of it that is only there to be read (`is_small` in `emit.rs`, `available_externally`). The `next` of a generator is copied like a generic function, and always inlined if it is small (`SMALL_NEXT`)
- `x.f()` finds a field, then a method of the type, then a trait method. A free function `f(x)` is not a method
- Functions between `open` and `close` belong to that block, and are not free functions. Without a `close` the
  block lasts until the end of the file
- A subtype uses the trait implementations of its supertypes. As a type argument it can only do so when the
  trait's methods do not return the type itself
- The body of a function can be a single assignment in the same line, as in `def reset(c: mut Counter) -> () = c.n = 0`. Constants and `let` cannot
- After a `while true:`, which only a `return` ends, there is no value. With a `break` in it, the program goes on after that
- A function or branch without a result can end with a call that has one, as in `def f() -> () = set.mut.add(1)`. If nothing
  says so, write `fn() -> () => ...`. After `return`, there must be no value
- If the first branch of an `if` or `match` gives a `ref` of something copyable, the result is a copy
- In a pattern, a name that starts with a capital letter must be a variant
- An argument can contain a whole block, and so change variables. `changes` in `lower.rs` finds out if a value has to be read before.
  Fields next to each other are independent, unless they are on the heap, where changing one can copy the others. Reading a value
  before makes another owner, which costs a lot in a loop: it kept `Items.next` from being inlined
- A `.share` and a copy are independent of what they came from. The borrow checker relies on that, so it does not report changes to the original.
  After `let q = v.mut`, `q` and `v` are the same, so `Lowering::can_change` also looks for changes through other variables. A loop over a
  `v.share` goes through `v` itself, and only takes a real share if the body can change it
- Reading a variable borrows it. Making it part of another value, or passing it to a `given` parameter, needs
  `x.give` (moves) or `x.share` (adds an owner). `return x` and a last expression move by themselves, also for
  variables in it that become part of a new value, as in `Ok(rows)` or `(rows.len(), rows)`. In `(rows, rows.len())`, `rows`
  is still needed, so that is an error
- While `let q = p` is still used, `p` cannot be changed or moved. After `let q = p.mut`, it cannot be read either.
  Different fields do not conflict, also as in `swap(p.a.mut, p.b.mut)`. `let q = p.share` is independent, and `q` owns it, so it can be changed. For a `Mutex`,
  `Reader`, `Task` or `Cleanup`, both mean the same one
- Every type can be shared, and generic code relies on it. A share is the same value, and independent from then on, so a shared `Random`
  gives the same numbers. `mut` on a method means that only this value changes. A method that changes something outside, which every
  share sees, has no `mut`, such as `Writer.write`
- Advice about something that is only borrowed depends on where it comes from (`Checker::origins` in `permissions.rs`)
- A `let` has no `given`. It owns what is new, moved or shared, and borrows everything else. Only what comes from a constant is `Mode::Shared`,
  which can be passed on without a word, but not changed
- `x.ref` borrows where a value is needed, as in `Some(x.ref)`, which is an `Option[ref Tree]`
- What a call gives as a `mut` can be assigned to, and so can its fields and elements: `people.mut.at(id).name = "Ada"`. The same goes for `.mut`, as in `grow(people.mut.at(id).age.mut)`. The new value is made before the call, as for `list[f()] = g()`.
  As an argument, it is looked up after all others (`Expr::is_lent`), in `permissions.rs`, `borrows.rs` and `lower.rs`. Such a place has no `Path`, so `Builder::lent` in `borrows.rs` borrows all that the call can lend. A value of its own, as in `made().n = 1`, is an error, and so is a value of a map that comes from a call, as in `lent(m.mut)[key].n = 1`
- A result that borrows says so: `-> ref[a] T`, or `-> mut[a] T` for one that can be changed. Without names, it
  can borrow from every parameter
- `match x.mut` binds variables that change parts of `x`
- That only matters for types `without copy` such as `Vec` and `Cleanup`, those that contain themselves such as trees, type
  parameters, and types with one of these in them, such as `Reader`. All other types are copyable, also with strings in them
- Parameters are borrowed, whatever their type is: `p: Tree` and `x: T`. Those that own say `given`, as in `x: given T`. In a function,
  `x: ref T` is the same as `x: T`. In a trait, it allows a result to be borrowed from the `x` itself
- A `mut` argument is written `x.mut`, and must be a variable or field of exactly the parameter's type.
  Only `mut` and `given` parameters can be changed.
  `x: mut {name: String}` accepts every type with that field
- `x: Show` is short for `x: T` with `for T: Show`, also as `x: mut Show`, `x: given Iterate[T]` and `x: {id: i32} & Show`. Two of them can have different types, so `a: T, b: T` is for the same one. Everywhere else, a trait is not a type. In the
  compiler, it is a type parameter at the end that `any_type_with` in `interface.rs` adds (`is_implicit`), which nobody can write in `f[...]`. `Resolver::unnamed` does it for a trait or function type anywhere in the signature, and `Resolver::exactly` turns that off where there can be none. Their bounds are resolved after that, and can add others, as in `(T) -> Iterate[U]`

### How Compiled Programs Work

- Values larger than a register are passed as pointers. The caller releases what it passes to a borrowed
  parameter, the function what it gets through a `given` one. `mut` passes a pointer to the caller's variable
- Strings, a `Vec`, and types that contain themselves are on the heap behind a count of their owners. Constants have a
  count of zero, which never changes
- A value of a `Ty::Own` is a record of what it has captured, and a call is one of `Instance::Direct`, which gets that as its first parameter (`with_captured` in `ir.rs`). To the checker of the last form, both are like everything else, so there are no rules for them
- If a function that changes something calls one that does not, and that it only got as `mut (A) -> B`, it gets a copy of it, which is next to it on the stack (`Builder::copies` in `build.rs`)
- A `dyn (A) -> B` points at its code and what it captured, with a count of owners. The code gets that pointer as its
  last argument. The value owns what it captured, although the borrow checker treats it as borrowed. Of what it
  changes, it only knows the address
- A function that is made and then only lent, to parameters such as `f: mut (A) -> B`, is on the stack. `lend` in `mir/optimize.rs` finds these variables, which are `owned lent` then, and the checker makes sure that
  such a function never leaves its variable. That is for functions without a type of their own, such as those that change something. One for a plain `(A) -> B` has one, so it is
  only a record and never on the heap, and a `.dyn` is. `PLAN.md` has more, under "Counting less"
- Counts are changed atomically once `end_threads` is set, which happens when the first task is made. Whoever sees a
  count of one is the only owner. After copying a value to change it, the old one may have no owner left
- `src/codegen/unicode.c` has tables about characters, which `tests/unicode.rs` makes from Rust and compares with it.
  `UPDATE_UNICODE=1 cargo test --test unicode` writes them again
- Nothing but `posix.c` and `windows.c` calls the system, apart from what C has everywhere. New functions go into `system.h`, and into both. The C files of the
  library can include it, and those that need more have a part for each, such as `files_posix.h` and `files_windows.h`. No other file may include
  `windows.h`, which has names for thousands of things
- On Windows, a full stack is an exception. `on_exception` has hardly any space left, so it lets the thread go on in `after_overflow`, over calls that never return
- `src/codegen/runtime.c` has the threads. One lock protects tasks and channels. `running` counts the threads that do not
  wait, and is raised by whoever wakes one up, so that it is zero only if nothing can go on any more
- Timers are in a sorted list. One thread, `run_clock`, waits for the next one and puts a task for it into the queue. `sleeping`
  counts threads that go on by themselves after some time, so that it is no deadlock if all others wait
- Threads that wait for the input are counted by `reading`. They are not in the way of others, and if nothing else runs, what
  was printed is written out
- A task or message is a `Vec` with one element for the runtime, which therefore needs to know no types
- `parallelEach` calls `end_change_parts` of the runtime, which gives the addresses of other elements to each thread. The `Vec` has a single owner by then, who waits
- The elements of an `Array` are in the value, which is on the stack for a variable. It can have at most 1 MB
- Variables that only borrow do not count. `src/release.rs` keeps what they borrowed from alive while they are used
- `push` and `takeLast` are a part of the program as long as a `Vec` has one owner and enough room (`vec_end` in `emit.rs`), and only call the
  runtime otherwise. Functions that get a function have an `inlinehint`, since `map` is slow if it calls one for each element
- Before writing into a box or `Vec` with other owners, a program copies it. So changes are only visible through the
  variable that was changed
- `let _ = x.give` moves `x` into a variable that nobody uses, so it is released right there
- Variables release what they hold after their last use, not at the end of their block. Those with a `Cleanup` somewhere
  in their type (`Env::is_cleaning`) keep it until the end, which `Statement::Keep` marks, the last one first. That is not so
  inside generic functions, which do not know the type. On paths where they are given away, the new owner decides. Where such a
  path meets one that still has the value, it is released there. `settle` in `release.rs` finds that out from `Statement::Give`
- Variables with a `Mutex` or a `dyn` in their type keep their value until the end in the same way (`Env::is_kept`), because a `Weak` tells when it is gone, and a `dyn` can have a `Cleanup` in it. But they have
  none of the errors for a `Cleanup`, which `Env::is_cleaning` is for
- A `Mutex` is a channel, and a `Weak` in the runtime points at that. `end_strongOf` only adds owners to both of its ends if they still have some, and the memory stays until
  the last `Weak` is gone. Ordinary values never have a `Weak`, so one that sees a count of one is still the only owner. In modules of the library
  other than the prelude, a type that is `= pass` is such a handle of the runtime
- If only a part without a `Cleanup` is given away, as in `file.tags.give`, the variable still keeps the rest until the end of its block (`Lowering::place`)
- Nothing is cleaned up after a `panic` or `exit`, but files are saved
- An `A | B` has a tag that is a hash of the type's name, and its value always starts at byte 8. So an `A | B | C` that
  can only be an `A` or a `B` can be read as an `A | B` where it is, which `Step::As` does
- Fields are laid out in the order of their names, so types with the same fields have the same layout
- Functions of the library that can stop the program get the position of their call as a last parameter (`Signature::is_placed`), so
  that messages are about the program. Functions without a name in the library do not have it
- `dacapo test` makes one program with all tests, which runs the one whose number is its argument (`Start::Tests`)
- Arithmetic that overflows, and division by zero, stop the program with a message and exit code 101
- A recursion that is too deep ends with a message and code 101. `on_signal` in `posix.c` does that, and `probe-stack` makes
  functions touch every page of the stack that they use, so that none can skip the protected page after it
- Constants that are `lazy` are computed when first used. Each has a state of its own (`end_enter_constant`), so that a thread can compute one while others compute or wait for another
- A C library can call `setlocale`, and then `snprintf` and `strtod` use a comma in many countries. `use_point` and `end_tryToFloat` in `runtime.c` make up for that, so everything else that
  writes or reads numbers with a point in C has to use them. `tests/run/decimal_point` only tests something where such a country is installed
- A `String` has as much room as all with a similar length (`text_size`), so that `text += x` seldom moves it. Every text has to come from `allocate` in `runtime.c`, or has to have that much room
- A `String` has the address of its bytes. They come right after that, in `own`, or are in another text that this is a part of. Then `own` has the address of the whole one, which is never a part itself, and of which the part is an owner. So only `part_of` in
  `runtime.c` makes them, `end_free_text` releases them, and only a text that is no part can be written to
- After the bytes of a `String` is a zero, for C. Functions of the runtime that make one shorter have to write it again. A part has none, so `end_text_for_c` makes a copy for a call of C
- A `Foreign` in the runtime is a handle of C. Its lock is that of the whole that it is a part of. Several are always locked in the same order.
  The same thread can take it again, since C can call the program, which calls C. Waiting for one counts as waiting, so deadlocks are found
- Threads that C has started only count as running between `end_enter` and `end_leave`, around calls of functions that C can keep
- `c_object` in `link.rs` remembers which files a C file includes, and compiles it again if one of them has changed
- Object files are kept in `~/.cache/end-lang`, or `END_CACHE`, by a hash of the code. `--no-cache` ignores them. In `builds` there are finished programs, for a
  day after they were used, and what `changes.rs` knows. A program with libraries of the system (`link`, `pkg-config`) is always linked again
- Only on Linux, and only for a file called `clang...`, its version is remembered. Elsewhere `clang --version` runs each time, since it may only start another one
- Symbols look like `math.geometry:area` and `:main`, and contain the type arguments of generic functions

### Error Reporting
Errors are printed with the `ariadne` crate, or as `path:line:column: error: message` with
`--error-format=short`. They are ordered by file and position. Any error exits with status 1.

- A message is `problem. Advice`: the first sentence is the headline, and the others are drawn as `Help:`. A `.` in code between
  backticks does not count. The advice says what to write, and has to be true, so try it
- The place is the smallest one that is wrong, such as the name of a module and not the whole import. `Diagnostic::label` says what
  is there, and `notes` show other places. If a type was expected, `explain_since` in `body.rs` says why
- A `Note` with a `file` is in another one. In the checker, that is the number of the module, which `check_all` turns into that of the
  file. Notes about the library are dropped there. Definitions keep their places in the interfaces for this
- One mistake gives one error. What follows from it is left out: `Ty::Error` fits everything, and names of an import that failed
  are not reported again
- `Parser::advice` is for the syntax of other languages, by what was expected and what was found

## Key Files to Understand

- `MIR.md` - The last form of a program, the rules of its checker, what is proven, and what all of that costs
- `PLAN.md` - Language decisions, designs for the memory model and backend, and the task list
- `lang-design-summary.md` - The language as it is, in a few pages. A test checks its examples. Update it when the language changes
- `examples/syntax_complete.end` - Most current syntax examples
- `src/lib.rs` - Both programs, with their options and all steps
- `src/ast.rs` - Complete AST definitions
- `src/parser.rs` - Parser implementation
- `src/checker/mod.rs` - Entry point of the type checker
- `src/changes.rs` - What is not compiled again

## Status

`PLAN.md` has the milestones. M0 (tests and tooling), M1 (lexer and parser), M2 (type checker),
M3 (first binaries), M4 (ownership and the heap), M5 (borrowing) and M6 (library) are done. M7 is a list of separate designs.

**Not supported yet**, and reported as errors: returning functions that change what they captured, and `mut` inside other types.

## Contributor Guidelines

- **Nothing may depend on a function body** other than the checking of that body. That is what allows
  modules to be compiled in parallel. Only values of constants do: those that are sizes are in the keys of all modules (`Hidden::sizes`), and all others in `-constants`
- **Changes to `permissions.rs`, `borrows.rs`, `release.rs`, `generator.rs` or `lower.rs`** can break memory safety. Add programs
  to `tests/run`, which valgrind checks, and rejected ones to the tests of the checker. Then run many random programs, as above
- **"could use memory wrongly"** from the compiler is a mistake in the compiler, and never in the program. It shows the function. First find out if the statement is really wrong,
  before thinking about the rules in `src/mir/check.rs`. Those are written a second time in `proof/Mir/Check.lean`, and both have to stay the same. After
  a change there, everything has to be proven again, since the proof is about all of them. `MIR.md` explains the idea of it, also for threads. In `proof`, `lake build` checks everything, and `grep sorry` has to find nothing
- **New syntax** needs parser tests and checker tests in `src/checker/tests.rs`. Test what is rejected as well as what is accepted
- Run `cargo run -- format <path>` for changed `.end` files. A test checks the examples and the library
- `.github/workflows/checks.yml` runs the tests and the formatter on every push, on Linux, Windows and macOS. A Mac can take long to get, and is sometimes
  cancelled for that. Warnings of Rust are errors there
- **Tests that pass at once** may test nothing. Plant a mistake, and see if they notice
- **Documents:** what somebody has to know to work here goes into this file, the language into `lang-design-summary.md`, and decisions with their reasons and
  what is missing into `PLAN.md`. A new module of the library is in the lists of the first two, and a new example in the one here
- Run `cargo test` before committing. It covers the examples, single files and module collections
