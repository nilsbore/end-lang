# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project Overview

This is **end-lang**, an experimental programming language that combines structural typing with nominal classes, featuring intersection types via the `^` operator. The language draws inspiration from Python syntax, OCaml's type system, Rust's traits, and MLscript's structural subtyping.

## Language Design Principles

- **Structural typing with nominal anchoring**: Types are compared structurally but retain nominal identity
- **Intersection types**: The `^` operator creates intersections like `i32^Add` (a type that is both i32 AND has the Add trait)
- **Retroactive trait implementation**: Types can gain new capabilities after definition through open/close blocks
- **Strict names**: A type name in a signature asks for that name. A function that only needs fields asks for them: `p: {name: String}`
- **No automatic trait propagation**: Generic code can use a field's trait implementation, but the containing type does not implement the trait itself
- **Full type annotations at function boundaries**: All function parameters and return types must be explicitly annotated - no type inference across function boundaries
- **Complete type information at module boundaries**: All top-level definitions have explicit types, so modules can be checked independently
- **Tuple-first collection literals**: `[1, 2, 3]` creates tuple expressions using square bracket syntax - there are no built-in list types

## Architecture Overview

### Core Components

1. **Lexer** (`src/lexer.rs`): Hand-written and indentation-aware
   - Emits `Newline`, `Indent` and `Dedent` tokens, except inside brackets and after an operator or comma
   - Spans count characters, not bytes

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
   - `permissions.rs` checks who owns values: moves, borrowed parameters, `mut` arguments
   - `borrows.rs` checks that nothing changes while it is borrowed. Compiled programs rely on this for memory safety
   - `verify.rs` re-checks every typed tree in debug builds
   - `prelude.alg` declares what every module can use: `print`, `range`, `sqrt`, `ToString`, `pass`

5. **Code generation**: Takes the typed tree, returns LLVM IR as text, one file per module
   - `src/lower.rs` turns bodies into the control-flow graphs of `src/ir.rs`. These are still generic
   - `src/release.rs` decides where variables release what they hold, and turns last uses into moves
   - `src/codegen/emit.rs` writes the LLVM code of a module, with every version of a generic function it uses
   - `src/codegen/layout.rs` decides sizes and offsets, `src/codegen/runtime.c` has strings, printing and panics
   - `src/link.rs` runs `clang` on all modules in parallel and links them

6. **Module loading** (`src/module_system.rs`): Finds files and names their modules

7. **Diagnostics** (`src/diagnostics.rs`): Spans and error printing

8. **Threads** (`src/parallel.rs`): Runs independent work in parallel, keeping results in order

### Key Language Features

- **Type definitions**: `def type Person = { name: String, age: u8 }`
- **Generic types**: `def type Vec3 for T: type = { x: T, y: T, z: T }`
- **Sum types**: `def type Option for T: type = | None | Some(T)`
- **Traits**: `def trait Print for T: type = { print: (T) -> str }`
- **Trait implementation**: Open/close blocks for retroactive implementation
- **Intersection types**: `i32^Add` creates a subtype of both i32 and Add
- **Method syntax sugar**: `def Person.method(self: Person) -> ()` equivalent to open/close blocks
- **Tuple literals**: `[1, 2, 3]` creates tuple expressions (square brackets, not lists)
- **Module system**: Export-at-definition with `export def`, Python-style imports with `from module import item`
- **Cross-module type checking**: Full intersection type system works across module boundaries

### Tuple Design Philosophy

End-lang uses a distinctive approach to collection literals with different syntax for types vs expressions:

- **Tuple expressions**: `[1, 2, 3]` creates tuple values using square bracket syntax
- **Tuple types**: `(i32, i32, i32)` defines tuple types using parentheses syntax
- **No built-in lists**: There is no built-in `List[T]` type - collections must be user-defined
- **Type annotations**: Tuples have explicit arity - `[1, 2, 3]: (i32, i32, i32)` not `List[i32]`
- **Parser design**: Square brackets `[...]` map to `Expr::Tuple`, parentheses `(...)` map to `Type::Tuple`
- **Structural typing**: Tuples participate in the intersection type system like other types

**Key Distinction - Expression vs Type Syntax**:
```rust
# Type definitions use parentheses
def type Dataset = {values: (Number, Number, Number), count: i32}

# Expressions use square brackets
def dataset: Dataset = Dataset(values = [Number(value = 1), Number(value = 2), Number(value = 3)], count = 3)

# Complete example
def coordinates: (f64, f64, f64) = [1.0, 2.0, 3.0]  # Correct
def invalid: List[i32] = [1, 2, 3]                  # Error: List undefined
```

**Rationale**: This design emphasizes explicit typing and structural composition over convenient but potentially ambiguous collection types, while maintaining clear separation between type and expression syntax.

## Module System Architecture

End-lang features a complete multi-module compilation system that supports the full intersection type system across module boundaries.

### Module Organization

**Directory Structure**:
```
examples/module_system/
├── main.alg                    # Root module
├── math/
│   ├── mod.alg                 # math module
│   ├── geometry/
│   │   └── mod.alg            # math.geometry module
│   ├── statistics.alg          # math.statistics module
│   └── utils/
│       ├── mod.alg            # math.utils module
│       └── helpers.alg        # math.utils.helpers module
└── graphics/
    └── mod.alg                 # graphics module
```

### Export/Import Syntax

**Export-at-definition syntax**:
```rust
# math/mod.alg
export def type Number = {value: i32}
export def add(x: Number, y: Number) -> Number = Number(value = x.value + y.value)
export def multiply(x: Number, y: Number) -> Number = Number(value = x.value * y.value)
```

**Python-style import syntax**:
```rust
# main.alg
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
- Trait implementations apply everywhere, exported or not. Each must be in the module of the trait or the type
- Methods without a trait must be in the module of their type, and are private unless exported

### Important Implementation Details

**Parser Features**:
- **Postfix chains**: `r.end.value`, `a.inc().inc()`, `v.mut.push(x.give)`
- **Permission words**: `mut`, `give`, `given`, `share`, `shared` and `ref` are reserved, so they cannot be names
- **Tuple syntax**: Square brackets `[]` for expressions, parentheses `()` for types
- **Import statement parsing**: Full AST support for `from module import item` syntax

**Testing**:
- `examples/module_system/` has 7 modules that parse and type check

## Development Commands

### Build and Run
```bash
cargo build                    # Build the project
cargo run <file.alg>           # Check a single source file
cargo run <directory>          # Check all modules in a directory
cargo run -- run <path>        # Compile and run. Needs clang 15 or later
cargo run -- build -o x <path> # Compile to the executable x
cargo run -- build --emit-llvm=DIR <path>  # Also write the LLVM code
cargo run -- --parse-only <p>  # Stop after parsing
cargo run -- --trace <p>       # Also print the syntax tree and the typed tree
cargo run -- --threads=1 <p>   # Do not run anything in parallel
```

### Module System Examples
```bash
# Single file mode
cargo run examples/struct.alg

# Module collection mode
cargo run examples/module_system    # A program with 7 modules
```

### Testing
```bash
cargo test           # Run all tests
cargo check          # Fast syntax/type checking
```

Whole programs are in `tests/pass` and `tests/fail`, run by `tests/programs.rs`:
- A `tests/fail` program lists its expected errors as `# error: line: text`
- A `tests/run` program must print its `.out` file, and end with the code in `# exit: N`
- `memory_is_released` runs the same programs under valgrind, if it is installed
- A `tests/build_fail` program passes the type checker, but cannot be compiled
- `# known-failure: reason` marks a program the compiler gets wrong today. Remove it when the bug is fixed
- `cargo test --test programs -- --nocapture` lists the known failures

### Example Files
The `examples/` directory contains various language examples:
- `syntax_complete.alg` - The reference for the language's syntax
- `syntax.alg` - More syntax. Uses functions that no library defines yet
- `simplified.alg` - A sketch of an older syntax. Does not parse
- `types.alg`, `struct.alg`, `enum.alg` - Type system examples
- `trait.alg` - Trait definition and implementation examples
- `generic_*.alg` - Generic programming examples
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
- **Constants**: `def name: T = value` - type must be explicitly declared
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
- `a + b` on types that are not built in calls the method `add`. The others are `subtract`, `multiply`,
  `divide` and `remainder`
- `x.f()` finds a field, then a method of the type, then a trait method. A free function `f(x)` is not a method
- Functions between `open` and `close` belong to that block, and are not free functions. Without a `close` the
  block lasts until the end of the file
- A subtype uses the trait implementations of its supertypes. As a type argument it can only do so when the
  trait's methods do not return the type itself
- In a pattern, a name that starts with a capital letter must be a variant
- Reading a variable borrows it. Making it part of another value, or passing it to a `given` parameter, needs
  `x.give` (moves) or `x.share` (adds an owner). `return x` and a last expression move by themselves
- While `let q = p` is still used, `p` cannot be changed or moved. After `let q = p.mut`, it cannot be read either.
  Different fields do not conflict. `let q = p.share` is independent
- `x.ref` borrows where a value is needed, as in `Some(x.ref)`, which is an `Option[ref Tree]`
- A result that borrows says so: `-> ref[a] T`, or `-> mut[a] T` for one that can be changed. Without names, it
  can borrow from every parameter
- `match x.mut` binds variables that change parts of `x`
- That only matters for types that contain themselves, such as lists and trees, and for type parameters. All
  other types are copyable, also with strings in them
- Parameters are borrowed: `p: Tree`. `p: given Tree` owns. `x: T` with a type parameter owns too, except `self`
  and in trait implementations. `x: ref T` borrows
- A `mut` argument is written `x.mut`, and must be a variable or field of exactly the parameter's type.
  Only `mut` and `given` parameters, and those whose type is a type parameter, can be changed.
  `x: mut {name: String}` accepts every type with that field
- A trait is not a type: write `x: T` with `for T: Show`

### How Compiled Programs Work

- Values larger than a register are passed as pointers. The caller releases what it passes to a borrowed
  parameter, the function what it gets through a `given` one. `mut` passes a pointer to the caller's variable
- Strings, and types that contain themselves, are on the heap behind a count of their owners. Constants have a
  count of zero, which never changes
- Variables that only borrow do not count. `src/release.rs` keeps what they borrowed from alive while they are used
- Before writing into a box with other owners, a program copies it. So changes are only visible through the
  variable that was changed
- Variables release what they hold after their last use, not at the end of their block
- Fields are laid out in the order of their names, so types with the same fields have the same layout
- Arithmetic that overflows, and division by zero, stop the program with a message and exit code 101
- Constants are computed when first used
- Symbols look like `math.geometry:area` and `:main`, and contain the type arguments of generic functions

### Error Reporting
Errors are printed with the `ariadne` crate, or as `path:line:column: error: message` with
`--error-format=short`. They are ordered by file and position. Any error exits with status 1.

## Key Files to Understand

- `PLAN.md` - Language decisions, designs for the memory model and backend, and the task list
- `lang-design-summary.md` - Comprehensive language design document
- `examples/syntax_complete.alg` - Most current syntax examples
- `src/main.rs` - Entry point showing parsing pipeline
- `src/ast.rs` - Complete AST definitions
- `src/parser.rs` - Parser implementation
- `src/checker/mod.rs` - Entry point of the type checker

## Status

`PLAN.md` has the milestones. M0 (tests and tooling), M1 (lexer and parser), M2 (type checker),
M3 (first binaries), M4 (ownership and the heap) and M5 (borrowing) are done. M6, a library, is next.

**Not supported yet**, and reported as errors: `for` over anything but `range(...)`, sizes as type parameters
(`tensor[T, M, N]`), traits with several type parameters, `mut` inside other types,
`==` on structs and enums.

## Contributor Guidelines

- **Tuple syntax**: `(T, U)` for types, `[a, b]` for values. `(a, b)` as a value is a syntax error
- **Nothing may depend on a function body** other than the checking of that body. That is what allows
  modules to be compiled in parallel
- **Changes to `permissions.rs`, `borrows.rs`, `release.rs` or `lower.rs`** can break memory safety. Add programs
  to `tests/run`, which valgrind checks, and rejected ones to the tests of the checker
- **New syntax** needs parser tests and checker tests in `src/checker/tests.rs`. Test what is rejected as well as what is accepted
- Run `cargo test` before committing. It covers the examples, single files and module collections
