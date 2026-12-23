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
- **Complete type information at module boundaries**: All top-level definitions (types, functions, constants, traits) require explicit type annotations, enabling a fully-typed module registry that supports forward references and retroactive trait implementation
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

4. **Module Symbol Registry** (`src/checker.rs`): Complete fully-typed registry of all module symbols
   - Collects ALL module definitions: types, functions, constants, traits with complete type information
   - Enables forward references within modules and retroactive trait implementation
   - Three-phase architecture: symbol collection → enhancement application → type checking

5. **Type Checker** (`src/checker.rs`): Bidirectional type checking with contexts
   - Implements complex type inference for intersection types and structural subtyping
   - Uses ordered context for existential types and constraint solving
   - Works with enhanced types from the fully-populated registry

6. **Diagnostics** (`src/diagnostics.rs`): Spans, error printing, and the `trace!` macro

7. **Module System** (`src/module_system.rs`): Complete multi-module compilation system
   - Module discovery and parsing from directory structures
   - Export/import resolution with Python-style import syntax
   - Three-phase compilation: Interface Collection → Dependency Resolution → Implementation Compilation
   - Cross-module type checking with enhanced intersection types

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

### Three-Phase Compilation

The module system uses a three-phase compilation architecture:

1. **Phase 1: Interface Collection**
   - Collect module interfaces from all modules in parallel
   - Extract exports: types, functions, constants, traits
   - Build complete module registry without dependencies

2. **Phase 2: Dependency Resolution**
   - Resolve import statements across modules
   - Build dependency graph and topological ordering
   - Validate import/export compatibility

3. **Phase 3: Implementation Compilation**
   - Compile modules in dependency order (levels)
   - Type check with full cross-module symbol resolution
   - Apply retroactive trait implementations globally

### Key Features

**Cross-Module Type Checking**:
- Full intersection type system works across modules
- Enhanced types from one module are available in importing modules
- Retroactive trait implementations apply globally

**Forward References**:
- Modules can reference types/functions defined later in the same module
- Cross-module forward references work through interface collection

**Enhanced Type Propagation**:
- Trait implementations in one module enhance types visible to importing modules
- `open Add^Counter` in module A affects `Counter` usage in module B

### Important Implementation Details

**Parser Features**:
- **Postfix chains**: `r.end.value`, `a.inc().inc()`, `v.mut.push(x.give)`
- **Permission words**: `mut`, `give`, `given`, `share`, `shared` and `ref` are reserved, so they cannot be names
- **Tuple syntax**: Square brackets `[]` for expressions, parentheses `()` for types
- **Import statement parsing**: Full AST support for `from module import item` syntax

**Testing**:
- `examples/module_system/` has 8 modules that parse and type check

## Development Commands

### Build and Run
```bash
cargo build                    # Build the project
cargo run <file.alg>           # Parse and analyze a single source file
cargo run <directory>          # Parse and analyze a module collection
cargo run -- --parse-only <p>  # Stop after parsing
cargo run -- --trace <p>       # Also print the syntax tree and type checker steps
```

### Module System Examples
```bash
# Single file mode
cargo run examples/struct.alg

# Module collection mode
cargo run examples/module_system    # Complete module system with 8 modules
```

### Testing
```bash
cargo test           # Run all tests
cargo check          # Fast syntax/type checking
```

Whole programs are in `tests/pass` and `tests/fail`, run by `tests/programs.rs`:
- A `tests/fail` program lists its expected errors as `# error: line: text`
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
- `module_system/` - Complete multi-module system with 8 modules demonstrating:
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

**Rationale**: This design enables the fully-typed module registry while maintaining ergonomic local programming. Module boundaries require complete type information to support forward references, retroactive trait implementation, and cross-module imports.

### Type System Implementation
- **Bidirectional typing**: Uses contexts for constraint-based type inference
- **Structural subtyping**: Types are compared by structure while maintaining nominal identity
- **Intersection handling**: The `^` operator creates complex subtyping relationships

### Error Reporting
Syntax errors have spans and are printed with the `ariadne` crate, or as `path:line:column: error: message`
with `--error-format=short`. Type errors do not have locations yet. Any error exits with status 1.

## Registry Architecture and Type Information

### Complete Type Information Storage

End-lang's registry stores **complete type information** for all module-boundary definitions, enabling the intersection type system's advanced features like forward references and retroactive trait implementation.

### ModuleSymbolTable Structure (`src/checker.rs:154-177`)

```rust
struct ModuleSymbolTable {
    type_definitions: HashMap<String, Type>,     // Complete intersection types
    function_signatures: HashMap<String, Type>,  // Full function type signatures  
    constants: HashMap<String, Type>,            // Declared constant types
    traits: HashMap<String, TraitDefinition>,    // Complete trait definitions with all members
    enhancements: HashMap<String, Vec<String>>,  // Retroactive trait enhancement registry
    // ... orphan rule and method tracking ...
}
```

### What Gets Stored

#### 1. **Types** → **Complete Intersection Types**
- **Source**: `def type Person = {name: String, age: i32}` (required type annotation)
- **Registry Entry**: `"Person" → Person^{name: String}^{age: i32}`
- **Why**: Automatic nominal+structural intersection creation enables seamless subtyping

#### 2. **Functions** → **Full Type Signatures**  
- **Source**: `def add(x: i32, y: i32) -> i32` (required parameter and return type annotations)
- **Registry Entry**: `"add" → (i32, i32) -> i32`
- **Why**: Complete signatures enable forward references and method dispatch

#### 3. **Constants** → **Declared Types**
- **Source**: `def answer: i32 = 42` (required type annotation) 
- **Registry Entry**: `"answer" → i32`
- **Why**: Explicit types prevent inference ambiguity at module boundaries

#### 4. **Traits** → **Complete Definitions with Member Types**
- **Source**: `def trait Add for T: type = { add: (T, T) -> T }`
- **Registry Entry**: Complete `TraitDefinition` with all member types and kinds
- **Why**: Full trait information enables retroactive implementation and method resolution

### Why Complete Type Information Matters

#### **Forward References Work**
```rust
def useCounter(c: Counter) -> i32 = c.value  // ✅ Works before Counter is defined
def type Counter = {value: i32}              // Defined later
```
**How**: Registry collects all type names in Pass 1, complete definitions in Pass 2

#### **Retroactive Enhancement Possible**
```rust
def type Counter = {value: i32}              // Initially: Counter^{value: i32}
open Add^Counter                             // Enhancement: Counter^{value: i32}^Add
def add(a: Counter, b: Counter) -> Counter   // Function can use enhanced type
close Add^Counter
```
**How**: Registry stores complete type information, then applies enhancements in-place

#### **Method Dispatch Ready (Phase 4)**
```rust
def counter: Counter = {value = 5}
def result: Counter = counter.add(other)     // Future: method call through enhanced type
```
**How**: Registry has complete trait member information for method resolution

### Module Boundary vs Local Scope Design

| **Context** | **Typing** | **Registry** | **Rationale** |
|-------------|------------|--------------|---------------|
| **Functions** | `def func(x: T) -> U` | Full signature | Clear interfaces, forward references |
| **Constants** | `def name: T = value` | Complete type | Module interface clarity |
| **Types** | `def type A = {fields...}` | Full intersection | Retroactive enhancement |
| **Traits** | `def trait T = {members...}` | All member types | Method dispatch capability |
| **Let bindings** | `let x = value` or `let x: T = value` | Not stored | Local inference flexibility |

### Three-Phase Architecture Benefits

1. **Phase 1 - Symbol Collection**: Complete registry enables forward references
2. **Phase 2 - Enhancement Application**: Full type information allows retroactive modification  
3. **Phase 3 - Type Checking**: Enhanced registry provides all types for bidirectional checking

This design makes end-lang's intersection type system both **powerful** (retroactive traits, forward references) and **safe** (complete type information, orphan rule compliance).

## Key Files to Understand

- `PLAN.md` - Language decisions, designs for the new type checker and backend, and the task list
- `lang-design-summary.md` - Comprehensive language design document
- `examples/syntax_complete.alg` - Most current syntax examples
- `src/main.rs` - Entry point showing parsing pipeline
- `src/ast.rs` - Complete AST definitions
- `src/parser.rs` - Parser implementation
- `src/checker.rs` - Bidirectional type checker

## Status

`PLAN.md` has the milestones. M0 (tests and tooling) and M1 (lexer and parser) are done. M2 replaces
`src/checker.rs`, so prefer that over patching it.

**Works**: parsing the whole language, the module loader, and type checking simple programs, including
`examples/module_system`.

**The current type checker is unreliable.** It accepts many wrong programs, for example
`def f() -> i32 = "hello"`, wrong constructor arguments, extra arguments and non-exhaustive matches. It
rejects `return`, unary and logical operators, permissions, `f64` literals, passing a type with extra
fields, and `examples/syntax_complete.alg`. The confirmed cases are the known failures in `tests/`. A
successful type check is therefore weak evidence.

**Not started**: ownership checking and code generation.

### Working on the current checker

- Entry points: `check_program()` and `check_program_with_imports()`
- `collect_module_symbols()` collects every definition of a module before any body is checked
- `synthesizes_to()` infers, `checks_against()` checks, `subtype()` compares types
- Type errors are panics, turned into error messages at the entry points

## Contributor Guidelines

- **Tuple syntax**: `(T, U)` for types, `[a, b]` for values. `(a, b)` as a value is a syntax error
- **Module phases stay separate**: interface collection, dependency resolution, compilation. Modules will be
  compiled in parallel, so nothing may depend on another module's bodies
- **New syntax** needs parser tests and, once the checker handles it, a program in `tests/pass`
- Run `cargo test` before committing. It covers the examples, single files and module collections
