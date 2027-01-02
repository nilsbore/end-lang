# End-lang: from parser to native binaries

Goal: finish (and shrink) the type checker, add a Dada-style ownership model instead of
a GC, and compile to native binaries through LLVM.

Written 2026-12-23, and kept up to date since then. Sections 1 and 7 also describe the compiler before any work started, of which nothing is left.
M0 to M6 (section 8) are done: sections 4, 6 and 7 are built. What came after that is under M7, where an open box is something that is still missing. Section 5 is built
with the differences listed under M4 and M5.
Section 3 records the language decisions.

## 1. Where we started

The parser covers most declarations, the module loader works, and all 156 unit tests pass.
But the checker accepts most wrong programs, and the two main example files do not work:

| Input | Result |
|---|---|
| `examples/syntax_complete.end` | Parse error at line 9 (`3.14159`), never reaches the checker |
| `examples/syntax.end` | Type checking fails (`variable not found: N` in `mmul`), although `CLAUDE.md` says it passes |
| `examples/module_system` | Passes |
| Any failing single file | Process still exits 0 (directory mode does exit 1) |

Small probe programs:

| Program | Expected | Actual |
|---|---|---|
| `def f() -> i32 = "hello"` | reject | **accepted**: bodies are inferred but never compared to the return type |
| `P(x="no", bogus=1)` | reject | **accepted**: constructor arguments are ignored |
| `a + "x"` with `a: i32` | reject | **accepted**: becomes `Unknown`, which is compatible with everything |
| `a = "str"`, or assigning an undefined name | reject | **accepted** |
| Calling a 2-argument function with 3 arguments | reject | **accepted**: tuples are zipped, extras dropped |
| Non-exhaustive `match` | reject | **accepted** |
| `open Show & A` / `close Show & A` with no methods | reject | **accepted** |
| `Point[f64].x` returned as `i32` | reject | **accepted** |
| `P` with fields x, y, z passed as `{x: i32, y: i32}` | accept | **rejected** |
| Two types implementing the same trait method | accept | **rejected**: methods share one global namespace |
| `return b` | accept | **rejected**: `return` is not a keyword |
| Floats, `&&`, unary `-`, `a.inc().inc()`, `p.x = 3` | accept | parse error |
| `(a + 1) * 2` | accept | reports a parse error, then "Type checking completed successfully" |
| `let a = g` then `(a)` on the next line | two statements | one call, `g(a)`: newlines are not tokens |

### Why the checker should be replaced, not patched

`checker.rs` has about 3,300 lines of non-test code. The problems are structural:

- **Failure is a panic.** Subtyping backtracks with `catch_unwind`, so there are no spans in
  errors and a compiler bug is indistinguishable from a type error.
- **Intersections are binary trees.** `A & B & C` has many shapes, so there are special cases per
  shape, and results depend on order.
- **`Unknown` is both top and bottom.** Every unhandled case silently succeeds.
- **Names are guessed.** Type parameters are matched by letter (`T`→0, `U`→1, `E`→1), and
  method lookup returns true if *any* type has a method with that name.
- **Wrong algorithm for the language.** The ordered-context algorithm (Dunfield & Krishnaswami)
  solves inference for higher-rank polymorphism. End requires annotated signatures, so it does
  not need it, and the algorithm does not cover intersections or records.

`checker2.rs`, `ref_checker.rs` and `types.rs` were not compiled (no `mod` declaration), and are now deleted.

## 2. How the language is supposed to work

My reading of the examples and notes:

1. A type is a set of facts: *nominal tags*, *fields*, *traits*. `def type Person = {name: String}`
   gives `Person & {name: String}`.
2. `A <: B` when every fact B asks for is provided by A.
3. `open Trait & Type ... close` supplies the implementation. It holds globally, so `Type` gains the
   trait everywhere, including before the block.
4. Signatures are fully annotated. Inference is local to a body.
5. `for T: Bound` is bounded generics, where a bound can mix nominals, fields and traits.

## 3. Decisions

The sources contradicted each other or were silent here. All were settled on 2026-12-23.

**D1. Does a type name in a signature mean the name, or just its structure? Decided: the name.**
(Author's decision, 2026-12-23.) Asking for `NamedEntity` requires the `NamedEntity` tag, so a
`FullEntity` is rejected even though it has all the fields. A function that only cares about
structure says so, and any type with those fields is accepted:

```python
def processNamed(entity: {name: String}) -> String = entity.name   # accepts FullEntity
def processNamed(entity: NamedEntity) -> String = entity.name      # rejects FullEntity
```

An object literal still constructs a named type when one is expected (`let p: Person = {...}`).
`syntax_complete.end` assumed the opposite in `distance2D`, `processNamed` and
`processTimestamped`, which now take structural parameters.

**D2. Do traits propagate through structure automatically? Decided: no.** Implementing `Add` for
`i32` does not implement it for types with `i32` fields. Generic code can *use* a field's `Add`.
Automatic implementation would conflict with explicit implementation, and `Person + Person` has no
obvious meaning. A trait can offer something to types that ask for it:
see "Code that the compiler writes" (2026-12-30).

**D3. Permission syntax. Decided: postfix words.** `x.mut`, `x.give`, `x.share`, and in types
`mut Person`, `given Person`, `shared Person`, `ref[x] Person`. Dada's `x!` would make `x!=y`
ambiguous. These words are reserved, so they cannot be field names.

**D4. Is `String` immutable? Decided: yes.** It is reference counted and freely copyable, with a
separate builder for mutation. So `def getName(p: ...) -> String = p.name` works unannotated.

**D5. Does `return x` move a local out? Decided: yes**, and so does a tail expression, since the
local dies there anyway. Moves elsewhere are written `x.give`.

**D6. Is `def type Point2D = Point[f64]` an alias? Decided: no, a new type**, like every other
`def type`. A `Point2D` is a `Point[f64]`, but a `Point[f64]` is not a `Point2D`.

**D7. How are tuples written? Decided: `(a, b, c)`** for values, types and patterns (2026-12-23). `[a, b, c]` was
the old syntax for values, and is now a `Vec`.

**D8. How is an intersection written? Decided: `A & B`** (2026-12-29), instead of `A^B`. It is the partner of `A | B`, as in
TypeScript, Scala 3 and MLscript, and `&` meant nothing else, since values say `and`. `+` was not possible, because sizes
use it in types. With spaces, `def Show & Box.show(...)` looks as if `.show` belonged to `Box`, so a method of an intersection
is `def (Show & Box).show(...)`. `def Equal & Box` and `open Show & Box` need no parentheses. `&` binds tighter than `|`.

## 4. Type checker design

**Normalized types.** Replace the binary intersection tree with one flat form:

```
Ty   = Prim | Tuple | Func | Param(id) | Meta(id) | Meet
Meet = { nominals: {TypeId -> args}, fields: {name -> Ty}, traits: {TraitId -> args} }
```

`A & B` merges two meets, so order and nesting vanish. A field in both sides gets the meet of its
types, and two different primitives are an error. Nominals are ids resolved up front and expand to
their fields on demand, so recursive types terminate.

**Subtyping** checks each required fact on the right against the left. There is no backtracking and
it returns `Result` with a reason. `T: Trait` is a lookup in an implementation table keyed by
(trait, type). That gives retroactive traits without rewriting any types.

**Bidirectional checking** keeps the two modes, with these main rules:

- `check(expr, expected)` is used wherever a type is known: bodies against return types, arguments,
  annotated `let`, branches, constructor fields.
- An object literal *checked* against a nominal type constructs it, requiring exactly its fields.
  An object literal *inferred* is a plain record.
- Generic calls create metavariables solved by unification, first from the expected type, then from
  arguments left to right. Unsolved at the end of the body is an error asking for an annotation.
- Unconstrained integer literals become `i32`, floats `f64`.
- `x.m(args)`: field, then inherent method, then trait implementation, then bounds of a type
  parameter. More than one match at a level is an error.
- `error` is a separate type that only suppresses follow-on errors. `Unknown` goes away.

Output is a **typed tree** with every name, method, structural narrowing and type argument resolved. Today the
checker returns `()`, so there is nothing for a backend to consume.

**Front end (built in M1).** A hand-written indentation-aware lexer and recursive-descent parser, which
replaced `chumsky` and the `# dummy` line preprocessing. The syntax tree kept its shape.

## 5. Memory model

### What Dada provides

Sources: the [blog series](https://smallcultfollowing.com/babysteps/series/dada/) (five posts,
February 2026) and [dada-model](https://github.com/dada-lang/dada-model), the formal model.

| Permission | Meaning | Copyable | Rust analogue |
|---|---|---|---|
| `given T` | unique owner | no, moves | `T` |
| `shared T` | shared owner, immutable | yes | `Arc<T>` |
| `ref[x] T` | read access borrowed from `x` | yes | `&T` |
| `mut[x] T` | exclusive access borrowed from `x` | no | `&mut T` |

`shared T` is not part of the language any more: no program used it, since `.share` gives an owned value that can be changed.
Neither is `given` for a `let`, where it had no effect except to add an owner without saying so.

- Naming a variable gives a `ref`; moving and mutating are explicit.
- Borrows name *places*, not lifetimes. Changing `x` is an error only while something borrowed from
  `x` is still *live*.
- Permissions propagate: a field of a `shared` object is `shared`.
- **A `ref` is a shallow copy, not a pointer.** Moving the owner therefore does not break it, which is
  what permits structs whose fields borrow from each other. Only `mut` is a pointer.

Two cautions. The blog says the compiler does not really work, and dada-model's September 2026
soundness review records open holes (loans during construction, block exit, branches). Its v2
rewrite does not yet cover borrowing. We should take the core ideas, start with a conservative
subset, and use those known holes as our own regression tests.

### Proposed version for End

**Layout.** Structs are flat values. Only variable-size or recursive data is on the heap, as a buffer
with a reference count in its header. Recursive type definitions are boxed automatically.

**Simplification over Dada: no runtime ownership flags.** Dada tags handles as given/shared/borrowed
because one compiled function serves all permissions. If we specialize generics per type (needed
anyway) and treat the permission as part of the type, ownership is always known statically:

| Operation | Generated code |
|---|---|
| move `given`; `.share`; make a `ref` | copy the words, no count change |
| copy `shared`, or read a `shared` value out of something | copy the words, increment counts |
| drop `given` or `shared` | decrement; at zero, drop contents and free |
| drop `ref` or `mut` | nothing |

`given` and `shared` drop identically, since a unique owner is just a count of one. Without interior
mutability, cycles cannot be built, so counting does not leak. This part is my own reasoning, not
taken from Dada, so milestone 4 tests it under a leak checker before more is built on it.

Since there is `Mutex`, that is no longer quite true: a function that uses a `Mutex` can be put into that
same `Mutex`, and then neither is ever released. It is a leak, but never a use of something released. Rust has the same with
`Arc` and `Mutex`.

**Structural types fit this well.** Passing a `FullEntity` as `{name: String}` copies a subset of
fields, which is what a shallow-copy `ref` does already. Because that changes the layout, it applies
to a value being passed, returned or bound, not inside a generic: `Vec[FullEntity]` is not a
`Vec[{name: String}]`. The exception is `mut`, which must point at
the original: a structural `mut` parameter is compiled as a generic, specialized per caller type.

**Defaults, chosen so ordinary code needs no annotations:**

| Position | Default |
|---|---|
| parameter `p: Person` | readable; the caller keeps ownership |
| parameter `x: T` (type variable) | the same. `x: given T` owns |
| return type, field type | owned |
| `let q = p` | `ref[p]` |
| numbers, `bool`, `String` | copyable |

```python
def birthday(p: mut Person) -> () =
    p.age = p.age + 1

def main() -> i32 =
    let p: Person = {name="Alice", age=30, address="123 Main St"}
    birthday(p.mut)
    let q = p.share      # q is another owner, and p can still be used
    let n = q.name       # String: count incremented, not copied
    return q.age
```

In `syntax_complete.end`, the one signature I found that needs a permission is `unwrapOrDefault`: it
returns the payload of its argument, so it takes `opt: given Option[T]`. More may turn up once the
checker runs on it.

**Checking** runs after type checking, on a small control-flow graph whose operations are explicit
(`move`, `copy`, `borrow`, `drop` on places like `p.address.city`):

1. Forward pass: which places are initialized, to catch use after move and to insert drops.
2. Backward pass: which places are live.
3. At each access, compare with the borrows held by live values. Reads conflict with `mut`; writes,
   moves of a part, and drops conflict with both.

Initially moving a borrowed owner is an error, as in Rust. Following the move, and borrows between
fields, are a later step.

**Not in the first version:** destructors, interior mutability, permission generics,
closures that change what they capture, stored trait objects.

## 6. Compiling through LLVM

```
source -> tokens -> AST -> typed tree -> CFG -> permission check, insert drops
       -> specialize generics -> LLVM IR text -> clang -> binary
```

**Emit textual IR and call `clang`**, rather than bind to LLVM with `inkwell`. I tried both here: `clang`
18 built and ran a hand-written `.ll`, while `inkwell` failed to build because the LLVM headers are not
installed. Text needs no Rust dependency, works across LLVM versions with opaque pointers, and is
easy to inspect.

- **Runtime**: a small C file for allocate, release, string operations, print, and panic.
- **Generics**: one copy per combination of types; trait calls become direct calls.
- **Enums**: tag plus payload.
- **Library**: a built-in unsafe `Array[T]`; `Vec`, `Option`, `range` and iteration written in End.

### The last form, and proofs

**Decided (2026-12-27):** before LLVM, every function gets a form with concrete types in which each use of memory is a statement, and a checker has to accept that. `MIR.md` has the
rules and measurements. The reasons for some choices:

- **It is what is compiled**, and not an extra output for the checker. Otherwise somebody would have to trust that both are the same
- **It has jumps, and says at each block what is known there**, so a block can be checked on its own. Blocks inside of each other would have been a larger change, and not easier to prove
- **It comes after releases were decided, and types filled in.** So `lower.rs`, `release.rs` and optimizations do not have to be trusted. `borrows.rs` stays, because it explains mistakes in the
  source, and looks at generic functions only once
- **The checker exists twice**, since nobody should need Lean to use the compiler
- **Functions that call others have a stack** in the proof, and no contracts. So recursion needs nothing special, and only functions outside of the proof have to promise something
- **Paths in memory only have fields and pointers** there. Elements and cases are turned into these, and the comparisons of the checker are proven to be right about them
- The proof is about the checker in Lean itself. A small language only for the proof would have been easier, but would say nothing about programs

- [x] The form, its checker, and the same in Lean
- [x] Proofs for owned and borrowed variables, records and boxes, with `unique` and `replace`
- [x] Proofs about calls, texts, cases, elements, and functions as values that change nothing. That was 64 % of all functions
- [x] A proof about `mut` parameters, with which it is 89 % (2026-12-28). A `mut` argument is a value that the caller gives away and gets back, with a hole in its place in the meantime.
  Whoever looks at the hole is wrong. Several parts of a value can be lent at the same time, if they do not overlap. The other way would have been an address, as in the real program. Then a pointer
  has to stay valid while others change things, and which pointers and borrowed variables can exist next to each other is a tree, as in Stacked Borrows for Rust. With a hole, a parameter is nearly an owned
  variable, and most of the proofs stayed the same. The price is that somebody has to believe that both are the same
- [x] Pointers in variables, and functions that give a `mut`, with which it is 99.7 % (2026-12-28). A pointer is another name for a place, and functions that give a `mut` are put into their callers. The other way was that the
  value moves into the pointer and comes back after its last use. Then a function has holes in its own variables while it runs, and every proof about a statement would have to say that it does not touch them. To use
  places instead of pointers in programs too would leave nothing to believe, but made loops up to 1.8 times slower
- [x] Functions that change what they have captured, with which it is 98 % (2026-12-28). Whoever gets such a function gets what it changes along with it, for as long as the call takes. The other way was to
  leave everything where it is, and to say in the proof that nobody touches it for as long as the function exists. Then every statement would have to keep that. Now it only has to be true at the moment of the
  call, which the checker knows. For that, a function that is lent became a kind of `mut` parameter in the last form (`pointer lent`), also in the compiler
- [x] **Everything that the checker accepts** (2026-12-28). The three steps above each had an idea of their own: values that are lent and come back, names instead of pointers, and functions that take along what they
  change. Each left something out, and something to believe. All of that is gone, and there is only one idea now, in a proof that is as long as before: a pointer is an address, as in the program, and everybody who waits
  has a list of what must stay as it is (`Interest`). The first two steps had avoided that, because it looked harder: every statement has to show that it touches nothing on such a list. But that is one theorem for all
  statements, and not one for each. What made it possible is that the rules became stricter in a few places where nobody had noticed, and simpler in others: calls and functions without a name are checked by the same
  code, and a function that is called is an argument like any other
- [x] Several modules. Each is checked on its own, and `link` compares what they believe about each other. For that, types have their full names in the last form
- [x] The promise of the runtime is checked at every call with `--sanitize=promises`. Checking real programs says more than random calls alone, since the values are those that programs have. A version that
  calls each function with values made up from its signature would need to know which of them make sense, such as positions in a text
- [x] **Threads** (2026-12-28). That was meant to be a proof of its own, as large as all of this. It took 1,100 lines, because of the step before: everybody else is one more caller who waits. The
  others are in a variable that no function has, so counts are right, and nothing about statements had to be proven again. Before, everything about callers compared with the moment of the call, and nobody
  could have done something in the meantime
- [x] `parallelEach` had two functions of the runtime that changed what they were only lent. That was the only known exception to the promise. It is one function now, which gets the `Vec` as `mut` and gives parts of it to
  other threads. To write it in End, with a `Vec` of its own for each task, needed no trusted code at all, but was 4 to 13 times slower if there is not much to do for each element
- [x] What the proof does not need any more is gone (2026-12-28). The compiler had put functions that give a `mut` into their callers, and copied the numbers of elements for pointers, so that a pointer could be a name for a place.
  LLVM puts them there now (`alwaysinline`), and `map.mut.at(key)` is as fast. A constant is an ordinary call, and a function that is a value is its own first argument
- [ ] To decide in the last form where variables are released, and not before, in `release.rs`. The types are known there, so a `Cleanup` could last until the end of its block in generic functions too, and one of two
  analyses of which variables are still used could go. **Decided (2026-12-28): not now**, since the last form should be finished when it is made
- [ ] To move a `unique` out of a loop
- [x] Functions that are only lent are on the stack, see "Counting less"

### Counting less

**Assessed and decided (2027-01-01).** Everything on the heap counts its owners, and a `unique` looks at that count. So it has to stay, but not every change of it is needed.

**What it costs.** To find out, programs were built that add every owner twice. That is within 2 % for JSON, CSV, regular expressions, `word_count`, and `words`, `sorting` and `trees` of `benches`. It is 5 to 8 % for
functions without a name and looking up in a `Map`, and only much with threads, where counts are atomic: 17 % for `examples/sales`, and around 30 % for `pools`, which does little else.

| | 1. Lent functions on the stack | 2. And they only borrow what they capture | 3. Borrowed parts in values, as in `Option[ref T]` |
|---|---|---|---|
| `any` and `fold` with functions that capture (`benches/functions.end`) | -21 % | -25 % | |
| `pools` | -4 to -7 % | -7 to -26 % | maybe -40 % more |
| `examples/sales` | | nothing | at most 17 % |

- [x] **1. is done,** because `list.any(fn(x) => x == y)` took 45 % longer than the same loop, for an allocation that nothing needed. The signature says that `any` cannot keep the function, so nobody has to guess. In the larger examples, around
  half of all functions that capture something are only lent. The checker got no new kind of rule: such a function counts as one that changes something `%outside`. So it cannot be copied, stored or returned, and the
  proofs stayed the same, except for about ten lines
- **2. is left out,** until a real program needs it. It saves counting, and not an allocation, which only matters with threads. The checker would have to know that what is captured stays as it is for as long as there is the function,
  which is a new kind of loan, and more to prove
- **3. is left out,** since it does not fit the design. In compiled programs, a `ref` in a type does not exist. So there is one version of a generic function for `T` and `ref T`, and implementations that only differ in that are the same. Both
  would be gone. Who needs it fast can write `people[key].age`, which reads it where it is, and counts nothing

**A flaw that this has shown (2027-01-02):** `mut (A) -> B` says two things, that a function may change something, and that nobody can keep it. Nobody should have to write the first to get the second. For all other types, a parameter
is only borrowed, and `given` says that it can be kept. But `def keep(f: (i32) -> i32) -> (i32) -> i32 = f` is accepted, since a function can always be copied. So whoever passes one cannot rely on it, and needs the heap.

- [ ] Functions follow the rule of all other types: `f: (A) -> B` is only called and passed on, and `f: given (A) -> B` can be kept. Then `mut` is only about changes, and what is written without thinking is the fastest

Borrowing instead of copying in the last form itself had been tried before, and helped nowhere (`MIR.md`): it can only borrow a place, and the copies that matter are in values that are made around them.

## 7. Compiling modules in parallel

**Principle: a function body never affects anything outside itself.** Signatures are fully annotated,
so once every module's definitions are collected, every body can be compiled independently.

### What existed

The definition-collecting step was already there, in two forms: `collect_module_symbols`
(`checker.rs`, everything in a file) and `extract_exports` (`main.rs`, what other modules see).
Neither looks at bodies, which is exactly the right split. What is missing:

- `extract_exports` drops exported traits, generic parameters, and the methods in an `open` block,
  so importers cannot see them. The two versions also disagree on the type of a function with no
  parameters. They should become one step that produces one interface.
- Every phase runs serially.
- `topological_levels` puts all modules that have any dependency in one level, even when they depend on
  each other. With the design below, levels are not needed.
- Two modules that import each other are rejected; longer cycles are not detected.

### Pipeline

| Step | Runs | Needs |
|---|---|---|
| 1. Parse, collect definition names | parallel per module | own source |
| 2. Resolve signatures, types, trait implementations into an *interface* | parallel per module | names from step 1 |
| 3. Merge: duplicate implementations, recursive type layout | serial, small | all interfaces |
| 4. Check bodies, permissions, generate code | parallel per module (or function) | interfaces only |
| 5. `clang -c` | parallel per module | own LLVM file |
| 6. Link | once | object files |

Step 4 does not wait for dependencies, so a long import chain costs nothing, and modules may import each
other. Existing modules keep working unchanged.

### Rules this places on the language

- **An interface contains everything a caller may depend on**: signatures with permissions, trait
  implementations, the layout of types (including private types used inside exported ones), and the
  bodies of generic functions, because those are specialized where they are used.
- **Private things stay private to the checker.** Using a private name from another module is an error
  even though layout information crosses the boundary.
- **Trait implementations are always global**, whether or not the `open` is exported. Otherwise a type's
  traits would depend on who is asking. The orphan rule keeps this manageable: an implementation must
  live in the module of the trait, of the type, or of an argument of the trait, so those are the only places to look.
- **Methods without a trait** (`def Person.greet`) must be in the type's own module.
- **Constants are compile-time expressions** at first, so there is no initialization order between modules.

### Implementation

- Merged interfaces are read-only during step 4. Metavariables, errors and other mutable state belong to
  one body. The current checker already passes its state explicitly, so there are no globals to undo.
- Errors are sorted by module and position, so output does not depend on thread timing.
- Each module emits the specializations it uses as `linkonce_odr`, and the linker keeps one copy. I tested
  this with two modules sharing a function, compiled in parallel: they linked, ran, and kept one copy.
  The cost is some repeated work.
- **Incremental builds** follow from the same split: a module is rebuilt only when its source or an
  interface changes. Editing a non-generic body rebuilds one module, and without a change nothing is done.
  - **Decided (2026-12-29): a module depends on the interfaces of all others,** and not only on those it uses. Finding out what it uses
    is possible, but an implementation in any module can decide which type is inferred, and a mistake there gives wrong programs that nobody can explain. After a
    change of an interface, all modules are generated again, but `clang` only compiles those whose code is different
  - **The last form (`mir`) is not kept.** It depends on the same things as the object file, and making it is a small part of the work
  - [ ] With `--release`, a changed module is compiled as a whole, which takes most of the time. Smaller parts would lose some inlining
  - [ ] `check` and the language server do not use any of this

## 8. Tasks

Each milestone ended with something runnable. The new checker was built beside the old one, which was
deleted once the module example passed on the new one.

### M0. Honest baseline (done)
- [x] Probes became `tests/pass` and `tests/fail`; cases the checker gets wrong are marked `known-failure`
- [x] Non-zero exit on errors; nothing is checked after a parse error; traces need `--trace`
- [x] Uncompiled files deleted; status claims in `CLAUDE.md` corrected
- [x] D2-D6 settled; examples fixed accordingly

### M1. Front end (done)
- [x] Indentation-aware lexer: newline/indent tokens, floats, string escapes, comments
- [x] Parser: precedence, parentheses, unary and logical operators, postfix chains, `return`,
      field assignment, nested patterns, permission syntax, spans on statements, names and expressions

Every example parses except `simplified.end`, a sketch of an older syntax. The current checker does
not handle the new syntax: it rejects `return`, unary operators and permissions. M2 replaces it.

### M2. Type checker (done)
- [x] One interface step for types, traits, generics, constants, functions and implementations
- [x] Names resolved to (module, position) ids, so modules can import each other
- [x] Interface merge, then bodies checked against read-only interfaces on several threads
- [x] Flat types, intersection, subtyping
- [x] Declarations: implementation table, orphan rule, trait completeness, duplicates, overlap
- [x] Expressions and statements in both modes, structural narrowing, metavariables
- [x] Method resolution, bounded generics, operators through methods
- [x] Pattern typing and exhaustiveness
- [x] Typed tree output, verified in debug builds; errors with locations; old checker deleted

Choices made on the way, all open to change:

- `a + b` calls the method `add` for types that are not built in, whichever trait it comes from. Since 2027-01-01, it has to be the trait `Add`, see Operators as traits.
- A free function is never called as a method: `x.f()` needs `f` in an `open` block or `def Type.f`.
- Capitalized names in patterns must be variants, so that a typo does not match everything.
- Traits have one type parameter. Traits like `Into[U]` need a design for selecting implementations.
- A small prelude declares `print`, `range`, `sqrt`, `toString` and `pass`.

### M3. First binaries (done)
- [x] Control-flow graph from the typed tree
- [x] Specialization, one LLVM file per module, parallel `clang`, `build` and `run` commands
- [x] Numbers, functions, control flow, structs, enums, `match`, generics, traits, constants, `print`
- [x] `mut` parameters as pointers, with the checks that this needs

`syntax_complete.end` and the module example already run. Choices made on the way, all open to change:

- Integer overflow and division by zero stop the program with a message, the position and exit code 101.
- Integer division rounds towards zero, and the remainder has the sign of the left operand.
- A `lazy` constant is computed when it is first used, and all others by the compiler (2026-12-30). One that depends on itself is an error.
  With threads, each has its own state (2026-12-27). There was one lock for all: a task that a constant waited for could not use another one, and
  a constant that started the first task let two threads compute the same one
- `main` gives `i32`, the exit code, or `()`.
- Values of all sizes are copied. A `ref` is not a borrow yet, but a copy looks the same to the program.

### M4. Ownership and the heap (done)
- [x] Permissions on parameters, results and variables, with the defaults in section 5
- [x] Move checking, including fields, branches, loops and patterns
- [x] Release after the last use, and moving instead of counting there
- [x] Counted strings, heap boxes for types that contain themselves, `.share`

String, list and tree programs run without leaks or invalid accesses under valgrind, which is part of the
test suite. So does `syntax_complete.end`. How it differs from section 5, all open to change:

- **Writing to a box that has other owners copies it first.** So a change is never visible through another
  variable, and a shared value can be stored where an owned one is expected. It costs one comparison per write.
- **Types without boxes are copyable**, also when they contain strings. Only types that contain themselves, and
  type parameters, have to be moved with `.give` or shared with `.share`.
- `.share` leaves the original usable, because a later change to either copies.
- Every parameter is borrowed unless it says `given`, also if its type is a type parameter. That was different until 2026-12-25: `x: T`
  owned, except for `self` and in trait implementations. It made `show(v)` depend on how generic `show` is, and the library needed
  `x: ref T` for that
- A type is in a box if its definition leads back to it. `Option[Tree]` is not, but `Tree` is.

### M5. Borrowing (done)
The author chose to check borrows as in Dada (2026-12-23), instead of only removing counts.

- [x] While something borrowed from a variable is still used, the variable cannot be changed or moved, and
      cannot end. While something can change it through `mut`, it cannot be read either
- [x] Borrows of single fields, through calls (`-> ref[a] T`), and out of blocks and functions
- [x] `ref T` and `shared T` (removed later) inside other types, `x.ref`, and types that hold borrows
- [x] `mut` for variables, results (`-> mut[p] T`) and patterns (`match x.mut`)
- [x] `x: mut {name: String}` accepts any type with that field, and compiles a version for each
- [x] Variables and patterns that only borrow do not count
- [x] Counterexamples from the review of dada-model: S1 (values under construction), S2 (block exit) and
      S5 (branches). S3 and S4 are about explicit drops and destructors, which End does not have

Reading a tree changes no counts. **Uncounted borrows and `mut` pointers rely on the borrow checker for memory
safety**, so changes to it need more than unit tests. It was tested with random programs full of conflicts,
comparing accepted ones with a model under valgrind. The same test finds errors when the check is turned off.

What could be better:

- Moving a value while it is borrowed is an error. Dada lets the borrow follow the value.
- A variable that borrows and is later assigned to counts, and borrows from it are borrows of the variable.
- A `mut` variable cannot be made to point somewhere else, so walking down a list in place needs recursion.
- Borrows from `x: mut T` last as long as the result of the call is used, even if that is only read.
- `mut` inside other types.

### M6. Usable language (done)
- [x] `Vec` with literals, indexing, and loops, which can also change the elements
- [x] Conversions between number types, taking tuples apart
- [x] A library for `Vec`, `Option`, `Result`, `String`, comparison, sorting, files, input and arguments
- [x] Builds only compile modules whose code changed

Choices made on the way, all open to change:

- `Vec` is built in, and most of its methods are written in End.
- Lengths and indices are `i32`, like undecided literals. A `Vec` can have 2147483647 elements.
- Compiled modules are found by a hash of their LLVM code, not of the interfaces they use. That cannot go
  stale, but checking and generating code still happen for all modules.
- `==` and `<` on types of a program go through the traits `Equal` and `Order`.
- Borrowing one element borrows all of them.

### M7. Beyond Rust
- [ ] Borrows that follow a moved owner, then structs that borrow from their own fields
- [x] Functions without a name: `fn(x) => x + n`, also with a block, patterns and written types
- [x] Functions that change what they capture, with the type `mut (A) -> B`
- [x] Size parameters (`tensor[T, M, N]`), and `Array[T, N]`
- [x] Threads: `parallelMap`, `parallelEach`, `both`, tasks, channels and `Mutex`
- [x] `mut` parameters in function types: `(mut T) -> ()`
- [x] Destructors: `onRelease`, and `File`
- [x] Private fields: `{path: String, private number: i64}`
- [x] Errors, step 1: `?`, no ignored results, and `main` that returns a `Result`
- [x] Errors, step 2: `A | B`, with `match`, also of only a part of it
- [x] Errors, step 3: types for the errors of the library instead of texts
- [x] Errors, step 4: `E | Timeout` in generic code
- [x] Traits with several type parameters, and loops over types of a program with `Iterate`
- [x] `Map`, `Set` and the trait `Hash`
- [x] Constants that are computed while compiling, and `def lazy`
- [ ] Code that the compiler writes: `const for`, what a trait offers, and any number of arguments
- [x] Values in texts: `f"{name} has {count:>8}"`

#### Threads

**Decided (2026-12-23): parallel functions, tasks and channels,** and then also `Mutex` and `parallelEach`.

Two things that the language already had do most of the work:

- A function of the type `(A) -> B` changes nothing outside of it, so any number of threads can call it.
- Nothing is changed while it has several owners: a program copies it first. So a function that captured a `Vec` can
  run on another thread while the original is changed, and still sees the old one.

So no value is unsafe to send to another thread, and marks such as `Send` and `Sync` in Rust are not needed. Only a
`mut (A) -> B` may not go there, and its type already prevents that.

How it works, all open to change:

- `parallelMap`, `both` and tasks give the same results with any number of threads. With channels, results can depend
  on timing if several tasks send or receive.
- The result of a task does not change, so `wait` can be called several times and does not use up the task.
- A channel closes when nobody has its sender any more. That needs no `close`, because variables release what they hold
  after their last use. A sender that is still used later keeps it open.
- Putting something into a channel that nobody can receive from does nothing, so a reader can stop early. `isOpen` tells.
- As many threads run as there are cores. One that waits lets another one start, so tasks can wait for each other in
  any order. A waiting thread also does a task itself if nobody has started it.
- If all threads wait, the program stops with a message instead of hanging.
- Counts of owners only change atomically once there are tasks. That costs programs without threads nothing that could be
  measured, while always doing it made one that counts a lot 40% slower.

What was measured on 4 cores: finding primes got 3.3 times as fast, and a recursive `both` 3.7 times. A message through a
channel takes 0.9 microseconds. A tiny task that is waited for at once takes up to 16, since threads fall asleep and
wake up all the time. Many threads that add owners to the same values slow each other down, so borrow instead.

How it was tested: random functions ran 16 times at once on the same arguments, and had to do the same as one after the
other. Those, a pipeline of channels and `tests/run/threads.end` also ran under ThreadSanitizer, which found no data
race in the end. It does find them if counts are not atomic.

What could be better:

- A mutex or channel whose value has the mutex or channel itself in it is never released. For a mutex, `Weak` of `std.cycles` avoids that.
- Waiting for a file or a line of input keeps a core busy in the eyes of the runtime.
- Waiting for one of several channels, and waiting with a time limit.

How `mut` parameters in function types work:

- The caller follows the rules of any `mut` argument, since the type says what the function changes. The function knows
  nothing about the caller's variable, so it cannot move it away.
- The result never borrows from a `mut` parameter. `Mutex` depends on that: a reference that leaves `change` could be used
  while another task changes the value.
- `Mutex` is a channel with room for one value, written in End. Taking the value out locks it. Using a mutex inside of its
  own `change` waits for itself, which stops the program with a message.
- `parallelEach` does something that the borrow checker cannot check, because it counts all elements of a `Vec` as one
  place. So it is trusted, like the functions of the library that are `builtin`. It was 3.7 times as fast with 4 cores.

#### What can be done with a value

A value can usually be copied without a word, ignored, shared with `.share`, and dropped. A type can take away the first two:
`without copy`, and ignoring it with the trait `MustUse`. Like in the language Move, which calls these abilities, a type can do what all of its parts can.

- [x] `without copy` for types, and `MustUse` for types and functions. The latter was `must use` first. It became a trait
  (2026-12-24), because forgetting it is harmless, like using a value as one with fewer facts. `without copy` is a restriction, which
  must not be forgotten, so it stays with the name
- [x] `def Trait & Type` without a body, for traits without methods and for `Equal`. `Hash` and `Order` could follow. `ToString` would
  not help, since programs choose their own words
- [x] Types that contain something `without copy` have to say it too (2026-12-24), so that one can see it without looking at the
  types of all fields. A quarter of the types in this repository do
- Every type can be shared and given away, so generic code never has to ask. **`x.share` is the same value, and independent from then
  on.** For a `Vec` that is the same elements, for an iterator the same position, and for a `Random` the same numbers again, which is what
  an undo needs. A value that only refers to something outside of itself, such as a `Mutex`, `Reader` or `Task`, still refers to the same
  thing. New types of the library should follow this
- `mut` changes only this value, and no share sees that. A method without `mut` can change something outside, such as a file, and
  every share sees that
- Decided against (2026-12-25): `without share`, for values that can never have two owners. It needs a trait `Share` that nobody can
  implement, since a type has the traits of its fields, and `for T: Share` in about 17 of 151 generic functions of the library and in
  other people's code. Only `Random` would gain from it. A file could still be used by a task after it was closed. To think about
  again if there are several types where a second one is a mistake
- Also decided against: a `.share` that does something else for some types, such as splitting a `Random`. It only reads the value, so
  two shares would still be the same, and types would need code of their own for it. A `Random` that all shares continue
  would need a lock
- Considered (2026-12-24), and not worth it: functions that are called once at most, so that they can move what they captured. It
  would be a third kind of function, and none of the examples needs it. `spawnWith` gives a value to a task with a channel. To
  think about again if real programs keep missing it
- Not planned: values that cannot be dropped. Nearly all generic code drops something, and every `?` is a way out

#### Loops over types of the program

**Decided (2026-12-25): a collection says where its elements are.** `nextPlace` goes to the next place, `itemAt` gives the element there,
and `changeAt` gives it to change it. So `for x in c` and `for x in c.mut` work in the same way, and there is one element at a time,
borrowed from the collection. That needs nothing from the borrow checker that it could not do before. Loops over a type around a
`Vec` are as fast as those over the `Vec`. The latter stay built in, for their messages and the time to compile.

**What a method of a trait gives is only borrowed from an argument if the trait says so** (2026-12-25), with `ref[c] Item` as the result
or with a parameter that is a `ref`. So an element of an iterator, whose `next` gives an `Option[Item]`, is borrowed from what the iterator
refers to, and can be kept while the loop goes on. Otherwise it could not be one type for all elements. An iterator that gives
its own things has to share them.

**Taking a collection apart** (2026-12-25) leaves nothing that could have places, so `for x in c.give` goes through an iterator that has the
elements: `CollectionGive`, with `taken`. `Vec` uses it as well. Before, that loop shared the elements of a list that nobody
could use any more, so each of them was copied when it was changed, and all were released at the end. If the list has other
owners, that is still so. A loop over a new value, as in `for x in make()`, only reads it. `for x in make().give` takes it apart

**Making a collection from an iterator** (2026-12-25): `CollectionFrom`, with `empty` and `addItem`. `gather` makes the one that is expected
there, and `addAll` adds to one. `collect` still makes a `Vec`, since `print(collect(it))` would need a type otherwise

**What every iterator can do** (2026-12-25): `map`, `filter`, `take`, `skip`, `enumerate` and `zip` give another iterator, and `fold`, `any`,
`all` and `count` go through it. All are written in End. The first ones are `MustUse`, since they do nothing alone. `chars()` had
its own `map` and `filter`, which made a list, and has those of all iterators now. A chain of `map` and `filter` over 10
million numbers takes 30 ms, a loop 17 ms, and the same functions of a `Vec` 75 ms, since these make lists. Most of
that is new memory. For lists of 1000 elements, they take about as long as the iterators

Found while rewriting `examples/runner` with all this (2026-12-25): `first`, `max`, `min` and `join` were missing, and `gatherOk` for
functions that can fail. An expected `Result` with more errors was taken for the type of the items. A plain loop stays clearer when it needs
the number of the item, can stop with an error, or only adds rows

**A loop over an own iterator needs `.give`** (2026-12-25). `.mut` changes the elements of a collection, but it moves an iterator forward. As a
loop only ends when nothing is left, or with the function, a second one over the same iterator did nothing, and nobody was told. Now it is
used after it was moved. `Chars` and similar ones are `without copy`, because a function got a copy, and moved only that.
A trait can ask for that with `for T: type without copy`, as `Iterate` does. It only counts for implementations that change the value, so a
`Receiver` can still be copied. Functions with `for I: Iterate[T]` do not have to say it. `Range` is `without copy` too

Not chosen:

- `items()` for each collection, which gives an iterator. That was the first version, and it cannot change elements
- The collection calls the body of the loop, as in Go. It is the fastest for trees, but code that looks like a part of a function
  would run in another one. `tree.each(fn(x) => ...)` does the same, and shows it
- `mut` inside of types, as in Rust, where an iterator can give an `Option[mut T]`. It needs trusted code to know that elements are
  different ones, and does not fit with `.share` for every type: sharing a `mut i32` would give two ways to change the same number
- Generators with `yield`, at that time. They are for other things than places, see Generators below
- Turning a collection into an iterator without a word, where a function asks for one

Gaps:

- [x] Generic code could not change the values of a `Map`, since a pair of a key and a `mut` value is not a type. Now `map.mut.valuesMut()` lends
  them. A trait of its own for places was considered, so that a `Map` could be read as pairs and changed as values. But that decides
  silently what changing a map means, and everybody who writes a collection would need one more trait
- [ ] Going through a tree with paths takes several times as long as a function that calls itself

#### Found while reviewing `mut`, `ref` and `share` (2026-12-27)

- [x] `for x in v.share` went through `v` itself, so it saw changes to it, and `for x in v.share: v.mut.push(x)` did not end. Arguments and parts of a new
  value had the same problem after `let q = v.mut`, as in `f(q.share, v.mut)`, and for types that are always copied also without `.share`
- [x] `match o: | Some(x) => x.mut.push(1)` changed something that nobody could see. That a changed part is taken out of `o` is on purpose
- [x] **Decided (2026-12-27):** a function that takes something over cannot be used as a value, unless that is always copied. It got a share of each argument, the
  only place where one was made without a word. With `def roll(r: given Random)`, `generators.map(roll)` gave the same numbers each time. Now it is
  `fn(r) => roll(r.share)`, which the error says
- [x] `Result[ref T, E]` had no `shared()`, but `Option[ref T]` had
- [x] Messages about something borrowed always said `.share`, also where `let w = v.give`, `v.mut` or `replace` is what one needs
- Kept: the fields of a parameter without `mut` cannot change, although the parameter can get another value. `p.n = 5` looks as if the caller would see it

#### Destructors

**Decided (2026-12-23): a value that calls a function when it is released, at the end of the block.**

```python
def type TempFile = {path: Path, cleanup: Cleanup}

def TempFile.new(path: Path) -> TempFile =
    {path = path, cleanup = onRelease(fn() => removeFile(path))}
```

**Changed (2026-12-24): a value with a `Cleanup` moves**, like one with a `Vec`. Before, it could be copied without a word, so
`file.close()` closed a copy, and `file` could still be used. Now that needs `file.share`, and `close` takes `given self`. The
function runs once, when no owner is left. It only has what it captured, so it cannot keep the value alive.

A variable that is given away on some paths keeps its value until the end of the block on the others, or until it meets a path
where it is gone. After that point nothing could use it.

Two alternatives were not chosen. With a trait such as `Release & TempFile`, a value that is changed while it has two owners
becomes two, and both would clean up. So such types could not be changed at all. With types that have exactly one owner,
as in Rust, every generic function would have to say whether it shares its values.

How it works, all open to change:

- **Decided (2026-12-27):** a new or moved value cannot lose its `Cleanup` by being used as something smaller. `temporaryDirectory()?.path` was the path of a
  directory that was gone. Types where all fields are private were considered instead. But a method `path()` has the same problem, and functions that ask for a
  `{path: Path}` could not even borrow such a value
- **Decided (2026-12-27):** a call cannot give something that is borrowed from a new value with a `Cleanup`, going by its signature. Not chosen: keeping new
  values until the end of the statement, as in Rust, since `let s = make().name()` would still be wrong, or until the end of the block, since nobody sees that a
  file stays open. If the result is a copy, as with `-> Path`, nothing tells if it needs the value. That is up to whoever writes the type, who also
  wrote the `Cleanup`, and can say `ref[self]`. If the result is a function,
  that can keep the value itself: `fn() => self.read()` uses all of `self`, and `fn() => self.path` only a field. So this is up to the author as well. An
  error for functions found 13 places in the examples and tests, such as `Screen.new(ui, todoApp(ui))`
- In generic functions, a `Cleanup` still runs after the last use, and not at the end of the block. To change that, `release.rs` would have to know the types
- Memory is released after the last use, which nobody can tell. A variable whose type has a `Cleanup` in it keeps its value
  until the end of the block instead. Otherwise, `let guard = onRelease(...)` would run at once, and after
  `let path = temp.path`, the file would be gone while `path` is still needed.
- A variable that is given away anywhere with `.give` follows the last use, since its new owner decides. In generic functions
  the type is not known, so there it is the last use as well.
- It runs on the thread that releases the last owner, but not after a `panic` or `exit`, and never for constants.
- It cannot report an error. `close` of a file can, and also tells what went wrong before. If nobody calls it, problems are
  printed to the error output, and the program ends with code 1, so they are not lost.
- A `Reader` has a number and not a pointer. The runtime looks it up for each use, so a copy that is used after `close` stops
  the program, and never reaches another file.

#### Found while writing `examples/sales`

What got in the way of an ordinary program of 470 lines. What is left is not done:

- [x] `Ok(rows)` at the end of a function needs `Ok(rows.give)`, although `rows` alone moves by itself. This came up most often
- [x] No patterns for numbers and texts, as in `| 1 =>`
- [x] `if` and `match` cannot be arguments or parts of other expressions
- [x] A line that starts with an operator does not continue the one before
- [x] No `toUpper`, `toLower`, `replace` or `repeat` for a `String`, and no `zip` or `flatten`
- [x] No list of the files in a directory, and no way to make a directory
- [x] No way to measure time
- [x] Tuples with one and with up to 8 values (any number since 2026-12-30) can be printed, compared, sorted and hashed. The library had each length, which cost
  every program 5 ms, so there are no longer ones

#### Texts

**Decided (2026-12-24):** as in Rust. Texts are valid UTF-8, positions are bytes, and `len()` is the number of bytes.

- A length in characters would take time for each call, and a position in characters for each use. So bytes are the honest unit.
- `chars()` walks through the text instead of making a list, which took four bytes for each character.
- `text[start..end]` is a text, and does not borrow. A long one points into the whole text, see Parts of lists.
- `graphemes()` goes through what people see as characters (extended grapheme clusters). Rust leaves that to a package, but there
  are none here, and every text field needs it. Tests compare it with the cases of Unicode, and with `unicode-segmentation`.
- Normal forms are not in the library. `"é"` can be written in two ways, which are not equal. Neither is the width of characters
  in a terminal, where `中` takes two columns.

#### Found while writing `std.toml`

A parser of 570 lines passes all official tests of TOML 1.1. What got in the way:

- [x] A `Vec` had no `get`, although texts and maps do
- [x] After an error in the value of a `match`, all of its arms were errors as well
- [x] `v.first().isNone()`, and other uses of an `Option` that borrows something copyable, were errors with a strange message
- [x] After a `while true:` that only `return` ends, a value was needed that no program ever reaches
- [x] A recursion that is too deep ended the program with a segmentation fault, and no message. A function with a large `Array`
  could even skip the page after the stack that nothing can use
- [ ] A function in a trait or a type of another module cannot be implemented where both are used, so `ToString` of an error has to be
  next to its type. That is on purpose, since implementations apply everywhere

#### Debuggers

**Done (2027-01-02):** programs say which line each instruction is from, where variables are and what types look like, and `dacapo debug` starts `gdb` or `lldb` with them.

- **Decided: all programs without optimizations have it.** Nobody knows before that they need it. Optimized ones only have it with `-g`, as it makes them larger
- **Decided: a variable without a value says so.** Values are released after their last use, and not at the end of the block. Keeping them longer for the debugger would be
  another program: a `Vec` with one more owner is copied when it changes, and a `Weak` can tell. Showing what is there would be wrong, or a strange number. The checker of the last
  form knows where each variable has a value, so this needs no analysis that could be wrong in another way
- **Decided: one script for both debuggers,** and types as C has them. DWARF has a form for enums, which `gdb` knows for Rust, and `lldb` does not. Neither would show a `Map`
- The address of each such variable is stored whenever its value comes or goes. The other way, telling LLVM where a value ends (`llvm.dbg.value`), does not work for places on the stack without optimizations

What it costs, without optimizations: builds take 3 to 17 % longer, programs need up to 6 % more instructions, and are 1.5 to 3 times as large. Programs with `--release` stay the same.

What is missing:

- macOS needs `dsymutil`, or object files that stay. Windows is not tested either
- Names of numbers in `lldb`, which says `int` for an `i32`
- `step` goes over calls through a `dyn` or an `A | B`, since nobody has written what is in between. The expressions of debuggers are those of C
- `dacapo debug` for a test by its name, and a command in the extension for Visual Studio Code

#### Language server

It has mistakes, types and comments of names, definitions, references, outlines, completion, renaming and the types of variables.
It never guesses: all of that comes from the ordinary checker. A new name is only accepted if the changed program has no new
mistakes, and all names in it still mean the same.

- [ ] Everything is checked again after each change. That takes about 20 ms for a program of 1000 lines, most of it for the library
- [ ] No suggestions for the fields in `{...}` and `T(...)`, and none for variants in patterns
- [x] No formatter. It works like `gofmt`: no options, and long lines stay long

#### Library

**Decided (2026-12-24): types prevent mistakes in using it.** Before, a file opened for reading could be written, `sleep(500)` could be
meant as milliseconds, and `writeFile(text, path)` compiled.

- [x] `Path`, `Duration` and `Instant`, and `Reader` and `Writer` instead of one type for files
- [x] Modules that have to be imported, such as `std.random`. Every program checks what needs no import, so that part should not grow much
- [x] `std.random`: a generator that moves, so that it does not give the same numbers twice unnoticed. `random.share` does, on purpose
- [x] `std.process`: programs with a list of arguments, and never a shell. One that is not run is an error (`MustUse`)
- [x] `std.json`: reads into types. Numbers keep their digits, and a key that is there twice is an error
- [x] `std.toml`, which was `examples/toml` before. It has the errors of `std.json`, and the dates of `std.date`
- [x] `std.cli`: a function asks for the options, so it is also what the help is made from. Its result cannot be used if something is wrong
- [x] `std.date`: a `Date` and a `Moment` are different, and nothing goes from one to the other without a `Zone`
- [x] `std.math`: plain functions. Types for angles were decided against (2026-12-24), since they would be in the way more than they help
- [ ] Named time zones, such as that of another city. They need the data of the system
- [x] `std.files`, `std.encoding`, `std.hash` and `std.csv`. Modules of the library can have C files now. `copyFile` and `moveFile` do not replace anything,
  since that loses data without a word. `removeTree` refuses an empty path, `/`, `.` and `..`, which are almost always a mistake
- [x] `std.net`, `std.tls`, `std.url`, `std.http` and `std.server`. TLS is Mbed TLS, which is downloaded and becomes a part of the program, as in Go and Rust.
  The OpenSSL of the system would get its updates, but has to be installed with its headers, and does not work when compiling for another system.
  An answer such as 404 is an error, because it is easily forgotten to look at the status
- [x] `std.regex` in the way of Rust: all ways through a pattern go on at the same time. Reading patterns is written in End. The search was too, but
  is in C now, which is 150 times faster. 160,000 random patterns were compared with the `regex` crate of Rust
- [x] `std.compress` with zlib, and zip archives in End
- [x] Connections are used again with a `Client`. It looks if one is still there before it is used, and only asks again for what can be done twice.
  Nothing hidden: `get` alone has a connection of its own. Answers can be sent and read bit by bit
- [x] HTTP/2 for `Client` and `std.https`, and WebSockets on both sides (2026-12-26). The rules are written in End and not in C, because they read what strangers send. Compared with
  the implementations of Python, Node, curl and Chrome. The headers that are sent are not remembered by the other side, since their size could tell secrets
- [x] `examples/site`, a program that uses most of the library at once (2026-12-26). It showed what was missing: functions with a name that ask for less than they
  get, `orPanic`, `gatherAll`, `Path.relativeTo`, an order for `Option`, and arms in brackets that belonged to the wrong `match`
- [x] **Decided (2026-12-27):** a `ref` of a record stays a `ref`, also if the record is always copied. Making them the same type would work, and compiled programs do not
  know the difference. But then `ref P` would not mean what it says, and it would depend on what is in the record. Instead, `ps.first().shared()` and
  `ps.items().shared()` make shares, and the messages say so. Texts, numbers and tuples of what is always copied have no fields to change, so they need no `ref`
- [x] **Decided (2026-12-28): where a `ref` is written, there is one.** It is something that somebody has chosen, so nothing turns it into a copy. That was not so for a type that is always copied: `let b = f(a)` was a copy if
  `f` gives a `ref[x] C`, and an `Option[ref C]` did not keep `a` as it was if it came from a parameter. Now the type of such a call is `ref C`, the arguments that it can come from are borrowed, and a function cannot give a `ref`
  of its own variable. The type of such a function as a value is `(C) -> ref C`. Before, `let h = f` forgot the `ref`, so `h(x)` and `v.map(f)` made shares without a word, also of a `Random`.
  Nothing in the library or the examples had to change. A `ref String` is still a `String`, and so for all built-in types, since nobody can mistake a copy for a reference there
- [x] **Decided (2026-12-28): `ref` stays**, although compiled programs do not know it, and it is not needed for the safety of memory. Without it, `let it = v.items()` and then `v[i] = 0` copies all of `v`, and nothing says so:
  1,000 of these take 290 ms with a million numbers. With it, that is an error, and whoever wants the copy writes `.share`. An experiment on the branch `claude/ref-experiment` has the library and most examples work without it,
  which says nothing about this, because all of them were written with these errors
- [x] `examples/backup`, a program that is mostly about what can go wrong (2026-12-27). It showed what was missing: a name for several types in a pattern, functions in
  variables that ask for less, names of errors that `std.http` did not pass on, `Cli.eachParsed` and `Cli.problem`, and `Moment.earlier`
- [x] `if let`, `let ... else` and `while let`, with several conditions (2026-12-27). In the examples, 42 of 217 `match` had an arm that did nothing. **Decided:** without an `else`, they
  cannot ignore a value of a type with `MustUse`. So the rule is not about `Result`, and `.ok()` and `.err()` already say what does not matter. An exception for
  an ignored `()`, as in `if let Err(e) = save()`, would make it depend on the type of the value if a caller compiles. It could still be added later
- [x] `break`, `break x` and `continue` (2026-12-27). **Decided:** a loop that can end by itself only has a value with an `else`, like an `if`, and is not an `Option`
  without a word. `break` is `break ()`, and does not lead to the `else`, so that a loop that was stopped does not look like one that was not. The `else` belongs to what is
  at the start of the line, and not to the closest loop with a `break`, since adding one would then change what an `else` is for. No labels: that is what `return` is for
- [x] `std.files` can read where a link leads, and read and change permissions and times (2026-12-27)
- [x] `std.cycles` (2026-12-27). **Decided:** data with an identity is in a `Mutex`, and everything else is a value. So values that refer to each other are in a `Pool`, which is
  written in End, and `Weak` is only for a `Mutex`. If other values had one, a count of one would not mean a single owner any more, which all changes in place rely on. Not
  chosen: a collector for cycles, since a `Cleanup` would run at any time, and a second kind of `Mutex` for one thread, since then not every value could be sent to others
  - Ids are numbers that are unique in the whole program. With a position and how often it was used, two copies of a pool would give out the same ones
  - A variable with a `Mutex` keeps it until the end of its block now. After its last use, `Weak.of(m).get()` would have been `None` at once. As for a `Cleanup`, that is not so in
    generic functions that do not know the type
  - `merge` takes over another pool, so tasks can make parts of a graph. For what both have, since one started as a share of the other, the pool keeps its own, and
    gives the ids. Stopping would be in the way of tasks that all start from the same pool
  - `pool.mut.at(id).name = "a"` is an error, since only variables and fields can be changed. It needs a `let` first
  - What is missing: a list of everything that was not released at the end, to find cycles, and a `Weak` for channels and handles of C
- [x] `std.log` (2027-01-02): levels, named fields, and one line for each entry. **Decided:** a log is a value that functions get, and there is none that all modules share without a word, since nobody would see who writes where. A program that wants
  one has a `lazy` constant. Dependencies should not write to anything that they did not get
  - It is only a level and a function, so `with`, `also` and `Log.to` are a few lines each, and a log can be copied
  - Fields are texts (`ToString`), so everything that can be printed can be one. With `ToJson`, numbers would stay numbers in a JSON, but paths, durations and most errors could not be there. So there is no JSON built in. `Log.to` can write it, with texts as values
  - A file is opened for each line. That needs no `flush`, which a `Writer` does not have, loses nothing if the program is killed, and lets `logrotate` move the file away
  - `log.info("started")` was not possible, as `**fields` needed at least one. Now it can be a record without fields, as `*values` could be a `()` before
  - Missing: fields keep the order of the alphabet and not that of the call, the place in the program that wrote an entry, and a limit for the size of a file
- [ ] Not there yet: only a part of a file, requests to a server bit by bit, compressed messages of WebSockets, HTTP/3, and names with other letters in URLs
- [ ] `getaddrinfo` cannot be given a limit, so looking up a name can take longer than `within` says
- Not planned: a type for a `Vec` that is not empty, since `first()` gives an `Option`, and types for positions in texts, which would be
  in the way of every small parser

#### Found while writing `examples/runner`

- [x] A bound such as `{message: String}` did not accept an `A | B`, although that has the field
- [x] Nothing said which file an error was about: `context`
- [x] Settings that can be missing took four lines each: `optional` and `listOf`
- [x] `output` of a program showed its warnings, whoever they came from: `capture`
- [x] Options could only be texts and numbers, and nothing suggested a name that looks alike
- [x] `let copy = list.share` could not be changed. `let copy: given Vec[String] = list.share` could, although both are copies. Now
  `x.share` is owned, like the result of a function. So passing it to several functions that keep it needs `.share` or `.give`. `x.share.give` is the same as `x.share`
- [x] `def f(x: mut T) -> () = x.n = 1` had to be on two lines, but `fn(x) => x.n = 1` did not
- [x] `examples/shop.end` is about structural types. Asking for fields worked well, but making a record with one more field meant copying every
  field by hand. Now there is `{**order, price}`, also in calls, as in Python. `*` for tuples would only be a shorter `let`, unless functions
  could take any number of arguments, which is a large change
- [x] There was no pattern for fields, such as `let {name, city} = customer`. In 7,700 lines, there were only 13 places for one, but 121 that said
  `name = name` to make a value or call a function. So `{name, city}` now does both. It is not for calls, where `f(name)` goes by position

#### C libraries

Decided on 2026-12-26, and built:

- **C stays in `.c` files, and End gets no pointers.** The other way is that of Rust, with pointers and `unsafe` blocks. It saves the few lines of C
  for each function, but makes the language larger for everybody, and whoever writes the block has to know the rules of both sides. With a
  C file, `clang` checks one side against the real header of the library, and the End compiler the other one
- **Packages use the source**, which they have themselves, or download with a checksum. SQLite was in the repository of this compiler first, which made it
  2.4 MB larger for one example. A git dependency would not do: the repository of SQLite only has the finished `sqlite3.c` after running scripts.
  An intermediate product such as LLVM bitcode is already decided for one system (sizes, `#ifdef`), cannot be read by an
  older `clang`, and was not smaller for SQLite: 2.7 MB, and 2.4 MB for the compressed source. It saved 8 of 26 seconds, once
- **Handles have a lock**, because every value can be sent to other threads, and most C libraries do not expect that. It costs little if nobody waits
- [x] C can call functions that are lent to it until its own function is done. The permission says it: without a word, C only borrows them
- [x] Functions that C keeps, as `f: given (i32) -> ()`. The type already says that such a function changes nothing outside, so C can call it from
  any thread. They were tried with GTK. As feared, a button whose function closes its window was never released: the window remembers
  which widget had the focus, also after it was closed. So the package takes windows apart when they are closed
- [x] `examples/gui` shows real windows with that, through `examples/gui_gtk`. The app did not have to change
- [ ] C++, whose functions have no plain names, and which has exceptions
- [x] Windows, with MinGW (2026-12-26). Its headers have `pthread`, everything needed is one download, and most C libraries can be compiled with it. A separate
  file has all of Windows, so Visual Studio could be added later
- [ ] Libraries for Windows that are only there for Visual Studio

#### Messages

- [x] Every stage was read as somebody who is new to the language would (2026-12-24): what is wrong, exactly where, and what to write.
  Names that look alike are suggested, and the syntax of other languages is recognized. `ariadne` is at 0.6
- `chumsky` is not coming back for that. Good messages came from knowing what was expected and found, which the parser does anyway
- [x] Notes can show places in other files: the parameter, field, variant or trait that a mistake is about (2026-12-24)
- [x] If a type lacks a trait or field that a type parameter needs, they show the function or type that asks for it
- [ ] They cannot show the library, which is no file. Only its name is mentioned

#### Tests

- `def test "..."` is a definition like `def type` and `def trait`, so it needs no attributes or naming rules.
- Each test has its own process. That costs about a millisecond, and nothing has to be caught: a stop, a deadlock and a full stack
  are all just programs that end.
- Builds are not optimized unless `--release` is given. They take a quarter of the time, and most programs are about half as fast.
- [ ] A test that never ends is not stopped

#### Pages about a program

`dacapo doc`, all open to change:

- **Ordinary comments are the documentation**, as the library and the examples already had them, and editors show them. So there is no `##` or `"""`.
  A comment that is only for whoever works on the code belongs into the body, or needs an empty line after it.
- **Signatures are shown as they are written**, since all types at a boundary are. Only bodies and private fields are left out.
- **A library is what its `mod.end` exports**, on a single page. Where something is defined inside of it does not matter to others.
- Pages need no script and no other files, so they can be opened, sent and put on any server.
- [ ] Names from the library or a dependency have no links, because there is no place yet where its pages are
- [ ] No search, other than that of the browser
- [ ] The code in comments is not checked

#### Packages

How they work is in `CLAUDE.md`. What was decided, all open to change:

- **The highest version that anyone asks for**, as in Go. Cargo looks for the newest that fits, which needs a search, and a lock file
  to say what it found. Here the files say it. The lock file only makes sure that a version is still the same. It also has what
  was asked for, to tell without a network if it still fits.
- **One version of each package in a program.** Names are strict, so a `Value` of 1.x would not be one of 2.x.
- **Only what `mod.end` exports** can be imported by others. So everything else can change without a new major version.
- The names of packages have to be different within a program, since they are in the names of compiled functions.
- Modules of a dependency are compiled like all others, in parallel, and come from the same cache.

Not there yet:

- [ ] A package has to be at the top of its repository
- [ ] No way to replace a dependency by a folder while working on both, other than changing `dacapo.toml` in all that use it
- [ ] Modules of a dependency are checked and compiled also if nothing uses them

#### Interfaces: `examples/gui` and `examples/todo`

A pattern that the language should support well: views that are described once, and a tree that stays and updates itself. How
the example does it, all open to change:

- A function that changes a variable cannot be stored, so a button cannot change a local variable. A `State[T]` is a handle
  like a `Mutex` instead. Copies mean the same one, so functions that use it can be stored, and other threads can change it.
- A view is made once. Its live parts are functions, and reading a state in one of them is remembered. So a change only
  computes the parts that read it, and there is no comparison of whole trees as in React.
- A list compares its items, which takes time for each of them, but only changed rows are computed. Rows keep their nodes and
  their own state as long as their key is there.
- A `Binding[T]` is two functions, one to read and one to change. So it can be for a part of a state, and a view does not need
  to know of what. The one for changes takes a function `(mut T) -> ()`, so nothing outside can keep a reference.

What got in the way:

- [x] A signature could not go on with `for T: type` on the next line
- [x] `map.mut.at(key, []).mut.push(x)` was an error, and only worked without the second `.mut`
- [x] What a generic function gives counted as borrowed from all of its arguments
- [x] The result of a function value counts as borrowed from everything that it captured, if there is a function in it. So
      `items.map(fn(item) => Row(make = ...))` does not work if the outer function also uses something that changes
- [x] The first arm of a `match` decides its type. If that is a `ref`, the others have to be as well, or it needs an annotation
- [x] A function without a result cannot end with a call that has one. It needs a `()` after that, or `let _ =`
- [x] No timers, and no way to wait for some time
- [x] `pop` of a list with functions counted as borrowed from the list, so it could not be changed while the result was used
- [x] A copy of what `first()` or `get(key)` gives still did, if there is a function in it. Now a loan tells if it is a reference, or can be used by
      a function in the value. A copy only keeps the second kind
- [x] A function that changes something with functions in it counted as if it put everything that it uses in there

How windows work: `Screen.refresh()` gives a list of changes, such as `Show(id, look)`, and `examples/gui_gtk` keeps a widget for each part. The first
idea was a trait for toolkits, but values are simpler: nothing is generic, and a test can apply them without any window. A state can change on any
thread. It then only wakes up the thread of the window, which has the screen as an ordinary variable, so no lock is needed.

How timers work, all open to change:

- They give a `Cleanup` and not a number or a type of their own. Whoever needs a timer keeps it, and it stops with them. A view
  can keep one with `keep(every(...), view)`, so there is nothing to forget when it is removed.
- Not keeping a `Cleanup` is an error, since the timer would stop at once. `let _ = ...` stops it at once as well.
- The time is between the starts of two calls, and delays do not add up. If a call takes longer, the ones in between are left out.

#### Errors

**Decided (2026-12-23):** functions return a `Result`, as in Rust. Structural types combine the errors of several functions, in
two ways. `{message: String}` is what they have in common, and `NotFound | BadNumber` is one of them.

- `|` works for all types, since a `Result` is a type like any other. An enum is for cases that belong together, and `|` is
  for types that exist already, often in other modules.
- At first only types with a name can be in it, and built-in ones. With `{a: i32} | {b: i32}`, a value could be both.
- Nothing becomes `A | B` by itself. It has to be written, or a mistake would be found far away from where it is.

How `A | B` works, all open to change:

- A name for one, such as `def type LoadError = NotFound | BadNumber`, is not a new type, unlike other definitions. Otherwise, a
  `NotFound` would not be a `LoadError`, and two modules could not combine their errors without knowing of each other.
- Each type can only be in it once, whatever its arguments are. `Vec[i32] | Vec[u8]` could not be told apart in a pattern.
- If a value has several names, the nearest one counts. An `Employee` in a `Person | String` is a `Person`.
- It implements a trait if all of its types do. Containing types do not get that, but an `A | B` does not contain an `A`, it is
  one. Methods with two values of the type, such as `equals`, are left out: the values could have different types.
- With `E | Timeout` in generic code, `E` can be every type. If it is a `Timeout`, both are the same, as in a set. A way to
  keep them apart would be an enum such as `| Failed(E) | TimedOut`.
- A call can lead to an `Option[i32] | Option[String]`, which cannot be written. It can be passed on and printed, but no
  pattern can take it apart.

How the errors of the library work, all open to change:

- `NotFound`, `NoPermission`, `NotText` and `IoError` each have a `path` and a `message`. The path is in the message as well, so
  that `?` in `main` prints something useful.
- Signatures only list what can happen: `writeFile` does not fail with `NotText`, and `close` not with `NotFound`.
- `FileError` is for all of them, so that functions that do several things with files have one name to write.
- The runtime gives a number, from `errno`, and the library makes the types. So the runtime knows no types.

How `?` works, all open to change:

- It converts the error as an argument would be. There is no trait for conversions, as `From` in Rust. `mapErr` is for those.
- Passing on a `Result` converts it as well, as an exception to the rule that type arguments do not. Otherwise, every function
  that only calls `writeFile` would have to say `Ok(writeFile(path, text)?)` if it promises a `FileError`.
- It does not turn an `Option` into a `Result` or back, since that would invent or lose an error.
- Ignoring a `Result` is an error and not a warning, because the compiler has no warnings. An `Option` can be ignored, as in
  `v.mut.pop()`.

How private fields work, all open to change:

- **Decided (2026-12-23):** fields are visible unless they are marked with `private`, each for itself.
- For other modules, a type does not have its private fields at all. So a function that asks for `{balance: i64}` does not
  accept an `Account` there. Otherwise, structural types would be a way around it.
- They can also not make values of the type, because they could not fill in all fields. That is what makes a function like
  `Account.new` the only way, so whatever it promises is true for every value.
- Private means private to the module, not to the type or its methods.
- There is no way to let other modules read a field but not change it, except for a method that borrows it.

How sizes work, all open to change:

- `N: size` is a type parameter, so it is found out like a type: from arguments, the expected type, or written as
  `f[3]()`. Each size gets its own version of a function, as each type does. That makes matrix multiplication as fast
  as in C, but a program that uses many sizes gets larger.
- `Array[T, N]` was added with it, because only something that has a size makes checking one useful. A literal is a
  `Vec` unless an `Array` is expected.
- Sizes are computed with `+` and `*`, and compared as sums of products (2026-12-26). There is no `-`: `Array[T, N - 1]` would need a proof that `N` is
  not 0, or an error that only shows up in the program that calls the function. `rest: Array[T, N + 1] -> Array[T, N]` says the same without that
- **Decided (2026-12-30): a constant can be a size,** as in `Array[i32, width]`. The type has the number, and so the constant is only a name for it. That includes constants that need
  functions, such as `def width: i32 = names.len()`. Signatures are resolved without these first, then the constants are computed, and signatures are resolved once more.
- What computes a size cannot have a type whose size has to be computed too. So there is no loop, and the cost has a limit. The value of the other constant can be used, which is nearly
  always enough. All sizes are computed again in the end, because an implementation for a type with an unknown size can hide a more general one
- A call in a type, such as `Array[T, padded(N)]`, is still not possible. With an unknown `N`, nobody could say if two of those are the same. So the body of a function only
  gets into a type through a constant, where everybody can see that. `+` and `*` are enough to put arrays and matrices together, as in `examples/matrix.end`
- What it costs: nothing for programs without such constants, since the text says which names could be sizes. Otherwise, one more round for the signatures
- An `Array` can have at most 1 MB, because variables are on the stack. Assigning and capturing one copies it.

How `Map` works, all open to change:

- It keeps the order in which keys were added, so programs always print the same. Removing one puts the last one in
  its place, which keeps that fast.
- It is written in End, with a table of positions next to a `Vec` of keys and one of values. The compiler only knows
  `m[key]` and loops.
- `m[key]` stops the program if there is no such key, like an index of a `Vec`. `m.get(key)` gives an `Option`.
- Its fields are private, since changing the keys would break it. `m.keys()` and `m.values()` borrow them.
- `f64` cannot be a key, because it has values that do not equal themselves.
- Hashes are the same in every run, so who chooses the keys can make a map slow. A server should not rely on it yet.
- Counting numbers takes 1.8 times as long as with `std::unordered_map` in C++, and counting words 1.2 times.

How traits with several type parameters work, all open to change:

- `Iterate[i32] & Countdown` implements `Iterate` for `Countdown`. The arguments of the trait do not have to follow from
  the type, so `Multiply[f64, Vec2] & Vec2` and `Multiply[Vec2, f64] & Vec2` can exist together.
- Where only one implementation fits, it decides the unknown arguments. So adding a second one can make code
  ambiguous that was not before, which is then an error. Nothing silently changes its meaning.
- An iterator gives `Option[Item]`. An `Item` can be a `ref`, but the loop then counts as its owner: such values cannot
  be kept in a variable outside of the loop. `collect(...)` can do that.

How functions without a name work, all open to change:

- They have the same type as other functions, `(A) -> B`, so whatever takes one accepts both.
- Capturing is like `let`: copyable values are copied, and others borrowed. What is borrowed cannot be
  changed or moved while the function may still be called. Only the fields that are used are captured.
- A function value has a count of owners and keeps what it captured, so it can be returned or stored, also
  when it captured a `Vec` that belongs to the function that made it.
- It cannot move what it captured. Changing it is described below.
- Its parameters are borrowed, like those of every function that is called through a value.
- It cannot call itself, since its name is only known after it is made.
- One that captures nothing needs no memory. One that is only lent, to a `mut (A) -> B`, is on the stack (2027-01-01, see below). The others are one allocation each.

#### Constants while compiling

**Done (2026-12-29):** the compiler runs the code of each constant, and the value becomes data of the program.

**Decided (2026-12-30): what the compiler cannot compute is an error,** and `def lazy start: Instant = Instant.now()` leaves it to the program, when it first uses it.
At first, that happened without a word. But nobody could see which constants are free and which cost something, one could change from the first to the second
without anybody noticing, and a file was read wherever the program happened to be then. With this, `def x: T = ...` is a promise, so nothing else has to
force it. A `lazy` one is never computed by the compiler, and one that needs it has to be `lazy` too.

What that gives: tables such as `codes` in `std.hpack`, and regular expressions in constants, cost nothing when a program runs. A wrong pattern in one of those is an
error of the compiler. And it is a second opinion about `emit.rs`, which the proofs do not cover.

Not part of this: functions whose result is part of a type, and templates for traits. Constants as sizes came later, see above.
For templates, see "Code that the compiler writes" below.

**What runs is the last form (`src/mir`).** There, types are known, calls of traits are resolved, and conversions, copies
and releases are statements of their own. `run.rs` only reads it, so no rule and no proof has changed. It does not wait for `check.rs`, since everything that becomes a
program is checked anyway, and it cannot do harm: using what was released stops the compiler.

- The heap is a table of numbered objects that count their owners, as in `proof/Mir/Machine.lean`. `Rc` of Rust would count what is only borrowed
  too, and then `Unique` would copy a `Vec` for each `push`
- Values are trees, and no bytes. Offsets do not matter, and the system that the program is for makes no difference
- It has a stack of its own, so that a deep recursion cannot end the compiler

**What is possible:** a `builtin` works if `natives.rs` has it. A test makes sure that somebody has decided about each. Files, the clock, threads, `onRelease` and
`= c` are not possible, and so neither is a `Mutex`.

- `sin` and the like can round in another way than on the computer that runs the program. LLVM computes them while compiling too, if it sees the argument
- A function is data too, with what it has captured. The file of constants has a copy of its code if it has no name. A constant with one is never in other modules, since that
  code can say where it is in the file
- The value can have at most 4 MB
- The limits count statements and copies, and never measure time, or some programs would not compile on a slow computer. A constant that never ends
  takes 200 ms until the error
- **Decided (2026-12-29):** a `panic`, an overflow or a wrong index is an error of the compiler, at the place where it happens, with a note at the constant.
  That is also so if nothing uses the constant, so some programs do not compile any more. The other way was to leave such constants to the
  program, which hides a mistake that is known
- `dacapo check` and the language server find these errors too
- One that depends on itself is only an error if it really does, or if it is `lazy`. `if true: 1 else: b` in `a` never asks for `b`

**Where the value goes.** A module must not depend on bodies in other modules, and the value of a constant does: `def a: i32 = f()` changes with the body
of `f`. If it were in the object file of its module, a build after a change would use an old value.

- So constants have a file of their own, `-constants`, for the whole program, with a function for each. The modules only call that
- A constant that is only made of literals and arithmetic is put where it is used, since the texts of constants are never hidden (`Program::plain`)
- With optimizations, the same goes for small values that only depend on what all modules see: other constants, generic functions, and the library
  (`Computed::with_open`). Without that, LLVM could not see them, and a loop over a record of two numbers took more than twice as long. Now loops that read tables, records or computed numbers are 1.7 to 3.4 times as fast as
  when the program computed constants
- Data has a count of zero owners, like texts before. Whoever changes it copies it first

**Builds after a change.** The file of constants says which modules it has used, and is taken from the cache as long as these are the same (`link::Cache::constants`).
Bodies of modules that were not checked again are checked when a constant needs one (`Checked::body`). The plan was to check all of them then, but this is simpler and faster.

What it costs: nothing that could be measured for builds. Looking for mistakes took `dacapo check` 8 ms for `examples/site`, with its five regular expressions. It does not
free its memory any more before it ends, which saves 15.

**How it was tested**

- `dacapo run --interpret` runs a whole program in this way. All programs of `tests/run` that need nothing outside have to print the same as when they are compiled, and so do
  those of `tests/random.rs`
- `dacapo test --interpret` does the same with tests (2026-12-30): around 160 of the library and the examples, among them those of JSON, TOML, CSV, texts and maps
- `tests/run/builtins.end` calls the functions that are written twice, with many values. That showed that Rust can know a newer Unicode than the runtime, so
  `characters.rs` reads the tables of `unicode.c`
- `nothing_is_missed` in `src/changes.rs` also compares the file of constants

**Copies (2026-12-30).** Changing a `Vec` or box with other owners copies it, without a word. `--interpret --copies` lists these places, with how often and how many elements. A copy was not
needed if nobody looked at the other one before that was released. This is exact, but only for what ran: small inputs, and nothing with files, threads or C.

- In `tests/library`, there was nothing worth a change: 5 places with needless copies, 31 elements in all. Two are `median`, which copies a list that nobody else
  needs, one is the help of `std.cli`, and two are in the tests themselves. The most copies are from shuffling the same list 6,000 times, which needs them
- The examples that can run have one more, of 3 elements, for the same reason as `median`: a borrowed parameter that a caller could have given away
- [ ] The same for compiled programs would see the modules with large buffers, such as `std.http` and `std.compress`. Only worth it if a real program is slow

#### Code that the compiler writes

**Designed (2026-12-30), steps 1 to 5 are done.** Parts of a function can run in the compiler. That way, code can go through the fields of a type, the variants of an enum or any number of arguments, and
is written out for each of them.

```python
def trait ToJson for T: type = {toJson: (T) -> Json}

# The trait offers this to types with fields
def ToJson.toJson(self: T) -> Json for T: fields ToJson =
    let all: Vec[(String, Json)] = []
    const for field in T.fields:
        all.mut.push((field.name, field.of(self).toJson()))
    object(all)

def ToJson & Person         # and `Person` takes it
```

For a `Person` with a `name` and an `age`, that is the same as writing `all.mut.push(("name", self.name.toJson()))` and `all.mut.push(("age", self.age.toJson()))`.

**The compiler runs what says `const`**

| | |
|---|---|
| `const f(x)` | a value. It takes everything after it, so it often needs parentheses |
| `const:` and a block | the same, with several lines |
| `const let n = 0`, `const n = n + 1` | a variable of the compiler. The program only sees the values that it has |
| `const if c: ... else: ...` | only one branch becomes a part of the program |
| `const for x in list: ...` | the body becomes a part of the program once for each item |

- Every line says who runs it. `const` in front of a `for` or `if` is about its head. What is below is normal code, in which there can be `const` lines again
- They work in ordinary code too, as in `const for i in range(0, 4): step(i)`. `const` is a reserved word
- Normal lines can use variables of the compiler, and get the value as it is at that place in the text. `const` lines cannot use those of the program, since nobody knows them yet. The values have to be
  possible in a constant, with the same limits
- `continue`, `break` and `return` in a `const if` count for the compiler too: it does not get to the `const` lines after that. Otherwise, `const if x == 2: continue` would still count that round
- The compiler goes through the text once, from top to bottom. So a `const let` cannot change under a normal `if`, `match` or loop, or in a function without a name. `if x > 0: const n = n + 1` would always count, which nobody expects
- Both branches of a `const if` are checked, so a mistake in one does not wait for the first type that needs it. A `const` in the other branch is not computed
- `return`, `?`, `break` and `continue` in a `const for` work like in every loop. If all items have the same type, it does the same as a normal `for`
- What a `const` computes can depend on the type parameters whose parts it goes through (`T: fields X`), as the code is written once for each of these. It cannot depend on others
- A `panic` in a `const` is an error of the compiler, at the line that asks or the call. So `const if T.fields.len() > 8: const panic(...)` refuses some types

**What can be gone through**

- `T.fields` is a list of `Field[T]`, in the order of the definition, with a `name` and a `position`. `T.variants` is the same for enums. They are ordinary values, also as `Person.fields`, so
  `Person.fields.map(fn(field) => field.name)` can run in the program too
- In a `const for`, `field.of(x)` is the value of that field in `x`. That is only possible where the compiler knows the field
- The head can compute the list: `const for field in visible(T.fields)`, where `visible` is any function from a `Vec[Field[T]]` to another, or `T.fields.zip(columns)`
- A tuple can be in the head although only the program knows its values, since its length and types are known: `const for x in pair`. `a.zip(b)` and `a.enumerate()` of tuples make no tuple there, but only say
  what belongs together. If `a` and `b` can have different lengths, that is an error
- `const for field: F in T.fields` gives the type of the field a name, as in `F.sqlType()`

**The body is checked once.** The item has a type that nobody knows, except for what the bounds say. Another round has another type, so nothing of that type can leave the loop. In ordinary code
there are no bounds. The compiler collects what the body asks for, and looks for each item if it has that: "`tags` is a `Vec[Tag]`, which does not implement `ToString`". Zig checks the body for each
type instead. That needs fewer rules, but shows mistakes of a library to those who use it.

**Where several things can be, `const for` and `const if` can be too**

```python
match self:
    const for variant in T.variants:
        | variant(*values) => object([(variant.name, values.toJson())])     # `values` is a tuple

Ok(T(const for field in T.fields: field = read(part.get(field.name)?)?))    # all fields of a new value

(const for f in fs: spawn(f))                                               # a tuple with as many values
```

- If the variant is in a pattern twice, as in `match (a.ref, b.ref):` with `| (variant(*xs), variant(*ys)) => ...`, both are the same one. Only the compiler of the type knows what that covers, so a `| _` is needed
- In front of a `=`, the variable of such a loop means that field, and in a pattern or call, that variant. `variant(const for value in variant.values: ...)` makes a value, as in `if variant.name == name: return Ok(variant(...))`
- `| variant(*others)` can also be in a `match` inside of the arm, for the same variant of another value. That needs a `| _`
- All of `T.fields` or `T.variants` is complete. With a computed list, a `match` needs a `| _`, and a new value needs the other fields next to it. If it is still not complete, the error is at the line that asks

**Any number of values**

```python
def (Order & T).compare(a: T, b: T) -> i32 for T: tuple Order =         # done
    const for (x, y) in a.zip(b):
        let order = x.compare(y)
        if order != 0: return order
    0

add(*pair)                                                              # done

def printAll(*values: T) -> () for T: tuple ToString =                  # done
    const for x in values: print(x)
def json(**fields: T) -> Json for T: fields ToJson = ...                # done
```

- `T: tuple Order` is a type parameter for a whole tuple, whose values all have `Order`. It reads like `T: fields Order`, and needs no new kind of type parameter
- With `*values: T` as the last parameter, a function takes any number of arguments, which are a tuple in there. `**values: T` takes any number of arguments with names, which are a record. So `*` and `**` are for positions and
  names everywhere, for whoever calls a function and for the function itself: `printAll(*pair)` passes a tuple on, and `json(**person, active = true)` a record
- What is given to `**values` has no name as a type, so its fields have no order but that of the alphabet, also in a JSON. Keeping the order of the call would mean that `{a, b}` and `{b, a}` are different types
- `*names: String` is an error, since a `Vec[String]` does that. A function with such a parameter can only be a value where something says how many arguments it gets. Then `words.each(print)` is `words.each(fn(x) => print(x))`
- `print(a, b)` prints both, with a space between them, as in Python. For anything else, there is `join`
- It cannot give a tuple with *other* types than it got, such as `all(fn() => 1, fn() => "two")`, which would be an `(i32, String)`. A type parameter for several types can do that, as in
  `def all(*tasks: () -> Rs) -> (*Rs) for *Rs: type`. But it needs a `*` in types too, and most functions do not need it. So it is only for later, if something really needs it
- `(first, *others)` is possible if the types are known, but not in generic code. It would lead to recursion, and to lengths without an end

**What a trait offers**

> With `&`, a type has the trait. Without it, the trait only offers something to those who ask.

| | |
|---|---|
| `def (ToJson & Person).toJson(...)` | `Person` has it |
| `def (Order & T).compare(...) for T: tuple Order` | all tuples have it. They are nothing more than their values, and have no name to ask with |
| `def ToJson.toJson(...) for T: fields ToJson` | the trait offers it to types with fields. For several methods: `open ToJson for T: fields ToJson` |
| `def ToJson & Person` | `Person` takes what is offered |

- So D2 stays: no type with a name gets a trait from its parts without being told
- Bounds are those of every type parameter, and also `fields X` and `variants X`, for types with fields or variants that all have `X`. These belong to what comes right after them: `Named & fields ToJson`
  has `Named` itself, and `fields (ToJson & Equal)` is for two traits of the fields
- An offer can be for every type, as in `def Show.twice(self: T) -> String for T: type = self.show() + self.show()`. In an offer, `T` always has the trait itself, since only types that take it get there
- Methods that are written for the type come first, and the others are taken. If all of them are written, or there are two such lines, that is an error, since the line asks for nothing then
- If something is missing, the error is at the line that asks. The same goes for two offers that both fit. If the more special one won, adding a trait to a type could change what another trait does
- An offer sees the private fields that the module with the line sees. If one is hidden, that is an error
- An offer is in the module of the trait, like every implementation that is not for a type of its own module. Another format for many types needs another trait
- Nothing else is needed for settings, such as another name in JSON: a trait can have `jsonName: (Field[T]) -> String`, and offer `field.name`

What the library offers:

- `ToString`: `Person(name = Ada, age = 36)`, and variants like those of `Option`. `T.name` is the name of the type
- `Equal`, `Order` and `Hash`. `Order` goes by the order of the definition, also for variants
- `ToJson`: an object with all fields. A variant is `"Nothing"`, `{"Circle": 1.5}` or `{"Rect": [2, 3]}`, as in `serde` of Rust. An enum without values becomes a text, which is what most others expect.
  An object with a `kind` would need names for which every API has others
- `FromJson` and `FromToml`. They are two traits, because the documents have different values. In TOML, a key that means nothing is an error, or nobody notices a misspelled setting. In JSON it is not, since other programs add keys at any time. A type that needs it the other way
  writes its own function, with or without `part.only(...)`. A missing key is fine for an `Option`, and for a field with a default, see below

**What was tried**

There is a first version on the branch `claude/awesome-cori-shomi6`, with `def template`, `for field in T.fields`, `| each variant(values)`, and `const` in expressions. It showed:

- Checking a body once and writing it out for each item works. That has to happen with the typed tree. As a text, `x.label()` can mean something else once the type is known, since a method of the type comes before
  one of a trait
- Nothing changes in `src/mir`, its rules and proofs
- One implementation for all tuples instead of 32 makes every check 2.5 ms faster, and there is no limit of 8 values. What is written out is as fast as what the compiler wrote for `Equal`
- That version wrote everything out for each length of a tuple that is in the text of any module. This cannot work for all arguments, and what other modules contain must not matter
- `Facts::fields` is sorted by name, so the order of the definition has to be kept as well

What was considered instead:

- **Only what is built in,** such as `def Equal & T` today. Nothing to learn, but no own traits, and JSON would have to be built in too
- **`def template` and `each`,** as in the first version. Easy to read, but with many words for a single purpose, and `ToJson & T` says that every type has it. No building, and no functions with any number of arguments
- **Recursion** with `(A, *Rest)` and `{N: A, **Rest}`. This has the fewest new ideas. With nested pairs, it works today, also for building values and `all`, and is as fast. But every trait needs two implementations, and
  often a helper. It is harder to read, mistakes are about a `Rest` that nobody wrote, and the rest of a type would have to remember its order. **If `const for` needs too many rules, or makes compiling slow, this is the
  other way**
- **`for x in *a`** without a word for it. Short, but it looks like a normal loop and is none. What the head can use would surprise everybody
- **Syntax trees as values,** with quotes. `const for` is a short form for a program that puts these together. They can do the most, and are the hardest to read and explain: names have to mean what they
  meant where they were written, and no variable can leave its place. They can still come, for example to make a function from a regular expression
- **Macros that make definitions.** Names have to be known before anybody looks at a body, modules are checked independently, and renaming and `dacapo doc` have to see everything

**In the compiler**

- **Tuples whose length is in the text** are written out while a body is checked, once for each value. All types are known there, so there is nothing that has to be collected and looked up later. This is different from
  the design above, and the errors are the same: they say which type it is, and in which round
- **Lists** are not written out at all. All items have the same type, so it is a loop over a constant, and a `const` that uses the item is a constant with a value for each round. Nobody can see the difference, but what a module
  is compiled to never depends on a body in another one, and nothing has to be remembered for that. A list of fields can work in the same way: each round chooses what is written for the field with this position
- Something that is slow to compute after the `in` is computed again for each `const` in the body that uses the item. Nothing needs that so far, and it could be avoided
- **What a type takes from a trait** is written out in the typed tree when that type is checked. All fields are known then, also for a type with type parameters. It is as fast as the same code written by hand. A `==` of
  a built-in type had to become a direct comparison for that, as small functions of the library cannot be inlined into programs
- A `const` cannot depend on a type parameter yet. So a type with some, such as `Pair[A, B]`, cannot take an offer that goes through a computed list of fields, since the type of such a list contains `Pair[A, B]`. Those
  that only use names are fine. Constants for each version of a generic function would solve this
- The prefix `type of` in a name marks the type of a field in messages, as in "`type of field` does not implement `ToString`. Write `for T: fields (Show & ToString)`"
- **All tuples:** the body is checked once and stays as it is. When code generation needs it for three values, it writes the typed tree out for three type parameters, finds out again who owns what, and lowers that. Each
  length is there once in a program, and nothing has to know before which ones there are. Everything that needs the graph of a function goes through one place (`Program::of_shape`), so a `const` for each version of a generic
  function could be made there too
- Where types are only known later (`T: tuple X`), `const for` and `const if` stay in the typed tree of a body, which is checked once. Code generation writes them out when somebody needs the function for certain types. There, the compiler can already run code
- `dacapo check` writes out everything that a line asks for, all calls with any number of arguments, and all `const` in ordinary code, since only that finds some of the mistakes
- Who owns what is checked for the body as it is written, for the errors, and found out again for what is written out, where each field is a place of its own
- Only something whose type contains the length, such as a tuple made from a list, would depend on what a `const` in a head computes, and so on bodies in other modules. That is like a size (`Hidden::sizes`)
- A `const` without a name becomes a constant like any other, in `-constants`, named after the function that it is in

**Steps.** After each, everything works, and there is only one way to do things

- [x] 1. `const` in expressions, and `const:`. Taken over from the first version. It cannot depend on any type parameter yet. That comes with `const for`
- [ ] 2. `const for` between statements, over tuples, `T.fields` and lists of values, also in ordinary code, and what a trait offers. Test: `Equal` without `derived_equals`, and one implementation of `Order` for all tuples
  - [x] Tuples and lists, in ordinary code
  - [x] What a trait offers, and `T.fields`
  - [x] All tuples at once, with `for T: tuple Order` in implementations. This makes the function for each length in code generation, and the plan holds
  - [x] `f(*pair)`
- [x] 3. `const let` and `const if`. The program has an `if` with a constant, as what a module is compiled to must not depend on bodies in other modules. Nobody can see the difference, but the other branch is still there. In a loop over any tuple, a
  `const let` cannot change yet
- [ ] 4. `const for` in brackets, calls and a `match`, `T.variants`, and building. Test: `ToJson` and `FromJson`, with `examples/backup` and `examples/settings`
  - [x] `const for` in a `match`, and `T.variants`. The library offers all of its traits to enums, and the compiler writes no `Equal` any more. Comparing enums became 5 % slower
  - [x] Building a record, variant or tuple from its parts, with `FromJson` and `FromToml`. `variant.values` and `T.values` are what is gone through, since these have no names. An argument with a `const for` can be in every call,
    if the type is known
  - [x] `const for` in all brackets. `*pair` and `**order` are short forms of it: `const for x in pair: x`, and a loop over the fields that are needed there. That is all that `**` adds, and the loop cannot say it, because only the function that is
    called knows what it needs. All three are the same code in the compiler. A list can go through any number of values, since all elements have the same type
- [x] 5. Any number of arguments: `*values: T` with `for T: tuple X`, and `**values: T` with `for T: fields X`
- [ ] 6. Only if something needs it: `*Rs`, for functions that give a tuple of other types. Test: `all`

**Open**

- Changing or moving each part, as in `const for x in a.mut` and `a.give`. The first version only reads and shares
- `def Equal & Order & Hash & Date` for several traits at once. It is an error today, so it is free
- How long it takes. Every such loop runs a small program in the compiler, and comparing tuples is common

#### Defaults

**Decided (2026-12-31).** Fields and parameters can say what they are if nobody gives them a value. It means the same for both: whoever makes a value or calls a function can leave it out.

```python
def type Server without copy = {host: String, port: u16 = 80, tags: Vec[String] = []}     # done
def FromToml & Server                                                                     # a missing `port` is 80
let server = Server(host = "a")

def join(words: Vec[String], sep: String = ", ") -> String = ...                          # done
```

- The compiler computes them, once, like every constant. So a wrong one is an error where it is written, and nobody can change one for others, as with a list in Python. It also means that one cannot use another field
  or parameter, or the time. For that, there is `Option` and `or`
- They are not part of a type. `{port: u16}` means the same everywhere, and only a type with a name can have defaults
- A type takes those of the types that it is made from, and the nearest one decides. If two are equally near, that is an error, unless the type has one of its own
- The danger is a value that is left out by mistake. `**x` is where nobody would see it: with `for T: {price: i64}`, `x` can have a `count` that this function does not know about, and `Priced(**x)` would silently use the
  default. So that is an error: `count` has to be in the bound, or written. If the type is known, there is nothing hidden
- After adding a field with a default, the compiler does not show the places that should set it. That is the price, and only for fields where somebody wrote one
- In something that a trait offers, `field.default` is an `Option`, with the type of the field. A `const` cannot use it, since a value for all fields has one type, but there is `field.hasDefault`
- In JSON, `null` is not a missing key, and so never means the default

- With `lazy` in front, the program computes it once, when it first uses it, like `def lazy`. A default with a type parameter needs that, as in `lazy items: Vec[T] = []`, because the compiler does not know the type. Each type has a value
  of its own then

**In the compiler,** each default is a constant that no name leads to (`Server.port default`). A `lazy` one with type parameters is a function without parameters, and what it gives is stored for each instance. Several modules can have the same
instance, and share the value.

What was considered for type parameters:

- **Computing them each time,** without a word for it. That was the first version, and `([], Instant.now())` was another value each time, only because there was a `T` in the type
- **Checking them once** with `()` for `T`, since without a bound nothing can depend on it. Nobody would have to write `lazy`, but it needs a rule for bounds, and is hard to explain
- **Every default as an expression that each call computes,** as in Kotlin. One rule, but defaults would not be constants any more, and mistakes in them would be found late

**For parameters:**

- Those with a default come after the others. A `mut` parameter cannot have one, and a method of a trait neither: generic code would see that of the trait, and all others that of the implementation
- With `*values`, they come before it, and only a name can give them something, as in `words(1, 2, sep = "; ")`. Otherwise, the `1` would be the `sep`
- `rows.map(total)` works if `total` has more parameters, which all have defaults. A function type never has any
- The error for `**x` is the same

**Steps**

- [x] 1. Defaults for fields, `field.default` and `field.hasDefault`, and `FromJson` and `FromToml`
- [x] 2. Defaults for parameters
- [x] 3. The library uses them, instead of 13 functions such as `connectWithin` and `startServerWith`, which only existed to change a usual value. Limits are in the signatures now. Methods such as `request.within(limit)` stay, so that
  there is one way to say it, and so does everything that does something else, such as `copyOver`. The `args` of `command` have no default, because `command("rm -r a")` would not be an error any more. `examples/runner` and `examples/site` read their settings into types with defaults

#### Values in texts

**Decided (2026-12-31): a text with an `f` in front has values in it.** All of it is built.

```python
print(f"{all.len()} links, {bad} lead nowhere")
print(f"{name:<20}{count:>9} sales{cents:>16} EUR")          # columns
print(f"{price:.2} EUR on {year:04}-{month:02}-{day:02}")
```

It is needed all the time: around 250 lines in the library and the examples have a `" + x + "`. `padded` was written three times, before there
were methods for that.

**What is in the braces**

- Any expression, also with texts in it, as in `f"{ages["Ada"]}"`. It is the same code as elsewhere: `?` and `const` work, a value is only borrowed, and mistakes are shown at their place in the text
- It needs `ToString`, and `x` means what `print(x)` shows. A `String` is taken as it is. Each value becomes a text before the next one is looked at, from left to right, so `f"{v.len()} {v.mut.pop()}"` is fine
- `{{` and `}}` are braces, as in Python and Rust. A `}` alone and an empty `{}` are errors. All escapes such as `\n` work outside of the braces
- The result is an ordinary `String`. There is no type for a text that is not finished
- It ends in its line, like every text, so there can be no block or comment in the braces
- The first `:` that is not in brackets of its own starts the format. So an `if` or `match` needs parentheses: `f"{n} file{(if n == 1: "" else: "s")}"`. The error for a format that makes no sense says so
- It cannot be a pattern, the name of a test, or anywhere else where the text has to be known. In a `const`, it is fine

Without the `f`, nothing changes. Many texts have braces that mean something else, such as `"/users/{name}"` for `routes`, JSON and CSS. So a forgotten `f` is no error, and shows in what the program prints.

**Formats**

Each is short for a method, which can also be used without an `f`:

| Format | Method | Example |
|---|---|---|
| `{x:<8}`, `{x:>8}` | `x.toString().padEnd(8)`, `padStart(8)` | `"Ada     "`, `"     Ada"` |
| `{x:.2}` | `x.toFixed(2)`, for `f32` and `f64` | `"3.14"` |
| `{x:02}` | `x.toDigits(2)`, for whole numbers | `"07"`, `"-07"` |
| `{x:>8.2}` | `x.toFixed(2).padStart(8)` | `"    3.14"` |

- That is all of it. `padStart` and `padEnd` have a second parameter `fill: char = ' '`. A width that is computed is not in the format: `f"{cell.padEnd(width)}"`. `examples/runner` needs that for its columns
- `{x:8}` is an error. In Python, it puts numbers to the right and texts to the left, which nobody could say for a `T`
- A width counts what people see as characters (`graphemes()`), and never cuts anything off. In a terminal, `中` still takes two columns, see "Texts"
- `toDigits` counts only digits, so a `-` comes in addition. In Python, it is a part of the width. For dates and times, the digits are what matters
- `toFixed` rounds the number that is really there, to the nearest one, and to an even digit if both are equally near: `2.675` is a little less than that, and becomes `2.67`. `-0.001` becomes `0.00`, without a `-`.
  `inf` and `nan` stay as they are. There is always a `.` and never a comma, whatever the language of the computer is
- A `.2` for a whole number is an error, and not `3.00`. Often it is an amount in cents, which would be wrong by a factor of 100
- Formats are checked while compiling. For a type parameter, only a width is possible

**In the compiler**

- The lexer gives a token for each piece of text and each format, and ordinary ones for what is in the braces, with their places. So names in there are found, renamed and completed like all others. In the braces, lines and
  blocks are off, as in brackets. The lexer has to remember the brackets for each text, since there can be another `f"..."` in the braces
- The parser makes one expression with all pieces. `body.rs` checks each value against `ToString`, and writes the calls into the typed tree. It calls the methods of the library directly, so a program with a `toFixed` of its own changes nothing.
  Nothing after that knows about it: not the borrow checker, `lower.rs`, the last form or the proofs
- The pieces go through `joined`, which allocates the result once. `a + b + c` copies the `a` for each `+`. But it needs a `Vec`, which may cost more for two or three pieces, so measure both, and take `+` for few pieces if that is faster
- `toFixed` has a `builtin`, `fixedText`. It is written twice, in `runtime.c` and `numbers.rs`, and both round the same. The other methods are written in End
- `format.rs` must not touch the pieces of text, but gives the code in the braces its usual spaces. The two grammars in `editors` need rules for it, and `doc.rs` colors
- `hints.rs` and `Parser::advice` can know what others write: `$"..."`, `s"..."`, `${x}`, and `{x:.2f}` or `{x:>8s}` with a letter at the end

**What was considered**

- **Every text has values in it,** as in Kotlin and Swift. Nobody could forget the `f`, but all braces in texts would need a second one, and programs that work today would change
- **Only methods, and no formats:** `f"{price.toFixed(2)}"`. There would be nothing to learn, and an `if` would need no parentheses. But columns and amounts are what formats are for, and `:.2` is what people know from Python and Rust.
  If the four formats turn out to be too much, they can be left out, as step 3 is separate
- **All formats of Python,** with `^`, `+`, `,`, `e`, `x`, `%` and others. Few people know them all, and each can be a method if a program needs it
- **A trait for formats,** as in Rust, so that a type can have its own. A method with a name says more, such as `moment.text(Local)`
- **`{x=}`** for `x = 3`. It is good for looking for mistakes, and could be added later

**Open**

- `f"select * from notes where name = '{name}'"` is easier to write than before, and as wrong as with `+`. `examples/sqlite` takes values separately, but cannot refuse such a text. A function could ask for a text that is known while
  compiling, which would need a type for that. The same goes for HTML and `escapeHtml`
- An `Option` in braces shows `Some(3)`, as `print` does. That is rarely what somebody wants in a sentence, but an error would make `ToString` mean two things

**Other texts, decided (2026-12-31):** `"""` is for several lines, and an `r` in front for texts without escapes, as in Python.

- Both go together with `f`: `f"""..."""`, `rf"..."` and `rf"""..."""`. There is only the order `rf`, and no `fr`, so that all texts look the same
- In `r"\d+"`, a `\` is a `\`. So it cannot have a `"` in it, but `r"""..."""` can. In `rf"..."`, `{{` is still a brace
- The indentation of the last `"""` is left out of all lines, as in Swift. In Python, all spaces stay, so such texts either have too many or are not indented like the code around them. Without looking at the last line, as in Java, nobody could write a text
  that is indented as a whole
- A line that is indented less is an error, and so is a `"""` behind the last line. Both could mean two things
- The formatter moves all lines of a text by the same number of spaces as the line where it starts
- A value in braces ends in its line. With several lines, everything about blocks and columns would need rules inside of a text

With `f`, it made the lexer longer by more than a third, which is why everything about texts is in a file of its own. The largest part is the combination of values with several lines, and going on after a mistake, so that a missing `"""` is a single error.

**Steps**

- [x] 1. `padStart`, `padEnd`, `toDigits` and `toFixed` (2026-12-31). The library and the examples use them instead of functions of their own. `toFixed` takes 0 to 100 digits, and anything else stops the program.
  It showed a mistake: after a C library had called `setlocale`, as GTK does, `1.5` was printed as `1,5` in many countries, and `"1.5".toFloat()` was `None`
- [x] 2. `f"..."` without formats, in the lexer, parser, checker, formatter, both grammars and `dacapo doc`. Test: errors, renaming and completion in the braces, borrowing, `?`, a text in a text, and random programs that have them.
  Up to three parts are put together with `+`, which took 0.4 to 0.7 of the time of a list (2026-12-31). With five, both are the same
- [x] 3. Formats. The lexer reads them, so what comes after a `:` and is none can say that an `if` needs parentheses
- [x] `"""` and `r`, in the same places as step 2
- [x] 4. The library and the examples use it wherever it is easier to read (2026-12-31). `"a" + x` often is, and so is a value that is a text with braces or quotes of its own. `examples/site/start.end` shows best what `"""` is for

#### Arms of a `match`

**Decided (2026-12-31).** An arm can have several patterns, and a condition:

```python
match event:
    | Key('q' | 'Q') | Closed => stop()
    | Key(c) if c.isDigit() => count(c)
    | Key(_) | Moved(_, _) => ()
```

- A `|` was already what separates the types of an `A | B`, and `| NotFound | NoPermission =>` means the same as that. Patterns next to each other can have lines of their own, as each starts with a `|`
- **Variables in alternatives,** as in `| A(x) | B(_, x) =>`, need the same names with the same types in each. The first version had none, and about 16 places in the library and the examples missed them. In 11 of these, the types are the same. If they are not, the variable could be
  an `A | B`, but nobody would have written that, and it cannot work with `.mut`. That can still be added, since it only allows more
- **The arm is there for each of them** in the program. A single one would need rules for a variable that comes from two places, and after `A(t) | B(_, t)`, what is left of the value depends on which it was. Nobody can see the difference, so that can change later. The price is a larger
  program, and nested ones multiply. More than 64 are an error
- A `let ... else` cannot have them, because the rest of the block would be there for each
- **A condition starts with `if`,** as in Rust and Scala, and can be everything that an `if` takes, also with a `let`. Such an arm never counts as covering something, even for `n > 1` and `n < 2`, since the compiler does not prove things about numbers
- **It can only read.** The arms after it rely on what the ones before have ruled out. If a condition could change the value, they would read a `B` where there is an `A` now. The rule is for all variables outside of the condition, since that is easier to
  explain, and a condition that changes something is hard to read
- Nothing after the type checker knows about conditions, so the proofs did not change. The value is taken apart twice for such an arm. With an `Option[String]`, that took 3 to 8 % more time than an `if` in the arm, and with numbers nothing (2026-12-31)

- [x] Several patterns and conditions
- [x] Variables in several patterns, if all have the same ones with the same types

#### Bits of numbers

Decided and built on 2027-01-01.

```python
let isLast = first.bitAnd(0x80) != 0
let key = key.shiftLeft(8).bitOr(u32(byte))
```

- **Methods, and no operators.** `|` is between patterns, types and variants, and `&` between types. With a second meaning, `| 1 | 2 =>` and `a | b` would only be told apart by where they are, and everybody has to look up if `a & b == c`
  compares first. Programs need these rarely: of the library, only parts of `std.websocket`, `std.http2`, `std.encoding` and `std.files` do. Whoever writes an operator of another language is told the name of the method
- `a.and(b)` was the other choice for the names. But `and` and `or` are for conditions here, and `option.or(x)` is something else again
- `shiftLeft` never counts as an overflow, since what falls out is usually meant to. To multiply, there is `*`, which checks it
- **How far** is always an `i32`, like all other counts. Less than zero, or all bits and more, stops the program. C leaves open what happens then, and Java silently takes the rest of a division
- `shiftRight` keeps the sign of a number that has one. Convert it to one without a sign for the other kind
- They are in the prelude, where editors and `dacapo doc` find them, but `write_bits` in `body.rs` turns each call into a `BinaryOp`. So they are single instructions, also without `--release`
- `0xff`, `0b101` and `0o755` are ordinary whole numbers, also in patterns. `0XFF` is an error, so that there is one way to write it, and a zero in front means nothing, as before
- [x] Numbers in other bases, and the six methods
- [ ] Printing them: `toDigits` is only for decimal numbers, and `toHex` of `std.encoding` for bytes
- [ ] Counting bits, and turning them around (`rotateLeft`), if something needs it
- [ ] `0xff.bitOr(x)` is about an `i32`, as with all methods of a number that is written out. Otherwise, it has to be `u32(0xff)`, or the second one

#### Arithmetic that may not fit

Decided and built on 2027-01-02.

```python
let hash = hash.bitXor(u32(byte)).wrappingMultiply(16777619)
let bytes = count.checkedMultiply(size).okOr(TooLarge())?
let volume = volume.saturatingAdd(10)
```

- `+`, `-` and `*` still stop the program, also with `--release`. That is right for nearly all programs, and these are for when it can happen without a mistake. Without them, a hash needed a larger type and a `%`, and an `i64` has no larger one
- **Three kinds,** as in Rust: `wrapping`, `checked` and `saturating`. They end with `Add`, `Subtract` and `Multiply`, like the traits of the operators. No operators such as `&+` in Swift, for the same reasons as with bits
- `wrappingAdd` and `addOverflows`, which only the prelude can use, are each a `BinaryOp`. The other two are written in End with these. So LLVM makes a single multiplication from `checkedMultiply`
- [x] All nine methods for all whole numbers
- [ ] `checkedDivide`, and a `checked` form of `-x`, if something needs it. `0.checkedSubtract(x)` is the second one

#### Assigning to what a call gives

Decided and built on 2027-01-01.

```python
people.mut.at(id).name = "Ada"
better(a.mut, b.mut) = person("New")
grow(better(a.mut, b.mut).scores[0].mut)
```

- **Everything that is a place can be assigned to:** a variable, a call that gives a `mut[...]`, and a field or element of either. Before, such a call needed a `let` in between, although its type already says that it is a place
- **`.mut` follows the same rule,** so that a place can be passed on wherever something could be assigned to it
- **The new value is made first,** then the call runs, as for `list[f()] = g()`. So `counts.mut.at(word, 0) = counts.get(word).or(0) + 1` works
- A new value or a `ref` is an error, with the reason. So is `(if c: a else: b) = x`, which is hard to read. A function such as `better` does that
- The borrow checker missed something that a call lends: after `lists.mut.at(key, []).mut.push(Some(t.ref))`, `t` could still be changed, which a `let` in between did not allow. Memory was never used wrongly, since the list has an owner of its own. Both are errors now. So is putting something that ends with the function into what belongs to the caller through another variable, as in `let all = r.all.mut` and `all[0] = Some(c.ref)`
- What a call lends is looked up after all other arguments. The borrow checker always assumed that, but programs did it first, so that `lists.mut.at(1, []).mut.push(lists.len())` crashed the compiler
- [x] `=` and `.mut`
- [ ] `lent(map.mut)[key].n = 1`. Looking for a key needs the map twice, so it has to be in a variable. `lent(map.mut)[key] = value` works

#### Operators as traits

Decided on 2027-01-01. Until then, `a + b` calls whatever method is called `add`.

```python
def trait Add for T: type, Other: type = T, Sum: type = T = {add: (T, Other) -> Sum}
def trait AddInPlace for T: type, Other: type = T = {addInPlace: (mut T, Other) -> ()}
```

- **`Add`, `Subtract`, `Multiply`, `Divide` and `Remainder`** say that a type has the operator, and only these do. A method with that name is not enough any more, as with `Set.add`. The same goes for `Equal` and `==`, and `Order` and `<`
- **Numbers and texts have them too,** so that generic code can use them. What is known stays a single instruction
- **`a += b` calls `addInPlace(a.mut, b)`** of a trait of its own. A first version made `a = a + b` of it, which is not what it looks like: `text += x` would copy the whole text each time
- **A type with only a `+` has no `+=`,** or nobody would see that it copies. `def AddInPlace & Vec2` takes what the trait offers to types with `Add`, which is `self = self + other`
- **Defaults for type parameters** keep the usual case short: `Add & Vec2`, and `for T: Add`. With a single type parameter, there would be no `instant + duration`, whose result and other side are of other types

Steps:

- [x] 1. Defaults for type parameters of types and traits
- [x] 2. The five traits, and `==` and `<` only through theirs. `Multiply[Vec2, Vec2] & f64` is for `2.0 * v`, so an implementation can now also be in the module of a type that is an argument of the trait. In generic code, an operator of a
  number was a call at first, which made a sum of products four times slower. Now `build.rs` makes the instruction of it
- [x] 3. `+=`, `-=`, `*=`, `/=` and `%=`, also for what a call lends, as in `counts.mut.at(word, 0) += 1`. The library and the examples use them. It is a statement and gives no value, and there is no `++`

About `+=`:

- **The other side is computed first,** then the place, and then it is added to what is there at that time. So `self.sum += self.mut.next()` also has what `next` adds to `self.sum`. That is how every call with a `mut` argument works. `a = a + b` reads the old `a` first
- **A text grows where it is,** if nothing else has it. Putting 200,000 parts together took 0.5 s with `text = text + x`, and now 4 ms. All texts have up to a quarter more room than they need, by sizes that follow from their length (`text_size` in
  `runtime.c`), so nothing has to remember the capacity
- There is none for a `Vec`, as it could mean an element or a list. `push` and `extend` say which one
- `text = text + x` still makes a new text. It could be done in place too, if nothing else has it
- [ ] The prelude gets larger: 51 implementations for numbers and texts, which add 2 to 3 ms to the 18 ms of checking any program. Its interface could be kept in the cache

About the defaults:

- They can only use the type parameters before them, as for values of parameters, and those after one with a default need one too
- They only count where a type is written. `Pair(a = 1, b = "x")` is a `Pair[i32, String]`, since the values say it
- The one that implements a trait has none, and neither have functions, since their arguments say what the type parameters are
- The name of a type in a default means what it does in the module with the definition, also if that is private there
- Errors leave out what is the default: "`V` does not implement `Add`", and not `Add[V, V]`

#### An index and a minus as traits

Decided on 2027-01-02, with the user.

```python
def trait Negate for T: type, Result: type = T = {negate: (T) -> Result}
def trait Index for C: type, Key: type, Item: type = {elementAt: (collection: C, key: Key) -> ref[collection] Item}
def trait IndexMut for C: Index[Key, Item], Key: type, Item: type = {changeElementAt: (collection: mut C, key: Key) -> mut[collection] Item}
```

- **`Index` is a trait of its own,** and not a part of `Collection`. The place of a loop and a key are not always the same: those of a `Map` are positions, and something that is computed has no end to loop to. But if they are, `def Index[i32, String] & Names` takes `itemAt`.
  A type has to ask for it, as for everything that a trait offers
- **Reading and changing are two traits,** like `Collection` and `CollectionMut`. What is an element of a place that changes calls `changeElementAt`, also in the middle, as in `grid[a].rows[b][0] += 1`
- **A `Map` has no `IndexMut`.** `map[key] = value` adds a key, and a function with `c: mut IndexMut[K, V]` would stop the program instead. A third trait for adding could be made if something needs it
- Lists and maps keep their own way, which is faster, and knows that different fields of `list[i]` do not conflict. Two elements of a type of the program are the whole value to the borrow checker, so `swap(g[a].mut, g[b].mut)` is an error, as it is for a list
- `Negate` has no offer. `self * -1` would need to know what `-1` is for the type
- The names `elementAt` and `changeElementAt` are long, as nobody has to write them except in an implementation, and `Map` has an `at` already
- [x] Both, for the types of the library too
- [ ] `grid[a..b]` for types of the program. A method can give a `Slice`

#### Parts of lists

Decided on 2027-01-01, with the user. Until then, `list.slice(a, b)` copied, and 40 % of all calls had to write `x.slice(a, x.len())`.

| | |
|---|---|
| `list[2..5]` | borrows `list`, like `list[2]` |
| `list[2..5].share` | another owner of `list`, without a copy |
| `list[2..5].give` | moves `list` into the slice. `return list[2..5]` does that by itself |
| `list[2..5].mut` | changes that part of `list` where it is, as an argument or in a loop |
| `list[2..5].toVec()` | the only one that copies |

- **The word comes last,** as in `list[2].mut`, and not `list.mut[2..5]`. So `[2]` can become `[2..5]` without moving the word, and `rows[1..][0].tags.mut` needs no rules of its own. `list[a..b].word` is a slice of `list.word`, so `.give` is possible wherever `list.give` is.
  `list[0].give` is not, since it would leave a hole
- **`Slice[T]` is a type of its own.** If a `Vec` were a slice, it would not be clear what `list[2..5].mut.push(x)` does to the rest. So: take a `Slice` to read a list, and a `Vec` to keep it or change its length. Rust has the same two
- **Every method is written once,** for `Slice`, and a `Vec` has them too. `map` and `filter` still give a `Vec`
- A slice keeps the whole list in the memory. That is what a `.share` costs, and why `.toVec()` is there
- `a..b` is no value, only an index, and loops keep `range(a, b)`. A part that is not there stops the program, and so does an `a` that is larger than `b`. `slice` gave an empty list then, which hid mistakes

- [x] 1. `list[a..b]` with borrowing, `.share` and `.give`, and the methods that read
- [x] 2. `list[a..b].mut` as an argument and in loops, and `list[a..b][i] = x`. For a call, the list moves into a slice, and back afterwards. So nothing is copied, and the last form of a program needed no new statements
- [x] 3. Texts: a part with more than 64 bytes points into the whole text. 100 KB in one paragraph took `examples/site` 109 ms, and now 7 ms

About the second step:

- `let part = list[2..5].mut` is not possible. The list would have to move back wherever the variable ends, also on the way out of a loop or function. Nothing needed it so far
- A `mut Slice[T]` cannot become another list, as the rest of the whole one would be lost. So it is only passed on to functions that ask for a `mut Slice[T]`, and not for any `mut T`

About the third step:

- The first idea was a `String` with 16 bytes. Instead, a part is an object of its own, with the address of its bytes and that of the whole text. So a `String` is still one address, and what the compiler, the proof and the code in C know about texts stays the same.
  A part costs as much as allocating 32 bytes, which a short copy needs too. That is why short ones are copies
- A part keeps the whole text in the memory. With 64 bytes as the limit, a word never does, but a long line can. `copied()` is for that. Java had parts like these until 2012, and gave them up for this reason, but there, also a single letter kept everything
- C needs a zero at the end, so a part is copied for a call of C
- Only the runtime knows about parts. `--sanitize=promises` counts the owner that a part is of the whole text

- [ ] A borrowed slice counts as an owner while it is used. That is around 4 ns, and 20 ns once there are threads, for each `any` or `find` of a `Vec` too. Such a slice does not need it, but the last form of a program can only borrow places, and not build something around them

#### Traits as types

Decided on 2027-01-01, with the user: a trait can be written as the type of a parameter or result, which is on the stack and has its real type in the program. Only `dyn` puts something on the heap.

```python
def draw(shape: Show) -> String = shape.show()                                # any type with `Show`
def evens(n: i32) -> Iterate[i32] = range(0, n).filter(fn(x) => x % 2 == 0)   # one type, which only the function knows
let shapes: Vec[dyn Show] = [Circle(2).dyn, Square(3).dyn]                    # different types, each on the heap
```

In all three, whoever gets the value only knows what is written there.

**1. Parameters**

- `x: Show` is `x: T` with `for T: Show`, for a parameter without a name (`is_implicit`, as for `x: mut {name: String}` already). Also with `mut`, `given` and `ref`, and for `{id: i32} & Show`
- `a: Show, b: Show` can be two types. For the same one, or to give back a `T`, the parameter needs a name
- `Person & Show` stays a `Person`. Inside of other types, as in `Vec[Show]`, a trait stays an error. So does the signature of a method for a trait, which has to be that of the trait

**2. Results**

- `-> Show` is a type of its own, which only belongs to this function and its type arguments: `Ty::Hidden`. All results of `evens` have the same type, and that of another function is a different one, also if it is the same inside
- **Checking does not look into bodies.** The caller is checked with the traits alone, like generic code with a `T`. So modules are still checked in parallel, and nobody waits
- **Only code generation replaces it** by the real type, as it does with type parameters. For that, it needs the body, like that of every generic function that a module uses. So such a function counts as generic in `changes.rs` (`Hidden::generic`): after a change of its body, modules are compiled again.
  That is the price of having it on the stack, and only such functions pay it
- All values that the body gives need the same type. Otherwise, the error suggests an `A | B`, and then `dyn Show`
- A result always moves, also if its type could be copied. Otherwise, a change of the body could break callers. A `Cleanup` in it is not seen by the checker of the caller, as in generic code. It is kept until the end of the block, as for a `dyn`
- It can borrow from all arguments, like a `dyn` or a function. The first plan was to write what it borrows, as in `-> ref[self] Iterate[i32]`, but for functions, that already means a reference to one that was there before
- Errors: a function whose hidden type would contain itself, and fields or constants with a trait as their type

**3. `dyn`**

- `dyn Show` is a type like all others, for fields, lists, results and parameters. It has `Show` itself, so it can be passed to `draw`
- `x.dyn` makes one, where a `dyn Show` is expected. It was `dyn x` first. But all other words like it come in front of a type, and after a value, as in `ref T` and `x.ref`, and `tree.give.dyn` says things in the order in which they happen. Without the word, it is an error that says to write it. So everybody sees each value that goes on the heap. An `A` becomes an `A | B` by itself, but that costs nothing
- It has one address, like a `Vec`. There, the value comes after its count of owners and a table with the methods, and how to copy and release it
- It moves, and `.share` is another owner. A method that changes the value copies it first if there are others, like everything else
- Possible for a trait if each member takes the type as its first parameter, and mentions it nowhere else. So for `Iterate`, `ToString` and `ToJson`, and not for `Add`, `Equal`, `Order` and `FromJson`. The error names the member
- Also for several, `dyn (Show & Order2)`, later if somebody needs it. There is no way back to the type inside. `A | B` is for that
- **The proof:** to the rules, a `dyn` is a `Shape::Handle`, which only the runtime looks into. Behind it is an ordinary box of the library (`DynBox`), so the functions in the table are checked like all others. Only the two small functions that turn one into the other have to be believed.
  `tests/mir/dyn.mir` is what it looks like, and the checker in Lean accepts it
- What a method gives can be a `ref`, but not a `mut`, since the rules for that ask where in the value it is
- Measured with a list of a million small values of two types, in ms to make it and to call a method of each: 23 and 4 for a `dyn`, 14 and 2 for an `A | B`. For function values it is 17 and 24

**4. Results of methods of a trait** (2027-01-02)

- `def trait Numbers for T: type = {numbers: (T) -> Iterate[i32]}` is short for a trait with one more parameter, `I: Iterate[i32]`, which nobody sees. Each implementation says what it is with the result of its method, and `x: Numbers` adds a type parameter for it to the function. So nearly everything was
  there already, and the last form and the proof know nothing about it
- The other way would be a type such as "what `numbers` of `T` gives". Then a `for T: Numbers` in a type would be possible, but everything that compares types would have to look up implementations first
- It can borrow from everything that the method got, and generic code has to expect that. So these type parameters count as something that borrows, unlike others
- A type has one implementation of such a trait, and what that gives does not tell two apart
- Errors for now: as the bound of a type or of another trait, which have no place for the parameter, and for what a trait offers. There is no `dyn` of such a trait, and an `A | B` has it only if the results have the same type
- If somebody writes that parameter, as in `{numbers: (ref T) -> I}` with `for T: Numbers[I]`, it counts as something that borrows too, and so does what comes out of it, such as the `S` of an `I: Iterate[S]` (2027-01-02). Before, generic code could change `x` while it used `x.numbers()`, and saw the old value.
  The price is that a function with `mut x` cannot give such an `S`, also if it turns out to be a `String`, since it could be a `ref Tree`

**5. Type parameters of methods of a trait** (2027-01-02)

- `{visit: (T, U) -> U for U: type}`. Each call says what `U` is, and the program has a version for each, as for all generic functions. Before, the trait needed a parameter for it, and an implementation for every `U`
- **After a comma, a name with a capital letter is the next type parameter,** and every other one the next member. `V: (i32) -> i32` could be both. All type parameters are written like that anyway, and no member is
- `x: Show` and `f: (A) -> B` are such type parameters too, so they work in a trait like everywhere else. Whoever wants a `dyn` of the trait has to write one there
- An implementation has to do with what the trait says about a type, and can need less. Its `for` has all type parameters in any order, and those that its type mentions are the ones of the implementation
- The last form and the proof know nothing about it, as they only see functions for certain types
- Errors for now: an offer for such a method, and `map: (given T, (A) -> U) -> Iterate[U]`. What that gives is another type for each `U`, so a type parameter of the trait cannot stand for it, as in 4. It would need a type such as "what `map` of `T` gives for `U`". With that, `HasMap`, `HasFilter` and so on could be one trait.
  `HasFold` and `HasTest` could go already
- With `f: (ref Tree) -> U`, whoever calls it decides what it gives, and with `fn(t) => t`, that is a reference to what the function had. The borrow checker did not see that, for all functions. A program then saw an old value, or changed a list while it went through it.
  No memory was used wrongly, which is what the proof is about: a result has an owner of its own. Since 2027-01-02, such a result can be borrowed from all arguments

**Order**

- [x] 1. Parameters. In errors, the type of the second `x: Show` is called `Show of x`, as it is another one
- [x] 2. `dyn`, also in constants
- [x] 3. Results. Only code generation changed a little, since it replaces the type where it replaces type parameters. The library stays as it is: its long types, such as `Filtered`, are results of methods of a trait, where nobody could look them up
- Open: `temp("a").name()` is an error if the type of `temp` says that it has a `Cleanup`, which would run before the name is used. For `-> Named` and `dyn Named`, nobody knows that, so it is none, as in generic code. An error for all of them would also be about most types, which have none
- **To need `dyn` less often**, which is wanted:
  - An `A | B` has traits whose methods change the value or take it over too, such as `Iterate` (`choosing` in `build.rs`). No rule had to change, since a `match` does the same
  - Decided on 2027-01-01, with the user: `-> Iterate[i32]` with several types stays an error, which shows the `A | B` or the enum to write. The compiler could make an enum. But then another type in a branch would be no mistake any more, and nobody would see that the value is as large as the largest one,
    and that each call looks at which one it is
- **Why not like in Rust,** where `dyn Show` has no size, and is behind a `&`, `Box` or `Arc`: the address of the methods is next to that of the value there, so everything can be a `&dyn Show` without being moved. But there are no such pointers here, and everything on the heap is one address with a count of its owners. `x.ref.dyn` only borrows, but makes a small box for the reference.
  A `ref dyn Show` with two addresses would need new rules and proofs, and no program needs it yet. Measured like above, `Box<dyn>` takes 16 to 37 ms and 4 to 6 ms
- A value is made first, and then moved into its box, like all others on the heap. With `--release`, LLVM writes the fields of a small one right into the box. One with a large `Array` is copied, which could be avoided if functions could write their result there
- Later, if somebody needs it: functions with any number of arguments. Results of methods of a trait are done, see below
- Each step has tests of what is accepted and rejected, programs that valgrind and the interpreter run, random programs for 2 and 3, and for 3 also a case in `tests/changes`, where the hidden type changes

#### Traits inside of other types

**Done (2027-01-02), with the user.** A trait or `(A) -> B` can also be a part of the type of a parameter or result, and not only all of it.

```python
def flat(it: given Iterate[T], f: (T) -> Iterate[U]) -> Iterate[U] for T: type, U: type
def showAll(items: Vec[Show]) -> String
def walk(directory: Path) -> Result[Iterate[Result[Path, AccessError]], AccessError]
def maker(k: i32) -> (i32) -> Iterate[i32]
```

- In a parameter, each is a type parameter, as if somebody had written `for I: Iterate[U]`. Whoever calls the function chooses it. Also in a bound, as in `for F: (T) -> Iterate[U]`
- In a result, each is a type that only the function knows. There can be several, and one can be in what is known about another: `maker` gives a function, and that gives an iterator
- All values that a function gives have to agree on each of them. `Ok(upto(n))` says what the iterator is, and `Err("negative")` nothing about it. If no value says it, that is an error
- **`Vec[Show]` has values of a single type.** That is what it means for a type parameter too, but it will surprise some, who wanted a `Vec[dyn Show]`. So the error for two different elements says that
- **Where it stays an error:**
  - Fields, as the type would have a parameter that nobody sees
  - What another function gets, as in `f: (Show) -> i32`. It looks like a function for anything with `Show`, but would be one for a type that the caller chooses
  - An `A | B`, whose types have names so that a `match` can tell them apart, and a `dyn`, which has to be the same everywhere
  - Methods of traits, which got this later, see below
- Only the checker changed. Code generation has always looked for hidden types inside of others, and the last form and the proof know nothing about them
- It also showed that a plain `(A) -> B` was still accepted in what another function gets, where it was a `dyn` without the word

#### Generators

Designed on 2027-01-01, with the user. Results such as `-> Iterate[T]` have solved the hardest part: the type of a generator is the variables that it still needs at each `yield`, and nobody can write that down. Now nobody has to.

```python
def sums(v: Vec[i32]) -> Iterate[i32] =
    let sum = 0
    for x in v:
        sum += x
        yield sum

for s in sums([1, 2, 3]): print(s)
sums(list).filter(fn(x) => x > 2).take(3)
```

**What it means**

- A function with a `yield` gives an `Iterate[T]`, and nothing else. A call only stores the arguments. The body starts when somebody asks for the first value, stops after each `yield`, and is done at its end or a `return`. After that, there is only `None`
- So it is an iterator like all others: it moves, has `map` and so on, and a loop over one in a variable says `.give`. A `.share` goes on independently from the same place
- **`yield` is enough,** without a word in front of the function or a block like `gen: ...`. The signature says all that a caller has to know. What is different is that mistakes in the arguments are only found at the first value. A function that wants to fail before that gives a `Result`, and has to name the type in it
- **`x?` gives the error as the last value,** if the values are a `Result`, and is an error of the compiler otherwise. Without a value in an `Option`, the generator is done. What goes on after an error, like `walk` of `std.files`, says `yield Err(e)`
- `yield` is a statement and gives nothing back. It is a reserved word
- Whoever calls a function that gives an `Iterate` has to do something with it, also if it is no generator. Nothing would happen otherwise

**What is refused**

- `mut` parameters, since the call is over when the body runs
- A way to change something, such as `let w = v[0].mut`, a loop over `v.mut`, or a function that changes a variable, if it is still used after a `yield`. The generator can be moved until it goes on, and everything in it is somewhere else then. To change elements, go through positions
- Borrowing over a `yield` is fine. In a compiled program, a `ref` that is stored is an owner, and no address of a variable. So nothing like `Pin` of Rust is needed
- Values that borrow from the generator's own variables, or a `given` parameter. That is the rule for results, and what `next` of `Iterate` promises
- A generator that contains itself. The one inside goes on the heap: `let inner: dyn Iterate[i32] = walk(kid).dyn`

**How it is compiled**

- A pass over the graph of `ir.rs` cuts the function at each `yield` into an ordinary `next(self: mut State)`. So the last form, its checker, the proof, the interpreter and `emit.rs` stay as they are
- The state is a value on the stack, a tuple: a number for where to go on, and a slot for each variable that is still needed after some `yield`. A slot is an `Option`, as the caller can release the state at any time. Only numbers, `bool` and `char` always have some value
- The checker of the last form forgets the case of an `Option` when somebody changes it, or the function returns. So `next` looks at it again after that, which LLVM leaves out where it is clear. In return, there is no new rule, and nothing to prove again
- What is only borrowed becomes another owner if it has to stay until after a `yield`. Nothing changes it in the meantime, so nobody can tell
- Nothing can be moved out of a slot without leaving a hole. So a value that is given away has two owners for a moment
- **Variables stay in the state while `next` runs,** and are not moved out and back. Measured with states written by hand, with `--release`:

| | State machine | For comparison |
|---|---|---|
| only numbers, moved out and back | 295 ms | loop 285 ms, `filter` and `map` 1040 ms |
| a `Vec` and a `ref` to another one, moved out and back | 400 ms | loop 43 ms |
| the same, where they are, with an `Option` for each | 108 ms | |
| the same, without an `Option` | 81 ms | |

What the compiler makes is as fast: 306 ms for the numbers, and 85 ms for the lists

- A `.share` of a record or `Array` in the state copies its bytes, as everywhere. So does borrowing one as a parameter
- **Made faster on 2027-01-02.** One that goes through another one was 2.6 times as slow as a plain loop. What helped, in this order:
  - `next` is always inlined up to 40 steps, which most have fewer than. LLVM did not do that by itself. It also has to be there: one that is not generic was only compiled in its own module
  - A smaller state. Loops had a variable that says if they go on, and `for x in it.give` had two slots for the same iterator. A `yield` at the end of a loop goes on where the start does, so both have the same number now
  - `next` of `range` was not inlined either, as it is a function of the library without type parameters. It got the address of the state, which therefore had to be in the memory. Now, modules can read small functions of the library. That helps all programs: JSON is 10 % faster

  | In ms | Before | Now | `filter` and `map` of the library | A loop |
  |---|---|---|---|---|
  | `filter` and `map` as generators, with a division for each | 1600 | 626 | | 623 |
  | The same with almost nothing to do (`benches/generators.end`) | 4442 | 938 | 800 (1372 before) | 496 |
  | Two that go through words, where each has an owner more | 126 | 116 | | 97 |

  It takes 1 to 3 % longer to compile, and programs are not larger
- If a generator is released early, it releases what is in its slots, the last variable first, because of a `Cleanup`
- Later: variables that are never needed at the same time could have the same place

**They do not replace `Collection`.** That can go back to an element and change it. A tree with 350,000 nodes, in ms: a function that calls itself 2, an iterator with a stack of its own 4, `Collection` with paths 20, and a generator that calls itself through `dyn` 30, as it has one
allocation for each node, and each value goes up through all levels. With a list in a variable, a generator is as fast as the iterator, and needs no type.

- [x] 1. Syntax, types, borrowing, and everything that is refused
- [x] 2. Compile them. `tests/run/generators.end` and `generator_owners.end` have most of what there is, and every other function of the random programs is one now. The checker in Lean accepts them too
- [ ] `endless_results` looks at all variables of a generator, and not only at those that are kept. So `let inner = walk(kid)` is an error, also if only `inner.give.dyn` is there after the next `yield`
- [x] `walk` of `std.files` is one (2027-01-02), since `-> Result[Iterate[T], E]` is possible. It is half as long as the type with a `next` before, and as fast: 105 and 107 ms for 88800 files. `csvRows` keeps its type, which has a method for the names of the columns
- Later, if somebody needs it: `taken` of `CollectionGive` as `(given C) -> Iterate[Item]`, which is possible now. Then a loop over a tree could be a generator too. Also all values of another generator without going through each level, as C++ has it

#### Functions that change what they capture

**Decided (2026-12-23): a second function type, `mut (A) -> B`,** and calls are written `f(x)`.

```python
let total = 0
v.each(fn(x) =>
    total = total + x)
print(total)
```

The problem is copying. A function value can be copied, stored and returned. If two copies could change the same
`Vec`, one could change it while the other has borrowed an element, and memory safety would be gone. So a function
that changes `total` is to `total` what `total.mut` is, and gets the same rules:

- A parameter `f: mut (T) -> ()` accepts it, and also every function that changes nothing. A plain `(A) -> B` stays a
  promise that calling it changes nothing outside, which running a `map` on several threads will need.
- It cannot be copied, stored in another type, used as a type argument, or returned.
- Creating it is a change of what it captures. Calling it, or passing it on, is a change of the function itself.
- Whether a function changes something follows from its own body, and is not written.
- What it returns cannot borrow from what it changes, because the next call could change that.
- It can keep a parameter only if the type says `ref T`. Then the caller knows, and tracks what was borrowed.
- `f: mut (A) -> B` used to mean that the variable `f` could get another function. It does not any more.
- The library accepts such functions everywhere, as `map`, `filter` and `sortBy` only call what they get.

This was tested like borrowing in M5. Random programs change a variable in a function while its argument borrows
from the same variable. With the check turned off, 8% of them read freed memory or give wrong results.
With it, none did.

What could be better:

- Returning one that owns its state, such as a counter. A type with a method `next` does that today.
- Whether a value is copied or borrowed depends on its type, so `fn() => t.n` has the number from when it was made.
- `Vec.map` and others take functions with `T`, so `each(fn(x) => refs.mut.push(x.ref))` is refused. A `for` works.

These were the alternatives:

**Design B: no second type; parameters cannot keep functions unless they say so,** as in Swift. `f: (A) -> B` would
accept both, and one that keeps `f` needs `f: given (A) -> B`. Nothing has to be written in the common case. But a
signature no longer says whether something may change, `adder` and `compose` have to change, and an own rule has to
prevent passing a function to itself.

**Design C: functions own what they change, and copies are independent,** like those of a `Vec`. That suits counters
and generators. But `total` above would not change, only the copy of it in the function, so it does not solve the
main case. A type with a method `next` already does this. It could be added to A later, for functions that
are returned.

**Design D: a trait for each kind of function, as in Rust,** with `for F: ChangingCall[A, B]`. It is the most general and
avoids calls through pointers. But every function that takes one becomes generic, and code gets larger. Something like this was made later, see the next part.

#### A type for each function

**Done (2027-01-02), on a branch of its own (`claude/function-types`), to compare it with functions that are only borrowed (`claude/given-functions`).** Decided with the user: a function type in a signature works like a trait there, and `dyn` like for every other type.

```python
def twice(f: (i32) -> i32) -> (i32) -> i32 = fn(x) => f(f(x))                       # any function, and one that only `twice` knows
def type Button = {label: String, action: dyn () -> ()}                             # on the heap
def button(label: String, action: () -> ()) -> Button = {label, action.dyn}
```

| | `x: Show` | `f: (A) -> B` |
|---|---|---|
| As a parameter | any type with the trait | any type that can be called like this |
| With a name | `for T: Show` | `for F: (A) -> B` |
| As a result | `-> Show`, one type that others do not know | `-> (A) -> B` |
| Different ones in a list or field | `dyn Show`, made with `.dyn` | `dyn (A) -> B`, made with `.dyn` |

**How it works**

- Each `fn(x) => ...` has a type of its own (`Ty::Own`), whose values are what it has captured. So it is a record, and a call goes right to its function. Both are nothing new to the rules of the last form and the proof, which did not have to change
- It can be kept, returned and stored without the heap, if the type says for which function: `Mapped[I, T, U, F]` of an iterator has it inside
- A parameter that is a function can still be copied without a word, as before. So nobody has to write `given`, and nothing spreads to callers
- `mut (A) -> B` is the same for functions that can change something. One that does has no type of its own yet. It is on the stack, as it is only lent (see "Counting less"), and called through its address. All of these share one version
- `dyn (A) -> B` is what `(A) -> B` was. For C and methods of traits, there is also `mut dyn (A) -> B`, for which nobody writes `.dyn`

**What came out**

- **How fast it is,** in ms, compared with the version before. The first two columns are in `claude/given-functions`:

  | | Before | `mut` on the stack | Borrowed on the stack | A type for each |
  |---|---|---|---|---|
  | `borrowed_functions`: parameters without `mut` | 36.2 | 37.6 | 22.7 (-37 %) | 16.1 (-55 %) |
  | `functions`: `any` and `fold` | 70.3 | 55.6 (-21 %) | 55.6 (-21 %) | 52.2 (-26 %) |
  | `kept_functions`: iterators, and one that is returned | 22.6 | 21.7 (-4 %) | 22.7 | 15.5 (-32 %) |
  | `pools`, `words`, and JSON | | within 5 % | within 3 % | within 4 % |

- **The compiler** is 1 to 3 % slower when it checks `site` and `backup`, and builds them in the same time. The programs are around 1 % larger. A large function that takes another one is there once for each, so `std.server` passes on a `.dyn`
- **What has to be written:** nothing where a function is only passed, which is by far the most common. `dyn` is in the types of 14 lines of the library, and `.dyn` at 30 places of it and 92 of the examples. Most of these are in records of functions, such as the `Store` of `backup` and the `Wire` of `std.headers`, and in lists of them:
  `Store` could be a trait with a `dyn Store` instead. Routes of a server had one each too, until `route("GET", "/", fn(request) => ...)` of `std.server` did it for them. That is what a library should do wherever it keeps functions
- **The iterators need more traits:** a method of a trait could not have type parameters then, so `filter` and `any` moved out of `Iterator` into `HasFilter` and `HasTest`, which have one for the function, like `HasMap` and `HasFold`
- **Types with functions in them cannot be written,** such as `Filtered[Range, i32, ...]`. `-> Iterate[i32]` is for that. Two different ones need a `dyn Iterate[i32]`, where there could be an `A | B` before
- Functions in what a trait offers, with any number of arguments, or in a `const` are still a `dyn` inside, and so on the heap

**Open**

- [ ] Types of their own for functions that change something, so that they are called directly too. Their record would have addresses in it, which needs a rule in both checkers
- [ ] Types of their own in what a trait offers

M3 comes before M4 on purpose. It tests the typed tree and backend while they are still simple, and
the ownership work can then be checked by running programs instead of only by reading traces.

## 9. Main risks

- **Borrowing plus structural types is unexplored.** Dada has no structural subtyping. The rule that
  narrowing to fewer fields copies, and never happens behind `mut` or inside a generic, is what keeps them apart.
- **Soundness of the borrow rules.** Dada's own model is unfinished, hence the conservative subset.
- **`ref` as a shallow copy** is costly for large structs. The compiler can pass a pointer when the
  callee does not store the value; measure before optimizing.
- **Repeated specialization** across modules can slow builds that use many generics. Measure first.
- **Code size** from specializing on types and permissions. Owned/borrowed is the only distinction
  drops need, so copies can be merged later.
