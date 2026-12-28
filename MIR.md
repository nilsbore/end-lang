# The last form of a program

Before a program becomes LLVM code, the compiler writes every function down in a form where nothing about memory is left out: each copy,
move, borrow and release is a statement. A checker goes through that. What it does not accept never becomes a program.

```
source → typed tree → graphs (`ir.rs`) → last form (`mir`) → LLVM code
                      generic            concrete types
                                             ↓
                                          checker
```

So nothing before that has to be trusted for memory safety: not the borrow checker, nor `lower.rs`, `release.rs` or any optimization. If they make a
mistake, the compiler stops with an error. This is called MIR here, after a similar form in the compiler of Rust.

`dacapo build --emit-mir=DIR program.end` writes it. `tests/mir/example.end` is a small program with most of what there is, and `example.mir` what becomes of it.

## Reading it

```python
def rename(tree: mut Tree, name: String) -> () =
    tree.name = name
    if !tree.kids.isEmpty(): tree.kids[0].name = name + "'s first"
```

```
function ":rename" ( pointer Tree , borrowed String ) -> ()
block 0
  holds %0 %1 %10
  %3 = copy %1_name
  replace %0_tree.1_name move %3
  %6 = call "-prelude:-prelude.Vec[T].isEmpty[.Tree]" borrow read %0_tree.0_kids
  %5 = not read %6
  branch 1 3 read %5
block 1
  holds %0 %1 %10
  %9 = binary add read %1_name , const "'s first" String
  unique %0_tree.0_kids
  replace %0_tree.0_kids[0].1_name move %9
  goto 2
```

- `%0_tree` is variable 0. What comes after the number is only for people, also in `.1_name`, which is field 1
- `.*` is what is in a box, `[0]` an element, `.1_Some:0` the first value of a case, and `.as:{A|B}` an `A | B | C` that is known to be one of those
- Variables are **owned** (their value has to be moved or released, once), **borrowed** (the same bits as something else, which nobody counts) or a
  **pointer** (the address of a place, for `mut`)
- `pointer lent` is a function that may change something, and `lend %1_f` passes one. The program passes it as it is, without an address

| Statement | What it does |
|---|---|
| `copy P` | Another owner of what is in a place |
| `move %1` | The variable has no value after that |
| `borrow P` | The bits of a place, without counting |
| `address P` | A pointer to a place |
| `unique P` | If the `Vec` or box there has other owners, it is copied |
| `replace P x` | Put something else into a place, and release what was there |
| `release %1` | Give up an owner |
| `switch 1 3 P 0` | To block 1 if the value has case 0, else to block 3 |

Every block starts with what is known on all ways that lead there:

| Line | What it means |
|---|---|
| `holds %0 %3` | These variables have a value |
| `loan %2 like P` | `%2` was borrowed from this place |
| `loan %2 at P` | `%2` points at this place, or a part of it |
| `loan %4 changes P` | `%4` is a function that can change this place |
| `alone P` | The `Vec` or box there has no other owners |
| `case P 1` | The value there has this case |

So each block can be checked on its own, and nothing has to be searched for.

## The rules

- An owned variable is released or moved exactly once on every way, and never used after that
- When a place is used, whatever has borrowed it in a way that does not allow this ends. Using it later is an error. Reading ends pointers, and
  changing something also ends what has borrowed it
- To change something, everything on the way has to be `alone`. Copying a value, borrowing it or passing it on ends that. For a `mut` argument, that has to be so when the
  function is called, whatever the other arguments are
- A value of a case can only be read if the value is known to have that case
- A function that can change variables can be called and lent, but not copied, stored or returned. While somebody has it, nobody else has what it changes, so it cannot be lent twice in one call
- `unreachable` needs a contradiction, such as a value without any possible case. Where the checker finds none, there is a `stop`, which ends the program

## The two checkers

- `src/mir/check.rs` runs in the compiler, for every function of every program
- `proof/Mir/Check.lean` has the same rules, written a second time in Lean. It also checks that calls fit the functions that they call

`tests/proof.rs` compares them, if Lean is installed. GitHub always does that. For somebody's own program:

```bash
cd proof && lake build
dacapo build --emit-mir=out program.end && proof/.lake/build/bin/mircheck out/main.mir
```

## What is proven

`proof/Mir/Machine.lean` says what statements do to a heap that counts owners, and `proof/Mir/Program.lean` how functions call each other. Using what was released, releasing
twice, losing an owner, changing what somebody else can see, reading a value of the wrong case and getting to an `unreachable` are faults there.
`proof/Mir/Theorem.lean` proves about the checker in Lean, without any gaps:

- **`never_wrong`:** a program whose functions are accepted never gets such a fault, whatever its numbers and conditions are, however long it runs, and however deep its
  functions call each other
- **`never_leaks`:** at the end, only the result of the first function still owns something
- **`Module.accepted`:** if `mircheck` finds no mistake in a module, both are true for its program

**This covers 5,952 of the 5,971 different functions (99.7 %)** in the test programs, examples and benchmarks. They can use owned and borrowed variables, `mut` parameters and arguments,
pointers in variables, records, boxes, texts, enums, `A | B`, the elements of a `Vec` or `Array`, calls, functions as values, also those that change what they have captured, constants, `panic`,
and all kinds of loops and branches.

**A `mut` argument is a value that is lent and comes back.** The machine of the proof has no addresses for them. In `f(x.mut)`, the value of `x` moves to `f`, and a hole stays in its place.
When `f` returns, whatever it has made of the value goes into the hole. Until then, looking at the hole is a fault, and so is lending, copying or releasing something that has one in it. So the proof
says that nobody ever does.

This also works for several parts of a value at the same time, as in `swap(p.a.mut, p.inner.b.mut)` or `f(p.a.mut, p.b)`. There is a hole for each `mut`, and none of them is in the way of another,
because the checker only accepts places that do not overlap. Two elements of a `Vec` are not such places, since nobody knows if `i` and `j` are the same.

**A function that changes what it has captured takes it along.** Nothing is in it while nobody uses it. When it is called or lent, everything that it can change is lent as well, as if each was one
more `mut` argument, and put into the function. Whoever has it can call it or pass it on, and what it changes is part of its value. After the call, all of that is taken out again, and goes back. So the
proof about `mut` arguments did most of the work, and what is new is that the checker knows at that moment that nobody else has these places.

**A pointer in a variable is another name for a place.** After `let a = pair.left.mut`, the proof reads `a.name` as `pair.left.name`, and the checker in Lean accepts the function once more
in that form (`withoutNames` in `proof/Mir/Names.lean`). That is only done if the name always means the same place: the variable gets its value at one point only, and so does every variable on the way that
says which element it is. The compiler makes such a variable if the program changes the number later, as every loop does.

**Functions that give a `mut` become a part of their callers.** `map.mut.at(key)` is a few lines that find a place, and in the caller it is clear which place that is. This happens in the compiler (`inlined` in
`build.rs`) and made `at` about 30 % faster. Those that call themselves stay as they are, and so do those that are in another module and not in the library, because their messages have to name their own file.

`proof/Mir/Run.lean` runs programs with this machine, and `Examples.lean` one with such a function. That shows that the machine goes on there, since a proof that nothing goes wrong says little about one that
stands still.

**Not covered:**

- Pointers that can lead to different places, as in `let x = if b: p.left.mut else: p.right.mut`, functions that give a `mut` themselves, and those that call one which calls itself. That is 16 functions,
  all of them in tests
- A function that captures another one which was made in the same place, if both change something, or that uses another name for one. That is 3 functions
- Threads, and values that belong to the runtime, such as a channel

`isCovered` in `proof/Mir/Program.lean` decides that. For functions that change something, it also looks at what the checker knows where they are used (`isClear` in `Covered.lean`).

The checkers have rules for all of these except for threads, which were tested but not proven.

**What has to be trusted:**

- Functions that are not covered, `builtin`, in C or in another module have to keep a promise, which `Promise` in `Program.lean` writes down: they count owners correctly, leave alone what
  others own, and only keep what they were given or could see. Nothing checks that. It is not only about those 19 functions: whoever calls such a function relies on it
- That it makes no difference if a function changes a `mut` argument where it is, as programs do, or gives it back at the end. Nobody looks at the place until then, which is proven, so
  nobody could tell. But this last step is not in the proof. The same goes for what a function changes that it has captured
- That a pointer in a variable leads to the same place for as long as it is used. That follows from the rules of the checker for pointers, but these rules are not a part of the proof. When the compiler
  used places instead of pointers for a try, all test programs still did the same, but loops that change elements were up to 1.8 times slower
- That a function which changes nothing can be lent without counting one more owner. The machine counts it, and programs do not
- `check.rs` has to do the same as the checker in Lean, which tests compare
- `emit.rs`, the runtime, and LLVM
- That types are right. A value with another shape than its type says is not what the proof is about, and neither is an index that is too large, which stops the program

**What the proofs have found:** ten gaps in the rules. None of them had made a wrong program, as far as the tests can tell, because `borrows.rs` or `build.rs` avoid all of that. But the
checker is there for when those are wrong, and it would have accepted this:

- What came from a pointer stayed valid after that was forgotten, and the same for another name of a function
- After `unique` had copied something, what is in it still counted as `alone`
- Two types counted as the same if only one of them has something to release
- A fact about `v[i]` stayed after `replace` had changed `i`. So another element could be changed, which others can see
- A change of an `A | B | C` as a `B | C` did not count as one of the whole value. So a value of the wrong case could be read
- With `f(mut v[0], copy v)`, the copy could see what `f` did to `v[0]`
- A `mut` parameter that says it is for a function was allowed to get something that others have too. No such parameter is ever made
- With `g(f, f)`, where `f` changes `n`, the first one could call the second while it changes `n` itself
- That a function changes a `mut` parameter was forgotten where nothing else used that parameter any more. So it could be copied

`gaps_are_closed` in `src/mir/tests.rs` and the files in `tests/mir/wrong` have the last six.

How well the checkers find mistakes: a test plants more than 6,000 of them in the functions of 10 programs, such as a missing, early or second `release`. All are found.

## Was it worth it?

Measured on 2026-12-27 with 4 cores, with `benches/compare.py`, against the compiler before this change. Differences below 3 % are not more than noise.

**Programs are as fast as before, or faster:**

| With `--release` | Before | After | |
|---|---|---|---|
| `records`: fields of records in a `Vec` | 106 ms | 70 ms | −34 % |
| `matrix`: elements of a `Vec[Vec[f64]]` | 536 ms | 425 ms | −21 % |
| `pools`: a graph, on several threads | 335 ms | 316 ms | −5 % |
| `sorting`, `trees`, `words` | | | ±2 % |

They are up to 7 % smaller. The gain is from `replace`: a change of `v[i]` was a release and an assignment before, and both looked at the owners and the bounds. That was hard to see
in `emit.rs`, and obvious in this form.

**Compiling takes a little longer:**

| | Before | After | |
|---|---|---|---|
| `examples/backup`, only the compiler | 354 ms | 364 ms | +3 % |
| `examples/site`, only the compiler | 383 ms | 402 ms | +5 % |
| `examples/backup` with `clang`, unoptimized | 4.2 s | 4.5 s | +6 % |
| `examples/backup` with `clang`, optimized | 7.0 s | 6.8 s | −3 % |

The checker itself is the smallest part. For `examples/backup`, all threads together need 53 ms to make this form, 31 ms to find out what holds in each block, **10 ms to check it**, and
54 ms to write LLVM code.

**Optimizations are easier to write, but harder to get wrong unnoticed.** One that leaves out a `unique` that does nothing took 30 lines, and made `records` 8 % faster. It does not have to be
right, since the checker looks at the result. Another one, which borrows instead of copying, was tried and left out: it applied to 3 % of all releases, made nothing faster, and changed when
a `Cleanup` runs. What the rules forbid cannot be done at all, but nothing useful was in the way so far. Possible now, and not done: to move a `unique` out of a loop.

**The compiler is larger, but each part is simpler:**

| Lines | Before | After |
|---|---|---|
| `emit.rs`: LLVM code | 2,741 | 2,481 |
| `build.rs`: makes this form | | 941 |
| `mir`: definitions, text and optimizations | | 967 |
| `check.rs`: the checker | | 1,077 |
| `proof`: the checker, parser and proofs in Lean | | about 13,100 |

That is around 2,700 lines more of Rust. In return, `emit.rs` decides nothing about memory any more, conversions between types are ordinary statements, and a mistake in the
4,500 lines of `permissions.rs`, `borrows.rs`, `lower.rs` and `release.rs` is an error of the compiler, and not a program that uses memory wrongly.
It is more to learn for whoever works on the compiler: a new statement needs a rule here and in Lean.
