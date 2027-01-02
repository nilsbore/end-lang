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
function ":rename" ( pointer .Tree , borrowed String ) -> ()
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
- `.*` is what is in a box, `[0]` an element, `.1_Some:0` the first value of a case, and `.as:{<.A,.B>}` an `A | B | C` that is known to be one of those
- Types have the name of their module in front, such as `std/json.Part`, or `.Tree` for the main one. Those that every program has are without, such as `Vec`
- Variables are **owned** (their value has to be moved or released, once), **borrowed** (the same bits as something else, which nobody counts) or a
  **pointer** (the address of a place, for `mut`)
- `pointer lent` is a function that may change something, and `lend %1_f` passes one. The program passes it as it is, without an address
- `owned lent` is a function that is made for this variable, and then only called and lent, such as the one in `list.any(fn(x) => x == y)`. It is in the variable, and not on the heap
- `borrowed lent` is a function that somebody else has, and that changes nothing. It can be in a variable of the caller, so it can be called and passed on, but not copied. A function without a name can capture one with `borrow read %1_f`, and
  is `owned lent` itself then

| Statement | What it does |
|---|---|
| `copy P` | Another owner of what is in a place |
| `move %1` | The variable has no value after that |
| `borrow P` | The bits of a place, without counting |
| `address P` | A pointer to a place |
| `unique P` | If the `Vec` or box there has other owners, it is copied |
| `replace P x` | Put something else into a place, and release what was there |
| `release %1` | Give up an owner |
| `call "f" mut P , borrow read Q` | Each argument says how it is passed. A constant is a call too. If the compiler does not know its value, the first one computes it, in a function that is called `f.value`. All of these are in `-constants.mir` |
| `apply lend %1 , own x` | Call a function that is a value. It is its own first argument |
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
- A function in an `owned lent` variable can never leave that, and nothing else gets into one. No function that is lent can be copied, stored or returned. If it changes nothing, several can use it at the same time. What it has captured with a `copy` or
  `move` has owners as always, and is released with it. What it has borrowed has to stay as it is for as long as it can be called
- `unreachable` needs a contradiction, such as a value without any possible case. Where the checker finds none, there is a `stop`, which ends the program

## The two checkers

- `src/mir/check.rs` runs in the compiler, for every function of every program
- `proof/Mir/Check.lean` has the same rules, written a second time in Lean. It also checks that calls fit the functions that they call

`tests/proof.rs` compares them, if Lean is installed. GitHub always does that. For somebody's own program:

```bash
cd proof && lake build
dacapo build --emit-mir=out program.end && proof/.lake/build/bin/mircheck out
```

`mircheck` takes the directory with all modules of a program, or single files. It also checks what the modules believe about each other: that a function has the same signature
where it is called and where it is defined, and that types with the same name are the same. `--outside` lists the functions that are in none of the modules.

## What is proven

`proof/Mir/Machine.lean` says what statements do to a heap that counts owners, and `proof/Mir/Program.lean` how functions call each other, and how threads take turns. Using what was released, releasing
twice, losing an owner, changing what somebody else can see, reading a value of the wrong case and getting to an `unreachable` are faults there.
`proof/Mir/Threads.lean` proves about the checker in Lean, without any gaps:

- **`never_wrong`:** a program whose functions are accepted never gets such a fault, whatever its numbers and conditions are, however long it runs, however deep its
  functions call each other, how many threads it has, and in which order these do something
- **`never_leaks`:** when all threads have ended, nobody owns anything except for the runtime
- **`never_seen`:** whatever a thread does, everything that another one can get to is still there, and as it was
- **`never_races`:** when a thread changes something on the heap, no other thread can get to that at all, and neither can the runtime
- **`linked_accepted`:** if `mircheck` finds no mistake in the modules of a program, all of that is true for it as a whole

**This is about everything that the checker accepts.** No function is left out, whatever pointers, functions as values or calls of itself it has.

**A pointer is an address there, as in the real program.** `f(x.mut)` passes the address of `x`, `let p = if b: a.left.mut else: a.right.mut` has one of the two, and a function that changes something has the
addresses of what it changes. Nothing is moved away and put back.

One idea is enough for all of it. Everybody who still needs something has a list of what that is, called `Interest` in `Sound.lean`: which values must not change, which places somebody can change
at any time, what has no other owners, and which cases are known. `Respects I m m'` says that a step from `m` to `m'` leaves all of that true. Then there are only two facts to show about each statement:

- What the checker allows it to touch is not on the list of anybody else (`Spots.free`)
- So it respects all lists, and whoever comes next can go on (`Inv.respected`)

A function that is called gets the list of its caller, which already has those of all others who wait. It does not have to know what they are. When it returns, the caller
finds everything as it needs it. So a recursion, a function that calls another one which it was given, or one that gives a pointer back are no special cases.

**Threads** have variables of their own and one heap, and take turns after every statement. For each of them, the machine has one more place, before the variables of all functions. In there is everything that the others own: the other
threads, and the runtime, which keeps messages in channels, results of tasks, and functions that nobody has started yet. So the owners in there count, and no function can get to them. For the proof of a single statement, that
is one more caller who waits and wants to find it as it was (`Inv.beside` in `Others.lean`). Everything that was proven for callers is true for other threads that way, and nothing about any statement had to be proven again.

Then the other direction: a thread still knows everything after somebody else has done something (`Holding.stay`). A waiting caller needs the same, so that is `Inv.respected` once more.

That a statement is one step there is no accident of the model. A real thread can stop in the middle of one. But what it reads in there belongs to it, so nobody changes that in the meantime, and what it writes can
be seen by nobody (`never_races`). The only thing that several threads change at the same time is the number of owners, and that is done with atomic instructions.

The runtime can start a function on any thread and at any time, also while the thread that has asked for something waits. So it makes no difference that `task.wait()` runs the task itself if nobody else does, or that a `Cleanup` calls
its function in the middle of a `release`.

`proof/Mir/Run.lean` runs programs with this machine, and `Examples.lean` some with such functions, or with two threads that change the same value. That shows that the machine goes on there, since a proof that nothing goes wrong says little about one that
stands still. It also has a program for each kind of mistake, which the checker does not accept.

**What has to be trusted:**

- Functions of the runtime, and those in C, have to keep a promise, which `Promise` in `Program.lean` writes down: they count owners correctly, leave alone what others need, and only keep what they
  were given or could see. That is tested, as the next part says
- The functions that make a `dyn` and call its methods (`DynPart::Make` and `DynPart::Call` in `emit.rs`) turn a handle into a box, or the other way around. The table in it has to be the one for its value. Everything behind them is checked
- `check.rs` has to do the same as the checker in Lean, which tests compare
- `emit.rs` has to write LLVM code that does what the machine says. A few things are simpler in the machine: arguments that are given away are taken before others are looked at, and a function that is lent
  is passed as a value, while programs pass where it is. One in an `owned lent` variable is a value in there too. In a program, it is next to the variable, on the stack
- The parser of `mircheck`, the few lines of `Main.lean`, Lean, and LLVM
- That counts are changed atomically, and that whoever sees a count of one also sees everything that former owners did
- `strongOf`, for a `Weak`, adds an owner to a `Mutex` that somebody else has. For the proof, the runtime counts as one more owner of it for as long as there is a `Weak`. Nothing but the runtime looks at that number
- That types are right. A value with another shape than its type says is not what the proof is about, and neither is an index that is too large, which stops the program

**Not covered:** that a program goes on. Threads can wait for each other forever, which the runtime notices, and reports.

## The promise of the runtime

A text can be a part of another one (`part_of` in `runtime.c`), and is an owner of that then. Only the runtime knows that: to the checker and the proof, a text has nothing in it. Such an owner can only make the whole text stay for longer, and never shorter. `promises.c` counts it too, so none is forgotten.

`--sanitize=promises` checks the promise at every call of the about 170 functions in the runtime and the C code of the library, and at every `unique` and `release`. Before a call, `src/codegen/promises.c` writes down all objects that the arguments lead to. Owners that
are neither arguments nor in one of these objects belong to somebody else. Afterwards, everything that such an owner leads to has to be there, unchanged, and with exactly the owners that it should have.

`the_runtime_keeps_its_promises` does that with all programs in `tests/run` and all tests of the library, among them one with random texts and lists that have several owners
(`tests/library/random_calls.end`). It also makes sure that every function was checked at least once, except for 20 that never return, get a function that nobody can look into, or are only used while there are other threads.
Random programs are run with it too. So far, no function has broken its promise. Five mistakes that were put into the runtime for a try were all found, four of them with the name of the function.

The sanitizers of `clang` look at the rest: `address` finds what was never released, and `thread` what two threads do at the same time.

## What the proofs have found

Eleven gaps in the rules. None of them had made a wrong program, as far as the tests can tell, because `borrows.rs` or `build.rs` avoid all of that. But the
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
- Finding out which case a value has did not end the pointers to it. So one of these could make another case of it, and the value of the first one could still be read
- A pointer could come from itself, over another variable. Then nobody knew any more where it leads, and it could be used after the value there was released

`gaps_are_closed` and `gaps_for_pointers_are_closed` in `src/mir/tests.rs` and the files in `tests/mir/wrong` have the last eight.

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
| `emit.rs`: LLVM code | 2,741 | 2,481, and 150 for `--sanitize=promises` |
| `build.rs`: makes this form | | 831 |
| `mir`: definitions, text and optimizations | | 856 |
| `check.rs`: the checker | | 1,107 |
| `proof`: the checker, parser and proofs in Lean | | about 13,900 |

That is around 2,700 lines more of Rust. In return, `emit.rs` decides nothing about memory any more, conversions between types are ordinary statements, and a mistake in the
4,500 lines of `permissions.rs`, `borrows.rs`, `lower.rs` and `release.rs` is an error of the compiler, and not a program that uses memory wrongly.
It is more to learn for whoever works on the compiler: a new statement needs a rule here and in Lean.
