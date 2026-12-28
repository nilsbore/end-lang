# First Steps

What it was like to write this spreadsheet as a first program, with only `README.md`, `lang-design-summary.md` and `word_count.end` read before.
About 400 lines, and 90 of tests. It took five rounds of `dacapo check` until it compiled, with 25 errors in all, and it then ran almost right. Behaviour as of December 2026.

## What Went Well

- `dacapo new`, `run` and `test` work at once, and are fast: a whole check takes milliseconds
- Most messages say what to write, and doing so works: `without copy`, `left.give`, `char` and `u32`, `.items().enumerate()`, the arguments of `toCsv`
- One round of the type checker shows mistakes in all modules. So 20 errors were gone in one go
- Ownership was mostly a matter of adding the word that the message names. `mut self` and trees needed no thought
- `A | B` for errors and `?` fit a program with layers very well. No conversion had to be written
- A crash with `1e300` named the line, and why. Nothing ever went wrong in memory
- `std.cli` and `std.csv` did what was needed, with good messages for the user of the program

## What Went Wrong

Most important first.

1. **`toChar(65).toString()` prints `Some(A)`.** `toChar` gives an `Option`, and that has `ToString`. So every heading of the table was wrong, and nothing
   said so. This was the only mistake that the compiler let through. Everywhere else, it insists on looking at an `Option`
2. **There was no way to print without a line break.** So `csvLine` and `toCsv`, whose texts end with one, printed an empty line too many. Also, a
   program could not ask a question and wait for the answer in the same line. Now, `printPart` does that
3. **Advice that did not work.** This is fixed:
   - `left = Binary(Add, left, ...)` suggested `left.give`, `left.share` or `left.ref`. The last one was an error there: "this is only borrowed"
   - `Hash` implemented with `-> i64` gave two errors. The second suggested `i64(...)`, which left the first one. The signature is what is wrong
4. **Missing advice** for what people know from other languages. There was only "expected ..., found ...". Now, the messages say what works:

   | Written | What works |
   |---|---|
   | `pair.0` | `let (a, _) = pair` |
   | `[a, b] =>` in a `match` | `v.len()` and `v[0]`. There are no patterns for a `Vec` |
   | `Some(x) if x > 0 =>` in a `match` | an `if` in the arm. There are no conditions in patterns |
   | `[1] + [2]` | `v.mut.extend(...)`. An `Array` does have `+` |
   | `v.find(fn(x) => ...)` | `v.items().filter(...).first()`, since `find` takes an element |

5. **It is hard to find out what the library has.** No document lists the functions with their types, so the way is to search in `prelude.end`. A
   newcomer does not know that this file exists: the README only names it indirectly, through the document for people who work on the compiler
6. **`elif` and `else` after `let x = if ...:`** belong under the `let`, not under the `if`. The message only
   said that the column is wrong. Now it also says which one is right
7. **A long chain of cells filled the stack**, at some length between 2,000 and 20,000. The message says so, but not where, unlike all others
8. **Imports that nothing uses** stay without a word
