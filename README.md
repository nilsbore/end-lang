# end-lang
The end programming language. It has structural types with names, traits that can be added to a type later, and owners and borrowing instead of a garbage collector.
Programs are compiled to native code for Linux, macOS and Windows.

```python
def type Person = {name: String, age: i32}

# Takes everything that has a name
def greet(x: {name: String}) -> String = "Hello " + x.name

def main() -> () =
    let people = [Person(name = "Ada", age = 36), Person(name = "Bo", age = 7)]
    for text in people.map(greet): print(text)
```

It is an experiment, and still changes.

### Try it

There is no release yet. With [Rust](https://rustup.rs) and `clang` 15 or later, this builds the compiler `endc` and the tool `dacapo` from a copy of this repository:

```
cargo install --path .
dacapo new hello
cd hello
dacapo run
```

`dacapo debug` starts `gdb` or `lldb`, which show values as they look in the program.

`dacapo doc --library -o library` writes pages about everything in the library, and `dacapo doc` about the package you are in.

On Windows, `clang` has to be the one of [llvm-mingw](https://github.com/mstorsjo/llvm-mingw/releases).

### Read on

* [The language](lang-design-summary.md), in a few pages
* [Examples](examples): `word_count.end` is a small one, and `site` and `backup` are whole programs
* [Editors](editors/vscode/README.md)
* [Decisions and plans](PLAN.md)
* [How the compiler works](CLAUDE.md), also for agents that work on it

### Naming

Tongue in cheek: in contrast to python, end encompasses an actual end statement for namespaces.
Also, considering tools like co-pilot, it could signify the end of history for programming languages ;).

### Influences

* Syntax: [python](https://www.python.org/)
* General: [OCaml](https://ocaml.org/)
* Syntax: [Lean4](https://leanprover.github.io/)
* General: [nim](https://nim-lang.org/)
* Trait system: [rust](https://www.rust-lang.org/)
* Memory model: [Dada](https://dada-lang.org/)
* Implementation: [tao](https://github.com/zesterer/tao)
* Type system: [MLscript](https://github.com/hkust-taco/mlscript)
