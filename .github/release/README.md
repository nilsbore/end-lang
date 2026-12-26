# end-lang

`dacapo` makes, builds, runs and tests packages. `endc` is only the compiler.

1. Put this directory somewhere it can stay, and add it to your `PATH`.
2. Both need `clang` 15 or later:
   - Linux: `sudo apt install clang`, or `sudo dnf install clang`. That of Debian 12 and Ubuntu 22.04 is too old. There, it is
     `sudo apt install clang-16` or `clang-15`, and `export CLANG=clang-16` or `clang-15` uses it
   - macOS: `xcode-select --install`
   - Windows: `llvm-mingw` from https://github.com/mstorsjo/llvm-mingw/releases, with its directory `bin` first in `PATH`
   On Linux, programs that use encryption, such as with `std.http`, also need `curl`, `bzip2` and `ca-certificates`, which most systems have.
3. Try it:

```
dacapo new hello
cd hello
dacapo run
```

macOS refuses programs that a browser has downloaded, as long as nobody has paid Apple for them. This allows them:

```
xattr -d com.apple.quarantine dacapo endc
```

More is at https://github.com/nilsbore/end-lang.
