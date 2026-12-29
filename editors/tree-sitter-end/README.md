# A tree-sitter grammar for End

Colors, indentation and text objects in editors that use tree-sitter, such as Helix and Neovim. Mistakes, types, definitions and
renaming come from `dacapo lsp`, which `editors/vscode/README.md` explains.

- `grammar.js` follows `src/parser.rs`, but accepts more, since it only has to tell what each word is
- `src/scanner.c` makes lines and blocks, like `src/lexer.rs`: a line that starts with an operator or `.` continues
  the one before if it is indented more, `else`, `elif` and `|` at the start of a line belong to what is above them, and a
  block after `=>` inside brackets ends at the `,` or bracket after it. A line that ends in `=`, `:` or `=>` without an
  indented one after it starts an empty block, which only happens while somebody writes it
- `src/parser.c` is made from `grammar.js`, and in the repository, because editors build the grammar from it
- `queries/highlights.scm` says which node gets which color, and `queries/textobjects.scm` what `maf` and the like select
- `queries/indents.scm` is for Helix: after Enter, a line is indented one step more after `=`, `:` or `=>` at the end of a
  line and inside brackets, and one step less after `return`, `break` and `continue`. A line that goes back a step for
  another reason, such as an `else`, needs a Backspace

## Helix

In `~/.config/helix/languages.toml`, besides the language and its server from `editors/vscode/README.md`:

```toml
[[grammar]]
name = "end"
source = { path = "/path/to/end-lang/editors/tree-sitter-end" }
```

Then build it, and give Helix the queries:

```bash
hx --grammar build
mkdir -p ~/.config/helix/runtime/queries
ln -s "$PWD/queries" ~/.config/helix/runtime/queries/end
```

`hx --health end` says if it has found everything. After a change to the grammar, run `hx --grammar build` again.
Changes to the queries count the next time that Helix starts.

## Neovim

With `nvim-treesitter`:

```lua
vim.filetype.add({ extension = { ["end"] = "end" } })
require("nvim-treesitter.parsers").get_parser_configs()["end"] = {
  install_info = { url = "/path/to/end-lang/editors/tree-sitter-end", files = { "src/parser.c", "src/scanner.c" } },
  filetype = "end",
}
```

Then `:TSInstall end`, and link `queries` to `queries/end` in a directory of the `runtimepath`, such as `~/.config/nvim`.

## Changing it

```bash
npm install                      # the tree-sitter CLI, into node_modules
npm run generate                 # src/parser.c from grammar.js, for ABI 14, which Helix and Neovim read
npm test                         # the cases in test/corpus
npx tree-sitter parse -q ../../examples/**/*.end   # lists files with an ERROR
```

New syntax needs a rule here and a case in `test/corpus`. All examples and programs in `tests` parse without an
error, except those that are meant to have a syntax error. `npx tree-sitter test --update` writes the
expected trees again, which then have to be read.
