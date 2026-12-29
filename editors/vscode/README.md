# End for Visual Studio Code

Shows mistakes while you type, types and comments of what is under the mouse, and types of variables. Finds definitions and
references, suggests what fits, and formats files. Renames things in all files, also in programs that use a library.

It needs `dacapo`, the tool for packages. From the root of this repository:

```bash
cargo install --path .
```

Then link the extension, and start the editor again:

```bash
cd editors/vscode && npm install && ln -s "$PWD" ~/.vscode/extensions/end-lang
```

If `dacapo` is not in your `PATH`, set `end.dacapo` to where it is.

## Other editors

Every editor with support for the language server protocol can use `dacapo lsp`.

Neovim 0.11, in `init.lua`:

```lua
vim.filetype.add({ extension = { ["end"] = "end" } })
vim.lsp.config("end", { cmd = { "dacapo", "lsp" }, filetypes = { "end" }, root_markers = { "dacapo.toml", ".git" } })
vim.lsp.enable("end")
```

Helix, in `languages.toml`:

```toml
[language-server.end]
command = "dacapo"
args = ["lsp"]

[[language]]
name = "end"
scope = "source.end"
file-types = ["end"]
comment-token = "#"
indent = { tab-width = 4, unit = "    " }
roots = ["dacapo.toml"]
language-servers = ["end"]
```

Colors in Helix and Neovim come from the tree-sitter grammar in `editors/tree-sitter-end`, whose README says how to install it.
