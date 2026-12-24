# End for Visual Studio Code

Shows mistakes while you type, types and comments of what is under the mouse, and types of variables. Finds definitions and
references, suggests what fits, and renames things in all files, also in programs that use a library.

It needs the compiler, `alg-lang`. From the root of this repository:

```bash
cargo install --path .
```

Then link the extension, and start the editor again:

```bash
cd editors/vscode && npm install && ln -s "$PWD" ~/.vscode/extensions/end-lang
```

If the compiler is not in your `PATH`, set `end.compiler` to where it is.

## Other editors

Every editor with support for the language server protocol can use `alg-lang lsp`.

Neovim 0.11, in `init.lua`:

```lua
vim.filetype.add({ extension = { ["end"] = "end" } })
vim.lsp.config("end", { cmd = { "alg-lang", "lsp" }, filetypes = { "end" }, root_markers = { "end.toml", ".git" } })
vim.lsp.enable("end")
```

Helix, in `languages.toml`:

```toml
[language-server.end]
command = "alg-lang"
args = ["lsp"]

[[language]]
name = "end"
scope = "source.end"
file-types = ["end"]
comment-token = "#"
indent = { tab-width = 4, unit = "    " }
roots = ["end.toml"]
language-servers = ["end"]
```
