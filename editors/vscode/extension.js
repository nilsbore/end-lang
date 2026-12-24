// Starts `dacapo lsp`, which does all of the work.
const path = require("path");
const vscode = require("vscode");
const { LanguageClient } = require("vscode-languageclient/node");

let client;

const dacapo = () => vscode.workspace.getConfiguration("end").get("dacapo");

async function start() {
    const server = { command: dacapo(), args: ["lsp"] };
    client = new LanguageClient("end", "End", server, {
        documentSelector: [{ scheme: "file", language: "end" }],
        // Files that are changed by something else, such as `git`.
        synchronize: { fileEvents: vscode.workspace.createFileSystemWatcher("**/{*.end,dacapo.toml}") },
    });
    try {
        await client.start();
    } catch (error) {
        vscode.window.showErrorMessage(`Cannot start \`${dacapo()} lsp\`. Set "end.dacapo" to the path of dacapo.`);
    }
}

function test() {
    const file = vscode.window.activeTextEditor?.document.uri.fsPath;
    if (!file) return;
    const terminal = vscode.window.createTerminal({ name: "End tests", cwd: path.dirname(file) });
    terminal.show();
    // In a package, this finds the `dacapo.toml` around it.
    terminal.sendText(`"${dacapo()}" test`);
}

exports.activate = async (context) => {
    context.subscriptions.push(
        vscode.commands.registerCommand("end.restart", async () => {
            await client?.stop().catch(() => {});
            await start();
        }),
        vscode.commands.registerCommand("end.test", test),
    );
    await start();
};

exports.deactivate = () => client?.stop();
