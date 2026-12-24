// Starts `alg-lang lsp`, which does all of the work.
const path = require("path");
const vscode = require("vscode");
const { LanguageClient } = require("vscode-languageclient/node");

let client;

const compiler = () => vscode.workspace.getConfiguration("end").get("compiler");

async function start() {
    const server = { command: compiler(), args: ["lsp"] };
    client = new LanguageClient("end", "End", server, {
        documentSelector: [{ scheme: "file", language: "end" }],
        // Files that are changed by something else, such as `git`.
        synchronize: { fileEvents: vscode.workspace.createFileSystemWatcher("**/{*.end,end.toml}") },
    });
    try {
        await client.start();
    } catch (error) {
        vscode.window.showErrorMessage(`Cannot start \`${compiler()} lsp\`. Set "end.compiler" to the path of the compiler.`);
    }
}

function test() {
    const file = vscode.window.activeTextEditor?.document.uri.fsPath;
    if (!file) return;
    const terminal = vscode.window.createTerminal({ name: "End tests", cwd: path.dirname(file) });
    terminal.show();
    // In a package, this finds the `end.toml` around it.
    terminal.sendText(`"${compiler()}" test`);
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
