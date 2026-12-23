//! Generates LLVM IR, one file for each module.
//!
//! A module's file has its own functions, and every version of a generic function that they need,
//! from whichever module. The linker keeps one copy of those. Files are therefore independent, and
//! are generated in parallel.

mod emit;
mod layout;

use crate::checker::typed::Checked;
use crate::checker::types::*;
use crate::checker::ModuleError;
use crate::diagnostics::Diagnostic;
use crate::ir::Function;
use crate::lower::lower;
use crate::parallel;
use std::collections::HashMap;

pub const RUNTIME: &str = include_str!("runtime.c");

/// Finds line numbers, for messages of the compiled program.
pub struct File {
    path: String,
    /// Offset of each line.
    lines: Vec<usize>,
}

impl File {
    pub fn new(path: &str, text: &str) -> Self {
        let ends = text.chars().enumerate().filter(|(_, c)| *c == '\n');
        let lines = std::iter::once(0).chain(ends.map(|(offset, _)| offset + 1)).collect();
        File { path: path.to_string(), lines }
    }

    fn position(&self, offset: usize) -> String {
        let line = self.lines.partition_point(|start| *start <= offset);
        format!("{}:{}:{}", self.path, line, offset - self.lines[line - 1] + 1)
    }
}

/// The graphs of one module, in the order of the definitions.
#[derive(Debug)]
struct ModuleGraphs {
    funcs: Vec<Function>,
    consts: Vec<Function>,
}

struct Program<'a> {
    env: &'a Env,
    modules: Vec<ModuleGraphs>,
    /// The prelude comes first, like in `env`.
    files: Vec<File>,
}

/// The code of one module.
struct Generated {
    text: String,
    errors: Vec<ModuleError>,
    /// What each generated function calls, by symbol.
    calls: Vec<(String, Vec<String>)>,
    /// The symbols of this module's constants.
    consts: Vec<(String, ConstId)>,
}

/// The LLVM IR of every module, starting with the prelude. `sources` are the path and text of
/// the others. The first of them is the main module.
pub fn generate(
    checked: &Checked,
    sources: &[(String, &str)],
    threads: usize,
    trace: bool,
) -> Result<Vec<String>, Vec<ModuleError>> {
    let env = &checked.env;
    let modules: Vec<usize> = (0..env.modules.len()).collect();
    let graphs = parallel::map(threads, &modules, |module| {
        let bodies = &checked.modules[*module];
        let interface = &env.modules[*module];
        let funcs = interface.funcs.iter().zip(&bodies.funcs);
        let consts = interface.consts.iter().zip(&bodies.consts);
        ModuleGraphs {
            funcs: funcs.map(|(def, body)| lower(&def.params, &def.result, body)).collect(),
            consts: consts.map(|(def, body)| lower(&[], &def.ty, body)).collect(),
        }
    });
    if trace {
        println!("{:#?}", graphs);
    }
    let mut files = vec![File::new("prelude", "")];
    files.extend(sources.iter().map(|(path, text)| File::new(path, text)));
    let program = Program { env, modules: graphs, files };

    let main = match main_function(env) {
        Ok(main) => main,
        // The main module is the first of the sources.
        Err(error) => return Err(vec![(0, error)]),
    };
    let generated = parallel::map(threads, &modules, |module| {
        let main = Some(main).filter(|main| main.module == *module);
        emit::module(&program, *module, main)
    });

    let mut errors: Vec<ModuleError> =
        generated.iter().flat_map(|generated| generated.errors.iter().cloned()).collect();
    errors.extend(circular_constants(env, &generated));
    // Several modules can need the same function.
    errors.sort_by_key(|(module, error)| (*module, error.span.start, error.message.clone()));
    errors.dedup();
    if errors.is_empty() {
        Ok(generated.into_iter().map(|generated| generated.text).collect())
    } else {
        Err(errors.into_iter().map(|(module, error)| (module - 1, error)).collect())
    }
}

/// The program starts at `main` in the main module.
fn main_function(env: &Env) -> Result<FuncId, Diagnostic> {
    let module = PRELUDE + 1;
    let Some(Symbol::Func(id)) = env.modules[module].scope.get("main").copied() else {
        return Err(Diagnostic::new("the program needs a function `def main() -> i32`", 0..0));
    };
    let def = env.func(id);
    let gives_code = def.result == Ty::Prim(Prim::Int(32, true)) || def.result.is_unit();
    if !def.params.is_empty() || !def.generics.is_empty() || !gives_code || id.module != module {
        let message = "`main` must have the type `() -> i32` or `() -> ()`";
        return Err(Diagnostic::new(message, def.span.clone()));
    }
    Ok(id)
}

/// Constants whose value needs the constant itself, directly or through functions.
fn circular_constants(env: &Env, generated: &[Generated]) -> Vec<ModuleError> {
    let mut calls: HashMap<&str, &Vec<String>> = HashMap::new();
    for (caller, callees) in generated.iter().flat_map(|generated| &generated.calls) {
        calls.insert(caller, callees);
    }
    let groups = cycles(&calls);
    let mut errors = Vec::new();
    for (symbol, id) in generated.iter().flat_map(|generated| &generated.consts) {
        if groups.contains(&symbol.as_str()) {
            let def = env.const_(*id);
            let message = format!("the value of `{}` depends on itself", def.name);
            errors.push((id.module, Diagnostic::new(message, def.span.clone())));
        }
    }
    errors
}

/// The nodes that can reach themselves, by Tarjan's algorithm without recursion.
fn cycles<'a>(edges: &HashMap<&'a str, &'a Vec<String>>) -> std::collections::HashSet<&'a str> {
    #[derive(Clone, Copy)]
    struct Node {
        index: usize,
        low: usize,
        on_stack: bool,
    }
    let mut nodes: HashMap<&str, Node> = HashMap::new();
    let mut stack: Vec<&str> = Vec::new();
    let mut found = std::collections::HashSet::new();
    for root in edges.keys() {
        if nodes.contains_key(root) {
            continue;
        }
        // Each entry is a node, and how many of its edges were followed.
        let mut work: Vec<(&str, usize)> = vec![(root, 0)];
        while let Some((name, next)) = work.pop() {
            if next == 0 {
                let index = nodes.len();
                nodes.insert(name, Node { index, low: index, on_stack: true });
                stack.push(name);
            }
            let callees = edges.get(name).map_or(&[][..], |callees| callees);
            if let Some(callee) = callees.get(next) {
                work.push((name, next + 1));
                match nodes.get(callee.as_str()).copied() {
                    None => work.push((callee, 0)),
                    Some(other) if other.on_stack => {
                        let node = nodes.get_mut(name).expect("visited");
                        node.low = node.low.min(other.index);
                    }
                    Some(_) => {}
                }
                continue;
            }
            let node = nodes[name];
            if let Some((parent, _)) = work.last() {
                let parent = nodes.get_mut(parent).expect("visited");
                parent.low = parent.low.min(node.low);
            }
            if node.low == node.index {
                let start = stack.iter().rposition(|other| *other == name).expect("on the stack");
                let group = stack.split_off(start);
                let calls_itself = callees.iter().any(|callee| callee == name);
                for member in &group {
                    nodes.get_mut(member).expect("visited").on_stack = false;
                    if group.len() > 1 || calls_itself {
                        found.insert(*member);
                    }
                }
            }
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_cycles() {
        let graph = [("a", "b c"), ("b", "d"), ("c", "e"), ("d", "b"), ("e", ""), ("f", "f"), ("g", "a x")];
        let graph: Vec<(&str, Vec<String>)> = graph
            .iter()
            .map(|(from, to)| (*from, to.split_whitespace().map(str::to_string).collect()))
            .collect();
        let edges = graph.iter().map(|(from, to)| (*from, to)).collect();
        let mut found: Vec<_> = cycles(&edges).into_iter().collect();
        found.sort();
        assert_eq!(found, ["b", "d", "f"]);
    }

    #[test]
    fn positions_count_characters() {
        let file = File::new("a.alg", "é\nxy\n\nz");
        let positions = [0, 1, 2, 4, 5, 6].map(|offset| file.position(offset));
        assert_eq!(positions, ["a.alg:1:1", "a.alg:1:2", "a.alg:2:1", "a.alg:2:3", "a.alg:3:1", "a.alg:4:1"]);
    }
}
