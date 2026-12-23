use std::collections::{HashMap, HashSet};
use std::hash::Hash;

/// The nodes that can reach themselves, by Tarjan's algorithm without recursion.
pub fn cycles<N: Copy + Eq + Hash>(edges: &HashMap<N, Vec<N>>) -> HashSet<N> {
    #[derive(Clone, Copy)]
    struct Node {
        index: usize,
        low: usize,
        on_stack: bool,
    }
    let mut nodes: HashMap<N, Node> = HashMap::new();
    let mut stack: Vec<N> = Vec::new();
    let mut found = HashSet::new();
    for root in edges.keys() {
        if nodes.contains_key(root) {
            continue;
        }
        // Each entry is a node, and how many of its edges were followed.
        let mut work: Vec<(N, usize)> = vec![(*root, 0)];
        while let Some((name, next)) = work.pop() {
            if next == 0 {
                let index = nodes.len();
                nodes.insert(name, Node { index, low: index, on_stack: true });
                stack.push(name);
            }
            let targets = edges.get(&name).map_or(&[][..], |targets| targets);
            if let Some(target) = targets.get(next) {
                work.push((name, next + 1));
                match nodes.get(target).copied() {
                    None => work.push((*target, 0)),
                    Some(other) if other.on_stack => {
                        let node = nodes.get_mut(&name).expect("visited");
                        node.low = node.low.min(other.index);
                    }
                    Some(_) => {}
                }
                continue;
            }
            let node = nodes[&name];
            if let Some((parent, _)) = work.last() {
                let parent = nodes.get_mut(parent).expect("visited");
                parent.low = parent.low.min(node.low);
            }
            if node.low == node.index {
                let start = stack.iter().rposition(|other| *other == name).expect("on the stack");
                let group = stack.split_off(start);
                for member in &group {
                    nodes.get_mut(member).expect("visited").on_stack = false;
                    if group.len() > 1 || targets.contains(&name) {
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
        let edges = graph.map(|(from, to)| (from, to.split_whitespace().collect())).into();
        let mut found: Vec<_> = cycles(&edges).into_iter().collect();
        found.sort();
        assert_eq!(found, ["b", "d", "f"]);
    }
}
