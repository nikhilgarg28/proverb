//! Rust that `flow.prvb` needs: the prototype can't pass a closure to Rust.

/// For each node, the first member of its component.
pub fn component_roots(edges: &[Vec<usize>]) -> Vec<usize> {
    let mut root = vec![0; edges.len()];
    proverb_work::graph::components(edges, |members| {
        for &m in members {
            root[m] = members[0];
        }
    });
    root
}
