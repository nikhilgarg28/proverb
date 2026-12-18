//! Ordering and cycle queries for dense dependency graphs.

/// Visit each strongly connected component once, dependencies first.
/// Iterative Tarjan. Both stacks are reused across disconnected roots.
/// Each edge must name a node in the graph.
pub fn components(edges: &[Vec<usize>], mut visit: impl FnMut(&[usize])) {
    const NONE: usize = usize::MAX;
    let n = edges.len();
    let (mut index, mut low) = (vec![NONE; n], vec![0; n]);
    let (mut on_stack, mut stack) = (vec![false; n], Vec::new());
    let mut frames = Vec::new();
    let mut next = 0;
    for root in 0..n {
        if index[root] != NONE {
            continue;
        }
        // each frame: a node and how many of its edges are walked
        frames.push((root, 0));
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut k)) = frames.last_mut() {
            if let Some(&w) = edges[v].get(*k) {
                *k += 1;
                if index[w] == NONE {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    frames.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            frames.pop();
            if let Some(&(u, _)) = frames.last() {
                low[u] = low[u].min(low[v]);
            }
            if low[v] == index[v] {
                // Each suffix is scanned once, then removed. The consumer
                // can finish the component without allocating another list.
                let first = stack.iter().rposition(|&w| w == v).expect("root on stack");
                let members = &stack[first..];
                for &w in members {
                    on_stack[w] = false;
                }
                visit(members);
                stack.truncate(first);
            }
        }
    }
}

/// Include self edges, even in singleton components.
pub fn on_cycle(edges: &[Vec<usize>]) -> Vec<bool> {
    let mut cyclic = vec![false; edges.len()];
    components(edges, |members| {
        for &v in members {
            cyclic[v] = members.len() > 1 || edges[v].contains(&v);
        }
    });
    cyclic
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_three_node_graph_agrees_with_transitive_closure() {
        for bits in 0..512 {
            let edges: Vec<Vec<usize>> = (0..3)
                .map(|v| (0..3).filter(|w| bits & (1 << (3 * v + w)) != 0).collect())
                .collect();
            let mut reachable = [[false; 3]; 3];
            for (i, row) in edges.iter().enumerate() {
                for &j in row {
                    reachable[i][j] = true;
                }
            }
            for k in 0..3 {
                for i in 0..3 {
                    for j in 0..3 {
                        reachable[i][j] |= reachable[i][k] && reachable[k][j];
                    }
                }
            }
            let mut order = [None; 3];
            let mut next = 0;
            components(&edges, |members| {
                assert!(!members.is_empty());
                for &v in members {
                    assert_eq!(order[v].replace(next), None);
                }
                next += 1;
            });
            let cyclic = on_cycle(&edges);
            for i in 0..3 {
                assert!(order[i].is_some());
                assert_eq!(cyclic[i], reachable[i][i]);
                for j in 0..3 {
                    assert_eq!(
                        order[i] == order[j],
                        i == j || reachable[i][j] && reachable[j][i]
                    );
                    if reachable[i][j] {
                        assert!(order[j] <= order[i]);
                    }
                }
            }
        }
    }
}
