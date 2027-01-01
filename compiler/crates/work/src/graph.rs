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

/// Indices of edges on a cycle through a marked edge (RFC 0244).
/// A single SCC pass finds a witness. Only on failure, recover one
/// return path by breadth first search. Both passes are linear.
pub fn marked_cycle<K: Copy + Eq + std::hash::Hash>(steps: &[(K, K, bool)]) -> Option<Vec<usize>> {
    marked_cycle_with(steps, |_| {})
}

/// Also quarantine every marked step on a cycle, even in independent
/// components, before continuing diagnostics on a rejected program.
pub fn marked_cycle_with<K: Copy + Eq + std::hash::Hash>(
    steps: &[(K, K, bool)],
    mut reject: impl FnMut(K),
) -> Option<Vec<usize>> {
    if !steps.iter().any(|e| e.2) {
        return None;
    }
    let mut ids = std::collections::HashMap::new();
    let mut id = |key| {
        let n = ids.len();
        *ids.entry(key).or_insert(n)
    };
    let arcs: Vec<_> = steps.iter().map(|&(a, b, m)| (id(a), id(b), m)).collect();
    let mut edges = vec![Vec::new(); ids.len()];
    for &(a, b, _) in &arcs {
        edges[a].push(b);
    }
    let mut component = vec![0; ids.len()];
    components(&edges, |members| {
        for &v in members {
            component[v] = members[0];
        }
    });
    let mut first = None;
    for (i, &(a, b, m)) in arcs.iter().enumerate() {
        if m && component[a] == component[b] {
            reject(steps[i].0);
            first.get_or_insert(i);
        }
    }
    let first = first?;
    let (end, start, _) = arcs[first];
    let mut from = vec![usize::MAX; ids.len()];
    let mut todo = std::collections::VecDeque::from([start]);
    from[start] = start;
    while let Some(v) = todo.pop_front() {
        if v == end {
            break;
        }
        for &w in &edges[v] {
            if from[w] == usize::MAX {
                from[w] = v;
                todo.push_back(w);
            }
        }
    }
    let mut incoming = vec![0; ids.len()];
    for (i, &(a, b, _)) in arcs.iter().enumerate().rev() {
        if from[b] == a {
            incoming[b] = i;
        }
    }
    let mut path = vec![];
    let mut at = end;
    while at != start {
        path.push(incoming[at]);
        at = from[at];
    }
    path.push(first);
    path.reverse();
    Some(path)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn marked_returns() {
        let mut edges = vec![(0, 1, false), (1, 0, false), (1, 2, true)];
        assert_eq!(marked_cycle(&edges), None);
        edges.extend([(2, 3, false), (3, 1, false)]);
        assert_eq!(marked_cycle(&edges), Some(vec![2, 3, 4]));
        assert_eq!(marked_cycle(&[(5, 5, true)]), Some(vec![0]));
    }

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
