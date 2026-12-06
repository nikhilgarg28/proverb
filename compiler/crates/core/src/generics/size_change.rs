//! Finite size-change closure. This implementation uses indexed matrix buckets
//! and a work queue; the independent Lean reference uses lists of graphs.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Relation {
    Unknown,
    Weak,
    Strict,
}

impl Relation {
    fn then(self, next: Self) -> Self {
        match (self, next) {
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Strict, _) | (_, Self::Strict) => Self::Strict,
            _ => Self::Weak,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Edge {
    pub from: usize,
    pub to: usize,
    /// Row-major caller/callee argument relations.
    pub matrix: Vec<Relation>,
}

fn compose(arities: &[usize], first: &Edge, next: &Edge) -> Option<Edge> {
    if first.to != next.from {
        return None;
    }
    let (rows, middle, columns) = (arities[first.from], arities[first.to], arities[next.to]);
    let mut matrix = vec![Relation::Unknown; rows * columns];
    for row in 0..rows {
        for column in 0..columns {
            for k in 0..middle {
                let relation =
                    first.matrix[row * middle + k].then(next.matrix[k * columns + column]);
                let result = &mut matrix[row * columns + column];
                *result = (*result).max(relation);
            }
        }
    }
    Some(Edge {
        from: first.from,
        to: next.to,
        matrix,
    })
}

/// Strongly connected components that contain a directed cycle, including a
/// single vertex with a self edge. All destinations must be vertex indices.
pub fn cyclic_components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut seen = vec![false; edges.len()];
    let mut order = Vec::new();
    for first in 0..edges.len() {
        let mut stack = vec![(first, false)];
        while let Some((node, done)) = stack.pop() {
            if done {
                order.push(node);
                continue;
            }
            if seen[node] {
                continue;
            }
            seen[node] = true;
            stack.push((node, true));
            stack.extend(edges[node].iter().rev().map(|n| (*n, false)));
        }
    }
    let mut reverse = vec![Vec::new(); edges.len()];
    for (i, es) in edges.iter().enumerate() {
        for &j in es {
            reverse[j].push(i);
        }
    }
    seen.fill(false);
    let mut result = Vec::new();
    for node in order.into_iter().rev() {
        if seen[node] {
            continue;
        }
        let mut group = Vec::new();
        let mut stack = vec![node];
        while let Some(i) = stack.pop() {
            if seen[i] {
                continue;
            }
            seen[i] = true;
            group.push(i);
            stack.extend(&reverse[i]);
        }
        if group.len() > 1 || edges[node].contains(&node) {
            group.sort_unstable();
            result.push(group);
        }
    }
    result.sort_by_key(|g| g[0]);
    result
}

/// Every idempotent self graph must contain a strict diagonal. Looking only
/// for a decrease on each original edge incorrectly accepts growth/reset and
/// alternating branches with incompatible descending threads.
pub fn terminates(arities: &[usize], edges: &[Edge]) -> bool {
    if edges.iter().any(|edge| {
        arities
            .get(edge.from)
            .zip(arities.get(edge.to))
            .is_none_or(|(&a, &b)| a.checked_mul(b) != Some(edge.matrix.len()))
    }) {
        return false;
    }
    if edges.is_empty() {
        return true;
    }
    // Every path from a vertex back to itself lies entirely inside its SCC.
    // Edges between components cannot contribute an idempotent self graph.
    let mut outgoing = vec![Vec::new(); arities.len()];
    for edge in edges {
        outgoing[edge.from].push(edge.to);
    }
    let groups = cyclic_components(&outgoing);
    let mut membership = vec![None; arities.len()];
    for (id, nodes) in groups.iter().enumerate() {
        for &node in nodes {
            membership[node] = Some(id);
        }
    }
    let mut seeds = vec![BTreeSet::new(); groups.len()];
    for edge in edges {
        if let Some(id) = membership[edge.from]
            && membership[edge.to] == Some(id)
        {
            seeds[id].insert(edge.clone());
        }
    }
    seeds
        .into_iter()
        .all(|seed| component_terminates(arities, seed))
}

fn component_terminates(arities: &[usize], seeds: BTreeSet<Edge>) -> bool {
    let mut outgoing = BTreeMap::<usize, Vec<&Edge>>::new();
    for edge in &seeds {
        outgoing.entry(edge.from).or_default().push(edge);
    }
    let mut known = seeds.clone();
    let mut pending: VecDeque<_> = seeds.iter().cloned().collect();
    while let Some(path) = pending.pop_front() {
        if path.from == path.to {
            let n = arities[path.from];
            if !(0..n).any(|i| path.matrix[i * n + i] == Relation::Strict)
                && compose(arities, &path, &path).as_ref() == Some(&path)
            {
                return false;
            }
        }
        // Every nonempty path is either a seed or a shorter path followed
        // by one seed. Composition is associative, so extending only by
        // original edges computes the same closure without pairing all paths.
        for next in outgoing.get(&path.to).into_iter().flatten() {
            let extended = compose(arities, &path, next).expect("matching endpoints");
            if known.insert(extended.clone()) {
                pending.push_back(extended);
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use Relation::{Strict as S, Unknown as U, Weak as W};
    fn e(from: usize, to: usize, matrix: &[Relation]) -> Edge {
        Edge {
            from,
            to,
            matrix: matrix.to_vec(),
        }
    }
    // Independent fixed point over arbitrary pairs, including non-seed paths.
    fn all_pairs_terminate(arities: &[usize], edges: &[Edge]) -> bool {
        let mut paths: BTreeSet<_> = edges.iter().cloned().collect();
        loop {
            let mut closure = paths.clone();
            for left in &paths {
                for right in &paths {
                    closure.extend(compose(arities, left, right));
                }
            }
            if closure.len() == paths.len() {
                break;
            }
            paths = closure;
        }
        paths.iter().all(|path| {
            path.from != path.to || compose(arities, path, path).as_ref() != Some(path) || {
                let n = arities[path.from];
                (0..n).any(|i| path.matrix[i * n + i] == S)
            }
        })
    }

    #[test]
    fn right_extensions_preserve_multidimensional_descent() {
        let matrices: Vec<_> = (0..81)
            .map(|mut n| {
                std::array::from_fn::<_, 4, _>(|_| {
                    let relation = [U, W, S][n % 3];
                    n /= 3;
                    relation
                })
            })
            .collect();
        for m in &matrices {
            for n in &matrices {
                let edges = [e(0, 1, m), e(1, 0, n)];
                assert_eq!(
                    terminates(&[2, 2], &edges),
                    all_pairs_terminate(&[2, 2], &edges)
                );
            }
        }
    }

    #[test]
    fn splitting_components_preserves_the_full_closure_verdict() {
        // All digraphs on three vertices, with several assignments of
        // strict, weak, and missing descent on each present edge.
        for mask in 0..512 {
            for offset in 0..3 {
                let edges: Vec<_> = (0..9)
                    .filter(|bit| mask & (1 << bit) != 0)
                    .map(|bit| e(bit / 3, bit % 3, &[[U, W, S][(bit + offset) % 3]]))
                    .collect();
                let full = all_pairs_terminate(&[1; 3], &edges);
                assert_eq!(
                    terminates(&[1; 3], &edges),
                    full,
                    "mask {mask}, offset {offset}"
                );
            }
        }
    }

    #[test]
    fn complete_cycles_not_local_decreases() {
        assert!(terminates(&[2], &[e(0, 0, &[S, U, U, W])]));
        assert!(terminates(&[2], &[e(0, 0, &[S, U, U, U])]));
        assert!(terminates(&[2], &[e(0, 0, &[U, S, W, U])]));
        assert!(terminates(&[1, 1], &[e(0, 1, &[W]), e(1, 0, &[S])]));
        assert!(!terminates(&[1, 1], &[e(0, 1, &[S]), e(1, 0, &[U])]));
        assert!(!terminates(
            &[2],
            &[e(0, 0, &[S, U, U, U]), e(0, 0, &[U, U, U, S])]
        ));
        assert!(!terminates(&[1], &[e(0, 0, &[W])]));
        assert!(!terminates(&[0], &[e(0, 0, &[])]));
        assert!(!terminates(&[1], &[e(0, 1, &[S])]));
        assert!(!terminates(&[2], &[e(0, 0, &[S])]));
    }
}
