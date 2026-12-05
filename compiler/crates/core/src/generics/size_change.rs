//! Finite size-change closure. This implementation uses indexed matrix buckets
//! and a work queue; the independent Lean reference uses lists of graphs.

use std::collections::{BTreeSet, VecDeque};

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

fn component_terminates(arities: &[usize], mut known: BTreeSet<Edge>) -> bool {
    let mut pending: VecDeque<Edge> = known.iter().cloned().collect();
    while let Some(edge) = pending.pop_front() {
        let mut new = Vec::new();
        for other in &known {
            for combined in [
                compose(arities, &edge, other),
                compose(arities, other, &edge),
            ]
            .into_iter()
            .flatten()
            {
                if combined.from == combined.to
                    && compose(arities, &combined, &combined).as_ref() == Some(&combined)
                {
                    let n = arities[combined.from];
                    if !(0..n).any(|i| combined.matrix[i * n + i] == Relation::Strict) {
                        return false;
                    }
                }
                if !known.contains(&combined) {
                    new.push(combined);
                }
            }
        }
        for edge in new {
            if known.insert(edge.clone()) {
                pending.push_back(edge);
            }
        }
    }
    known.iter().all(|edge| {
        edge.from != edge.to || compose(arities, edge, edge).as_ref() != Some(edge) || {
            let n = arities[edge.from];
            (0..n).any(|i| edge.matrix[i * n + i] == Relation::Strict)
        }
    })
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
                let full = component_terminates(&[1; 3], edges.iter().cloned().collect());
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
