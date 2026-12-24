//! Finite instantiation over parameter flow graphs, independent of
//! the syntax used to collect calls and type applications.
use crate::{Pattern, solve_observed};
use std::collections::BTreeSet;

fn contains(part: &Pattern, whole: &Pattern) -> bool {
    part == whole
        || match whole {
            Pattern::Variable(_) => false,
            Pattern::Constructor(_, cs) => cs.iter().any(|c| contains(part, c)),
        }
}
fn variables(p: &Pattern, out: &mut BTreeSet<usize>) {
    match p {
        Pattern::Variable(v) => {
            out.insert(*v);
        }
        Pattern::Constructor(_, cs) => {
            for c in cs {
                variables(c, out);
            }
        }
    }
}
/// Only local parameter positions participate in unification. Never
/// cache a program index, a call location or a cycle verdict.
#[derive(Hash, PartialEq, Eq)]
pub struct Query {
    pub actual: Vec<Pattern>,
    pub formal: Vec<Pattern>,
    pub callers: usize,
    pub callees: usize,
    pub unknown: bool,
}

pub fn variable(i: usize, side: usize) -> Pattern {
    Pattern::Variable(2 * i + side)
}

impl Query {
    /// Unify a call and candidate together. A strict subterm decreases,
    /// disjoint variables have no dependency, and projections can grow.
    pub fn solve(&self) -> Vec<(usize, usize, bool)> {
        let observed: Vec<_> = (0..self.callers)
            .map(|i| variable(i, 0))
            .chain((0..self.callees).map(|i| variable(i, 1)))
            .collect();
        let mut edges = Vec::new();
        let equations = self
            .actual
            .iter()
            .cloned()
            .zip(self.formal.iter().cloned())
            .collect();
        let Some(observed) = solve_observed(equations, &observed) else {
            return edges;
        };
        for (a, caller) in observed[..self.callers].iter().enumerate() {
            for (b, callee) in observed[self.callers..].iter().enumerate() {
                let grows = if self.unknown {
                    true
                } else if contains(callee, caller) {
                    false
                } else {
                    let mut av = BTreeSet::new();
                    let mut bv = BTreeSet::new();
                    variables(caller, &mut av);
                    variables(callee, &mut bv);
                    if av.is_disjoint(&bv) {
                        continue;
                    }
                    true
                };
                edges.push((a, b, grows));
            }
        }
        edges
    }
}

/// Return the first growing edge on a cycle, retaining its source location
/// through the caller's parallel list of origins.
pub fn growing_edge(count: usize, flows: &[(usize, usize, bool)]) -> Option<usize> {
    growing_edges(count, flows).1.first().copied()
}

/// Every growing edge on a cycle, in the order of `flows`, after the
/// component of each parameter, which is empty when no edge grows.
pub fn growing_edges(count: usize, flows: &[(usize, usize, bool)]) -> (Vec<usize>, Vec<usize>) {
    if !flows.iter().any(|&(_, _, grows)| grows) {
        return (vec![], vec![]);
    }
    let mut adjacency = vec![vec![]; count];
    for &(a, b, _) in flows {
        adjacency[a].push(b);
    }
    // An edge has a path back precisely when both ends belong to
    // one component. Choose in source order, independent of DFS order.
    let mut root = vec![0; count];
    proverb_work::graph::components(&adjacency, |members| {
        for &m in members {
            root[m] = members[0];
        }
    });
    let edges = (0..flows.len())
        .filter(|&i| {
            let (a, b, grows) = flows[i];
            grows && root[a] == root[b]
        })
        .collect();
    (root, edges)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deep_parameter_chain_is_finite_until_the_last_edge_closes_it() {
        let count = 32_768;
        let mut flows: Vec<_> = (1..count).map(|i| (i - 1, i, true)).collect();
        assert_eq!(growing_edge(count, &flows), None);
        flows.push((count - 1, count / 2, false));
        assert_eq!(growing_edge(count, &flows), Some(count / 2));
    }

    #[test]
    fn first_growing_edge_with_a_return_path_wins() {
        let flows = [(0, 1, true), (2, 3, true), (1, 1, true), (3, 2, false)];
        assert_eq!(growing_edge(4, &flows), Some(1));
        assert_eq!(growing_edge(4, &flows[..3]), Some(2));
        assert_eq!(growing_edge(4, &flows[..2]), None);
        assert_eq!(growing_edge(2, &[(0, 1, false), (1, 0, false)]), None);
    }

    #[test]
    fn equal_equations_can_observe_different_parameters_or_projections() {
        let mut memo = std::collections::HashMap::new();
        let mut solve = |callees, unknown| {
            let q = Query {
                actual: vec![variable(0, 0)],
                formal: vec![variable(0, 1)],
                callers: 1,
                callees,
                unknown,
            };
            memo.entry(q).or_insert_with_key(Query::solve).clone()
        };
        assert_eq!(solve(1, false), [(0, 0, false)]);
        assert_eq!(solve(1, true), [(0, 0, true)]);
        assert_eq!(solve(2, true), [(0, 0, true), (0, 1, true)]);
        assert_eq!(solve(1, false), [(0, 0, false)]);
        assert_eq!(memo.len(), 3);
    }
}
