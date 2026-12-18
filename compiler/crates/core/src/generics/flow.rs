//! Finite instantiation over parameter flow graphs, independent of
//! the syntax used to collect calls.
use proverb_unify::{Pattern, solve_observed};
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
pub(super) struct Query {
    pub actual: Vec<Pattern>,
    pub formal: Vec<Pattern>,
    pub callers: usize,
    pub callees: usize,
    pub unknown: bool,
}

pub(super) fn variable(i: usize, side: usize) -> Pattern {
    Pattern::Variable(2 * i + side)
}

impl Query {
    /// Unify a call and candidate together. A strict subterm decreases,
    /// disjoint variables have no dependency, and projections can grow.
    pub(super) fn solve(&self) -> Vec<(usize, usize, bool)> {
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
pub(crate) fn growing_edge(count: usize, flows: &[(usize, usize, bool)]) -> Option<usize> {
    let mut adjacency = vec![vec![]; count];
    for &(a, b, _) in flows {
        adjacency[a].push(b);
    }
    let mut visited = vec![0; count];
    let mut pending = Vec::new();
    for (i, &(a, b, grows)) in flows.iter().enumerate() {
        if !grows {
            continue;
        }
        pending.push(b);
        while let Some(at) = pending.pop() {
            if at == a {
                return Some(i);
            }
            if visited[at] != i + 1 {
                visited[at] = i + 1;
                pending.extend(&adjacency[at]);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_equations_can_observe_different_parameters_or_projections() {
        let mut memo = crate::intern::FxMap::default();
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
