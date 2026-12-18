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
/// Unify a call with a candidate head, observing both sets of parameters
/// under the same solution. A strict subterm is decreasing. Disjoint
/// variables carry no dependency. Unresolved projections are conservative.
pub(crate) fn parameter_flows(
    actual: &[Pattern],
    formal: &[Pattern],
    observations: &[Pattern],
    caller_count: usize,
    unknown: bool,
    mut emit: impl FnMut(usize, usize, bool),
) {
    let Some(observed) = solve_observed(
        actual.iter().cloned().zip(formal.iter().cloned()).collect(),
        observations,
    ) else {
        return;
    };
    for (a, caller) in observed[..caller_count].iter().enumerate() {
        for (b, callee) in observed[caller_count..].iter().enumerate() {
            let grows = if unknown {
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
            emit(a, b, grows);
        }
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
