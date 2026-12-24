//! First-order heads shared by source coherence and Core instantiation.
//! The callers choose the constructors and variable identities. Neither
//! source declarations nor Core terms are part of this interface.
pub mod flow;

use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Pattern {
    Variable(usize),
    Constructor(String, Vec<Pattern>),
}

fn chase<'a>(mut p: &'a Pattern, bindings: &'a BTreeMap<usize, Pattern>) -> &'a Pattern {
    while let Pattern::Variable(v) = p {
        if let Some(t) = bindings.get(v) {
            p = t;
        } else {
            break;
        }
    }
    p
}
fn occurs(v: usize, p: &Pattern, bindings: &BTreeMap<usize, Pattern>) -> bool {
    match chase(p, bindings) {
        Pattern::Variable(w) => v == *w,
        Pattern::Constructor(_, cs) => cs.iter().any(|c| occurs(v, c, bindings)),
    }
}

pub fn overlaps(equations: Vec<(Pattern, Pattern)>) -> bool {
    solve_observed(equations, &[]).is_some()
}

/// Unify scoped heads and apply the same solution to size observations.
pub fn solve_observed(
    mut equations: Vec<(Pattern, Pattern)>,
    observed: &[Pattern],
) -> Option<Vec<Pattern>> {
    let mut bindings = BTreeMap::new();
    while let Some((a, b)) = equations.pop() {
        let (a, b) = (chase(&a, &bindings), chase(&b, &bindings));
        if a == b {
            continue;
        }
        match (a, b) {
            (Pattern::Variable(v), t) | (t, Pattern::Variable(v)) => {
                if occurs(*v, t, &bindings) {
                    return None;
                }
                bindings.insert(*v, t.clone());
            }
            (Pattern::Constructor(a, as_), Pattern::Constructor(b, bs)) => {
                if a != b || as_.len() != bs.len() {
                    return None;
                }
                equations.extend(as_.iter().cloned().zip(bs.iter().cloned()));
            }
        }
    }
    fn apply(p: &Pattern, bindings: &BTreeMap<usize, Pattern>) -> Pattern {
        match chase(p, bindings) {
            Pattern::Variable(v) => Pattern::Variable(*v),
            Pattern::Constructor(n, cs) => {
                Pattern::Constructor(n.clone(), cs.iter().map(|c| apply(c, bindings)).collect())
            }
        }
    }
    Some(observed.iter().map(|p| apply(p, &bindings)).collect())
}

#[cfg(test)]
mod tests {
    use super::{
        Pattern::{Constructor, Variable},
        overlaps, solve_observed,
    };

    #[test]
    fn observations_follow_the_same_solution_as_the_heads() {
        let wrap = |t| Constructor("Wrap".into(), vec![t]);
        let atom = Constructor("Atom".into(), vec![]);
        let equations = vec![
            (Variable(0), wrap(Variable(1))),
            (Variable(1), atom.clone()),
        ];
        assert_eq!(
            solve_observed(equations, &[Variable(1), Variable(0)]),
            Some(vec![atom.clone(), wrap(atom)])
        );
    }

    #[test]
    fn repeated_variables_cannot_hide_an_infinite_type_or_conflicting_heads() {
        let x = Variable(0);
        let y = Variable(1);
        assert!(!overlaps(vec![
            (x.clone(), y.clone()),
            (y, Constructor("Wrap".into(), vec![x.clone()]))
        ]));
        assert!(!overlaps(vec![
            (x.clone(), Constructor("First".into(), vec![])),
            (x, Constructor("Second".into(), vec![]))
        ]));
    }
}
