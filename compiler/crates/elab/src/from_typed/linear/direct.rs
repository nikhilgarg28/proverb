//! A natural inequality that is a chain of comparisons in scope needs no
//! refutation: transitivity alone proves it.

use super::*;

/// Whether no fact would split the problem into cases.
pub(super) fn unsplit(st: &Store, facts: &[Fact]) -> bool {
    facts.iter().all(|f| matches!(f, Fact::Le(..))) && subtractions(st, facts).is_empty()
}

/// Search in premise order, remembering only how we first reached each
/// endpoint. Even a strict edge may be used as a weak one. The reverse
/// is never allowed. The number of premises is bounded by the solver.
pub(super) fn path(st: &mut Store, edges: &[Input], start: Tm, end: Tm) -> Option<Tm> {
    let mut queue = vec![(start, None::<(usize, &Input)>)];
    let mut head = 0;
    while head < queue.len() {
        let from = queue[head].0;
        if from == end {
            break;
        }
        let strict = succ(st, from);
        for edge in edges {
            if (edge.lhs == from || edge.lhs == strict)
                && !queue.iter().any(|(t, _)| *t == edge.rhs)
            {
                queue.push((edge.rhs, Some((head, edge))));
            }
        }
        head += 1;
    }
    let mut chain = Vec::new();
    while let Some((parent, edge)) = queue.get(head)?.1 {
        chain.push((queue[parent].0, edge));
        head = parent;
    }
    let mut proof = None;
    for (from, edge) in chain.into_iter().rev() {
        let mut link = edge.proof;
        if edge.lhs != from {
            link = tm!(st, ["Nat.lt_le" from (edge.rhs) link]);
        }
        proof = Some(match proof {
            None => link,
            Some(prefix) => tm!(st, ["Nat.le_trans" start from (edge.rhs) prefix link]),
        });
    }
    proof
}

#[cfg(test)]
mod tests {
    use super::super::super::trees::prop;
    use super::super::written::*;
    use super::super::{Encoding, FACTS, GaveUp, Scope, prove, prove_id};
    use proverb_core::chapter13 as c;

    #[test]
    fn strict_path_uses_only_the_winning_premises() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let (x, y, z) = (var("x"), var("y"), var("z"));
        let mut l = vec![
            ("x".into(), prop(st, &nat_ty())),
            ("y".into(), prop(st, &nat_ty())),
            ("z".into(), prop(st, &nat_ty())),
            ("dead".into(), prop(st, &le(succ(x.clone()), nat(100)))),
            ("first".into(), prop(st, &le(succ(x.clone()), y.clone()))),
            ("last".into(), prop(st, &le(succ(y.clone()), z.clone()))),
        ];
        let goal = id(st, &le(succ(x.clone()), z.clone()));
        let proof = prove(&k, st, &l, goal).unwrap();
        assert!(names(st, proof, "Nat.le_trans"));
        assert!(names(st, proof, "Nat.lt_le"));
        assert!(!names(st, proof, "dead"));
        assert!(!names(st, proof, "Lin.farkas"));
        // A weak first link cannot stand in for the strict one.
        l[4].1 = prop(st, &le(x.clone(), y.clone()));
        let a = c::LogicalTy::Ty { r#type: goal };
        assert!(!k.has_type(st, &l, &proof, &a));
        l[5].1 = prop(st, &le(y.clone(), z));
        assert!(prove_id(&k, st, &l, goal, None).is_err());
        l.push(("cycle".into(), prop(st, &le(y, x))));
        assert!(prove_id(&k, st, &l, goal, None).is_err());
    }

    #[test]
    fn a_goal_no_path_reaches_is_a_scaled_sum_of_its_premises() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let (x, y, a, b) = (app(var("f"), var("x")), var("y"), var("a"), var("b"));
        let to_nat = c::tree::pi(nat_ty(), nat_ty());
        let mut l = vec![
            ("x".into(), prop(st, &nat_ty())),
            ("y".into(), prop(st, &nat_ty())),
            ("a".into(), prop(st, &nat_ty())),
            ("b".into(), prop(st, &nat_ty())),
            ("f".into(), prop(st, &to_nat)),
            ("p".into(), prop(st, &le(x.clone(), a.clone()))),
            ("q".into(), prop(st, &le(y.clone(), b.clone()))),
        ];
        let goal = id(st, &le(add(twice(x), y), add(twice(a), b)));
        let mut scope = Scope::new(&k, &l);
        let [direct, compact] = [Encoding::Direct, Encoding::Compact]
            .map(|encoding| scope.build(st, goal, None, encoding).unwrap());
        assert_eq!(direct, compact);
        assert!(names(st, direct, "Lin.sum"));
        assert!(names(st, direct, "Lin.scale_le"));
        let ty = c::LogicalTy::Ty { r#type: goal };
        assert!(k.has_type(st, &l, &direct, &ty));
        l.pop();
        assert!(!k.has_type(st, &l, &direct, &ty));
    }

    #[test]
    fn a_direct_premise_still_obeys_the_fact_limit() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let goal = le(var("x"), var("y"));
        let mut l = vec![
            ("x".into(), prop(st, &nat_ty())),
            ("y".into(), prop(st, &nat_ty())),
        ];
        l.extend((0..FACTS).map(|i| (format!("h{i}"), prop(st, &goal))));
        let one_more = prop(st, &goal);
        let goal = id(st, &goal);
        // The limit counts the facts in scope, not the goal's negation.
        assert!(prove_id(&k, st, &l, goal, None).is_ok());
        l.push(("one_more".into(), one_more));
        assert_eq!(
            prove_id(&k, st, &l, goal, None),
            Err(GaveUp::Cap("facts", FACTS))
        );
    }
}
