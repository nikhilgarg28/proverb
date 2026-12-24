//! Two ways to emit an unsplit natural inequality after numeric search.
//! A path needs no refutation. A weighted refutation can share its
//! coefficient expressions directly in the Core store.

use super::*;
use c::{Tm as Id, TmTree as T, terms::mk};

pub(super) fn unsplit(facts: &[Fact]) -> bool {
    let mut subs = Vec::new();
    facts.iter().all(|fact| {
        let Fact::Le(a, b, _) = fact else {
            return false;
        };
        subtractions(a, &mut subs);
        subtractions(b, &mut subs);
        subs.is_empty()
    })
}

/// Search in premise order, remembering only how we first reached each
/// endpoint. Even a strict edge may be used as a weak one. The reverse
/// is never allowed. The number of premises is bounded by the solver.
pub(super) fn path(edges: &[Input], start: &T, end: &T) -> Option<T> {
    let mut queue = vec![(start, None::<(usize, &Input)>)];
    let mut head = 0;
    while head < queue.len() {
        let from = queue[head].0;
        if from == end {
            break;
        }
        let strict = succ(from.clone());
        for edge in edges {
            if (&edge.lhs == from || edge.lhs == strict)
                && !queue.iter().any(|(t, _)| **t == edge.rhs)
            {
                queue.push((&edge.rhs, Some((head, edge))));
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
        let mut link = edge.proof.clone();
        if &edge.lhs != from {
            link = apps(konst("Nat.lt_le"), [from.clone(), edge.rhs.clone(), link]);
        }
        proof = Some(match proof {
            None => link,
            Some(prefix) => apps(
                konst("Nat.le_trans"),
                [start.clone(), from.clone(), edge.rhs.clone(), prefix, link],
            ),
        });
    }
    proof
}

/// Bind the leaf's named variables once. Innermost first, the binders
/// are the environment (in the body only), shared lets and the negation
/// of the goal. Local binders inside a leaf are handled by binding::bind.
struct Scope<'a> {
    shared: &'a [(T, T)],
    negative: &'a str,
}

impl Scope<'_> {
    fn put(&self, st: &mut Store, t: T, offset: u32) -> Option<Id> {
        let t = binding::bind(t, &|u| {
            if matches!(u, T::Var { x } if x == self.negative) {
                return Some(offset + self.shared.len() as u32);
            }
            if trivial(u) {
                return None;
            }
            self.shared
                .iter()
                .position(|(v, _)| v == u)
                .map(|i| i as u32 + offset)
        })?;
        Some(c::tree::id(st, &t))
    }
}

struct Builder<'a> {
    scope: Scope<'a>,
    inputs: &'a [Input],
    leaf: Proof<'a>,
    env: Id,
    n: Id,
}

impl Builder<'_> {
    fn balanced(&self, st: &mut Store, terms: &[(usize, Z)]) -> Option<Certificate<Id>> {
        debug_assert!(!terms.is_empty());
        if let [(index, weight)] = terms {
            let Certificate(proof, values) = self.leaf.fact(&self.inputs[*index]);
            let mut put = |v| self.scope.put(st, v, 1);
            let h = put(proof)?;
            let [c, a, d, b] = values.map(&mut put);
            let leaf = Certificate(h, [c?, a?, d?, b?]);
            if weight.is_one() {
                return Some(leaf);
            }
            let k = mk::nat(st, weight);
            return Some(leaf.scale(st, self.env, self.n, k));
        }
        let (left, right) = terms.split_at(terms.len() / 2);
        let left = self.balanced(st, left)?;
        let right = self.balanced(st, right)?;
        Some(left.plus(st, self.env, self.n, right))
    }
}

pub(super) fn stored(st: &mut Store, case: &Case, x: &T, y: &T, negative: &str) -> Option<Id> {
    // The table mentions every atom (and therefore every shared part).
    // Numeral expressions can be dead, so leave those to the tree pass.
    if !case.atoms.numerals.is_empty() {
        return None;
    }
    let terms = case.plan.weights(&case.last)?;
    let shared = share_candidates(&case.atoms);
    let used = vec![true; shared.len()];
    let shared = share_order(shared, used);
    let entries: Vec<_> = case.atoms.terms.iter().cloned().enumerate().collect();
    let env = mk::bound(st, 0);
    let n = mk::nat(st, entries.len());
    let builder = Builder {
        scope: Scope {
            shared: &shared,
            negative,
        },
        inputs: &case.inputs,
        leaf: Proof {
            env: c::tree::bound(0),
            n: entries.len(),
            prefix: "",
            rows: vec![],
        },
        env,
        n,
    };
    let cert = builder.balanced(st, &terms)?;
    let yes = c::tree::id(st, &decided(true));
    let body = cert.contradiction(st, env, n, yes);
    let nat = mk::c(st, "Nat", &[]);
    let ty = mk::pi(st, nat, nat);
    let value = builder.scope.put(st, table(&entries, num(0)), 0)?;
    let mut out = mk::let_e(st, ty, value, body);
    for (i, (term, ty)) in shared.iter().enumerate() {
        let outer = Scope {
            shared: &shared[i + 1..],
            negative,
        };
        let ty = c::tree::id(st, ty);
        let value = outer.put(st, term.clone(), 0)?;
        out = mk::let_e(st, ty, value, out);
    }
    let domain = c::tree::id(st, &le(succ(y.clone()), x.clone()));
    let lam = mk::lam(st, domain, out);
    let (x, y) = (c::tree::id(st, x), c::tree::id(st, y));
    Some(st.call("Nat.le_of_not_lt", [x, y, lam]))
}

#[cfg(test)]
mod tests {
    use super::super::super::search::prop;
    use super::super::super::trees::occurs;
    use super::*;

    #[test]
    fn strict_path_uses_only_the_winning_premises() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let (x, y, z) = (var("x"), var("y"), var("z"));
        let mut l = vec![
            ("x".into(), prop(st, &nat_ty())),
            ("y".into(), prop(st, &nat_ty())),
            ("z".into(), prop(st, &nat_ty())),
            ("dead".into(), prop(st, &le(succ(x.clone()), num(100)))),
            ("first".into(), prop(st, &le(succ(x.clone()), y.clone()))),
            ("last".into(), prop(st, &le(succ(y.clone()), z.clone()))),
        ];
        let goal = le(succ(x.clone()), z.clone());
        let proof = prove(&k, st, &l, &goal).unwrap();
        assert!(occurs(&konst("Nat.le_trans"), &proof));
        assert!(occurs(&konst("Nat.lt_le"), &proof));
        assert!(!occurs(&var("dead"), &proof));
        assert!(!occurs(&konst("Lin.farkas"), &proof));
        let id = prove_id(&k, st, &l, &goal, None).unwrap();
        assert_eq!(id, c::tree::id(st, &proof));
        // A weak first link cannot stand in for the strict one.
        l[4].1 = prop(st, &le(x.clone(), y.clone()));
        let a = prop(st, &goal);
        assert!(!k.has_type(st, &l, &id, &a));
        l[5].1 = prop(st, &le(y.clone(), z));
        assert!(prove_id(&k, st, &l, &goal, None).is_err());
        l.push(("cycle".into(), prop(st, &le(y, x))));
        assert!(prove_id(&k, st, &l, &goal, None).is_err());
    }

    #[test]
    fn stored_sum_is_the_compact_term_including_scaling_and_shared_lets() {
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, c::prelude());
        let (x, y, a, b) = (
            c::tree::app(var("f"), var("x")),
            var("y"),
            var("a"),
            var("b"),
        );
        let twice = |t| apps(konst("Nat.mul"), [num(2), t]);
        let mut l = vec![
            ("x".into(), prop(st, &nat_ty())),
            ("y".into(), prop(st, &nat_ty())),
            ("a".into(), prop(st, &nat_ty())),
            ("b".into(), prop(st, &nat_ty())),
            ("f".into(), prop(st, &c::tree::pi(nat_ty(), nat_ty()))),
            ("p".into(), prop(st, &le(x.clone(), a.clone()))),
            ("q".into(), prop(st, &le(y.clone(), b.clone()))),
        ];
        let goal = le(add(twice(x), y), add(twice(a), b));
        let Candidate::Stored(id) =
            build(&k, st, &l, &goal, None, Encoding::Direct(Output::Stored)).unwrap()
        else {
            panic!("expected the stored builder");
        };
        let Candidate::Tree(tree) = build(&k, st, &l, &goal, None, Encoding::Compact).unwrap()
        else {
            panic!("expected a compact tree");
        };
        assert!(occurs(&konst("Lin.sum"), &tree));
        assert!(occurs(&konst("Lin.scale_le"), &tree));
        assert_eq!(id, c::tree::id(st, &tree));
        let ty = prop(st, &goal);
        assert!(k.has_type(st, &l, &id, &ty));
        l.pop();
        assert!(!k.has_type(st, &l, &id, &ty));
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
        assert_eq!(
            prove_id(&k, st, &l, &goal, None),
            Err(GaveUp::Cap("facts", FACTS))
        );
    }
}
