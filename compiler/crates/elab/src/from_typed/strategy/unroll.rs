//! Bounded universals (RFC 0256). Only the two endpoints compute during
//! recognition. In particular the diagnostic can use it without searching.

use super::*;
use c::terms::{shift, unshift};
use num_bigint::{BigInt, Sign};

struct Range {
    ty: Tm,
    body: Tm,
    signed: bool,
    lo: BigInt,
    hi: BigInt,
    premises: Premises,
}

enum Premises {
    Upper,
    Both { lower_first: bool },
    Separate { lower_first: bool },
}

fn number(k: &c::kernel::Kernel<'_>, st: &mut Store, t: Tm, signed: bool) -> Option<BigInt> {
    if !closed(st, t) || st.info(t.0).has_var() {
        return None;
    }
    let t = k.whnf(st, &[], &t)?;
    let (n, negative) = if !signed {
        (t, false)
    } else if let Some([n]) = args_of(st, t, "Int.ofNat") {
        (k.whnf(st, &[], &n)?, false)
    } else {
        let [n] = args_of(st, t, "Int.negSucc")?;
        (k.whnf(st, &[], &n)?, true)
    };
    let View::Nat { n } = st.tm_view(n) else {
        return None;
    };
    let n: BigInt = st.digits(n).parse().ok()?;
    Some(if negative { -n - 1 } else { n })
}

impl Range {
    fn read(k: &c::kernel::Kernel<'_>, st: &mut Store, goal: Tm) -> Option<Self> {
        let (ty, body) = pi(st, goal)?;
        let signed = match mk::as_const(st, ty)? {
            "Int" => true,
            "Nat" => false,
            _ => return None,
        };
        let i = mk::bound(st, 0);
        let (first, rest) = pi(st, body)?;
        let both = args_of(st, first, "And");
        let second = pi(st, rest).and_then(|(p, _)| unshift(st, p, 1));
        let lower = |p| {
            let [lo, x] = args_of(st, p, if signed { "Int.le" } else { "Nat.le" })?;
            // On Nat, a strict lower comparison is encoded as succ(a) <= i.
            (x == i && (signed || head_const(st, lo) != Some("Nat.succ"))).then_some(lo)
        };
        let upper = |p| {
            let [x, hi] = args_of(st, p, if signed { "Int.lt" } else { "Nat.le" })?;
            (if signed {
                x == i
            } else {
                args_of(st, x, "Nat.succ") == Some([i])
            })
            .then_some(hi)
        };
        let pair = both.or_else(|| Some([first, second?])).and_then(|[a, b]| {
            lower(a)
                .zip(upper(b))
                .map(|(l, h)| (l, h, true))
                .or_else(|| lower(b).zip(upper(a)).map(|(l, h)| (l, h, false)))
        });
        let (lo, hi, premises) = if let Some((lo, hi, lower_first)) = pair {
            let form = if both.is_some() {
                Premises::Both { lower_first }
            } else {
                Premises::Separate { lower_first }
            };
            (number(k, st, lo, signed)?, hi, form)
        } else if !signed {
            (BigInt::from(0), upper(first)?, Premises::Upper)
        } else {
            return None;
        };
        let hi = number(k, st, hi, signed)?;
        Some(Self {
            ty,
            body,
            signed,
            lo,
            hi,
            premises,
        })
    }

    fn literal(&self, st: &mut Store, n: &BigInt) -> Tm {
        if !self.signed {
            mk::nat(st, n)
        } else if n.sign() == Sign::Minus {
            let pred = mk::nat(st, -n - 1);
            tm!(st, ["Int.negSucc" pred])
        } else {
            let n = mk::nat(st, n);
            tm!(st, ["Int.ofNat" n])
        }
    }

    /// Instantiate proof arguments too, including occurrences in array reads.
    /// The lambdas we put back later accept *any* proofs of those premises
    /// by proof irrelevance.
    fn case(&self, k: &c::kernel::Kernel<'_>, st: &mut Store, n: Tm) -> Option<(Vec<Tm>, Tm)> {
        let mut goal = instantiate(st, self.body, n);
        let mut domains = vec![];
        for _ in 0..self.count() {
            let (p, rest) = pi(st, goal)?;
            let h = by_compute(k, st, p)?;
            domains.push(p);
            goal = instantiate(st, rest, h);
        }
        Some((domains, goal))
    }

    fn count(&self) -> usize {
        if matches!(self.premises, Premises::Separate { .. }) {
            2
        } else {
            1
        }
    }
}

pub(in crate::from_typed) fn hint(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    goal: Tm,
) -> Option<String> {
    let range = Range::read(k, st, goal)?;
    Some(format!("{} <= i < {}", range.lo, range.hi))
}

impl Host<'_, '_> {
    pub(super) fn unroll(&mut self, m: &mut Machine, goal: GoalId) -> R<Option<Tm>> {
        self.tried = Some(("unroll", goal));
        let want = self.goals[goal.0].want;
        let k = self.logic.k;
        let Some(range) = Range::read(k, self.logic.st, want) else {
            return Ok(None);
        };
        let l = self.goals[goal.0].l.clone();
        let mut cases = vec![];
        let mut n = range.lo.clone();
        while n < range.hi {
            self.charge_search(m, goal)?;
            let at = range.literal(self.logic.st, &n);
            let Some((domains, p)) = range.case(k, self.logic.st, at) else {
                return Ok(None);
            };
            let Some(mut proof) = self.check(&l, p) else {
                let failed = self.goal(Goal {
                    l,
                    want: p,
                    added: self.goals[goal.0].added.clone(),
                    from: From::Itself(None),
                });
                self.tried = Some(("check", failed));
                return Ok(None);
            };
            for d in domains.into_iter().rev() {
                proof = mk::lam(self.logic.st, d, proof);
            }
            m.charge(self.logic.size(proof) + 100)?;
            cases.push((at, proof));
            n += 1;
        }
        let x = self.fresh();
        Ok(range.assemble(k, self.logic.st, &x, &cases))
    }
}

impl Range {
    fn assemble(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        x: &str,
        cases: &[(Tm, Tm)],
    ) -> Option<Tm> {
        let i = mk::var(st, x);
        let goal = instantiate(st, self.body, i);
        let (first, rest) = pi(st, goal)?;
        let (low, high) = match self.premises {
            Premises::Upper => (tm!(st, ["Nat.zero_le'" i]), mk::bound(st, 0)),
            Premises::Both { lower_first } => {
                let [a, b] = args_of(st, first, "And")?;
                let left = tm!(st, ["And.left" a b {0}]);
                let right = tm!(st, ["And.right" a b {0}]);
                if lower_first {
                    (left, right)
                } else {
                    (right, left)
                }
            }
            Premises::Separate { lower_first } => (
                mk::bound(st, u32::from(lower_first)),
                mk::bound(st, u32::from(!lower_first)),
            ),
        };
        let leaf = if cases.is_empty() || self.signed {
            Some(self.interval_lemma(k, st, x, i, cases.is_empty())?)
        } else {
            None
        };
        let tree = TreeProof {
            leaf,
            range: self,
            i,
            goal,
            motive: shift(st, self.body, 1),
        };
        let proof = tree.build(st, cases, low, high)?;
        let proof = if self.count() == 2 {
            let (second, _) = pi(st, rest)?;
            tm!(st, [fun first [fun second [proof {1} {0}]]])
        } else {
            tm!(st, [fun first [proof {0}]])
        };
        let proof = bind_var(st, proof, x)?;
        Some(mk::lam(st, self.ty, proof))
    }
}

/// Each subtree proves the *whole implication* at i. This lets Eq.rec
/// transport a case even when the conclusion depends on a premise. Only
/// the two current inequalities travel down a path, as references to the
/// enclosing binders. No subtree copies its siblings.
struct TreeProof<'a> {
    leaf: Option<Tm>,
    range: &'a Range,
    i: Tm,
    goal: Tm,
    motive: Tm,
}

impl TreeProof<'_> {
    fn build(&self, st: &mut Store, cases: &[(Tm, Tm)], low: Tm, high: Tm) -> Option<Tm> {
        let i = self.i;
        let ty = self.range.ty;
        match cases {
            [] => {
                let a = self.range.literal(st, &self.range.lo);
                let b = self.range.literal(st, &self.range.hi);
                let le = konst(
                    st,
                    if self.range.signed {
                        "Int.le"
                    } else {
                        "Nat.le"
                    },
                );
                let reversed = tm!(st, [le b a]);
                let h = tm!(st, [(self.leaf?) a b low high]);
                let decider = super::super::deciders::of(st, reversed)?;
                let yes = tm!(st, ["Eq.refl" @[1] ["Bool"] ["Bool.true"]]);
                let absurd = tm!(st, [h(decider.sound(st, yes))]);
                Some(tm!(st, ["False.elim" @[0] (self.goal) absurd]))
            }
            &[(n, proof)] => {
                let eq = if self.range.signed {
                    tm!(st, [(self.leaf?) n low high])
                } else {
                    tm!(st, ["Nat.le_antisymm'" n i low ["Nat.le_of_succ_le_succ'" i n high]])
                };
                Some(Along::new(ty, n, i, eq).forward(st, self.motive, proof))
            }
            _ => {
                let (left, right) = cases.split_at(cases.len() / 2);
                let mid = right[0].0;
                let (test, below, above) = if self.range.signed {
                    let d = tm!(st, ["Int.blt" i mid]);
                    let yes = tm!(st, ["Int.blt.sound" i mid {0}]);
                    let no = tm!(st, ["Lin.pn_le" mid i ["Lin.not_lt_pn" i mid ["Int.blt.refute" i mid {0}]]]);
                    (d, yes, no)
                } else {
                    let d = tm!(st, ["Nat.ble" ["Nat.succ" i] mid]);
                    let yes = tm!(st, ["Nat.ble.sound" ["Nat.succ" i] mid {0}]);
                    let no = tm!(st, ["Nat.le_of_not_lt" mid i ["Nat.ble.refute" ["Nat.succ" i] mid {0}]]);
                    (d, yes, no)
                };
                let low = shift(st, low, 1);
                let high = shift(st, high, 1);
                let yes = self.build(st, left, low, below)?;
                let no = self.build(st, right, above, high)?;
                let yes = tm!(st, [fun (bool_eq(st, test, true)) yes]);
                let no = tm!(st, [fun (bool_eq(st, test, false)) no]);
                Some(broad::by_value(st, test, self.goal, no, yes))
            }
        }
    }
}

impl Range {
    /// Prove one lemma over variables, so the cost and coefficient limits
    /// of linear arithmetic don't depend on the endpoints. For an empty
    /// interval, a <= i < b contradicts b <= a. For a signed singleton,
    /// a <= i < a + 1 gives a = i.
    fn interval_lemma(
        &self,
        k: &c::kernel::Kernel<'_>,
        st: &mut Store,
        x: &str,
        i: Tm,
        empty: bool,
    ) -> Option<Tm> {
        let ty = self.ty;
        let a = mk::var(st, "$a");
        let mut scope = vec![(x.to_owned(), prop(ty)), ("$a".into(), prop(ty))];
        let b = if empty {
            scope.push(("$b".into(), prop(ty)));
            mk::var(st, "$b")
        } else {
            let one = mk::nat(st, 1);
            tm!(st, ["Int.add" a ["Int.ofNat" one]])
        };
        let le = konst(st, if self.signed { "Int.le" } else { "Nat.le" });
        let p = tm!(st, [le a i]);
        let q = if self.signed {
            tm!(st, ["Int.lt" i b])
        } else {
            tm!(st, [le ["Nat.succ" i] b])
        };
        scope.push(("$low".into(), prop(p)));
        scope.push(("$high".into(), prop(q)));
        let goal = if empty {
            scope.push(("$reversed".into(), prop(tm!(st, [le b a]))));
            tm!(st, ["False"])
        } else {
            tm!(st, ["Eq" @[1] ty a i])
        };
        let mut proof = linear::prove(k, st, &scope, goal).ok()?;
        for (name, domain) in scope[1..].iter().rev() {
            let body = bind_var(st, proof, name)?;
            proof = mk::lam(st, prop_of(domain)?, body);
        }
        Some(proof)
    }
}
