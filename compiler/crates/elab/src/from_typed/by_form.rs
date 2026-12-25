//! What the facts in scope give by their form alone (`logic.hole.fact`).
//!
//! From `p ==> q` and `p` comes `q`, and from `p ==> q` and `!q` comes `!p`.
//! [`Known`] answers whether `p` or `!q` is known: a connective by what is
//! known of its parts, a comparison also by its opposite, and a `bool` by
//! what it decides. [`given`] collects what follows. Nothing is searched
//! for: each question is a lookup by the id of a term, and each fact that is
//! found is a part of one in scope, or the negation of one.

use std::collections::hash_map::Entry;

use proverb_core::chapter13 as c;
use proverb_core::chapter13::kernel::Kernel;
use proverb_core::chapter13::terms::{Terms, View, instantiate, mk, unshift};
use proverb_store::fx::FxMap;
use proverb_store::terms::Store;

use super::decisions;
use super::search::{decided, proof_domain, prop, reduce_head, split_fact};
use super::term::{
    Along, Tm, args_of, bind_var, bool_eq, closed, eq_parts, head_const, negation, pi, tm,
};

/// The facts that follow from `known` by form, each with its proof: those of
/// `fields` that are new, and what the implications and the negations among
/// all of them give, with what that gives in turn.
pub(super) fn given(
    k: &Kernel<'_>,
    st: &mut Store,
    l: &[(String, c::LogicalTy)],
    known: &[(Tm, Tm)],
    fields: Vec<(Tm, Tm)>,
) -> Vec<(Tm, Tm)> {
    let mut all = Given {
        known: Known {
            k,
            l,
            values: super::linear::Scope::new(k, l),
            proofs: FxMap::default(),
            asked: FxMap::default(),
        },
        rules: vec![],
        added: vec![],
    };
    for &(p, t) in known {
        all.known.add(st, p, t);
    }
    for (p, t) in fields {
        all.learn(st, p, t);
    }
    for &(h, t) in known {
        all.read(st, h, t);
    }
    all.follow(st);
    all.added
}

/// The state of [`given`].
struct Given<'a> {
    known: Known<'a>,
    /// The facts that have not given anything yet and still may.
    rules: Vec<(Tm, Rule)>,
    added: Vec<(Tm, Tm)>,
}

/// A fact that gives another once one of its parts is known. `b` is under a
/// binder for the proof of `a`: the right side of a connective may use the
/// left (`logic.and.fact`).
#[derive(Clone, Copy)]
enum Rule {
    /// `a ==> b`.
    Implies(Tm, Tm),
    /// `!(a ==> b)`, where `b` uses the proof of `a`.
    NotImplies(Tm, Tm),
    /// `!(a && b)`, with `b` as written.
    NotBoth(Tm, Tm),
}

impl Given<'_> {
    /// Adds the fact `p : t`, if it says anything new.
    fn learn(&mut self, st: &mut Store, p: Tm, t: Tm) {
        if self.known.holds(st, t).is_some() {
            return;
        }
        self.added.push((p, t));
        let mut parts = vec![];
        split_fact(self.known.k, st, p, t, &mut parts);
        for (h, t) in parts {
            if self.known.add(st, h, t) {
                self.read(st, h, t);
            }
        }
    }

    /// Reads the form of the known fact `h : t`: what it gives at once, and
    /// the rule that it is.
    fn read(&mut self, st: &mut Store, h: Tm, t: Tm) {
        let Some(p) = negation(st, t) else {
            if let Some((a, b)) = pi(st, t) {
                self.rules.push((h, Rule::Implies(a, b)));
            }
            return;
        };
        if let Some([a, b]) = args_of(st, p, "And") {
            self.rules.push((h, Rule::NotBoth(a, b)));
        } else if let Some([a, b]) = args_of(st, p, "Or") {
            let (left, right) = (
                tm!(st, [fun a [h ["Or.inl" a b {0}]]]),
                tm!(st, [fun b [h ["Or.inr" a b {0}]]]),
            );
            let (no_a, no_b) = (not(st, a), not(st, b));
            self.learn(st, left, no_a);
            self.learn(st, right, no_b);
        } else if let Some(p) = negation(st, p) {
            if let Some(proof) = decisions::undenied(self.known.k, st, p, h) {
                self.learn(st, proof, p);
            }
        } else if let Some((a, b)) = pi(st, p) {
            let no_a = not(st, a);
            // `fun no: !a => h (fun x: a => ..)`
            let nor = tm!(st, [fun no_a [h [fun a ["False.elim" @[0] b [{1} {0}]]]]]);
            if let Some(proof) = decisions::undenied(self.known.k, st, a, nor) {
                self.learn(st, proof, a);
            }
            if let Some(b) = unshift(st, b, 1) {
                let no_b = tm!(st, [fun b [h [fun a {1}]]]);
                let t = not(st, b);
                self.learn(st, no_b, t);
            } else {
                self.rules.push((h, Rule::NotImplies(a, b)));
            }
        } else if let Some((b, value)) = decided(st, p) {
            let proof = decisions::other_value(st, b, value, h);
            let t = bool_eq(st, b, !value);
            self.learn(st, proof, t);
        }
    }

    /// Adds what the rules give, until there is nothing new. Each gives one
    /// fact at most.
    fn follow(&mut self, st: &mut Store) {
        loop {
            let mut facts = vec![];
            let known = &mut self.known;
            self.rules.retain(|&(h, rule)| {
                let fact = rule.gives(st, h, known);
                facts.extend(fact);
                fact.is_none()
            });
            if facts.is_empty() {
                return;
            }
            for (p, t) in facts {
                self.learn(st, p, t);
            }
        }
    }
}

impl Rule {
    /// What the fact `h` gives, with its proof.
    fn gives(self, st: &mut Store, h: Tm, known: &mut Known) -> Option<(Tm, Tm)> {
        match self {
            Rule::Implies(a, b) => {
                if let Some(p) = known.premise(st, a) {
                    return Some((mk::app(st, h, p), instantiate(st, b, p)));
                }
                let b = unshift(st, b, 1)?;
                let no = known.fails(st, b)?;
                let proof = tm!(st, [fun a [no [h {0}]]]);
                known.proves(st, a).then(|| (proof, not(st, a)))
            }
            Rule::NotImplies(a, b) => {
                let p = known.premise(st, a)?;
                let b = instantiate(st, b, p);
                let proof = tm!(st, [fun b [h [fun a {1}]]]);
                Some((proof, not(st, b)))
            }
            Rule::NotBoth(a, b) => {
                if let Some(p) = known.holds(st, a) {
                    let proof = tm!(st, [fun b [h ["And.intro" a b p {0}]]]);
                    return Some((proof, not(st, b)));
                }
                let q = known.holds(st, b)?;
                let proof = tm!(st, [fun a [h ["And.intro" a b {0} q]]]);
                Some((proof, not(st, a)))
            }
        }
    }
}

/// What the facts say of a proposition by its form.
struct Known<'a> {
    k: &'a Kernel<'a>,
    l: &'a [(String, c::LogicalTy)],
    /// Reads the sides of a comparison as `linear` does, so that a premise
    /// is met by a fact that writes the same value in another way.
    values: super::linear::Scope<'a, 'a>,
    /// Each fact's proof, under its [`Known::plain`] form, the newest fact's
    /// where two are one proposition.
    proofs: FxMap<Tm, Tm>,
    /// What the facts say of each compound proposition asked about: whether
    /// it is known (`true`) and whether it is denied. An implication asks
    /// both of its premise, so without this the work would double with each
    /// implication inside another.
    asked: FxMap<(Tm, bool), Option<Tm>>,
}

impl Known<'_> {
    /// Whether `t`, proved by `p`, is new.
    fn add(&mut self, st: &mut Store, p: Tm, t: Tm) -> bool {
        let t = self.plain(st, t);
        match self.proofs.entry(t) {
            Entry::Occupied(_) => false,
            Entry::Vacant(e) => {
                e.insert(p);
                self.asked.clear();
                true
            }
        }
    }

    /// A proof of `t`.
    fn holds(&mut self, st: &mut Store, t: Tm) -> Option<Tm> {
        let t = self.plain(st, t);
        if let Some(p) = self.proofs.get(&t) {
            return Some(*p);
        }
        if let Some(answer) = self.asked.get(&(t, true)) {
            return *answer;
        }
        let answer = self.holds_by_parts(st, t);
        self.asked.insert((t, true), answer);
        answer
    }

    fn holds_by_parts(&mut self, st: &mut Store, t: Tm) -> Option<Tm> {
        if let Some([a, b]) = args_of(st, t, "And") {
            let (p, q) = (self.holds(st, a)?, self.holds(st, b)?);
            return Some(tm!(st, ["And.intro" a b p q]));
        }
        if let Some([a, b]) = args_of(st, t, "Or") {
            if let Some(p) = self.holds(st, a) {
                return Some(tm!(st, ["Or.inl" a b p]));
            }
            let q = self.holds(st, b)?;
            return Some(tm!(st, ["Or.inr" a b q]));
        }
        if let Some(p) = negation(st, t) {
            return self.fails(st, p);
        }
        if let Some((a, b)) = pi(st, t) {
            if let Some(p) = self.premise(st, a) {
                let b = instantiate(st, b, p);
                let q = self.holds(st, b)?;
                return Some(tm!(st, [fun a q]));
            }
            if let Some(b) = unshift(st, b, 1)
                && let Some(q) = self.holds(st, b)
            {
                return Some(tm!(st, [fun a q]));
            }
            let no = self.fails(st, a)?;
            return Some(tm!(st, [fun a ["False.elim" @[0] b [no {0}]]]));
        }
        if let Some((b, value)) = decided(st, t)
            && let Some(decision) = decisions::to_prove(self.k, st, b, value)
        {
            let said = decision.said(st, value);
            let p = self.holds(st, said)?;
            return decision.goal(st, value, p);
        }
        // `a === b` from `b === a`
        let [ty, a, b] = eq_parts(st, t)?;
        let turned = tm!(st, ["Eq" @[1] ty b a]);
        let p = *self.proofs.get(&turned)?;
        Some(Along::new(ty, b, a, p).back(st).h)
    }

    /// A proof of `!t`.
    fn fails(&mut self, st: &mut Store, t: Tm) -> Option<Tm> {
        let t = self.plain(st, t);
        let no = not(st, t);
        if let Some(p) = self.proofs.get(&no) {
            return Some(*p);
        }
        if let Some(answer) = self.asked.get(&(t, false)) {
            return *answer;
        }
        let answer = self.fails_by_parts(st, t);
        self.asked.insert((t, false), answer);
        answer
    }

    fn fails_by_parts(&mut self, st: &mut Store, t: Tm) -> Option<Tm> {
        if let Some([a, b]) = args_of(st, t, "And") {
            if let Some(p) = self.fails(st, a) {
                return Some(tm!(st, [fun t [p ["And.left" a b {0}]]]));
            }
            let q = self.fails(st, b)?;
            return Some(tm!(st, [fun t [q ["And.right" a b {0}]]]));
        }
        if let Some([a, b]) = args_of(st, t, "Or") {
            let (p, q) = (self.fails(st, a)?, self.fails(st, b)?);
            return Some(tm!(st, [fun t ["Or.elim" a b ["False"] {0} p q]]));
        }
        if let Some(p) = negation(st, t) {
            let p = self.holds(st, p)?;
            return Some(tm!(st, [fun t [{0} p]]));
        }
        if let Some((a, b)) = pi(st, t) {
            let p = self.premise(st, a)?;
            let b = instantiate(st, b, p);
            let q = self.fails(st, b)?;
            return Some(tm!(st, [fun t [q [{0} p]]]));
        }
        if let Some((b, value)) = decided(st, t) {
            let other = bool_eq(st, b, !value);
            let p = self.holds(st, other)?;
            return Some(decisions::not_value(st, b, value, p));
        }
        if let Some(opposite) = opposite(st, t) {
            let p = *self.proofs.get(&opposite)?;
            return self.apart(st, t, p, opposite);
        }
        // `!(a === b)` from `!(b === a)`
        let [ty, a, b] = eq_parts(st, t)?;
        let turned = tm!(st, [pi ["Eq" @[1] ty b a] ["False"]]);
        let p = *self.proofs.get(&turned)?;
        let is = mk::bound(st, 0);
        let is = Along::new(ty, a, b, is).back(st).h;
        Some(tm!(st, [fun t [p is]]))
    }

    /// A proof of `a`, where `a` is a proposition: an implication's premise,
    /// and not the type that a quantifier ranges over.
    fn premise(&mut self, st: &mut Store, a: Tm) -> Option<Tm> {
        self.holds(st, a).filter(|_| self.proves(st, a))
    }

    fn proves(&self, st: &mut Store, a: Tm) -> bool {
        proof_domain(self.k, st, self.l, a)
    }

    /// `!t` from `p`, a proof of its [`opposite`]: arithmetic on the two.
    fn apart(&self, st: &mut Store, t: Tm, p: Tm, opposite: Tm) -> Option<Tm> {
        const IS: &str = "$is";
        const NOT: &str = "$not";
        let named = |x: &str| [t, opposite].iter().any(|u| u.any_var(st, &|y| x == y));
        // the other facts have no part in it
        let fact = |a: &c::LogicalTy| match a {
            c::LogicalTy::Ty { r#type } => self.proofs.contains_key(r#type),
            _ => false,
        };
        let mut both: Vec<(String, c::LogicalTy)> = self
            .l
            .iter()
            .filter(|(x, a)| named(x) || !fact(a))
            .cloned()
            .collect();
        both.push((NOT.into(), prop(opposite)));
        both.push((IS.into(), prop(t)));
        let never = tm!(st, ["False"]);
        let absurd = super::linear::prove(self.k, st, &both, never).ok()?;
        let body = bind_var(st, absurd, IS)?;
        let no = mk::lam(st, t, body);
        let body = bind_var(st, no, NOT)?;
        Some(tm!(st, [[fun opposite [body]] p]))
    }

    /// `t` as the facts are looked up: a `bool`'s value as an equation, and
    /// the numerals in a comparison written as such, a value written in one way.
    fn plain(&mut self, st: &mut Store, t: Tm) -> Tm {
        if let View::IsBool { t, value } = st.tm_view(t) {
            return bool_eq(st, t, value);
        }
        if let Some(p) = negation(st, t) {
            let p = self.plain(st, p);
            return not(st, p);
        }
        if !matches!(
            head_const(st, t),
            Some("Nat.le" | "Int.le" | "Int.lt" | "Eq")
        ) {
            return t;
        }
        let View::App { f, a: y } = st.tm_view(t) else {
            return t;
        };
        let View::App { f: relation, a: x } = st.tm_view(f) else {
            return t;
        };
        let (x, y) = (self.values.normal(st, x), self.values.normal(st, y));
        let (x, y) = (self.number(st, x), self.number(st, y));
        mk::apps(st, relation, [x, y])
    }

    /// A side of a comparison, as [`Self::plain`] has it: the value of a
    /// constant in run-time code is a pair, `PSigma.fst (PSigma.mk n p)`,
    /// and `3 + 4` is `7`.
    fn number(&self, st: &mut Store, x: Tm) -> Tm {
        if let Some([n]) = args_of(st, x, "Nat.succ") {
            let n = self.number(st, n);
            return tm!(st, ["Nat.succ" n]);
        }
        if let Some([_, _, pair]) = args_of(st, x, "PSigma.fst")
            && let Some([_, _, n, _]) = args_of(st, pair, "PSigma.mk")
        {
            return self.number(st, n);
        }
        if closed(st, x)
            && head_const(st, x).is_some_and(|f| f.starts_with("Nat."))
            && let Some(n) = reduce_head(self.k, st, self.l, x)
            && matches!(st.tm_view(n), View::Nat { .. })
        {
            return n;
        }
        x
    }
}

/// `!t`.
fn not(st: &mut Store, t: Tm) -> Tm {
    tm!(st, [pi t ["False"]])
}

/// The comparison that holds where the comparison `t` does not.
fn opposite(st: &mut Store, t: Tm) -> Option<Tm> {
    if let Some([a, b]) = args_of(st, t, "Nat.le") {
        return Some(match args_of(st, a, "Nat.succ") {
            Some([a]) => tm!(st, ["Nat.le" b a]),
            None => tm!(st, ["Nat.le" ["Nat.succ" b] a]),
        });
    }
    if let Some([a, b]) = args_of(st, t, "Int.le") {
        return Some(tm!(st, ["Int.lt" b a]));
    }
    let [a, b] = args_of(st, t, "Int.lt")?;
    Some(tm!(st, ["Int.le" b a]))
}

#[cfg(test)]
mod tests {
    use super::super::search::{facts, has_type};
    use super::*;

    /// What facts give, and what they do not: a denied premise denies
    /// nothing, nor does `!(p && q)` alone.
    #[test]
    fn what_facts_give_by_their_form() {
        let st = &mut c::new_store();
        let k = Kernel::new(st, c::prelude());
        let nat = prop(tm!(st, ["Nat"]));
        let bool = prop(tm!(st, ["Bool"]));
        let [x, y, z, b] = ["x", "y", "z", "b"].map(|v| mk::var(st, v));
        let p = tm!(st, ["Nat.le" x y]);
        let q = tm!(st, ["Nat.le" y z]);
        let r = tm!(st, ["Nat.le" z x]);
        let [no_p, no_q, no_r] = [p, q, r].map(|t| not(st, t));
        let [not_no_p, not_no_q] = [no_p, no_q].map(|t| not(st, t));
        let q_opposite = tm!(st, ["Nat.le" ["Nat.succ" z] y]);
        let [p_q, q_r] = [(p, q), (q, r)].map(|(a, b)| tm!(st, [pi a b]));
        let p_no_q = tm!(st, [pi p no_q]);
        let p_both = tm!(st, [pi p ["And" q r]]);
        let p_either = tm!(st, [pi p ["Or" q r]]);
        let p_implies = tm!(st, [pi p q_r]);
        let implied_r = tm!(st, [pi p_q r]);
        let no_p_q = tm!(st, [pi no_p q]);
        let neither = tm!(st, [pi ["Or" p q] ["False"]]);
        let not_both = tm!(st, [pi ["And" p q] ["False"]]);
        let not_implies = not(st, p_q);
        // `p && q`, where `q` may use the proof of `p`
        let not_both_in_turn = tm!(st, [pi ["And" p p_q] ["False"]]);
        let is = tm!(st, ["Eq" @[1] ["Nat"] x y]);
        let is_turned = tm!(st, ["Eq" @[1] ["Nat"] y x]);
        let isnt_turned = not(st, is_turned);
        let q_is = tm!(st, [pi q is]);
        let is_q = tm!(st, [pi is q]);
        let [off, on] = [false, true].map(|v| bool_eq(st, b, v));
        let off_turned = tm!(st, ["Eq" @[1] ["Bool"] ["Bool.false"] b]);
        let off_q = tm!(st, [pi off q]);
        let p_on = tm!(st, [pi p on]);
        let cases = [
            (vec![p_q, p], vec![q]),
            (vec![p_q, no_q], vec![no_p]),
            (vec![p_q, q_opposite], vec![no_p]),
            (vec![p_no_q, q], vec![no_p]),
            (vec![p_both, no_r], vec![no_p]),
            (vec![p_either, no_q, no_r], vec![no_p]),
            (vec![p_implies, q, no_r], vec![no_p]),
            (vec![implied_r, no_p], vec![r]),
            (vec![implied_r, q], vec![r]),
            (vec![p_q, q_r, no_r], vec![no_q, no_p]),
            (vec![no_p_q, no_q], vec![not_no_p, p]),
            (vec![not_no_q], vec![q]),
            (vec![q_is, isnt_turned], vec![no_q]),
            (vec![is_q, is_turned], vec![q]),
            (vec![off_q, off_turned], vec![q]),
            (vec![p_on, off_turned], vec![no_p]),
            (vec![neither], vec![no_p, no_q]),
            (vec![not_both, p], vec![no_q]),
            (vec![not_both, q], vec![no_p]),
            (vec![not_implies], vec![p, no_q]),
            (vec![not_both_in_turn, p], vec![not_implies, no_q]),
            (vec![p_q, no_p], vec![]),
            (vec![p_either, no_q], vec![]),
            (vec![implied_r, no_r], vec![not_implies, p, no_q]),
            (vec![not_both], vec![]),
        ];
        for (n, (given, expected)) in cases.into_iter().enumerate() {
            let mut l: Vec<(String, c::LogicalTy)> =
                ["x", "y", "z"].map(|v| (v.into(), nat.clone())).into();
            l.push(("b".into(), bool.clone()));
            l.extend((0..).zip(given).map(|(i, t)| (format!("h{i}"), prop(t))));
            let known = facts(&k, st, &l);
            let added = super::given(&k, st, &l, &known, vec![]);
            for &(proof, t) in &added {
                assert!(has_type(&k, st, &l, proof, &prop(t)), "case {n}");
            }
            let mut said: Vec<Tm> = added.into_iter().map(|(_, t)| t).collect();
            said.retain(|t| !known.iter().any(|(_, u)| u == t));
            assert_eq!(said, expected, "case {n}");
        }
    }
}
