//! The proof of a goal from the table.

use super::terms::{given, is_number, made, scrutinee};
use super::{Cx, Known, Later, Link, NodeId, Op, PROOF, Table, Why};
use crate::from_typed::search::{
    CtorValue, compares, decided, entry, place_shape, prop, prop_of, reflexivity, same,
    unfold_predicate, variants,
};
use crate::from_typed::term::{
    At, Tm, args_of, bind_var, bool_const, equation, head_const, is_const, konst, pi, tm,
};
use crate::from_typed::{decisions, linear};
use proverb_core::chapter13::terms::{Terms, View, instantiate, mk, subst};
use proverb_store::terms::Store;

/// How deep the parts of a goal are asked for.
const DEPTH: u32 = 12;
/// How the premises of a goal are named, and the comparisons that the table
/// gives to `linear`.
const GIVEN: &str = "$given.";
const NUMBER: &str = "$number.";

impl Table {
    /// The proof of `goal`, which can name what it needs of the table.
    pub(super) fn goal(&mut self, cx: Cx, st: &mut Store, goal: Tm, depth: u32) -> Option<Tm> {
        let goal = self.plain(st, goal);
        let n = self.node(cx, st, goal);
        self.settle(cx, st);
        if let Some(proof) = self.found(st, n) {
            return Some(proof);
        }
        if depth > DEPTH {
            return None;
        }
        let next = depth + 1;
        if let Some(node) = self.of(n).reduct
            && let Some(proof) = self.goal(cx, st, self.term(node), next)
        {
            let known = Known { node, proof };
            return Some(self.name(st, Later::Holds { known, to: n }));
        }
        if let Some([p, q]) = args_of(st, goal, "And") {
            let x = self.goal(cx, st, p, next)?;
            let y = self.goal(cx, st, q, next)?;
            return Some(tm!(st, ["And.intro" p q x y]));
        }
        if let Some(proof) = self.alike(cx, st, n) {
            return Some(proof);
        }
        if self.of(n).op != Op::Implies
            && let Some(proof) = self.quantified(cx, st, goal)
        {
            return Some(proof);
        }
        if let Some((domain, body)) = pi(st, goal) {
            return self.under(cx, st, domain, body, next);
        }
        if let Some(proof) = self.arithmetic(cx, st, goal, depth == 0) {
            return Some(proof);
        }
        if let Some((_, a, b)) = equation(st, goal) {
            let (a, b) = (self.node(cx, st, a), self.node(cx, st, b));
            self.parts_equal(cx, st, a, b);
            if let Some(proof) = self.found(st, n) {
                return Some(proof);
            }
            if let Some(proof) = reflexivity(cx.k, st, cx.l, goal) {
                return Some(proof);
            }
        }
        if let Some([p, q]) = args_of(st, goal, "Or") {
            if let Some(x) = self.goal(cx, st, p, next) {
                return Some(tm!(st, ["Or.inl" p q x]));
            }
            let y = self.goal(cx, st, q, next)?;
            return Some(tm!(st, ["Or.inr" p q y]));
        }
        if let Some((d, value)) = decided(st, goal)
            && let Some(decision) = decisions::to_prove(cx.k, st, d, value)
        {
            let said = decision.said(st, value);
            let proof = self.goal(cx, st, said, next)?;
            return Some(decision.goal(st, value, proof));
        }
        if let Some(proof) = self.by_cases(cx, st, n, next) {
            return Some(proof);
        }
        // The kernel converts a call of a predicate to its body.
        let body = unfold_predicate(cx.k, st, cx.l, goal);
        if body.is_none() {
            // what the goal supposes contradicts a fact, as numbers
            let never = konst(st, "False");
            if goal != never
                && cx.l.len() > self.outside
                && !self.numbers.is_empty()
                && let Some(proof) = self.arithmetic(cx, st, never, false)
            {
                self.contradict(proof);
                return self.found(st, n);
            }
        }
        let body = body?;
        self.goal(cx, st, body, next)
    }

    /// The proof of a call of a predicate from a fact that calls it at
    /// arguments that are equal as numbers.
    pub(super) fn alike(&mut self, cx: Cx, st: &mut Store, n: NodeId) -> Option<Tm> {
        let term = self.term(n);
        if self.of(n).op != Op::App || head_const(st, term).is_none_or(|h| !h.contains("::")) {
            return None;
        }
        let head = self.of(n).parts[0];
        for m in self.of(self.class(head)).uses.clone() {
            if m != n
                && self.of(m).op == Op::App
                && self.of(m).parts[0] == head
                && self.of(self.class(m)).holds.is_some()
            {
                self.parts_equal(cx, st, n, m);
                if let Some(proof) = self.holds(st, n) {
                    return Some(proof);
                }
            }
        }
        None
    }

    /// The proof of `goal`, which is of every value of a type, by a fact that
    /// the kernel converts to it.
    pub(super) fn quantified(&mut self, cx: Cx, st: &mut Store, goal: Tm) -> Option<Tm> {
        let (domain, _) = pi(st, goal)?;
        for n in 0..self.nodes.len() as NodeId {
            if self.of(n).op == Op::Leaf(self.term(n))
                && self.of(self.class(n)).holds.is_some()
                && let Some((from, _)) = pi(st, self.term(n))
                && same(cx.k, st, cx.l, domain, from)
                && same(cx.k, st, cx.l, goal, self.term(n))
            {
                return self.holds(st, n);
            }
        }
        None
    }

    /// The proof of a goal that is a `match` or an `if` on a value that
    /// nothing in scope fixes: in each case, under the equation of the
    /// value and that case.
    pub(super) fn by_cases(&mut self, cx: Cx, st: &mut Store, n: NodeId, depth: u32) -> Option<Tm> {
        let goal = self.term(n);
        if self.of(n).reduct.is_some() {
            return None;
        }
        let mut on = match self.of(n).op {
            Op::Cases(_) => self.term(self.of(n).parts[0]),
            _ => match given(cx.k, st, goal) {
                Some((d, _)) => d,
                None => {
                    let (head, args) = mk::spine(st, goal);
                    let name = mk::as_const(st, head).filter(|n| n.ends_with(".rec"))?;
                    *args.get(scrutinee(cx.k, name)?)?
                }
            },
        };
        // The model of a value is known once the value is.
        while let View::Model { t, .. } = st.tm_view(on) {
            on = t;
        }
        let node = self.node(cx, st, on);
        self.settle(cx, st);
        if self.value(node).is_some() {
            return None;
        }
        let At { mut ty, level } = self.type_of(cx, st, on)?;
        if let Some(s) = place_shape(cx.k, st, cx.l, on) {
            ty = mk::shape_ty(st, s);
        }
        // `(e: on = case) -> goal`, by `x => on = x -> goal`
        let premise = |st: &mut Store, x: Tm| tm!(st, [pi ["Eq" @[level] ty on x] goal]);
        let x = mk::bound(st, 0);
        let motive = premise(st, x);
        let motive = mk::lam(st, ty, motive);
        let mut proofs = vec![];
        let mut prove = |table: &mut Self, st: &mut Store, fields: &[Tm], value: Tm| {
            let says = premise(st, value);
            let says = (fields.iter().rev()).fold(says, |body, &f| mk::pi(st, f, body));
            proofs.push(table.goal(cx, st, says, depth)?);
            Some(())
        };
        let bounds = |st: &mut Store, n: usize| -> Vec<Tm> {
            (0..n as u32).rev().map(|i| mk::bound(st, i)).collect()
        };
        let cases = if let View::ShapeTy { s } = st.tm_view(ty) {
            for (v, fields) in variants(cx.k, st, s)? {
                let values = bounds(st, fields.len());
                let values = st.tms(&values);
                let value = st.tm(View::Variant { s, v, values });
                prove(self, st, &fields, value)?;
            }
            mk::cases(st, s, on, motive, 0, &proofs)
        } else if is_const(st, ty, "Bool") {
            for value in [false, true] {
                let value = bool_const(st, value);
                prove(self, st, &[], value)?;
            }
            let [no, yes] = proofs[..] else { return None };
            tm!(st, ["Bool.rec" @[0] motive no yes on])
        } else {
            let (name, params) = mk::spine(st, ty);
            let name = mk::as_const(st, name)?.to_owned();
            let ind = cx.k.inductive(&name)?;
            for ctor in 0..ind.ctors.len() {
                let value = CtorValue {
                    ind,
                    ctor,
                    params: params.to_vec(),
                    fields: vec![],
                    written: None,
                };
                let (fields, recursive) = value.telescope(st, ctor)?;
                if recursive > 0 {
                    return None;
                }
                let made = mk::c(st, &ind.ctors[ctor].name, &[]);
                let args = params.iter().copied().chain(bounds(st, fields.len()));
                let made = mk::apps(st, made, args);
                prove(self, st, &fields, made)?;
            }
            let rec = mk::c(st, &format!("{name}.rec"), &[0]);
            mk::apps(
                st,
                rec,
                params.into_iter().chain([motive]).chain(proofs).chain([on]),
            )
        };
        let refl = At { ty, level }.refl(st, on);
        Some(mk::app(st, cases, refl))
    }

    /// The proof of the term of `n` that the table has, or one from facts
    /// that contradict each other.
    pub(super) fn found(&mut self, st: &mut Store, n: NodeId) -> Option<Tm> {
        if let Some(proof) = self.holds(st, n) {
            return Some(proof);
        }
        let (never, goal) = (self.absurd?, self.term(n));
        if self.unreachable && !is_const(st, goal, "False") {
            return None;
        }
        Some(tm!(st, ["False.elim" @[0] goal never]))
    }

    /// The proof of `body` under a value or a proof of `domain`.
    pub(super) fn under(
        &mut self,
        cx: Cx,
        st: &mut Store,
        domain: Tm,
        body: Tm,
        depth: u32,
    ) -> Option<Tm> {
        let mark = self.undo.len();
        let name = format!("{GIVEN}{depth}");
        let mut l = cx.l.to_vec();
        l.push((name.clone(), entry(st, domain)));
        let cx = Cx { l: &l, ..cx };
        let x = mk::var(st, &name);
        let body = instantiate(st, body, x);
        self.state(cx, st, domain, x);
        self.settle(cx, st);
        let proof = self.goal(cx, st, body, depth);
        // while the table still has what the premise says
        let proof = proof.and_then(|p| self.written(cx, st, p));
        self.take_back(mark);
        let proof = bind_var(st, proof?, &name)?;
        Some(mk::lam(st, domain, proof))
    }

    /// Joins the parts of two values that arithmetic or the kernel finds
    /// equal.
    pub(super) fn parts_equal(&mut self, cx: Cx, st: &mut Store, a: NodeId, b: NodeId) {
        let (a, b) = (self.value(a).unwrap_or(a), self.value(b).unwrap_or(b));
        let (x, y) = (self.of(a), self.of(b));
        if x.op != y.op || x.parts.len() != y.parts.len() {
            return;
        }
        let pairs: Vec<_> = (x.parts.iter().copied())
            .zip(y.parts.iter().copied())
            .collect();
        if x.op == Op::App && !self.same(pairs[0].0, pairs[0].1) {
            return;
        }
        let numbers = |t: &Self, st: &mut Store, n| {
            let term = t.term(n);
            is_number(st, term)
                || t.type_of(cx, st, term)
                    .is_some_and(|at| is_const(st, at.ty, "Nat"))
        };
        for (from, to) in pairs {
            if from == PROOF || self.same(from, to) {
                continue;
            }
            let (t, u) = (self.term(from), self.term(to));
            if same(cx.k, st, cx.l, t, u) {
                let why = Why::Same;
                self.joins.push(Link { from, to, why });
            } else if numbers(self, st, from) {
                let equation = tm!(st, ["Eq" @[1] ["Nat"] t u]);
                let Some(proof) = self.arithmetic(cx, st, equation, false) else {
                    return;
                };
                self.state(cx, st, equation, proof);
            } else {
                return;
            }
        }
        self.settle(cx, st);
    }

    /// The proof of `goal` by `linear`, if it compares numbers or is
    /// `False`: from the scope, then from what the table says too, each
    /// term at what it is known to be.
    pub(super) fn arithmetic(
        &mut self,
        cx: Cx,
        st: &mut Store,
        goal: Tm,
        tried: bool,
    ) -> Option<Tm> {
        if !compares(st, goal) && !is_const(st, goal, "False") {
            return None;
        }
        if !(tried && compares(st, goal))
            && let Ok(proof) = linear::prove(cx.k, st, cx.l, goal)
        {
            return Some(proof);
        }
        let n = self.node(cx, st, goal);
        let (at_values, there) = self.at_values(cx, st, n);
        let mut l = cx.l.to_vec();
        let mut given = vec![];
        for i in 0..self.numbers.len() {
            let (t, proof) = self.numbers[i];
            let node = self.node(cx, st, t);
            let (u, to) = self.at_values(cx, st, node);
            if l.iter().any(|(_, a)| prop_of(a) == Some(u)) {
                continue;
            }
            let known = Known { node, proof };
            let proof = match to == node {
                true => proof,
                false => self.name(st, Later::Holds { known, to }),
            };
            let name = format!("{NUMBER}{i}");
            given.push((st.sym(&name), proof));
            l.push((name, prop(u)));
        }
        if given.is_empty() && there == n {
            return None;
        }
        let proof = linear::prove(cx.k, st, &l, at_values).ok()?;
        let proof = subst(st, proof, &given);
        if there == n {
            return Some(proof);
        }
        let known = Known { node: there, proof };
        Some(self.name(st, Later::Holds { known, to: n }))
    }

    /// The comparison of `n` with each term written as one for its class,
    /// and the node of that: `n` itself if the table can't tell that the two
    /// are the same.
    pub(super) fn at_values(&mut self, cx: Cx, st: &mut Store, n: NodeId) -> (Tm, NodeId) {
        let t = self.term(n);
        let u = self.number_at(st, t);
        if t == u {
            return (t, n);
        }
        let to = self.node(cx, st, u);
        self.settle(cx, st);
        match self.same(n, to) {
            true => (u, to),
            false => (t, n),
        }
    }

    pub(super) fn number_at(&self, st: &mut Store, t: Tm) -> Tm {
        let Some(&n) = self.ids.get(&t) else {
            return t;
        };
        if let Some(v) = self.value(n).map(|v| self.term(v))
            && let View::Nat { .. } = st.tm_view(v)
        {
            return v;
        }
        let arithmetic = head_const(st, t)
            .is_some_and(|h| h == "Eq" || h.starts_with("Nat.") || h.starts_with("Int."));
        if self.of(n).op == Op::Implies {
            let &[p, q] = &self.of(n).parts[..] else {
                return t;
            };
            let (p, q) = (self.number_at(st, self.term(p)), self.term(q));
            return made(st, Op::Implies, &[p, q]);
        }
        if !arithmetic {
            // `linear` knows the prelude's powers of two
            let power = |&m: &NodeId| head_const(st, self.term(m)) == Some("pow2");
            let power = self.members(n).find(power);
            return self.term(power.unwrap_or_else(|| self.class(n)));
        }
        let (head, args) = mk::spine(st, t);
        let args: Vec<Tm> = args.into_iter().map(|a| self.number_at(st, a)).collect();
        mk::apps(st, head, args)
    }
}
