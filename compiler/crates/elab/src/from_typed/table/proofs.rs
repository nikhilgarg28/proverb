//! Proofs of what the table holds, written out from its links.

use super::terms::{at_all, cases_of, made};
use super::{Cx, LATER, Later, Link, NodeId, Op, PROOF, Table, Why};
use crate::from_typed::search::CtorValue;
use crate::from_typed::term::{Along, At, Tm, args_of, head_const, konst, tm, visit};
use proverb_core::chapter13::snaps::field_names;
use proverb_core::chapter13::terms::{Terms, View, mk, subst};
use proverb_store::fx::FxMap;
use proverb_store::terms::Store;

impl Table {
    /// The path from `a` to `b` in the tree that joins their class.
    pub(super) fn path(&self, a: NodeId, b: NodeId) -> Vec<(Link, bool)> {
        // the link that led to each node
        let mut from: FxMap<NodeId, Option<(Link, bool)>> = FxMap::default();
        from.insert(b, None);
        let mut open = std::collections::VecDeque::from([b]);
        while let Some(n) = open.pop_front() {
            if n == a {
                break;
            }
            for &link in &self.of(n).links {
                let (next, forward) = match link.to == n {
                    true => (link.from, true),
                    false => (link.to, false),
                };
                from.entry(next).or_insert_with(|| {
                    open.push_back(next);
                    Some((link, forward))
                });
            }
        }
        let mut path = vec![];
        let mut at = a;
        while let Some(&Some((link, forward))) = from.get(&at) {
            path.push((link, forward));
            at = if forward { link.to } else { link.from };
        }
        path
    }

    /// `a = b` for two nodes of a class, with its proof. Within, none where
    /// the kernel converts one to the other.
    pub(super) fn equal(
        &mut self,
        cx: Cx,
        st: &mut Store,
        a: NodeId,
        b: NodeId,
    ) -> Option<Option<Along>> {
        let mut whole: Option<Along> = None;
        for (link, forward) in self.path(a, b) {
            let Some(step) = self.step(cx, st, link)? else {
                continue;
            };
            let step = if forward { step } else { step.back(st) };
            whole = Some(match whole {
                None => step,
                Some(so_far) => {
                    let Along { level, ty, t, .. } = so_far;
                    let body = tm!(st, ["Eq" @[level] ty t {1}]);
                    let h = step.forward(st, body, so_far.h);
                    let v = step.v;
                    Along { v, h, ..so_far }
                }
            });
        }
        Some(whole)
    }

    /// The proof of `a = b` for two nodes of a class.
    pub(super) fn equation(&mut self, cx: Cx, st: &mut Store, a: NodeId, b: NodeId) -> Option<Tm> {
        if let Some(along) = self.equal(cx, st, a, b)? {
            return Some(along.h);
        }
        let t = self.term(a);
        let at = self.type_of(cx, st, t)?;
        Some(at.refl(st, t))
    }

    pub(super) fn type_of(&self, cx: Cx, st: &mut Store, t: Tm) -> Option<At> {
        let known = cx.k.known_type_of(st, cx.l, &t);
        let (ty, level) = known.or_else(|| cx.k.type_of(st, cx.l, &t))?;
        Some(At { ty, level })
    }

    /// The equation that `link` stands for. Within, none where the kernel
    /// converts one side to the other.
    pub(super) fn step(&mut self, cx: Cx, st: &mut Store, link: Link) -> Option<Option<Along>> {
        let (from, to) = (self.term(link.from), self.term(link.to));
        Some(Some(match link.why {
            Why::Same => return Some(None),
            Why::Equation { at, proof } => at.along(from, to, proof),
            Why::Congruent => {
                let at = self.type_of(cx, st, from)?;
                let refl = at.refl(st, from);
                let h = self.congruent(cx, st, link.from, link.to, refl, |st, open| {
                    let At { ty, level } = at;
                    tm!(st, ["Eq" @[level] ty from open])
                })?;
                if h == refl {
                    return Some(None);
                }
                at.along(from, to, h)
            }
            Why::Part { left, right, part } => {
                let Some(whole) = self.equal(cx, st, left, right)? else {
                    return Some(None);
                };
                let at = self.type_of(cx, st, from)?;
                let body = self.part(cx, st, left, part, |st, there| {
                    let At { ty, level } = at;
                    tm!(st, ["Eq" @[level] ty from there])
                })?;
                let refl = at.refl(st, from);
                at.along(from, to, whole.forward(st, body, refl))
            }
        }))
    }

    /// `say` of part `part` of a value (bound 1), where that is written with
    /// the constructor of `node`.
    pub(super) fn part(
        &mut self,
        cx: Cx,
        st: &mut Store,
        node: NodeId,
        part: u32,
        say: impl Fn(&mut Store, Tm) -> Tm,
    ) -> Option<Tm> {
        let value = mk::bound(st, 1);
        let (op, term) = (self.of(node).op, self.term(node));
        if let Some(x) = CtorValue::written(cx.k, st, term) {
            let i = part as usize - (self.of(node).parts.len() - x.fields.len());
            let at = |st: &mut Store, _, fields: usize| {
                let there = mk::bound(st, (fields - 1 - i) as u32);
                say(st, there)
            };
            return x.by_cases(cx.k, st, at, Some(x.ctor));
        }
        Some(match op {
            Op::Record(s) => {
                let f = *field_names(cx.k.snaps(), st, s)?.get(part as usize)?;
                let there = st.tm(View::Field { t: value, f });
                say(st, there)
            }
            Op::Variant(s, v) => {
                let last = self.of(node).parts.len() as u32 - 1;
                let there = mk::bound(st, last - part);
                let at_v = say(st, there);
                cases_of(cx, st, s, value, |st, w| match w == v {
                    true => at_v,
                    false => konst(st, "True"),
                })?
            }
            _ => match (head_const(st, term)?, args_of(st, term, "PSigma.mk")) {
                ("PSigma.mk", Some([a, b, _, _])) => {
                    let there = tm!(st, ["PSigma.fst" @[1, 0] a b value]);
                    say(st, there)
                }
                ("Nat.succ", _) => {
                    let there = tm!(st, ["Nat.pred" value]);
                    say(st, there)
                }
                _ => return None,
            },
        })
    }

    /// A proof of `body` of the term of `to` from `p`, one of the term of
    /// `from`, which is the same operation at equal parts. The term's place
    /// in `body` is open to one part at a time: bound 1.
    pub(super) fn congruent(
        &mut self,
        cx: Cx,
        st: &mut Store,
        from: NodeId,
        to: NodeId,
        mut p: Tm,
        body: impl Fn(&mut Store, Tm) -> Tm,
    ) -> Option<Tm> {
        let (_, mut now) = self.parts_of(st, self.term(from));
        let (op, then) = self.parts_of(st, self.term(to));
        let (these, those) = (self.of(from).parts.clone(), self.of(to).parts.clone());
        let params = match op {
            Op::App => self.params(cx, st, now[0]),
            _ => None,
        };
        for i in 0..now.len() {
            if now[i] == then[i] || these[i] == PROOF {
                continue;
            }
            let Some(e) = self.equal(cx, st, these[i], those[i])? else {
                now[i] = then[i];
                continue;
            };
            // the proofs that the call takes about this part move with it
            let mut open = now.clone();
            open[i] = mk::bound(st, 1);
            let mut moved = now.clone();
            moved[i] = then[i];
            for j in i + 1..now.len() {
                let Some(ty) = (these[j] == PROOF)
                    .then(|| params.as_ref()?.types.get(j - 1).copied())
                    .flatten()
                else {
                    continue;
                };
                // under the binders of the value and of its equation
                let mut values = now[1..j].to_vec();
                values[i - 1] = mk::bound(st, 1);
                let says = at_all(st, ty, &values);
                let (value, is) = (mk::bound(st, 1), mk::bound(st, 0));
                let along = Along {
                    v: value,
                    h: is,
                    ..e
                };
                open[j] = along.forward(st, says, now[j]);
                moved[j] = e.forward(st, says, now[j]);
            }
            let term = made(st, op, &open);
            let motive = body(st, term);
            p = e.forward(st, motive, p);
            now = moved;
        }
        Some(p)
    }

    /// A proof of the term of `to` from `p`, one of the term of `from`, for
    /// two propositions of a class.
    pub(super) fn cast(
        &mut self,
        cx: Cx,
        st: &mut Store,
        from: NodeId,
        to: NodeId,
        mut p: Tm,
    ) -> Option<Tm> {
        for (link, forward) in self.path(from, to) {
            let (a, b) = match forward {
                true => (link.from, link.to),
                false => (link.to, link.from),
            };
            p = match link.why {
                Why::Same => p,
                Why::Congruent => self.congruent(cx, st, a, b, p, |_, open| open)?,
                _ => {
                    let step = self.step(cx, st, link)??;
                    let step = if forward { step } else { step.back(st) };
                    let body = mk::bound(st, 1);
                    step.forward(st, body, p)
                }
            };
        }
        Some(p)
    }

    /// `proof` with what it needs of the table written out.
    pub(super) fn written(&mut self, cx: Cx, st: &mut Store, proof: Tm) -> Option<Tm> {
        let mut done = FxMap::default();
        self.write_out(cx, st, proof, &mut done)
    }

    pub(super) fn write_out(
        &mut self,
        cx: Cx,
        st: &mut Store,
        proof: Tm,
        done: &mut FxMap<Tm, Tm>,
    ) -> Option<Tm> {
        let mut names = vec![];
        let mut seen = FxMap::default();
        visit(st, proof, &mut |t, _| {
            if !st.info(t.0).has_var() || seen.insert(t, ()).is_some() {
                return true;
            }
            if let View::Var { x } = st.tm_view(t)
                && let Some(i) = st.name(x).strip_prefix(LATER)
            {
                names.push((x, t, i.parse::<usize>().expect("a number")));
            }
            false
        });
        let mut values = Vec::with_capacity(names.len());
        for (x, var, i) in names {
            let value = match done.get(&var) {
                Some(&value) => value,
                None => {
                    let made = match self.later[i] {
                        Later::Equal(a, b) => self.equation(cx, st, a, b)?,
                        Later::Holds { known, to } => {
                            self.cast(cx, st, known.node, to, known.proof)?
                        }
                        Later::Fails { known, to } => {
                            let own = mk::bound(st, 0);
                            let there = self.cast(cx, st, to, known.node, own)?;
                            let (term, no) = (self.term(to), known.proof);
                            tm!(st, [fun term [no there]])
                        }
                    };
                    let value = self.write_out(cx, st, made, done)?;
                    done.insert(var, value);
                    value
                }
            };
            values.push((x, value));
        }
        Some(subst(st, proof, &values))
    }
}
