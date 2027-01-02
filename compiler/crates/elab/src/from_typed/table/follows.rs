//! What follows from what the table holds: classes that join, values that
//! compute, and propositions that hold or fail by others.

use super::terms::{
    Computes, case, cases_of, decides, given, is_literal, is_value, made, scrutinee, spelled,
};
use super::{Cx, LINKS, Later, Link, NodeId, Op, PROOF, Table, Undo, Why};
use crate::from_typed::arrays::array_length;
use crate::from_typed::search::{CtorValue, compares, decided, prop, split_fact};
use crate::from_typed::term::{
    Along, At, Tm, args_of, bool_const, bool_eq, bool_value, eq_at, equation, field, has_loose,
    head_const, is_const, is_nat, konst, negation, spine, tm,
};
use crate::from_typed::{decisions, powers};
use proverb_core::chapter13::terms::{Terms, View, mk};
use proverb_store::terms::Store;

/// The largest `n` whose `pow2(n)` is written out.
const BITS: u32 = 1024;

/// `t = v`, where `t` is an element of the list of `[v; n]`: at any index
/// and for any `n`, which the kernel's evaluation needs as numerals.
fn repeated_element(st: &mut Store, t: Tm) -> Option<Along> {
    let (_, levels, args) = spine(st, t)?;
    let (&[u], &[ty, list, i, bound]) = (&levels[..], &args[..]) else {
        return None;
    };
    let list = elements(st, list);
    let [_, n, v] = args_of(st, list, "List.replicate")?;
    let h = tm!(st, ["List.get_replicate" @[u] ty n v i bound]);
    Some(At { ty, level: u }.along(t, v, h))
}

/// An element of a list with a write at an index: `List.get(List.modify(old,
/// i, f), j)`.
struct Written {
    /// The type of the elements, and its level.
    at: At,
    old: Tm,
    i: Tm,
    f: Tm,
    j: Tm,
    bound: Tm,
}

impl Written {
    fn of(st: &Store, t: Tm) -> Option<Written> {
        let (_, levels, args) = spine(st, t)?;
        let (&[level], &[ty, list, j, bound]) = (&levels[..], &args[..]) else {
            return None;
        };
        let [_, old, i, f] = args_of(st, elements(st, list), "List.modify")?;
        let at = At { ty, level };
        Some(Written {
            at,
            old,
            i,
            f,
            j,
            bound,
        })
    }

    /// The element of the list before the write, at the same index.
    fn before(&self, st: &mut Store) -> (Tm, Tm) {
        let &Written {
            at: At { ty, level: u },
            old,
            i,
            f,
            j,
            bound,
        } = self;
        let length = tm!(st, ["List.length_modify" @[u] ty old i f]);
        let [new, len] = [tm!(st, ["List.modify" @[u] ty old i f]), old]
            .map(|l| tm!(st, ["List.length" @[u] ty l]));
        let body = tm!(st, ["Nat.le" ["Nat.succ" j] {1}]);
        let nat = konst(st, "Nat");
        let below = Along::new(nat, new, len, length).forward(st, body, bound);
        (tm!(st, ["List.get" @[u] ty old j below]), below)
    }

    /// `t` is what the write left, from `e : i = j`.
    fn same(self, st: &mut Store, t: Tm, e: Tm) -> Along {
        let (before, below) = self.before(st);
        let Written {
            at,
            old,
            i,
            f,
            j,
            bound,
        } = self;
        let At { ty, level: u } = at;
        let h = tm!(st, ["List.get_modify_same" @[u] ty old f i j e bound below]);
        let value = mk::app(st, f, before);
        at.along(t, value, h)
    }

    /// `t` is what was there before, from `apart : i = j -> False`.
    fn other(self, st: &mut Store, t: Tm, apart: Tm) -> Along {
        let (before, below) = self.before(st);
        let Written {
            at,
            old,
            i,
            f,
            j,
            bound,
        } = self;
        let At { ty, level: u } = at;
        let h = tm!(st, ["List.get_modify_other" @[u] ty old f i j apart bound below]);
        at.along(t, before, h)
    }
}

/// The list that `t` is, or that is the first part of the snapshot `t`.
fn elements(st: &Store, mut t: Tm) -> Tm {
    while let Some([_, _, pair]) = args_of(st, t, "PSigma.fst")
        && let Some([_, _, of, _]) = args_of(st, pair, "PSigma.mk")
    {
        t = of;
    }
    t
}

impl Table {
    /// Join and compute until nothing new follows.
    pub(super) fn settle(&mut self, cx: Cx, st: &mut Store) {
        self.left = LINKS;
        loop {
            if let Some(link) = self.joins.pop() {
                if self.left == 0 {
                    self.joins.clear();
                    self.again.clear();
                    return;
                }
                self.join(cx, st, link);
            } else if let Some(n) = self.again.pop() {
                self.read(cx, st, n);
            } else {
                return;
            }
        }
    }

    pub(super) fn join(&mut self, cx: Cx, st: &mut Store, link: Link) {
        let (mut into, mut child) = (self.class(link.from), self.class(link.to));
        if into == child {
            return;
        }
        self.left -= 1;
        self.nodes[link.from as usize].links.push(link);
        self.nodes[link.to as usize].links.push(link);
        if self.of(into).size < self.of(child).size {
            std::mem::swap(&mut into, &mut child);
        }
        let (a, b) = (self.of(into), self.of(child));
        let (value, holds, fails) = (a.value, a.holds, a.fails);
        let (other, yes, no) = (b.value, b.holds, b.fails);
        let (mine, theirs) = (a.uses.len(), b.uses.clone());
        self.undo.push(Undo::Merged {
            child,
            into,
            uses: mine,
            value,
            holds,
            fails,
        });
        self.undo.push(Undo::Link(link.from, link.to));
        // Those that learn their value here are read again.
        match (value, other) {
            (Some(_), None) => self.again.extend(self.members(child).collect::<Vec<_>>()),
            (None, Some(_)) => self.again.extend(self.members(into).collect::<Vec<_>>()),
            _ => {}
        }
        for n in self.members(child).collect::<Vec<_>>() {
            self.nodes[n as usize].class = into;
        }
        let (here, there) = (self.of(into).next, self.of(child).next);
        self.nodes[into as usize].next = there;
        self.nodes[child as usize].next = here;
        let size = self.of(child).size;
        let node = &mut self.nodes[into as usize];
        node.size += size;
        node.value = value.or(other);
        node.holds = holds.or(yes);
        node.fails = fails.or(no);
        // What names the class that changed its number, or learned a value.
        if value.is_none() && other.is_some() {
            self.again
                .extend_from_slice(&self.nodes[into as usize].uses);
        }
        for &n in &theirs {
            self.sign(n);
        }
        // Two sides that were apart are now together.
        self.again.extend_from_slice(&theirs);
        self.nodes[into as usize].uses.extend(theirs);
        if holds.is_some() != yes.is_some() || fails.is_some() != no.is_some() {
            self.decided(st, into);
        }
        if let (Some(a), Some(b)) = (value, other) {
            self.values(cx, st, a, b);
        }
    }

    /// Two values are equal: so are their parts, or this cannot be.
    pub(super) fn values(&mut self, cx: Cx, st: &mut Store, left: NodeId, right: NodeId) {
        let (a, b) = (self.of(left), self.of(right));
        let (x, y) = (a.term, b.term);
        if x == y {
            return;
        }
        if let (Some(x), Some(y)) = (
            CtorValue::written(cx.k, st, x),
            CtorValue::written(cx.k, st, y),
        ) {
            return self.constructors(cx, st, (left, x), (right, y));
        }
        let same = a.op == b.op
            && a.parts.len() == b.parts.len()
            && (a.op != Op::App || a.parts[0] == b.parts[0]);
        if same {
            let parts = match a.op {
                Op::Record(_) | Op::Variant(..) => 0..a.parts.len(),
                // the first of a pair, and the predecessor
                Op::App => match head_const(st, x) {
                    Some("PSigma.mk") => 3..4,
                    Some("Nat.succ") => 1..2,
                    _ => return,
                },
                _ => return,
            };
            for part in parts {
                let (from, to) = (self.of(left).parts[part], self.of(right).parts[part]);
                if from == PROOF || self.same(from, to) {
                    continue;
                }
                let part = part as u32;
                let why = Why::Part { left, right, part };
                self.joins.push(Link { from, to, why });
            }
            return;
        }
        if let (Some(a), Some(b)) = (bool_value(st, x), bool_value(st, y))
            && a != b
        {
            // `x = y` is `x === b`, and by computation `x === a`
            let is = self.name(st, Later::Equal(left, right));
            let own = tm!(st, ["Eq.refl" @[1] ["Bool"] x]);
            let no = decisions::not_value(st, x, a, is);
            self.contradict(tm!(st, [no own]));
        }
        if let (Op::Variant(s, v), Op::Variant(..)) = (self.of(left).op, self.of(right).op) {
            let is = self.name(st, Later::Equal(left, right));
            let (value, never) = (mk::bound(st, 1), konst(st, "False"));
            let truth = konst(st, "True");
            let arm = |_: &mut Store, w| if w == v { truth } else { never };
            if let Some(body) = cases_of(cx, st, s, value, arm) {
                let snap = mk::shape_ty(st, s);
                let holds = konst(st, "True.intro");
                let proof = Along::new(snap, x, y, is).forward(st, body, holds);
                self.contradict(proof);
            }
        }
        if let (View::Nat { .. }, View::Nat { .. }) = (st.tm_view(x), st.tm_view(y)) {
            let is = self.name(st, Later::Equal(left, right));
            let nat = konst(st, "Nat");
            let body = tm!(st, ["Eq" @[1] ["Bool"] ["Nat.beq" x {1}] ["Bool.true"]]);
            let refl = tm!(st, ["Eq.refl" @[1] ["Bool"] ["Bool.true"]]);
            let same = Along::new(nat, x, y, is).forward(st, body, refl);
            let tested = tm!(st, ["Nat.beq" x y]);
            let differ = tm!(st, ["Eq.refl" @[1] ["Bool"] ["Bool.false"]]);
            let no = decisions::not_value(st, tested, true, differ);
            self.contradict(tm!(st, [no same]));
        }
    }

    /// Two calls of constructors are equal.
    pub(super) fn constructors(
        &mut self,
        cx: Cx,
        st: &mut Store,
        (left, x): (NodeId, CtorValue<'_>),
        (right, y): (NodeId, CtorValue<'_>),
    ) {
        if x.ctor != y.ctor {
            let (truth, never) = (konst(st, "True"), konst(st, "False"));
            let at = |_: &mut Store, j, _| if j == x.ctor { truth } else { never };
            let term = self.term(left);
            if let Some(body) = x.by_cases(cx.k, st, at, None)
                && let Some(at) = self.type_of(cx, st, term)
            {
                let is = self.name(st, Later::Equal(left, right));
                let holds = konst(st, "True.intro");
                let along = at.along(term, self.term(right), is);
                let proof = along.forward(st, body, holds);
                self.contradict(proof);
            }
            return;
        }
        let Some((types, _)) = x.telescope(st, x.ctor, false) else {
            return;
        };
        let first = self.of(left).parts.len() - types.len();
        for (i, &ty) in types.iter().enumerate() {
            let (from, to) = (
                self.of(left).parts[first + i],
                self.of(right).parts[first + i],
            );
            // the type of a field that depends on those before it differs
            if from == PROOF || self.same(from, to) || has_loose(st, ty) {
                continue;
            }
            let part = (first + i) as u32;
            let why = Why::Part { left, right, part };
            self.joins.push(Link { from, to, why });
        }
    }

    /// What a node that changed, or whose parts did, says.
    pub(super) fn read(&mut self, cx: Cx, st: &mut Store, n: NodeId) {
        let (op, term) = (self.of(n).op, self.term(n));
        if let Some(proof) = self.holds(st, n) {
            self.holding(cx, st, n, proof);
        }
        match op {
            Op::Implies => self.implication(st, n),
            Op::App => match (head_const(st, term), &self.of(n).parts[..]) {
                (Some("And"), &[_, p, q]) => self.conjunction(st, n, p, q),
                (Some("Or"), &[_, p, q]) => self.disjunction(st, n, p, q),
                (Some("Eq"), &[_, _, a, b])
                    if self.same(a, b) && self.of(self.class(n)).holds.is_none() =>
                {
                    let proof = match eq_at(st, term) {
                        // two proofs of one proposition
                        Some((level, [ty, x, _])) if a == PROOF => At { ty, level }.refl(st, x),
                        _ => self.name(st, Later::Equal(a, b)),
                    };
                    self.hold(st, n, proof);
                }
                (Some("Nat.le"), &[_, a, b]) => self.at_most(cx, st, n, a, b),
                _ => {}
            },
            _ => {}
        }
        if self.of(n).reduct.is_none() {
            self.reduce(cx, st, n);
        }
        if self.of(n).reduct.is_none()
            && let Some(on) = self.by_cases_on(cx, st, n)
            && self.value(on).is_none()
        {
            self.open(cx, st, on);
        }
        if let Some((d, value)) = decided(st, term) {
            self.boolean(cx, st, n, d, value);
        } else if op == Op::App {
            match head_const(st, term) {
                Some("List.length") if self.of(n).reduct.is_none() => {
                    if let Some((length, proof)) = array_length(cx.k, st, cx.l, term)
                        && let is = prop(tm!(st, ["Eq" @[1] ["Nat"] term length]))
                        && cx.k.has_type(st, cx.l, &proof, &is)
                    {
                        let ty = konst(st, "Nat");
                        self.computes(cx, st, n, Along::new(ty, term, length, proof));
                    }
                }
                Some("List.get") if self.of(n).reduct.is_none() => self.element(cx, st, n),
                Some(head) if decides(head) => self.decider(cx, st, n),
                _ if self.of(n).reduct.is_none() => {
                    if let Some(e) = powers::power(cx.k, st, cx.l, term) {
                        self.computes(cx, st, n, e);
                    }
                }
                _ => {}
            }
        }
    }

    /// Joins `n`, an element of a list, with the value that the kernel finds
    /// there: after a call that wrote `a[2]`, that is the variable that the
    /// facts of the call name.
    fn element(&mut self, cx: Cx, st: &mut Store, n: NodeId) {
        let term = self.term(n);
        if let Some(value) = repeated_element(st, term) {
            return self.computes(cx, st, n, value);
        }
        // at two numerals the kernel finds the element
        if let Some(write) = Written::of(st, term)
            && !(is_literal(st, write.i) && is_literal(st, write.j))
        {
            return self.after_write(cx, st, n, write);
        }
        let Some(value) = cx.k.whnf(st, cx.l, &term) else {
            return;
        };
        // an element that the kernel does not find
        let (head, _) = mk::spine(st, value);
        if value == term
            || matches!(st.tm_view(head), View::Cases { .. })
            || mk::as_const(st, head).is_some_and(|h| h.ends_with(".rec") || h == "List.get")
        {
            return;
        }
        let value = self.plain(st, value);
        let (from, to, why) = (n, self.node(cx, st, value), Why::Same);
        if from != to {
            self.joins.push(Link { from, to, why });
            self.nodes[n as usize].reduct = Some(to);
            self.undo.push(Undo::Reduct(n));
        }
    }

    /// Joins `n`, an element after a write at an index, with what the write
    /// left or with what was there before, once it is known whether the two
    /// indices are equal. Until then what would tell it leads back here.
    fn after_write(&mut self, cx: Cx, st: &mut Store, n: NodeId, write: Written) {
        let term = self.term(n);
        let (i, j) = (write.i, write.j);
        let [at, index] = [i, j].map(|t| {
            let t = self.plain(st, t);
            self.node(cx, st, t)
        });
        if self.same(at, index) {
            let e = self.name(st, Later::Equal(at, index));
            let mut value = write.same(st, term, e);
            value.v = self.plain(st, value.v);
            return self.computes(cx, st, n, value);
        }
        let (i, j) = (self.term(at), self.term(index));
        let equal = tm!(st, ["Eq" @[1] ["Nat"] i j]);
        let below = tm!(st, ["Nat.le" ["Nat.succ" i] j]);
        let above = tm!(st, ["Nat.le" ["Nat.succ" j] i]);
        let [equal, below, above] = [equal, below, above].map(|t| self.node(cx, st, t));
        let apart = if let Some(no) = self.fails(st, equal) {
            Some(no)
        } else if let Some(h) = self.holds(st, below) {
            Some(tm!(st, ["Nat.ne_of_lt" i j h]))
        } else {
            self.holds(st, above)
                .map(|h| tm!(st, ["Nat.ne_of_gt" i j h]))
        };
        if let Some(apart) = apart {
            let value = write.other(st, term, apart);
            return self.computes(cx, st, n, value);
        }
        for on in [equal, below, above] {
            let class = self.class(on);
            if !self.of(class).uses.contains(&n) {
                self.nodes[class as usize].uses.push(n);
                self.undo.push(Undo::Use(class));
            }
        }
    }

    /// Decides `a <= b`, the comparison `n`, where both are known numbers.
    fn at_most(&mut self, cx: Cx, st: &mut Store, n: NodeId, a: NodeId, b: NodeId) {
        let class = self.of(self.class(n));
        let (Some(a), Some(b)) = (self.value(a), self.value(b)) else {
            return;
        };
        let (x, y) = (self.term(a), self.term(b));
        if class.holds.is_some() && class.fails.is_some()
            || !(is_literal(st, x) && is_literal(st, y))
        {
            return;
        }
        let test = tm!(st, ["Nat.ble" x y]);
        let Some(result) = cx.k.whnf(st, cx.l, &test) else {
            return;
        };
        let is = At::data(konst(st, "Bool")).refl(st, result);
        let at_values = tm!(st, ["Nat.le" x y]);
        let to = self.node(cx, st, at_values);
        match bool_value(st, result) {
            Some(true) => {
                let proof = tm!(st, ["Nat.ble.sound" x y is]);
                self.hold(st, to, proof);
            }
            Some(false) => {
                let proof = tm!(st, ["Nat.ble.refute" x y is]);
                self.fail(st, to, proof);
            }
            None => return,
        }
        if n != to {
            let (from, why) = (n, Why::Congruent);
            self.joins.push(Link { from, to, why });
        }
    }

    /// The part of `n` whose value decides what `n` computes to.
    fn by_cases_on(&self, cx: Cx, st: &Store, n: NodeId) -> Option<NodeId> {
        let node = self.of(n);
        let on = match node.op {
            Op::Field(_) | Op::Cases(_) | Op::Model(_) => 0,
            Op::App => match mk::as_const(st, self.term(node.parts[0]))? {
                "PSigma.fst" | "PSigma.snd" => 3,
                name => scrutinee(cx.k, name)? + 1,
            },
            _ => return None,
        };
        node.parts.get(on).copied().filter(|&on| on != PROOF)
    }

    /// Joins `n`, a call of a function whose body the kernel shows here, with
    /// that body. Whether anything opened.
    pub(super) fn open(&mut self, cx: Cx, st: &mut Store, n: NodeId) -> bool {
        let term = self.term(n);
        let Some(name) = head_const(st, term).filter(|h| h.contains("::")) else {
            return false;
        };
        let name = name.to_owned();
        if self.of(n).op != Op::App || self.opened.insert(n, ()).is_some() {
            return false;
        }
        self.undo.push(Undo::Opened(n));
        let Some(body) = cx.k.unfold_head(st, cx.l, &term, &name) else {
            return false;
        };
        let body = self.plain(st, body);
        let (from, to) = (n, self.node(cx, st, body));
        if from == to {
            return false;
        }
        let why = Why::Same;
        self.joins.push(Link { from, to, why });
        true
    }

    /// `n` is another way to write the right side of `e`.
    pub(super) fn computes(&mut self, cx: Cx, st: &mut Store, n: NodeId, e: Along) {
        let (at, proof) = (
            At {
                ty: e.ty,
                level: e.level,
            },
            e.h,
        );
        let to = self.node(cx, st, e.v);
        let why = Why::Equation { at, proof };
        self.joins.push(Link { from: n, to, why });
        self.nodes[n as usize].reduct = Some(to);
        self.undo.push(Undo::Reduct(n));
    }

    /// Joins `n` with what it computes to at the values of its parts.
    pub(super) fn reduce(&mut self, cx: Cx, st: &mut Store, n: NodeId) {
        let to = if let Some((at, proof, result)) = self.given_its_case(cx, st, n) {
            let (from, to) = (n, self.node(cx, st, result));
            let why = Why::Equation { at, proof };
            self.joins.push(Link { from, to, why });
            to
        } else if let Some((at_value, result)) = self.computed(cx, st, n) {
            let (from, to) = (self.node(cx, st, at_value), self.node(cx, st, result));
            for (from, to, why) in [(n, from, Why::Congruent), (from, to, Why::Same)] {
                if from != to {
                    self.joins.push(Link { from, to, why });
                }
            }
            to
        } else {
            return;
        };
        self.nodes[n as usize].reduct = Some(to);
        self.undo.push(Undo::Reduct(n));
    }

    /// `n` at the values of its parts, and what that computes to.
    pub(super) fn computed(&mut self, cx: Cx, st: &mut Store, n: NodeId) -> Option<(Tm, Tm)> {
        let (op, term) = (self.of(n).op, self.term(n));
        let of = |t: &Self| t.value(t.of(n).parts[0]).map(|v| t.term(v));
        let (at_value, result) = match op {
            Op::Field(f) => {
                let t = of(self)?;
                (st.tm(View::Field { t, f }), field(cx.k.snaps(), st, t, f))
            }
            Op::Cases(_) | Op::Model(_) => {
                let known = of(self);
                // of an element of a list, what this is of the element's
                // value, which is a node of its own
                let part = self.of(n).parts[0];
                if known.is_none() && head_const(st, self.term(part)) == Some("List.get") {
                    if self.of(part).reduct.is_none() {
                        self.element(cx, st, part);
                    }
                    if let Some(value) = self.of(part).reduct {
                        let value = self.term(value);
                        let at_value = made(st, op, &[value]);
                        self.node(cx, st, at_value);
                        return None;
                    }
                }
                let t = known.unwrap_or_else(|| self.term(self.of(n).parts[0]));
                let at_value = made(st, op, &[t]);
                let result = known.and_then(|_| case(cx, st, at_value));
                (at_value, result.or_else(|| spelled(cx, st, at_value, t))?)
            }
            Op::App => {
                let (head, mut args) = mk::spine(st, term);
                if let View::Lam { .. } = st.tm_view(head) {
                    return Some((term, self.plain(st, term)));
                }
                let name = mk::as_const(st, head)?;
                // the field of a snapshot, as the kernel writes it
                if let Some((_, f)) = name.split_once(".snap.get#") {
                    let f = f.to_owned();
                    let (t, f) = (*args.last()?, st.sym(&f));
                    return Some((term, st.tm(View::Field { t, f })));
                }
                let computes = Computes::of(name);
                if computes == Computes::No && !is_value(cx.k, st, term) {
                    return self.numeral(cx, st, n);
                }
                if is_value(cx.k, st, term) {
                    return None;
                }
                let scrutinee = scrutinee(cx.k, name);
                let mut known = false;
                for i in 0..args.len() {
                    let part = self.of(n).parts[i + 1];
                    if scrutinee.is_none_or(|at| at == i)
                        && part != PROOF
                        && let Some(v) = self.value(part)
                    {
                        (known, args[i]) = (true, self.term(v));
                    }
                }
                if computes == Computes::Numbers {
                    if matches!(name, "Nat.add" | "Nat.sub")
                        && let &[x, y] = &args[..]
                        && is_nat(st, y, "0")
                    {
                        return Some((mk::apps(st, head, [x, y]), x));
                    }
                    if name == "Int.tmod"
                        && let &[x, y] = &args[..]
                        && let (Some([a]), Some([b])) =
                            (args_of(st, x, "Int.ofNat"), args_of(st, y, "Int.ofNat"))
                        && !(is_literal(st, x) && is_literal(st, y))
                    {
                        let result = tm!(st, ["Int.ofNat" ["Nat.mod" a b]]);
                        return Some((mk::apps(st, head, [x, y]), result));
                    }
                    known = args.iter().all(|&a| is_literal(st, a));
                }
                if !known {
                    return None;
                }
                let at_value = mk::apps(st, head, args);
                (at_value, case(cx, st, at_value)?)
            }
            _ => return None,
        };
        let result = self.plain(st, result);
        (result != at_value).then_some((at_value, result))
    }

    /// `n`, a call of a function at numbers, at their values, and the number
    /// that it is, where the kernel shows the function's body here.
    fn numeral(&mut self, cx: Cx, st: &mut Store, n: NodeId) -> Option<(Tm, Tm)> {
        let (head, mut args) = mk::spine(st, self.term(n));
        let name = mk::as_const(st, head)?;
        if name != "pow2" && !name.contains("::") || args.is_empty() {
            return None;
        }
        for i in 0..args.len() {
            let v = Some(self.of(n).parts[i + 1]).filter(|&part| part != PROOF)?;
            args[i] = self.value(v).map(|v| self.term(v))?;
            if !is_literal(st, args[i]) {
                return None;
            }
        }
        // a power that is too large to write out
        if name == "pow2"
            && !matches!(st.tm_view(args[0]), View::Nat { n } if n.number().is_some_and(|n| n <= BITS))
        {
            return None;
        }
        let at_value = mk::apps(st, head, args);
        let result = cx.k.whnf(st, cx.l, &at_value)?;
        is_literal(st, result).then_some((at_value, result))
    }

    /// A `match` or an `if` whose cases take the proof of which case it is,
    /// `X.rec M .. d (Eq.refl d)`, where `d` is known: its case there, with
    /// the equation of the two and its type. The equation holds of any `x`
    /// for `d` under `d = x`.
    pub(super) fn given_its_case(
        &mut self,
        cx: Cx,
        st: &mut Store,
        n: NodeId,
    ) -> Option<(At, Tm, Tm)> {
        let term = self.term(n);
        let (d, open) = given(cx.k, st, term)?;
        let node = self.node(cx, st, d);
        let v = self.value(node)?;
        let value = self.term(v);
        let is = self.type_of(cx, st, d)?;
        let at = self.type_of(cx, st, term)?;
        let h = self.name(st, Later::Equal(node, v));
        // part of a term from here on, so it can't name the table
        let h = self.written(cx, st, h)?;
        let (x, e) = (mk::bound(st, 2), mk::bound(st, 0));
        let there = open(st, x, e);
        let given = tm!(st, ["Eq" @[is.level] (is.ty) d {1}]);
        let body = tm!(st, [pi given ["Eq" @[at.level] (at.ty) term there]]);
        let own = tm!(st, ["Eq" @[is.level] (is.ty) d d]);
        let refl = at.refl(st, term);
        let start = mk::lam(st, own, refl);
        let proof = is.along(d, value, h).forward(st, body, start);
        let proof = mk::app(st, proof, h);
        let at_value = open(st, value, h);
        let result = case(cx, st, at_value)?;
        Some((at, proof, self.plain(st, result)))
    }

    /// The proposition of `n` holds.
    pub(super) fn holding(&mut self, cx: Cx, st: &mut Store, n: NodeId, proof: Tm) {
        if self.split.insert(n, ()).is_some() {
            return;
        }
        self.undo.push(Undo::Split(n));
        self.stated.push(n);
        let term = self.term(n);
        if compares(st, term) || negation(st, term).is_some_and(|p| compares(st, p)) {
            self.numbers.push((term, proof));
            self.undo.push(Undo::Number);
        }
        if let Some((at, a, b)) = equation(st, term) {
            let (from, to) = (self.node(cx, st, a), self.node(cx, st, b));
            if !self.same(from, to) {
                let why = Why::Equation { at, proof };
                self.joins.push(Link { from, to, why });
            }
        } else if let View::IsBool { t, value } = st.tm_view(term) {
            let (at, value) = (At::data(konst(st, "Bool")), bool_const(st, value));
            let (from, to) = (self.node(cx, st, t), self.node(cx, st, value));
            if !self.same(from, to) {
                let why = Why::Equation { at, proof };
                self.joins.push(Link { from, to, why });
            }
        }
        let mut parts = vec![];
        split_fact(cx.k, st, proof, term, &mut parts);
        for (proof, t) in parts {
            if t != term {
                self.state(cx, st, t, proof);
            }
        }
    }

    pub(super) fn implication(&mut self, st: &mut Store, n: NodeId) {
        let &[p, q] = &self.of(n).parts[..] else {
            return;
        };
        let (from, to) = (self.term(p), self.term(q));
        let class = |t: &Table, n| {
            let node = t.of(t.class(n));
            (node.holds.is_some(), node.fails.is_some())
        };
        match (class(self, n), class(self, p), class(self, q)) {
            ((true, _), (true, _), (false, _)) => {
                let (f, x) = (self.holds(st, n).unwrap(), self.holds(st, p).unwrap());
                let proof = tm!(st, [f x]);
                self.hold(st, q, proof);
            }
            ((true, _), (_, false), (_, true)) => {
                let (f, no) = (self.holds(st, n).unwrap(), self.fails(st, q).unwrap());
                let proof = tm!(st, [fun from [no [f {0}]]]);
                self.fail(st, p, proof);
            }
            // Lifting a known conclusion to a constant function would
            // turn False into the denial of every proposition. Let under
            // check whether the new premise can close that proof instead.
            ((false, _), _, (true, _)) if !is_const(st, to, "False") => {
                let y = self.holds(st, q).unwrap();
                let proof = mk::lam(st, from, y);
                self.hold(st, n, proof);
            }
            ((false, _), (_, true), _) => {
                let no = self.fails(st, p).unwrap();
                let proof = tm!(st, [fun from ["False.elim" @[0] to [no {0}]]]);
                self.hold(st, n, proof);
            }
            ((_, false), (true, _), (_, true)) => {
                let (x, no) = (self.holds(st, p).unwrap(), self.fails(st, q).unwrap());
                let whole = self.term(n);
                let proof = tm!(st, [fun whole [no [{0} x]]]);
                self.fail(st, n, proof);
            }
            _ => {}
        }
    }

    /// `n` is `p && q`. That it holds is read as any other fact.
    pub(super) fn conjunction(&mut self, st: &mut Store, n: NodeId, p: NodeId, q: NodeId) {
        let (whole, a, b) = (self.term(n), self.term(p), self.term(q));
        let state = self.of(self.class(n));
        let (holds, fails) = (state.holds.is_some(), state.fails.is_some());
        let (hp, hq) = (self.holds(st, p), self.holds(st, q));
        if !holds && let (Some(x), Some(y)) = (hp, hq) {
            let proof = tm!(st, ["And.intro" a b x y]);
            self.hold(st, n, proof);
        }
        if fails {
            let no = self.fails(st, n).unwrap();
            if let Some(x) = hp {
                let proof = tm!(st, [fun b [no ["And.intro" a b x {0}]]]);
                self.fail(st, q, proof);
            }
            if let Some(y) = hq {
                let proof = tm!(st, [fun a [no ["And.intro" a b {0} y]]]);
                self.fail(st, p, proof);
            }
        } else if let Some(no) = self.fails(st, p) {
            let proof = tm!(st, [fun whole [no ["And.left" a b {0}]]]);
            self.fail(st, n, proof);
        } else if let Some(no) = self.fails(st, q) {
            let proof = tm!(st, [fun whole [no ["And.right" a b {0}]]]);
            self.fail(st, n, proof);
        }
    }

    /// `n` is `p || q`.
    pub(super) fn disjunction(&mut self, st: &mut Store, n: NodeId, p: NodeId, q: NodeId) {
        let (whole, a, b) = (self.term(n), self.term(p), self.term(q));
        if let Some(either) = self.holds(st, n) {
            if let Some(no) = self.fails(st, p) {
                let left = tm!(st, [fun a ["False.elim" @[0] b [no {0}]]]);
                let proof = tm!(st, ["Or.elim" a b b either left [fun b {0}]]);
                self.hold(st, q, proof);
            } else if let Some(no) = self.fails(st, q) {
                let right = tm!(st, [fun b ["False.elim" @[0] a [no {0}]]]);
                let proof = tm!(st, ["Or.elim" a b a either [fun a {0}] right]);
                self.hold(st, p, proof);
            }
        } else if let Some(x) = self.holds(st, p) {
            let proof = tm!(st, ["Or.inl" a b x]);
            self.hold(st, n, proof);
        } else if let Some(y) = self.holds(st, q) {
            let proof = tm!(st, ["Or.inr" a b y]);
            self.hold(st, n, proof);
        }
        if let Some(no) = self.fails(st, n) {
            let left = tm!(st, [fun a [no ["Or.inl" a b {0}]]]);
            let right = tm!(st, [fun b [no ["Or.inr" a b {0}]]]);
            self.fail(st, p, left);
            self.fail(st, q, right);
        } else if let (Some(x), Some(y)) = (self.fails(st, p), self.fails(st, q)) {
            let proof = tm!(st, [fun whole ["Or.elim" a b ["False"] {0} x y]]);
            self.fail(st, n, proof);
        }
    }

    /// The `bool` `n` decides a proposition: what is known of the one tells
    /// the other.
    pub(super) fn decider(&mut self, cx: Cx, st: &mut Store, n: NodeId) {
        let term = self.term(n);
        if let Some(v) = self.value(n) {
            if v != n
                && let Some(value) = bool_value(st, self.term(v))
            {
                let says = bool_eq(st, term, value);
                let says = self.node(cx, st, says);
                if self.of(self.class(says)).holds.is_none() {
                    let proof = self.name(st, Later::Equal(n, v));
                    self.hold(st, says, proof);
                }
            }
            return;
        }
        let Some(decision) = decisions::to_prove(cx.k, st, term, true) else {
            return;
        };
        let prop = decision.said(st, true);
        let new = !self.ids.contains_key(&prop);
        let prop = self.node(cx, st, prop);
        if new || !self.of(self.class(prop)).uses.contains(&n) {
            let class = self.class(prop);
            self.nodes[class as usize].uses.push(n);
            self.undo.push(Undo::Use(class));
        }
        for value in [true, false] {
            let known = match value {
                true => self.holds(st, prop),
                false => self.fails(st, prop),
            };
            if let Some(known) = known {
                let proof = decision.goal(st, value, known);
                let at = At::data(konst(st, "Bool"));
                let value = bool_const(st, value);
                let (from, to) = (n, self.node(cx, st, value));
                let why = Why::Equation { at, proof };
                self.joins.push(Link { from, to, why });
                return;
            }
        }
    }

    /// `n` says that the `bool` `d` is `value`.
    pub(super) fn boolean(&mut self, cx: Cx, st: &mut Store, n: NodeId, d: Tm, value: bool) {
        let bool = self.node(cx, st, d);
        let state = self.of(self.class(n));
        let (holds, fails) = (state.holds.is_some(), state.fails.is_some());
        if let Some(v) = self.value(bool)
            && let Some(is) = bool_value(st, self.term(v))
        {
            if is == value && !holds {
                let proof = self.name(st, Later::Equal(bool, v));
                self.hold(st, n, proof);
            } else if is != value && !fails {
                let other = self.name(st, Later::Equal(bool, v));
                let proof = decisions::not_value(st, d, value, other);
                self.fail(st, n, proof);
            }
        } else if fails {
            let no = self.fails(st, n).unwrap();
            let proof = decisions::other_value(st, d, value, no);
            let other = bool_eq(st, d, !value);
            self.state(cx, st, other, proof);
        }
    }
}
