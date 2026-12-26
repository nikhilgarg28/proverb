//! A decision (`logic.decide.decider`): a `bool`, the proposition it decides
//! and the proof that it does. There is one way to build one for each form of
//! `logic.decide.forms`, from the decisions of its parts and a lemma of the
//! prelude.
//!
//! Two readers use them. [`super::deciding`] starts from a proposition and
//! gives the `bool` that `decide!` is, and [`super::decisions`] starts from
//! that `bool` and gives back the proposition, for a fact or a goal.
//!
//! A part that stands under a binder names its variable while it is read
//! ([`Open`]), and the form that is built closes over the name. So no term
//! here has an index of a binder outside it, and none is ever shifted.

use super::term::{
    Tm, any, bool_const, bool_eq, elimination, head, head_const, is_const, konst, replace, spine,
    tm,
};
use proverb_core::chapter13::snaps::{cases_name, cases_of};
use proverb_core::chapter13::terms::{Terms, View, instantiate, mk};
use proverb_store::terms::Store;

/// A `bool`, the proposition `prop` that it decides, and `proof`, of
/// `Bool.Decides bool prop`.
#[derive(Clone, Copy, Debug)]
pub(super) struct Decision<T = Tm> {
    pub prop: T,
    pub bool: T,
    pub proof: T,
}

/// Where a reader stands: how many names it gave to the variables of the
/// binders it went under, and the induction hypotheses among them.
#[derive(Default)]
pub(super) struct Open {
    named: u32,
    hypotheses: Vec<Hypothesis>,
}

/// An induction hypothesis, the variable `h`: what decides what it says of
/// its field. In the decision that a reader builds, each part of that is a
/// variable of its own.
#[derive(Clone, Copy)]
struct Hypothesis {
    h: Tm,
    of: Decision,
}

/// The version of the induction hypothesis `h` that is a proposition, a
/// `bool`, or the proof that relates them.
pub(super) fn version(h: &str, which: &str) -> String {
    format!("{h}.{which}")
}

impl Hypothesis {
    fn new(st: &mut Store, h: &str) -> Hypothesis {
        let mut version = |which| mk::var(st, &version(h, which));
        let of = Decision {
            prop: version("prop"),
            bool: version("bool"),
            proof: version("proof"),
        };
        let h = mk::var(st, h);
        Hypothesis { h, of }
    }

    /// Whether `t` names it, or a version of it.
    fn is_in(&self, st: &Store, t: Tm) -> bool {
        let Decision { prop, bool, proof } = self.of;
        any(st, t, &mut |u| [self.h, prop, bool, proof].contains(&u))
    }
}

impl Open {
    /// Where the variable `h` stands for a fn's calls of itself.
    pub fn with(st: &mut Store, h: &str) -> Open {
        Open {
            hypotheses: vec![Hypothesis::new(st, h)],
            ..Open::default()
        }
    }

    /// A name for a variable. `$` keeps it apart from the program's, and it is
    /// gone when the reader is done.
    fn name(&mut self) -> String {
        self.named += 1;
        format!("$decide{}", self.named)
    }

    /// A variable of a new name.
    pub fn var(&mut self, st: &mut Store) -> Tm {
        mk::var(st, &self.name())
    }

    /// `t`, found under binders that are not in it, with a variable for each
    /// of theirs, innermost first: [`close_all`] undoes it.
    pub fn outside(st: &mut Store, t: Tm) -> (Tm, Vec<Tm>) {
        let mut vars = vec![];
        let t = replace(
            st,
            t,
            &|st, id| st.info(id).closed(),
            &mut |st, u, depth| {
                let View::Bound { i } = st.tm_view(u) else {
                    return None;
                };
                let i = i.checked_sub(depth)? as usize;
                while vars.len() <= i {
                    let name = format!("$outside{}", vars.len());
                    vars.push(mk::var(st, &name));
                }
                Some(vars[i])
            },
        );
        (t, vars)
    }

    /// The decision that `t` is, where it is an induction hypothesis at what
    /// its motive takes.
    pub fn hypothesis(&self, st: &mut Store, t: Tm) -> Option<Decision> {
        let h = head(st, t);
        let of = self.hypotheses.iter().find(|known| known.h == h)?.of;
        let (_, args) = mk::spine(st, t);
        let mut at = |f| mk::apps(st, f, args.iter().copied());
        Some(Decision {
            prop: at(of.prop),
            bool: at(of.bool),
            proof: at(of.proof),
        })
    }
}

pub(super) fn not(st: &mut Store, p: Tm) -> Tm {
    tm!(st, [pi p ["False"]])
}

/// `p -> q`, for two terms of no outer binder.
fn implies(st: &mut Store, p: Tm, q: Tm) -> Tm {
    mk::pi(st, p, q)
}

/// `a === b` of two `bool`s, as the `bool` that lowering writes for it
/// ([`super::logic::bool_eq`]): `b` when `a`, else `!b`.
pub(super) fn same_bool(st: &mut Store, a: Tm, b: Tm) -> Tm {
    tm!(st, ["Bool.rec" @[1] [fun ["Bool"] ["Bool"]] ["Bool.not" b] b a])
}

/// `t` with each of the variables `vars` replaced by the bound variable that
/// many binders outside `t`, the first by the innermost.
pub(super) fn close_all(st: &mut Store, vars: &[Tm], t: Tm) -> Tm {
    if vars.is_empty() {
        return t;
    }
    replace(
        st,
        t,
        &|st, id| !st.info(id).has_var(),
        &mut |st, u, depth| {
            let i = vars.iter().position(|x| *x == u)?;
            Some(mk::bound(st, depth + i as u32))
        },
    )
}

/// The body of a binder whose variable `t` names `x`.
pub(super) fn close(st: &mut Store, x: Tm, t: Tm) -> Tm {
    close_all(st, &[x], t)
}

/// `t` with each variable of `by` replaced by its term, of no outer binder.
fn put(st: &mut Store, t: Tm, by: &[(Tm, Tm)]) -> Tm {
    replace(st, t, &|st, id| !st.info(id).has_var(), &mut |_, u, _| {
        by.iter().find(|(x, _)| *x == u).map(|&(_, v)| v)
    })
}

/// Whether `t` names the variable `x`.
pub(super) fn names(st: &Store, t: Tm, x: Tm) -> bool {
    st.info(t.0).has_var() && any(st, t, &mut |u| u == x)
}

/// The side of a connective that its right side knows, where it needs it
/// (`logic.facts.flow`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum After {
    /// `p && q`, `q` where `p` holds.
    And,
    /// `p || q`, `q` where `p` does not.
    Or,
    /// `p ==> q`, `q` where `p` holds.
    Implies,
}

impl After {
    pub const ALL: [After; 3] = [After::And, After::Or, After::Implies];

    /// The prelude's connective of two `bool`s for it.
    pub fn name(self) -> &'static str {
        match self {
            After::And => "Bool.and_then",
            After::Or => "Bool.or_else",
            After::Implies => "Bool.implies_then",
        }
    }

    /// The value of the left side that the right side is read at.
    pub fn at(self) -> bool {
        self != After::Or
    }
}

impl Decision {
    /// The decision by a `bool` with lemmas of its own: `sound` proves the
    /// proposition from `d === true`, and `refute` its negation from
    /// `d === false`.
    pub fn of(
        st: &mut Store,
        d: Tm,
        prop: Tm,
        sound: impl FnOnce(&mut Store, Tm) -> Tm,
        refute: impl FnOnce(&mut Store, Tm) -> Tm,
    ) -> Decision {
        let given = mk::bound(st, 0);
        let (yes, no) = (sound(st, given), refute(st, given));
        let (is_true, is_false) = (bool_eq(st, d, true), bool_eq(st, d, false));
        let proof = tm!(st, ["Bool.decides" d prop [fun is_true yes] [fun is_false no]]);
        Decision {
            prop,
            bool: d,
            proof,
        }
    }

    /// The decision of `d === true` by `d` itself.
    pub fn of_bool(st: &mut Store, d: Tm) -> Decision {
        let is_true = bool_eq(st, d, true);
        let refute = |st: &mut Store, h| tm!(st, ["Bool.eq_false.ne" d h]);
        Decision::of(st, d, is_true, |_, h| h, refute)
    }

    pub fn known(st: &mut Store, value: bool) -> Decision {
        let (prop, proof) = match value {
            true => ("True", "Bool.true.decides"),
            false => ("False", "Bool.false.decides"),
        };
        Decision {
            prop: konst(st, prop),
            bool: bool_const(st, value),
            proof: konst(st, proof),
        }
    }

    pub fn not(st: &mut Store, a: Decision) -> Decision {
        let Decision { prop, bool, proof } = a;
        Decision {
            prop: not(st, prop),
            bool: tm!(st, ["Bool.not" bool]),
            proof: tm!(st, ["Bool.not.decides" bool prop proof]),
        }
    }

    pub fn and(st: &mut Store, a: Decision, b: Decision) -> Decision {
        Decision {
            prop: tm!(st, ["And"(a.prop)(b.prop)]),
            bool: tm!(st, ["Bool.and"(a.bool)(b.bool)]),
            proof: of_two(st, "Bool.and.decides", a, b),
        }
    }

    pub fn or(st: &mut Store, a: Decision, b: Decision) -> Decision {
        Decision {
            prop: tm!(st, ["Or"(a.prop)(b.prop)]),
            bool: tm!(st, ["Bool.or"(a.bool)(b.bool)]),
            proof: of_two(st, "Bool.or.decides", a, b),
        }
    }

    pub fn implies(st: &mut Store, a: Decision, b: Decision) -> Decision {
        Decision {
            prop: implies(st, a.prop, b.prop),
            bool: tm!(st, ["Bool.or"["Bool.not"(a.bool)](b.bool)]),
            proof: of_two(st, "Bool.implies.decides", a, b),
        }
    }

    /// `p <==> q`.
    pub fn iff(st: &mut Store, a: Decision, b: Decision) -> Decision {
        let there = implies(st, a.prop, b.prop);
        let back = implies(st, b.prop, a.prop);
        Decision {
            prop: tm!(st, ["And" there back]),
            bool: same_bool(st, a.bool, b.bool),
            proof: of_two(st, "Bool.same.decides", a, b),
        }
    }

    /// `a === b` of two `bool`s.
    pub fn same(st: &mut Store, a: Tm, b: Tm) -> Decision {
        Decision {
            prop: tm!(st, ["Eq" @[1] ["Bool"] a b]),
            bool: same_bool(st, a, b),
            proof: tm!(st, ["Bool.same_bool.decides" a b]),
        }
    }

    /// A connective whose right side `b` names the proof `x` of what the left
    /// side leaves it to know.
    pub fn after(st: &mut Store, form: After, a: Decision, x: Tm, b: Decision) -> Decision {
        let known = a.said(st, form.at());
        let given = bool_eq(st, a.bool, form.at());
        // under `h`, that the left side's `bool` has this value, which gives
        // the right side its `x`; a proof still to be found may use it
        let right = if names(st, b.bool, x) || has_hole(st, b.bool) {
            let h = mk::bound(st, 0);
            let (fact, _) = a.fact(st, form.at(), h);
            let body = close(st, x, b.bool);
            mk::let_e(st, known, fact, body)
        } else {
            b.bool
        };
        let bool = mk::lam(st, given, right);
        let (q, by) = (close(st, x, b.prop), close(st, x, b.proof));
        let right = mk::pi(st, known, q);
        let prop = match form {
            After::And => tm!(st, ["And" (a.prop) right]),
            After::Or => tm!(st, ["Or" (a.prop) right]),
            After::Implies => right,
        };
        let lemma = konst(st, &format!("{}.decides", form.name()));
        let name = konst(st, form.name());
        let left = a.bool;
        Decision {
            prop,
            bool: tm!(st, [name left bool]),
            proof: tm!(st, [lemma left bool (a.prop) [fun known q] (a.proof)
                [fun given [fun known by]]]),
        }
    }

    /// `let x: ty = value; p`, where `p` names `x`.
    pub fn after_let(st: &mut Store, x: Tm, ty: Tm, value: Tm, p: Decision) -> Decision {
        let mut with = |t: Tm| {
            let body = close(st, x, t);
            mk::let_e(st, ty, value, body)
        };
        Decision {
            prop: with(p.prop),
            bool: with(p.bool),
            proof: with(p.proof),
        }
    }

    /// `forall |x: Nat| p`, where `p` names `x` and `out` proves it for each
    /// `x` that is not below `end`: a proof of `(x < end -> False) -> p`.
    pub fn below(st: &mut Store, end: Tm, x: Tm, p: Decision, out: Tm) -> Decision {
        let nat = konst(st, "Nat");
        let mut on = |t: Tm| {
            let body = close(st, x, t);
            mk::lam(st, nat, body)
        };
        let (bool, prop, proof, out) = (on(p.bool), on(p.prop), on(p.proof), on(out));
        let each = close(st, x, p.prop);
        Decision {
            prop: mk::pi(st, nat, each),
            bool: tm!(st, ["Nat.all_below" end bool]),
            proof: tm!(st, ["Nat.all_below.decides" end bool prop proof out]),
        }
    }

    /// The prelude's `Bool.decides.{direction}` from this decision, at
    /// `from`, a proof of its premise.
    fn lemma(self, st: &mut Store, direction: &str, from: Tm) -> Tm {
        let Decision { prop, bool, proof } = self;
        let lemma = konst(st, &format!("Bool.decides.{direction}"));
        tm!(st, [lemma bool prop proof from])
    }

    /// What `d === value` says: `P`, or `!P`.
    pub fn said(self, st: &mut Store, value: bool) -> Tm {
        if value { self.prop } else { not(st, self.prop) }
    }

    /// The proof of [`Decision::said`] from `h : d === value`, and that
    /// proposition.
    pub fn fact(self, st: &mut Store, value: bool, h: Tm) -> (Tm, Tm) {
        let said = self.said(st, value);
        // a decider alone has its own lemmas
        if let Some(("Bool.decides", _, args)) = spine(st, self.proof)
            && let [_, _, sound, refute] = args[..]
            && let View::Lam { body, .. } = st.tm_view(if value { sound } else { refute })
        {
            return (instantiate(st, body, h), said);
        }
        let direction = if value { "sound" } else { "refute" };
        (self.lemma(st, direction, h), said)
    }

    /// `d === value` from `p`, a proof of `P`, or of `!P`.
    pub fn goal(self, st: &mut Store, value: bool, p: Tm) -> Tm {
        let direction = if value { "complete" } else { "complete_not" };
        self.lemma(st, direction, p)
    }
}

/// Whether `t` has a proof still to be found (`elab.hole`).
pub(super) fn has_hole(st: &Store, t: Tm) -> bool {
    st.info(t.0).has_hole()
}

/// `lemma`, about a connective of two operands, at their decisions.
fn of_two(st: &mut Store, lemma: &str, a: Decision, b: Decision) -> Tm {
    let lemma = konst(st, lemma);
    let args = [a.bool, b.bool, a.prop, b.prop, a.proof, b.proof];
    mk::apps(st, lemma, args)
}

/// The constructors of an inductive type: how many parameters the type has,
/// and for each constructor whether each field is the type itself.
pub(super) struct Constructors {
    pub params: usize,
    pub fields: Vec<Vec<bool>>,
}

impl Constructors {
    pub fn bool() -> Constructors {
        Constructors {
            params: 0,
            fields: vec![vec![], vec![]],
        }
    }
}

/// `T.rec params motive minors value rest` whose motive ends in `Prop`, or in
/// `Bool`: a `match`, or an `if`, of propositions or of what decides them.
pub(super) struct Recursor {
    /// The type matched, by its name.
    name: String,
    /// Whether it is by a definition, which gives no induction hypotheses.
    cases: bool,
    params: Vec<Tm>,
    /// The type matched, and the binders of the motive after the value, each
    /// over the value and those before it.
    of: Tm,
    taken: Vec<Tm>,
    minors: Vec<Tm>,
    /// For each constructor, whether each field is the type itself.
    fields: Vec<Vec<bool>>,
    value: Tm,
    rest: Vec<Tm>,
}

/// What a recursor's motive ends in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Into {
    Prop,
    Bool,
}

impl Into {
    fn is(self, st: &Store, t: Tm) -> bool {
        match self {
            Into::Prop => matches!(st.tm_view(t), View::Sort { u: 0 }),
            Into::Bool => is_const(st, t, "Bool"),
        }
    }
}

impl Recursor {
    pub fn read(
        st: &Store,
        t: Tm,
        into: Into,
        constructors: impl Fn(&str, bool) -> Option<Constructors>,
    ) -> Option<Recursor> {
        let (name, level, args) = elimination(st, t)?;
        let cases = head_const(st, t).and_then(cases_of).is_some();
        if level != 1 {
            return None;
        }
        let Constructors { params, fields } = constructors(name, !cases)?;
        if args.len() < params + fields.len() + 2 {
            return None;
        }
        let mut args = args.into_iter();
        let params: Vec<_> = args.by_ref().take(params).collect();
        let View::Lam { domain: of, body } = st.tm_view(args.next()?) else {
            return None;
        };
        let (mut taken, mut end) = (vec![], body);
        while let View::Pi { domain, body } = st.tm_view(end) {
            taken.push(domain);
            end = body;
        }
        if !into.is(st, end) {
            return None;
        }
        let minors: Vec<_> = args.by_ref().take(fields.len()).collect();
        let value = args.next()?;
        let rest: Vec<_> = args.collect();
        (rest.len() == taken.len()).then(|| Recursor {
            name: name.to_owned(),
            cases,
            params,
            of,
            taken,
            minors,
            fields,
            value,
            rest,
        })
    }

    /// The type matched.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The value matched.
    pub fn value(&self) -> Tm {
        self.value
    }

    /// The body of each minor premise, under what it takes.
    pub fn arms(&self, st: &Store) -> Vec<Tm> {
        let taken = |fields: &[bool]| {
            let own = fields.iter().filter(|own| **own).count();
            fields.len() + own + self.taken.len()
        };
        self.minors
            .iter()
            .zip(&self.fields)
            .filter_map(|(minor, fields)| {
                (0..taken(fields)).try_fold(*minor, |t, _| match st.tm_view(t) {
                    View::Lam { body, .. } => Some(body),
                    _ => None,
                })
            })
            .collect()
    }

    /// The motive that ends in `end`, over the value and what the motive
    /// takes.
    fn motive(&self, st: &mut Store, end: Tm) -> Tm {
        let body = (self.taken.iter().rev()).fold(end, |body, ty| mk::pi(st, *ty, body));
        mk::lam(st, self.of, body)
    }

    /// The recursor at `level` with its motive and minor premises, before the
    /// value.
    fn with(&self, st: &mut Store, level: u32, motive: Tm, minors: Vec<Tm>) -> Tm {
        let rec = match self.cases {
            true => mk::c(st, &cases_name(&self.name, level), &[]),
            false => mk::c(st, &format!("{}.rec", self.name), &[level]),
        };
        let params = self.params.iter().copied();
        mk::apps(st, rec, params.chain([motive]).chain(minors))
    }

    fn at(&self, st: &mut Store, f: Tm) -> Tm {
        let rest = self.rest.iter().copied();
        mk::apps(st, f, [self.value].into_iter().chain(rest))
    }

    /// The decision of the whole, where `each` reads the body of a minor
    /// premise. `None` for a premise that does not name what it takes, or a
    /// body that uses a hypothesis as anything but a decision.
    pub fn decision<E>(
        &self,
        st: &mut Store,
        open: &mut Open,
        mut each: impl FnMut(&mut Store, &mut Open, Tm) -> Result<Decision, E>,
    ) -> Result<Option<Decision>, E> {
        let mut arms = vec![];
        for (minor, fields) in self.minors.iter().zip(&self.fields) {
            let Some(arm) = Arm::open(st, *minor, fields, self.taken.len(), open) else {
                return Ok(None);
            };
            let outer = open.hypotheses.len();
            open.hypotheses
                .extend(arm.hypotheses.iter().map(|(h, _)| *h));
            let decided = each(st, open, arm.body);
            open.hypotheses.truncate(outer);
            arms.push((arm, decided?));
        }
        Ok(self.of_arms(st, &arms))
    }

    /// [`Recursor::decision`], from that of each minor premise's body.
    fn of_arms(&self, st: &mut Store, arms: &[(Arm, Decision)]) -> Option<Decision> {
        let minors = |st: &mut Store, sort: Tm, part: fn(&Decision) -> Tm| {
            let motive = self.motive(st, sort);
            let minors = arms
                .iter()
                .map(|(arm, d)| arm.minor(st, part, motive, part(d)))
                .collect::<Option<Vec<_>>>()?;
            Some(self.with(st, 1, motive, minors))
        };
        let (prop_sort, bool_ty) = (mk::sort(st, 0), konst(st, "Bool"));
        let prop = minors(st, prop_sort, |d| d.prop)?;
        let bool = minors(st, bool_ty, |d| d.bool)?;
        // `Bool.Decides` of the two, at the value and what the motive takes
        let motive = {
            let taken: Vec<_> = (0..=self.taken.len() as u32)
                .rev()
                .map(|i| mk::bound(st, i))
                .collect();
            let mut whole = |f: Tm| mk::apps(st, f, taken.iter().copied());
            let (d, p) = (whole(bool), whole(prop));
            let end = tm!(st, ["Bool.Decides" d p]);
            self.motive(st, end)
        };
        let proofs = arms
            .iter()
            .map(|(arm, d)| {
                // a hypothesis' proposition and `bool` are the recursor's own
                // values at its field
                let known: Vec<_> = arm
                    .hypotheses
                    .iter()
                    .flat_map(|&(h, field)| {
                        [(h.of.prop, prop), (h.of.bool, bool)]
                            .map(|(version, f)| (version, mk::app(st, f, field)))
                    })
                    .collect();
                let proof = put(st, d.proof, &known);
                arm.minor(st, |d| d.proof, motive, proof)
            })
            .collect::<Option<Vec<_>>>()?;
        let proof = self.with(st, 0, motive, proofs);
        Some(Decision {
            prop: self.at(st, prop),
            bool: self.at(st, bool),
            proof: self.at(st, proof),
        })
    }
}

/// A minor premise, its binders named: the constructor's fields, a hypothesis
/// for each field that is the type itself, and what the motive takes.
struct Arm {
    /// Each variable with its type.
    fields: Vec<(Tm, Tm)>,
    /// Each hypothesis with the field that it is about.
    hypotheses: Vec<(Hypothesis, Tm)>,
    taken: Vec<(Tm, Tm)>,
    body: Tm,
}

impl Arm {
    fn open(
        st: &mut Store,
        minor: Tm,
        recursive: &[bool],
        taken: usize,
        open: &mut Open,
    ) -> Option<Arm> {
        let mut t = minor;
        // the next binder's variable, by its name, and its type
        let mut next = |st: &mut Store| {
            let View::Lam { domain, body } = st.tm_view(t) else {
                return None;
            };
            let name = open.name();
            let x = mk::var(st, &name);
            t = instantiate(st, body, x);
            Some((name, x, domain))
        };
        let mut fields = vec![];
        for _ in recursive {
            let (_, x, ty) = next(st)?;
            fields.push((x, ty));
        }
        let mut hypotheses = vec![];
        for (_, &(field, _)) in recursive.iter().zip(&fields).filter(|(own, _)| **own) {
            let (name, ..) = next(st)?;
            hypotheses.push((Hypothesis::new(st, &name), field));
        }
        let taken = (0..taken)
            .map(|_| next(st).map(|(_, x, ty)| (x, ty)))
            .collect::<Option<_>>()?;
        Some(Arm {
            fields,
            hypotheses,
            taken,
            body: t,
        })
    }

    /// The minor premise of a recursor with `motive`, with this body, which
    /// names the version `which` of each hypothesis. `None` for one that uses
    /// another version.
    fn minor(
        &self,
        st: &mut Store,
        which: fn(&Decision) -> Tm,
        motive: Tm,
        body: Tm,
    ) -> Option<Tm> {
        let View::Lam { body: motive, .. } = st.tm_view(motive) else {
            return None;
        };
        let fun = |st: &mut Store, x: Tm, ty: Tm, t: Tm| {
            let body = close(st, x, t);
            mk::lam(st, ty, body)
        };
        let mut t = body;
        for &(x, ty) in self.taken.iter().rev() {
            t = fun(st, x, ty, t);
        }
        for (h, field) in self.hypotheses.iter().rev() {
            let ty = instantiate(st, motive, *field);
            t = fun(st, which(&h.of), ty, t);
        }
        if self.hypotheses.iter().any(|(h, _)| h.is_in(st, t)) {
            return None;
        }
        for &(x, ty) in self.fields.iter().rev() {
            t = fun(st, x, ty, t);
        }
        Some(t)
    }
}
