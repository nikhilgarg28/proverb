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

use super::holes::{instantiate, map_free};
use super::search::{bool_const, konst, spine};
use proverb_core::chapter13::TmTree as Tm;
use proverb_core::chapter13::tree::{app, apps, bool_ty, c, eq, lam, pi, var};

/// A `bool`, the proposition `prop` that it decides, and `proof`, of
/// `Bool.Decides bool prop`.
#[derive(Clone)]
pub(super) struct Decision {
    pub prop: Tm,
    pub bool: Tm,
    pub proof: Tm,
}

/// Where a reader stands: the names it gave to the variables of the binders it
/// went under, and the induction hypotheses among them.
#[derive(Default)]
pub(super) struct Open {
    named: u32,
    hypotheses: Vec<String>,
}

/// The version of the induction hypothesis `h` that is a proposition, a
/// `bool`, or the proof that relates them.
pub(super) fn version(h: &str, which: &str) -> String {
    format!("{h}.{which}")
}

impl Open {
    /// Where the variable `h` stands for a fn's calls of itself.
    pub fn with(h: &str) -> Open {
        Open {
            hypotheses: vec![h.to_string()],
            ..Open::default()
        }
    }

    /// A name for a variable. `$` keeps it apart from the program's, and it is
    /// gone when the reader is done.
    pub fn name(&mut self) -> String {
        self.named += 1;
        format!("$decide{}", self.named)
    }

    /// `t`, found under binders that are not in it, with a name for each of
    /// their variables, and those names with the index that each stands for.
    pub fn outside(t: &Tm) -> (Tm, Vec<(String, u32)>) {
        let used = std::cell::Cell::new(0);
        let name = |i: u32| format!("$outside{i}");
        let t = map_free(t, 0, &|i, _| {
            used.set(used.get().max(i + 1));
            var(&name(i))
        });
        (t, (0..used.get()).map(|i| (name(i), i)).collect())
    }

    /// The decision that `t` is, where it is an induction hypothesis at what
    /// its motive takes.
    pub fn hypothesis(&self, t: &Tm) -> Option<Decision> {
        let mut args = vec![];
        let mut head = t;
        while let Tm::App { f, a } = head {
            args.push(&**a);
            head = f;
        }
        let Tm::Var { x: h } = head else { return None };
        self.hypotheses.contains(h).then(|| {
            let args = || args.iter().rev().map(|a| (*a).clone());
            let at = |which| apps(var(&version(h, which)), args());
            Decision {
                prop: at("prop"),
                bool: at("bool"),
                proof: at("proof"),
            }
        })
    }
}

/// `d === value`.
pub(super) fn is(d: &Tm, value: bool) -> Tm {
    eq(bool_ty(), d.clone(), bool_const(value))
}

pub(super) fn not(p: &Tm) -> Tm {
    pi(p.clone(), konst("False"))
}

fn implies(p: &Tm, q: &Tm) -> Tm {
    pi(p.clone(), q.clone())
}

fn and(p: &Tm, q: &Tm) -> Tm {
    apps(konst("And"), [p.clone(), q.clone()])
}

fn or(p: &Tm, q: &Tm) -> Tm {
    apps(konst("Or"), [p.clone(), q.clone()])
}

/// The body of a binder whose variable `t` names `x`.
pub(super) fn close(x: &str, t: &Tm) -> Tm {
    t.bind_names(&[(x.to_string(), 0)], 0)
}

pub(super) fn names(t: &Tm, x: &str) -> bool {
    t.any_var(&|y| x == y)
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
    pub fn of(d: Tm, prop: Tm, sound: impl Fn(Tm) -> Tm, refute: impl Fn(Tm) -> Tm) -> Decision {
        let given = Tm::Bound { i: 0 };
        let args = [
            d.clone(),
            prop.clone(),
            lam(is(&d, true), sound(given.clone())),
            lam(is(&d, false), refute(given)),
        ];
        let proof = apps(konst("Bool.decides"), args);
        Decision {
            prop,
            bool: d,
            proof,
        }
    }

    /// The decision of `d === true` by `d` itself.
    pub fn of_bool(d: &Tm) -> Decision {
        let refute = |h| apps(konst("Bool.eq_false.ne"), [d.clone(), h]);
        Decision::of(d.clone(), is(d, true), |h| h, refute)
    }

    pub fn known(value: bool) -> Decision {
        let (prop, proof) = match value {
            true => ("True", "Bool.true.decides"),
            false => ("False", "Bool.false.decides"),
        };
        Decision {
            prop: konst(prop),
            bool: bool_const(value),
            proof: konst(proof),
        }
    }

    pub fn not(a: Decision) -> Decision {
        Decision {
            prop: not(&a.prop),
            bool: app(konst("Bool.not"), a.bool.clone()),
            proof: apps(konst("Bool.not.decides"), [a.bool, a.prop, a.proof]),
        }
    }

    pub fn and(a: Decision, b: Decision) -> Decision {
        let bool = apps(konst("Bool.and"), [a.bool.clone(), b.bool.clone()]);
        Decision {
            prop: and(&a.prop, &b.prop),
            bool,
            proof: of_two("Bool.and.decides", a, b),
        }
    }

    pub fn or(a: Decision, b: Decision) -> Decision {
        let bool = apps(konst("Bool.or"), [a.bool.clone(), b.bool.clone()]);
        Decision {
            prop: or(&a.prop, &b.prop),
            bool,
            proof: of_two("Bool.or.decides", a, b),
        }
    }

    pub fn implies(a: Decision, b: Decision) -> Decision {
        let left = app(konst("Bool.not"), a.bool.clone());
        let bool = apps(konst("Bool.or"), [left, b.bool.clone()]);
        Decision {
            prop: implies(&a.prop, &b.prop),
            bool,
            proof: of_two("Bool.implies.decides", a, b),
        }
    }

    /// `p <==> q`.
    pub fn iff(a: Decision, b: Decision) -> Decision {
        let bool = super::logic::bool_eq(a.bool.clone(), b.bool.clone());
        Decision {
            prop: and(&implies(&a.prop, &b.prop), &implies(&b.prop, &a.prop)),
            bool,
            proof: of_two("Bool.same.decides", a, b),
        }
    }

    /// `a === b` of two `bool`s.
    pub fn same(a: &Tm, b: &Tm) -> Decision {
        Decision {
            prop: eq(bool_ty(), a.clone(), b.clone()),
            bool: super::logic::bool_eq(a.clone(), b.clone()),
            proof: apps(konst("Bool.same_bool.decides"), [a.clone(), b.clone()]),
        }
    }

    /// A connective whose right side `b` names the proof `x` of what the left
    /// side leaves it to know.
    pub fn after(form: After, a: Decision, x: &str, b: Decision) -> Decision {
        let known = a.said(form.at());
        let given = is(&a.bool, form.at());
        // under `h`, that the left side's `bool` has this value, which gives
        // the right side its `x`; a proof still to be found may use it
        let right = if names(&b.bool, x) || has_hole(&b.bool) {
            Tm::LetE {
                ty: Box::new(known.clone()),
                value: Box::new(a.fact(form.at(), &Tm::Bound { i: 0 }).0),
                body: Box::new(close(x, &b.bool)),
            }
        } else {
            b.bool
        };
        let bool = lam(given.clone(), right);
        let right = pi(known.clone(), close(x, &b.prop));
        let prop = match form {
            After::And => and(&a.prop, &right),
            After::Or => or(&a.prop, &right),
            After::Implies => right,
        };
        let proof = apps(
            konst(&format!("{}.decides", form.name())),
            [
                a.bool.clone(),
                bool.clone(),
                a.prop,
                lam(known.clone(), close(x, &b.prop)),
                a.proof,
                lam(given, lam(known, close(x, &b.proof))),
            ],
        );
        Decision {
            prop,
            bool: apps(konst(form.name()), [a.bool, bool]),
            proof,
        }
    }

    /// `let x: ty = value; p`, where `p` names `x`.
    pub fn after_let(x: &str, ty: &Tm, value: &Tm, p: Decision) -> Decision {
        let with = |t: &Tm| Tm::LetE {
            ty: Box::new(ty.clone()),
            value: Box::new(value.clone()),
            body: Box::new(close(x, t)),
        };
        Decision {
            prop: with(&p.prop),
            bool: with(&p.bool),
            proof: with(&p.proof),
        }
    }

    /// `forall |x: Nat| p`, where `p` names `x` and `out` proves it for each
    /// `x` that is not below `end`: a proof of `(x < end -> False) -> p`.
    pub fn below(end: &Tm, x: &str, p: Decision, out: &Tm) -> Decision {
        let nat = || konst("Nat");
        let on = |t: &Tm| lam(nat(), close(x, t));
        let args = [end.clone(), on(&p.bool)];
        Decision {
            prop: pi(nat(), close(x, &p.prop)),
            bool: apps(konst("Nat.all_below"), args.clone()),
            proof: apps(
                app(apps(konst("Nat.all_below.decides"), args), on(&p.prop)),
                [on(&p.proof), on(out)],
            ),
        }
    }

    /// The prelude's `Bool.decides.{direction}` from this decision, at
    /// `from`, a proof of its premise.
    fn lemma(&self, direction: &str, from: &Tm) -> Tm {
        let args = [&self.bool, &self.prop, &self.proof, from].map(Tm::clone);
        apps(konst(&format!("Bool.decides.{direction}")), args)
    }

    /// What `d === value` says: `P`, or `!P`.
    pub fn said(&self, value: bool) -> Tm {
        if value {
            self.prop.clone()
        } else {
            not(&self.prop)
        }
    }

    /// The proof of [`Decision::said`] from `h : d === value`, and that
    /// proposition.
    pub fn fact(&self, value: bool, h: &Tm) -> (Tm, Tm) {
        // a decider alone has its own lemmas
        if let Some(("Bool.decides", _, args)) = spine(&self.proof)
            && let &[_, _, sound, refute] = args.as_slice()
            && let Tm::Lam { body, .. } = if value { sound } else { refute }
        {
            return (instantiate(body, h), self.said(value));
        }
        let direction = if value { "sound" } else { "refute" };
        (self.lemma(direction, h), self.said(value))
    }

    /// `d === value` from `p`, a proof of `P`, or of `!P`.
    pub fn goal(&self, value: bool, p: &Tm) -> Tm {
        self.lemma(if value { "complete" } else { "complete_not" }, p)
    }
}

/// Whether `t` has a proof still to be found (`elab.hole`).
pub(super) fn has_hole(t: &Tm) -> bool {
    t.holes().iter().any(|(_, now)| now.is_none())
}

/// `lemma`, about a connective of two operands, at their decisions.
fn of_two(lemma: &str, a: Decision, b: Decision) -> Tm {
    let args = [a.bool, b.bool, a.prop, b.prop, a.proof, b.proof];
    apps(konst(lemma), args)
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
pub(super) struct Recursor<'t> {
    name: &'t str,
    params: Vec<&'t Tm>,
    /// The type matched, and the binders of the motive after the value, each
    /// over the value and those before it.
    of: &'t Tm,
    taken: Vec<&'t Tm>,
    minors: Vec<&'t Tm>,
    /// For each constructor, whether each field is the type itself.
    fields: Vec<Vec<bool>>,
    value: &'t Tm,
    rest: Vec<&'t Tm>,
}

/// What a recursor's motive ends in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Into {
    Prop,
    Bool,
}

impl Into {
    fn sort(self) -> Tm {
        match self {
            Into::Prop => Tm::Sort { u: 0 },
            Into::Bool => bool_ty(),
        }
    }
}

impl<'t> Recursor<'t> {
    pub fn read(
        t: &'t Tm,
        into: Into,
        constructors: impl Fn(&str) -> Option<Constructors>,
    ) -> Option<Recursor<'t>> {
        let (name, [1], args) = spine(t)? else {
            return None;
        };
        let Constructors { params, fields } = constructors(name.strip_suffix(".rec")?)?;
        if args.len() < params + fields.len() + 2 {
            return None;
        }
        let mut args = args.into_iter();
        let params: Vec<_> = args.by_ref().take(params).collect();
        let Tm::Lam { domain: of, body } = args.next()? else {
            return None;
        };
        let (mut taken, mut end) = (vec![], &**body);
        while let Tm::Pi { domain, body } = end {
            taken.push(&**domain);
            end = body;
        }
        if *end != into.sort() {
            return None;
        }
        let minors: Vec<_> = args.by_ref().take(fields.len()).collect();
        let value = args.next()?;
        let rest: Vec<_> = args.collect();
        (rest.len() == taken.len()).then_some(Recursor {
            name,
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
    pub fn name(&self) -> &'t str {
        self.name.strip_suffix(".rec").unwrap_or(self.name)
    }

    /// The value matched.
    pub fn value(&self) -> &'t Tm {
        self.value
    }

    /// The body of each minor premise, under what it takes.
    pub fn arms(&self) -> Vec<&'t Tm> {
        let taken = |fields: &[bool]| {
            let own = fields.iter().filter(|own| **own).count();
            fields.len() + own + self.taken.len()
        };
        self.minors
            .iter()
            .zip(&self.fields)
            .filter_map(|(minor, fields)| {
                (0..taken(fields)).try_fold(*minor, |t, _| match t {
                    Tm::Lam { body, .. } => Some(&**body),
                    _ => None,
                })
            })
            .collect()
    }

    /// The motive that ends in `end`, over the value and what the motive
    /// takes.
    fn motive(&self, end: Tm) -> Tm {
        let body = self
            .taken
            .iter()
            .rev()
            .fold(end, |body, ty| pi((*ty).clone(), body));
        lam(self.of.clone(), body)
    }

    /// The recursor at `level` with its motive and minor premises, before the
    /// value.
    fn with(&self, level: u32, motive: Tm, minors: Vec<Tm>) -> Tm {
        apps(
            c(self.name, &[level]),
            self.params
                .iter()
                .map(|p| (*p).clone())
                .chain([motive])
                .chain(minors),
        )
    }

    fn at(&self, f: Tm) -> Tm {
        let rest = self.rest.iter().map(|a| (*a).clone());
        apps(app(f, self.value.clone()), rest)
    }

    /// The decision of the whole, where `each` reads the body of a minor
    /// premise. `None` for a premise that does not name what it takes, or a
    /// body that uses a hypothesis as anything but a decision.
    pub fn decision<E>(
        &self,
        open: &mut Open,
        mut each: impl FnMut(&mut Open, &Tm) -> Result<Decision, E>,
    ) -> Result<Option<Decision>, E> {
        let mut arms = vec![];
        for (minor, fields) in self.minors.iter().zip(&self.fields) {
            let Some(arm) = Arm::open(minor, fields, self.taken.len(), open) else {
                return Ok(None);
            };
            let outer = open.hypotheses.len();
            let own = arm.hypotheses.iter().map(|(h, _)| h.clone());
            open.hypotheses.extend(own);
            let decided = each(open, &arm.body);
            open.hypotheses.truncate(outer);
            arms.push((arm, decided?));
        }
        let minors = |which: &str, sort: Tm, part: &dyn Fn(&Decision) -> &Tm| {
            let motive = self.motive(sort);
            let minors = arms
                .iter()
                .map(|(arm, d)| arm.minor(which, &motive, part(d)))
                .collect::<Option<Vec<_>>>()?;
            Some(self.with(1, motive, minors))
        };
        let (Some(prop), Some(bool)) = (
            minors("prop", Tm::Sort { u: 0 }, &|d| &d.prop),
            minors("bool", bool_ty(), &|d| &d.bool),
        ) else {
            return Ok(None);
        };
        // `Bool.Decides` of the two, at the value and what the motive takes
        let n = self.taken.len() as u32;
        let taken = || (0..=n).rev().map(|i| Tm::Bound { i });
        let whole = |f: &Tm| apps(f.clone(), taken());
        let motive = self.motive(apps(konst("Bool.Decides"), [whole(&bool), whole(&prop)]));
        let proofs = arms
            .iter()
            .map(|(arm, d)| {
                // a hypothesis' proposition and `bool` are the recursor's own
                // values at its field
                let known: Vec<_> = arm
                    .hypotheses
                    .iter()
                    .flat_map(|(h, field)| {
                        [("prop", &prop), ("bool", &bool)]
                            .map(|(which, f)| (format!("{h}.{which}"), app(f.clone(), var(field))))
                    })
                    .collect();
                arm.minor("proof", &motive, &d.proof.subst(&known))
            })
            .collect::<Option<Vec<_>>>();
        let Some(proofs) = proofs else {
            return Ok(None);
        };
        Ok(Some(Decision {
            prop: self.at(prop),
            bool: self.at(bool),
            proof: self.at(self.with(0, motive, proofs)),
        }))
    }
}

/// A minor premise, its binders named: the constructor's fields, a hypothesis
/// for each field that is the type itself, and what the motive takes.
struct Arm {
    fields: Vec<(String, Tm)>,
    /// Each hypothesis with the field that it is about.
    hypotheses: Vec<(String, String)>,
    taken: Vec<(String, Tm)>,
    body: Tm,
}

impl Arm {
    fn open(minor: &Tm, recursive: &[bool], taken: usize, open: &mut Open) -> Option<Arm> {
        let mut t = minor.clone();
        let mut next = || {
            let Tm::Lam { domain, body } = &t else {
                return None;
            };
            let x = open.name();
            let domain = (**domain).clone();
            t = instantiate(body, &var(&x));
            Some((x, domain))
        };
        let fields: Vec<_> = recursive.iter().map(|_| next()).collect::<Option<_>>()?;
        let hypotheses = recursive
            .iter()
            .zip(&fields)
            .filter(|(recursive, _)| **recursive)
            .map(|(_, (field, _))| Some((next()?.0, field.clone())))
            .collect::<Option<_>>()?;
        let taken = (0..taken).map(|_| next()).collect::<Option<_>>()?;
        Some(Arm {
            fields,
            hypotheses,
            taken,
            body: t,
        })
    }

    /// The minor premise of a recursor with `motive`, with this body, which
    /// names the hypotheses' versions `which`. `None` for one that uses
    /// another version.
    fn minor(&self, which: &str, motive: &Tm, body: &Tm) -> Option<Tm> {
        let Tm::Lam { body: motive, .. } = motive else {
            return None;
        };
        let mut t = body.clone();
        for (x, ty) in self.taken.iter().rev() {
            t = lam(ty.clone(), close(x, &t));
        }
        for (h, field) in self.hypotheses.iter().rev() {
            let ty = instantiate(motive, &var(field));
            t = lam(ty, close(&format!("{h}.{which}"), &t));
        }
        let stray = |x: &str| {
            self.hypotheses.iter().any(|(h, _)| {
                x.strip_prefix(h.as_str())
                    .is_some_and(|x| x.is_empty() || x.starts_with('.'))
            })
        };
        if t.any_var(&stray) {
            return None;
        }
        for (x, ty) in self.fields.iter().rev() {
            t = lam(ty.clone(), close(x, &t));
        }
        Some(t)
    }
}
