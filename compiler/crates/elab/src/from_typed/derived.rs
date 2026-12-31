//! What `#[derive(DecidableEq)]` gives a type (`gen.derive.decidable-eq`):
//! `same`, and the proof `decides`, as Core terms.
//!
//! As a program, `same` is a `match` on `b` in each arm of a `match` on `a`,
//! and its proof takes every pair of constructors: for `n` of them, `n * n`
//! arms, each with a goal as large as `same`. These terms are linear in the
//! constructors instead, as those of Lean's derive are. The constructors
//! have numbers, `a`'s is compared with `b`'s, and only where the two agree
//! are the fields. That `b` then has the constructor of `a` is `pick`'s: it
//! takes a value apart at a function for its own constructor alone, whose
//! type `fields` computes from the number.

mod relations;

use relations::Law;

use super::logic::Sort;
use super::trees::bool_const;
use super::{R, Types, binding, unsupported};
use proverb_core::chapter13::TmTree as Tm;
use proverb_core::chapter13::snaps::CHECK;
use proverb_core::chapter13::tree::{app, apps, at_levels, bool_ty, c, eq, nat, var};
use proverb_typed as t;
use std::sync::Arc;

/// What a comparison of two values gives: a `bool`, as `same` does, or a
/// proposition, as a derived relation does.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Answer {
    Bool,
    Prop,
}

impl Answer {
    fn ty(self) -> Tm {
        match self {
            Answer::Bool => bool_ty(),
            Answer::Prop => sort(0),
        }
    }

    fn of(self, yes: bool) -> Tm {
        match self {
            Answer::Bool => bool_const(yes),
            // what `true` and `false` are where a proposition stands, so
            // that the relation of known variants is what its program says
            Answer::Prop => is(bool_const(yes), true),
        }
    }

    fn no(self) -> Tm {
        self.of(false)
    }

    fn yes(self) -> Tm {
        self.of(true)
    }

    fn both(self, p: Tm, q: Tm) -> Tm {
        let and = match self {
            Answer::Bool => "Bool.and",
            Answer::Prop => "And",
        };
        apps(c(and, &[]), [p, q])
    }

    /// The proposition that the answer `t` is yes.
    fn holds(self, t: Tm) -> Tm {
        match self {
            Answer::Bool => is(t, true),
            Answer::Prop => t,
        }
    }
}

/// How two values of a field are compared.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Compare {
    /// By the prelude's decider for `Nat`, `Int` or `bool`.
    Nat,
    Int,
    Bool,
    /// By the decider of the field type's own implementation, at the type
    /// and that implementation's witness.
    By {
        decider: String,
        at: Vec<Tm>,
    },
    /// By the relation of the field type's own implementation.
    Related(Tm),
    /// The field has the type itself.
    Itself,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Field {
    pub ty: Tm,
    pub by: Compare,
}

/// A type with a derived implementation, at the type's own parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Shape {
    /// The inductive type and its arguments.
    pub name: String,
    levels: Vec<proverb_core::proof_kernel::Level>,
    pub args: Vec<Tm>,
    pub ctors: Vec<(String, Vec<Field>)>,
    /// The implementation's binders, over which each definition is.
    pub binders: Vec<(String, Tm)>,
    answer: Answer,
    /// The comparison's name, and what it and its parts are taken at.
    compares: (String, Vec<Tm>),
}

/// A definition: its name, type and value.
pub type Definition = (String, Tm, Tm);

/// A member of a derived implementation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Derived {
    /// `same`'s, from which `decides` is written.
    pub shape: Option<Shape>,
    /// The definitions its value uses, in order.
    pub parts: Vec<Definition>,
    pub value: Tm,
}

/// `fun x: ty => body`, where `body` names `x`.
fn lam(x: &str, ty: Tm, body: Tm) -> Option<Tm> {
    Some(Tm::Lam {
        domain: Arc::new(ty),
        body: Arc::new(binding::var(body, x)?),
    })
}

/// `Π x: ty. body`, where `body` names `x`.
fn pi(x: &str, ty: Tm, body: Tm) -> Option<Tm> {
    Some(Tm::Pi {
        domain: Arc::new(ty),
        body: Arc::new(binding::var(body, x)?),
    })
}

/// `p -> q`.
fn to(p: Tm, q: Tm) -> Option<Tm> {
    pi("$premise", p, q)
}

fn is(d: Tm, value: bool) -> Tm {
    eq(bool_ty(), d, bool_const(value))
}

fn sort(u: u32) -> Tm {
    Tm::Sort { u: u.into() }
}

/// `Bool.rec` into `Sort u`: `yes` or `no` by `d`.
fn cases(u: u32, motive: Tm, no: Tm, yes: Tm, d: Tm) -> Tm {
    apps(c("Bool.rec", &[u]), [motive, no, yes, d])
}

/// `h : false === true` or what converts to it proves `goal`.
fn absurd(goal: Tm, h: Tm) -> Tm {
    let no = bool_const(false);
    let refl = apps(c("Eq.refl", &[1]), [bool_ty(), no.clone()]);
    let falsity = apps(c("Bool.eq_true.ne", &[]), [no, h, refl]);
    apps(c("False.elim", &[0]), [goal, falsity])
}

/// `body`'s value at `to` from `p`, its value at `from`, along
/// `h : from === to` at `ty`. `body` names the end `$end`.
fn along(u: u32, ty: &Tm, from: Tm, to: Tm, h: Tm, body: Tm, p: Tm) -> Option<Tm> {
    let ends = eq(ty.clone(), from.clone(), var("$end"));
    let motive = lam("$end", ty.clone(), lam("$equal", ends, body)?)?;
    Some(apps(
        c("Eq.rec", &[u, 1]),
        [ty.clone(), from, motive, p, to, h],
    ))
}

/// `fun p q (h : p && q === true) => ..`: `p === true`, or `q === true`.
fn conjunct(left: bool) -> Option<Tm> {
    let (p, q) = (var("$p"), var("$q"));
    let both = |p: Tm| is(apps(c("Bool.and", &[]), [p, q.clone()]), true);
    let goal = |p: Tm| is(if left { p } else { q.clone() }, true);
    let at = |v: bool| Some((both(bool_const(v)), goal(bool_const(v))));
    let motive = lam("$v", bool_ty(), to(both(var("$v")), goal(var("$v")))?)?;
    let (premise, claim) = at(false)?;
    let no = lam("$h", premise, absurd(claim, var("$h")))?;
    let (premise, _) = at(true)?;
    let refl = apps(c("Eq.refl", &[1]), [bool_ty(), bool_const(true)]);
    let yes = lam("$h", premise, if left { refl } else { var("$h") })?;
    let proof = app(cases(0, motive, no, yes, p.clone()), var("$both"));
    let proof = lam("$both", both(p), proof)?;
    lam("$p", bool_ty(), lam("$q", bool_ty(), proof)?)
}

/// `fun p q (hp : p === true) (hq : q === true) => ..`: `p && q === true`.
fn conjunction() -> Option<Tm> {
    let (p, q) = (var("$p"), var("$q"));
    let goal = is(apps(c("Bool.and", &[]), [var("$end"), q.clone()]), true);
    // `p` is `true`, so turn `true === p` around first
    let refl = apps(c("Eq.refl", &[1]), [bool_ty(), p.clone()]);
    let back = along(
        0,
        &bool_ty(),
        p.clone(),
        bool_const(true),
        var("$hp"),
        eq(bool_ty(), var("$end"), p.clone()),
        refl,
    )?;
    let proof = along(
        0,
        &bool_ty(),
        bool_const(true),
        p.clone(),
        back,
        goal,
        var("$hq"),
    )?;
    let proof = lam("$hp", is(p, true), lam("$hq", is(q, true), proof)?)?;
    lam("$p", bool_ty(), lam("$q", bool_ty(), proof)?)
}

/// `fun x y (h : (x === y) === true) => ..`: `x === y`, on `bool`.
fn bool_sound() -> Option<Tm> {
    let same = |x: Tm, y: Tm| super::logic::bool_eq(x, y);
    let claim = |x: Tm, y: Tm| to(is(same(x.clone(), y.clone()), true), eq(bool_ty(), x, y));
    let at = |x: bool| {
        let x = bool_const(x);
        let side = |y: bool| {
            let y = bool_const(y);
            let goal = eq(bool_ty(), x.clone(), y.clone());
            let proof = if x == y {
                apps(c("Eq.refl", &[1]), [bool_ty(), x.clone()])
            } else {
                absurd(goal, var("$h"))
            };
            lam("$h", is(same(x.clone(), y), true), proof)
        };
        let motive = lam("$v", bool_ty(), claim(x.clone(), var("$v"))?)?;
        lam(
            "$y",
            bool_ty(),
            cases(0, motive, side(false)?, side(true)?, var("$y")),
        )
    };
    let motive = pi("$y", bool_ty(), claim(var("$v"), var("$y"))?)?;
    let motive = lam("$v", bool_ty(), motive)?;
    lam(
        "$x",
        bool_ty(),
        cases(0, motive, at(false)?, at(true)?, var("$x")),
    )
}

/// `fun x => ..`: `(x === x) === true`, on `bool`.
fn bool_refl() -> Option<Tm> {
    let claim = is(super::logic::bool_eq(var("$x"), var("$x")), true);
    let refl = apps(c("Eq.refl", &[1]), [bool_ty(), bool_const(true)]);
    let motive = lam("$x", bool_ty(), claim)?;
    lam(
        "$x",
        bool_ty(),
        cases(0, motive, refl.clone(), refl, var("$x")),
    )
}

impl Compare {
    /// The decider at two values.
    fn decide(&self, same: &Tm, x: Tm, y: Tm) -> Tm {
        match self {
            Compare::Nat => apps(c("Nat.beq", &[]), [x, y]),
            Compare::Int => apps(c("Int.beq", &[]), [x, y]),
            Compare::Bool => super::logic::bool_eq(x, y),
            Compare::By { decider, at } => apps(c(decider, &[]), at.iter().cloned().chain([x, y])),
            Compare::Related(relation) => apps(relation.clone(), [x, y]),
            Compare::Itself => apps(same.clone(), [x, y]),
        }
    }

    /// `x === y` from `h`, a proof that the decider is `true`; `induction`
    /// proves it of the type itself.
    fn sound(&self, x: Tm, y: Tm, h: Tm, induction: Tm) -> Option<Tm> {
        Some(match self {
            Compare::Nat => apps(c("Nat.beq.sound", &[]), [x, y, h]),
            Compare::Int => apps(c("Int.beq.sound", &[]), [x, y, h]),
            Compare::Bool => apps(bool_sound()?, [x, y, h]),
            Compare::By { decider, at } => apps(
                c(&format!("{decider}.sound"), &[]),
                at.iter().cloned().chain([x, y, h]),
            ),
            Compare::Related(_) => return None,
            Compare::Itself => apps(induction, [y, h]),
        })
    }

    /// The decider is `true` at `x` and `x`.
    fn refl(&self, ty: &Tm, x: Tm, induction: Tm) -> Option<Tm> {
        let refl = || apps(c("Eq.refl", &[1]), [ty.clone(), x.clone()]);
        Some(match self {
            Compare::Nat => app(c("Nat.beq.refl", &[]), x),
            Compare::Int => apps(c("Int.beq.complete", &[]), [x.clone(), x.clone(), refl()]),
            Compare::Bool => app(bool_refl()?, x),
            Compare::By { decider, at } => apps(
                c(&format!("{decider}.complete"), &[]),
                at.iter().cloned().chain([x.clone(), x.clone(), refl()]),
            ),
            Compare::Related(_) => return None,
            Compare::Itself => induction,
        })
    }
}

/// The names of a constructor's fields, `x0`, `x1`, ...
fn names(side: &str, fields: &[Field]) -> Vec<Tm> {
    (0..fields.len())
        .map(|k| var(&format!("${side}{k}")))
        .collect()
}

/// The functions of a value that [`Shape::check`] takes it apart by, as
/// their names or as their values.
struct Reads {
    tag: Tm,
    pick: Tm,
}

impl Shape {
    fn whole(&self) -> Tm {
        apps(
            at_levels(&self.name, self.levels.clone()),
            self.args.iter().cloned(),
        )
    }

    /// The constructor number `i` at its fields.
    fn ctor(&self, i: usize, fields: &[Tm]) -> Tm {
        apps(
            at_levels(
                &format!("{}.{}", self.name, self.ctors[i].0),
                self.levels.clone(),
            ),
            self.args.iter().chain(fields).cloned(),
        )
    }

    /// A definition of this implementation at its own binders.
    fn at(&self, name: &str) -> Tm {
        apps(c(name, &[]), self.binders.iter().map(|(x, _)| var(x)))
    }

    /// The comparison itself, `which` being empty, or a part of it.
    fn compared(&self, which: &str) -> Tm {
        let (name, at) = &self.compares;
        let name = match which {
            "" => name.clone(),
            _ => format!("{name}.{which}"),
        };
        apps(c(&name, &[]), at.iter().cloned())
    }

    /// `body` over the implementation's binders, as a definition.
    fn define(&self, name: String, ty: Tm, value: Tm) -> Option<Definition> {
        let mut out = (ty, value);
        for (x, domain) in self.binders.iter().rev() {
            out = (
                pi(x, domain.clone(), out.0)?,
                lam(x, domain.clone(), out.1)?,
            );
        }
        Some((name, out.0, out.1))
    }

    /// `body` over the fields of a constructor, called `side0`, ..
    fn over(
        &self,
        fields: &[Field],
        side: &str,
        body: Tm,
        bind: fn(&str, Tm, Tm) -> Option<Tm>,
    ) -> Option<Tm> {
        fields.iter().enumerate().rev().try_fold(body, |b, (k, f)| {
            bind(&format!("${side}{k}"), f.ty.clone(), b)
        })
    }

    /// In a data-valued match, even a nullary constructor must give
    /// a function at the level of the whole type. Bind the scrutinee
    /// once in addition to its fields. The test ignores it, and pick
    /// supplies the reconstructed value. Proof-valued arms stay in Prop.
    fn over_case(
        &self,
        u: u32,
        fields: &[Field],
        side: &str,
        body: Tm,
        bind: fn(&str, Tm, Tm) -> Option<Tm>,
    ) -> Option<Tm> {
        let over = self.over(fields, side, body, bind)?;
        if self.bind_scrutinee(u) {
            bind("$scrutinee", self.whole(), over)
        } else {
            Some(over)
        }
    }

    fn bind_scrutinee(&self, u: u32) -> bool {
        u != 0 && !self.args.is_empty() && self.ctors.len() > 1
    }

    /// The recursor into `Sort u` at `motive`, a function of the value, of
    /// `value`: each constructor's case is over its fields `$x0`, .. and an
    /// induction hypothesis `$ih0`, .. for each that has the type itself.
    fn recursor(
        &self,
        u: u32,
        motive: &dyn Fn(Tm) -> Option<Tm>,
        value: Tm,
        case: &dyn Fn(usize, &[Field]) -> Option<Tm>,
    ) -> Option<Tm> {
        let mut minors = vec![];
        for (i, (_, fields)) in self.ctors.iter().enumerate() {
            let mut minor = case(i, fields)?;
            for (k, f) in fields.iter().enumerate().rev() {
                if f.by == Compare::Itself {
                    let holds = motive(var(&format!("$x{k}")))?;
                    minor = lam(&format!("$ih{k}"), holds, minor)?;
                }
            }
            minors.push(self.over(fields, "x", minor, lam)?);
        }
        let motive = lam("$value", self.whole(), motive(var("$value"))?)?;
        Some(apps(
            at_levels(&format!("{}.rec", self.name), {
                let mut levels = self.levels.clone();
                levels.push(u.into());
                levels
            }),
            self.args
                .iter()
                .cloned()
                .chain([motive])
                .chain(minors)
                .chain([value]),
        ))
    }

    /// The functions `leaves` of `M`, by halves: the function of `n` and `M`
    /// that is the leaf number `n` of `M`. Each half is closed, so that
    /// reduction at a number goes down to its leaf and leaves the others.
    fn choose(&self, u: u32, leaves: &[Tm], from: usize) -> Option<Tm> {
        let (n, m) = (var("$n"), var("$M"));
        let family = to(self.whole(), sort(u))?;
        let body = match leaves {
            [leaf] => leaf.clone(),
            _ => {
                let middle = leaves.len() / 2;
                let last = nat((from + middle - 1) as u128);
                let half = |leaves, from| {
                    let half = self.choose(u, leaves, from)?;
                    Some(apps(half, [n.clone(), m.clone()]))
                };
                cases(
                    u + 1,
                    lam("$v", bool_ty(), sort(u))?,
                    half(&leaves[middle..], from + middle)?,
                    half(&leaves[..middle], from)?,
                    apps(c("Nat.ble", &[]), [n.clone(), last]),
                )
            }
        };
        lam("$n", c("Nat", &[]), lam("$M", family, body)?)
    }

    /// `tag`: the number of a value's constructor.
    fn tag(&self, name: &str) -> Option<Definition> {
        let ty = to(self.whole(), c("Nat", &[]))?;
        self.define(name.into(), ty, self.number_of()?)
    }

    /// [`Shape::tag`]'s value.
    fn number_of(&self) -> Option<Tm> {
        let nat_ty = c("Nat", &[]);
        let value = self.recursor(1, &|_| Some(nat_ty.clone()), var("$a"), &|i, _| {
            Some(nat(i as u128))
        })?;
        lam("$a", self.whole(), value)
    }

    /// `fields n M`, for `M: T -> Sort u`: the type of a function to `M` of
    /// the constructor number `n`, from its fields.
    fn fields(&self, name: &str, u: u32) -> Option<Definition> {
        let leaves = (0..self.ctors.len())
            .map(|i| {
                let fields = &self.ctors[i].1;
                let at = app(var("$M"), self.ctor(i, &names("y", fields)));
                self.over_case(u, fields, "y", at, pi)
            })
            .collect::<Option<Vec<_>>>()?;
        let family = to(self.whole(), sort(u))?;
        self.define(
            name.into(),
            to(c("Nat", &[]), to(family, sort(u))?)?,
            self.choose(u, &leaves, 0)?,
        )
    }

    /// `pick b M k : M b`, for `k: fields (tag b) M`: `k` at `b`'s fields.
    fn pick(&self, name: &str, u: u32, fields: &str) -> Option<Definition> {
        let m = var("$M");
        let family = to(self.whole(), sort(u))?;
        let given = |n: Tm| apps(self.at(fields), [n, m.clone()]);
        // over `M`, so that the cases are closed terms
        let of = |b: Tm| {
            let step = to(
                given(app(self.compared("tag"), b.clone())),
                app(m.clone(), b),
            )?;
            pi("$M", family.clone(), step)
        };
        // a proof is in `Prop` whatever it is over, and `M` is not data
        let level = if u == 0 { 0 } else { u + 1 };
        let value = self.recursor(level, &of, var("$b"), &|i, fs| {
            let xs = names("x", fs);
            let k = if self.bind_scrutinee(u) {
                app(var("$k"), self.ctor(i, &xs))
            } else {
                var("$k")
            };
            let at = apps(k, xs);
            lam("$M", family.clone(), lam("$k", given(nat(i as u128)), at)?)
        })?;
        self.define(
            name.into(),
            pi("$b", self.whole(), of(var("$b"))?)?,
            lam("$b", self.whole(), value)?,
        )
    }

    /// `tag` and `pick` of the comparison, by name.
    fn reads(&self) -> Reads {
        Reads {
            tag: self.compared("tag"),
            pick: self.compared("pick"),
        }
    }

    /// The comparison's value, which names the implementation's binders, and
    /// the definitions it uses.
    fn compare(&self) -> Option<(Vec<Definition>, Tm)> {
        let part = |which: &str| format!("{}.{which}", self.compares.0);
        let (tag, fields) = (part("tag"), part("fields"));
        let whole = self.whole();
        let mut out = vec![];
        if !self.ctors.is_empty() {
            out.push(self.tag(&tag)?);
            out.push(self.fields(&fields, 1)?);
            let pick = self.pick(&part("pick"), 1, &fields)?;
            let by = Reads {
                tag: self.number_of()?,
                pick: apps(pick.2.clone(), self.compares.1.iter().cloned()),
            };
            out.push(pick);
            out.push(self.check(&part(CHECK), &by)?);
        }
        let compares = |_: Tm| to(whole.clone(), self.answer.ty());
        let value = self.recursor(1, &compares, var("$a"), &|i, fs| {
            // a field of the type itself is compared by its hypothesis
            let own = |k, y| app(var(&format!("$ih{k}")), y);
            let test = self.test(fs, ("x", "y"), &own);
            let test = self.over_case(1, fs, "y", test, lam)?;
            let check = apps(self.compared(CHECK), [nat(i as u128), test, var("$b")]);
            lam("$b", whole.clone(), check)
        })?;
        let value = lam(
            "$a",
            whole.clone(),
            lam("$b", whole.clone(), app(value, var("$b")))?,
        )?;
        Some((out, value))
    }

    /// What the comparison says of the fields of two values with one
    /// constructor, called `$x0`, .. and `$y0`, .. for the sides `x` and
    /// `y`, each pair of the type itself by `own`.
    fn test(&self, fields: &[Field], (x, y): (&str, &str), own: &dyn Fn(usize, Tm) -> Tm) -> Tm {
        let (xs, ys) = (names(x, fields), names(y, fields));
        fields
            .iter()
            .enumerate()
            .map(|(k, f)| match f.by {
                Compare::Itself => own(k, ys[k].clone()),
                _ => f.by.decide(&whole_same(), xs[k].clone(), ys[k].clone()),
            })
            .reduce(|a, b| self.answer.both(a, b))
            .unwrap_or_else(|| self.answer.yes())
    }

    /// `fun _ => Bool`, on the type, or `fun _ => Prop`.
    fn to_answer(&self) -> Option<Tm> {
        lam("$value", self.whole(), self.answer.ty())
    }

    /// `f`, given for the constructor number `$i`, for that of `$b`, whose
    /// number is the same by `h : Nat.beq $i (tag $b) === true`.
    fn moved(&self, u: u32, tag: &Tm, fields: Tm, m: &Tm, f: Tm, h: Tm) -> Option<Tm> {
        let (i, n) = (var("$i"), app(tag.clone(), var("$b")));
        let equal = apps(c("Nat.beq.sound", &[]), [i.clone(), n.clone(), h]);
        let body = apps(fields, [var("$end"), m.clone()]);
        along(u, &c("Nat", &[]), i, n, equal, body, f)
    }

    /// `$i`'s number against `$b`'s, the test [`Shape::check`] starts with.
    fn numbers(&self, tag: &Tm) -> Tm {
        apps(c("Nat.beq", &[]), [var("$i"), app(tag.clone(), var("$b"))])
    }

    /// What [`Shape::check`] is where the numbers are the same by `h`.
    fn picked(&self, by: &Reads, h: Tm) -> Option<Tm> {
        let m = self.to_answer()?;
        let f = self.moved(1, &by.tag, self.compared("fields"), &m, var("$f"), h)?;
        Some(apps(by.pick.clone(), [var("$b"), m, f]))
    }

    /// The type of `$f`: a function to the answer of the fields of the
    /// constructor number `$i`.
    fn tested(&self) -> Option<Tm> {
        Some(apps(
            self.compared("fields"),
            [var("$i"), self.to_answer()?],
        ))
    }

    /// [`Shape::check`]'s cases by `d`, the test of the numbers.
    fn checked(&self, by: &Reads, d: Tm, h: Tm) -> Option<Tm> {
        let numbers = self.numbers(&by.tag);
        let says = |v: Tm| eq(bool_ty(), numbers.clone(), v);
        let motive = lam("$v", bool_ty(), to(says(var("$v")), self.answer.ty())?)?;
        let no = lam("$h", says(bool_const(false)), self.answer.no())?;
        let yes = lam("$h", says(bool_const(true)), self.picked(by, var("$h"))?)?;
        Some(app(cases(1, motive, no, yes, d), h))
    }

    /// `check i f b`: whether `b` has the constructor number `i`, and `f`
    /// holds of its fields. It has the values of `by`, not their names: at a
    /// known `b`, opening `check` alone gives the answer.
    fn check(&self, name: &str, by: &Reads) -> Option<Definition> {
        let numbers = self.numbers(&by.tag);
        let refl = apps(c("Eq.refl", &[1]), [bool_ty(), numbers.clone()]);
        let body = self.checked(by, numbers, refl)?;
        let over = |body: Tm, bind: fn(&str, Tm, Tm) -> Option<Tm>| {
            let body = bind("$b", self.whole(), body)?;
            bind("$i", c("Nat", &[]), bind("$f", self.tested()?, body)?)
        };
        self.define(name.into(), over(self.answer.ty(), pi)?, over(body, lam)?)
    }

    /// `check.sound i f P k b : P b`, from a proof that `check i f b` holds,
    /// where `k` proves `P` of the constructor number `i` wherever `f` holds
    /// of its fields. `own` is the proof whose parts take a value apart.
    fn check_sound(&self, name: &str, own: &str) -> Option<Definition> {
        let by = self.reads();
        let numbers = self.numbers(&by.tag);
        let says = |v: Tm| eq(bool_ty(), numbers.clone(), v);
        let goal = app(var("$P"), var("$b"));
        // `fun b => Π h: numbers === true. picked === true -> P b`
        let due = pi(
            "$h",
            says(bool_const(true)),
            to(
                self.answer.holds(self.picked(&by, var("$h"))?),
                goal.clone(),
            )?,
        )?;
        let m = lam("$b", self.whole(), due)?;
        let part = |which: &str| format!("{own}.{which}");
        let given = apps(self.at(&part("fields")), [var("$i"), m.clone()]);
        let claim = |d: Tm, h: Tm| to(self.answer.holds(self.checked(&by, d, h)?), goal.clone());
        let motive = lam(
            "$v",
            bool_ty(),
            pi("$h", says(var("$v")), claim(var("$v"), var("$h"))?)?,
        )?;
        let no = lam(
            "$h",
            says(bool_const(false)),
            lam(
                "$e",
                self.answer.holds(self.answer.no()),
                absurd(goal.clone(), var("$e")),
            )?,
        )?;
        let k = self.moved(
            0,
            &by.tag,
            self.at(&part("fields")),
            &m,
            var("$k"),
            var("$h"),
        )?;
        let yes = lam(
            "$h",
            says(bool_const(true)),
            app(apps(self.at(&part("pick")), [var("$b"), m, k]), var("$h")),
        )?;
        let refl = apps(c("Eq.refl", &[1]), [bool_ty(), numbers.clone()]);
        let proof = app(cases(0, motive, no, yes, numbers.clone()), refl);
        let check = apps(self.compared(CHECK), [var("$i"), var("$f"), var("$b")]);
        let over = |body: Tm, bind: fn(&str, Tm, Tm) -> Option<Tm>| {
            let body = bind("$b", self.whole(), body)?;
            let body = bind("$k", given.clone(), body)?;
            let body = bind("$P", to(self.whole(), sort(0))?, body)?;
            bind("$i", c("Nat", &[]), bind("$f", self.tested()?, body)?)
        };
        self.define(
            name.into(),
            over(to(self.answer.holds(check), goal)?, pi)?,
            over(proof, lam)?,
        )
    }

    /// The equation of the constructor number `i` at `$x0`, .. and at
    /// `$y0`, .., from `h`, a proof that [`Shape::test`] of them is `true`.
    fn decided_equal(&self, same: &Tm, i: usize, h: Tm) -> Option<Tm> {
        let fields = &self.ctors[i].1;
        let (xs, ys) = (names("x", fields), names("y", fields));
        let tests: Vec<Tm> = (0..fields.len())
            .map(|k| fields[k].by.decide(same, xs[k].clone(), ys[k].clone()))
            .collect();
        // `((t0 && t1) && t2) === true` gives `t2` and `t0 && t1`
        let mut facts = vec![];
        let mut rest = h;
        for k in (1..fields.len()).rev() {
            let before = tests[..k]
                .iter()
                .cloned()
                .reduce(|a, b| apps(c("Bool.and", &[]), [a, b]))?;
            let at = [before, tests[k].clone(), rest];
            facts.push(apps(conjunct(false)?, at.clone()));
            rest = apps(conjunct(true)?, at);
        }
        facts.push(rest);
        facts.reverse();
        // without fields, `h` says only `true === true`
        let equal = |(k, (f, h)): (usize, (&Field, Tm))| {
            let (x, y) = (xs[k].clone(), ys[k].clone());
            f.by.sound(x, y, h, var(&format!("$ih{k}")))
        };
        let equal: Option<Vec<Tm>> = fields.iter().zip(facts).enumerate().map(equal).collect();
        self.equal(i, equal?)
    }

    /// The equation of the constructor number `i` at `$x0`, .. and at
    /// `$y0`, .., from `equal`, those of the fields.
    fn equal(&self, i: usize, equal: Vec<Tm>) -> Option<Tm> {
        let fields = &self.ctors[i].1;
        let (xs, ys) = (names("x", fields), names("y", fields));
        // one field after another, from `C(x..) === C(x..)`
        let left = self.ctor(i, &xs);
        let mut now = xs.clone();
        let mut proof = apps(c("Eq.refl", &[1]), [self.whole(), left.clone()]);
        for (k, (f, h)) in fields.iter().zip(equal).enumerate() {
            now[k] = var("$end");
            let body = eq(self.whole(), left.clone(), self.ctor(i, &now));
            proof = along(0, &f.ty, xs[k].clone(), ys[k].clone(), h, body, proof)?;
            now[k] = ys[k].clone();
        }
        Some(proof)
    }

    /// [`Shape::test`] is `true` of `$x0`, .. and themselves.
    fn reflexive(&self, same: &Tm, fields: &[Field]) -> Option<Tm> {
        let xs = names("x", fields);
        let mut out: Option<(Tm, Tm)> = None;
        for (k, f) in fields.iter().enumerate() {
            let test = f.by.decide(same, xs[k].clone(), xs[k].clone());
            let proof = f.by.refl(&f.ty, xs[k].clone(), var(&format!("$ih{k}")))?;
            out = Some(match out {
                None => (test, proof),
                Some((before, h)) => (
                    apps(c("Bool.and", &[]), [before.clone(), test.clone()]),
                    apps(conjunction()?, [before, test, h, proof]),
                ),
            });
        }
        let refl = || apps(c("Eq.refl", &[1]), [bool_ty(), bool_const(true)]);
        Some(out.map_or_else(refl, |(_, proof)| proof))
    }

    /// The parts of the proof `name` that take a compared value apart.
    fn taking_apart(&self, name: &str) -> Option<[Definition; 3]> {
        let part = |which: &str| format!("{name}.{which}");
        Some([
            self.fields(&part("fields"), 0)?,
            self.pick(&part("pick"), 0, &part("fields"))?,
            self.check_sound(&part("check"), name)?,
        ])
    }

    /// `P b` as a function of `b` and a proof that the comparison of the
    /// constructor number `i`, at the fields of the side `x`, with `b` holds.
    /// `proof` is of `P` at that constructor of the fields of the side `y`,
    /// from `h`, a proof that the comparison holds of the fields. `name` has
    /// the parts of [`Shape::taking_apart`].
    fn against(
        &self,
        name: &str,
        i: usize,
        (x, y): (&str, &str),
        h: &str,
        p: Tm,
        proof: Tm,
    ) -> Option<Tm> {
        let fields = &self.ctors[i].1;
        let number = nat(i as u128);
        let numbers = apps(c("Nat.beq", &[]), [number.clone(), number.clone()]);
        let test = self.test(fields, (x, y), &|k, y| {
            apps(self.compared(""), [var(&format!("${x}{k}")), y])
        });
        let proof = lam(h, self.answer.holds(test.clone()), proof)?;
        let proof = lam("$h", is(numbers, true), proof)?;
        Some(apps(
            self.at(&format!("{name}.check")),
            [
                number,
                self.over_case(1, fields, y, test, lam)?,
                p,
                self.over(fields, y, proof, lam)?,
            ],
        ))
    }

    /// `decides`'s value for the `same` of this shape, and the definitions
    /// it uses, as [`Shape::compare`] gives them.
    fn decides(&self, name: &str) -> Option<(Vec<Definition>, Tm)> {
        let whole = self.whole();
        let own = self.compared("");
        let mut out = vec![];
        if !self.ctors.is_empty() {
            out.extend(self.taking_apart(name)?);
        }
        let says = |a: Tm, b: Tm| is(apps(own.clone(), [a, b]), true);
        let equal = |a: Tm, b: Tm| eq(whole.clone(), a, b);
        // `same(a, b) === true -> a === b`, for every `b`
        let claim = |a: Tm| {
            let step = to(says(a.clone(), var("$b")), equal(a, var("$b")))?;
            pi("$b", whole.clone(), step)
        };
        let sound = self.recursor(0, &claim, var("$a"), &|i, fs| {
            let at = self.ctor(i, &names("x", fs));
            let p = lam("$b", whole.clone(), equal(at, var("$b")))?;
            let proof = self.decided_equal(&own, i, var("$e"))?;
            self.against(name, i, ("x", "y"), "$e", p, proof)
        })?;
        let refl = self.recursor(0, &|a| Some(says(a.clone(), a)), var("$a"), &|_, fs| {
            self.reflexive(&own, fs)
        })?;
        let (a, b) = (var("$a"), var("$b"));
        let same_ = says(a.clone(), b.clone());
        let equal_ = equal(a.clone(), b.clone());
        let complete = along(
            0,
            &whole,
            a.clone(),
            b.clone(),
            var("$e"),
            says(a.clone(), var("$end")),
            refl,
        )?;
        let halves = [
            to(same_.clone(), equal_.clone())?,
            to(equal_.clone(), same_)?,
        ];
        let [forward, back] = halves;
        let proof = apps(
            c("And.intro", &[]),
            [forward, back, app(sound, b), lam("$e", equal_, complete)?],
        );
        let proof = lam("$a", whole.clone(), lam("$b", whole.clone(), proof)?)?;
        Some((out, proof))
    }
}

impl Types<'_> {
    /// What the generated member `f` of a `DecidableEq` implementation is
    /// (`gen.derive.decidable-eq`), or of a relation's (`relations`), over
    /// `binders`; `None` for any other.
    pub(super) fn derived_member(
        &self,
        f: &t::FnDecl,
        binders: &[(String, Tm)],
    ) -> R<Option<Derived>> {
        let path = self.d.path_of(self.d.path);
        if !f.attrs.structural_comparison {
            return Ok(None);
        }
        let Some((r#impl, member)) = path.rsplit_once("::") else {
            return Ok(None);
        };
        let node = self.d.node;
        if proverb_resolve::compares_numbers(member) && f.body.is_some() {
            let proof = self.derived_numbers(f, binders)?;
            return Ok(proof.map(|(parts, value)| Derived {
                shape: None,
                parts,
                value,
            }));
        }
        let built = match (member, &f.body) {
            ("same", Some(body)) => {
                let Some(shape) = self.derived_shape(f, body, binders, path)? else {
                    return unsupported(node, "a derived `DecidableEq` of a type with proofs");
                };
                shape.compare().map(|(parts, value)| Derived {
                    shape: Some(shape),
                    parts,
                    value,
                })
            }
            ("decides", _) => {
                let same = format!("{impl}::same");
                let shape = (self.definition(&same))
                    .and_then(|d| d.derived.as_ref())
                    .and_then(|d| d.shape.as_ref());
                let Some(shape) = shape else {
                    return unsupported(node, "a derived proof without its `same`");
                };
                shape.decides(path).map(|(parts, value)| Derived {
                    shape: None,
                    parts,
                    value,
                })
            }
            ("equiv", Some(body)) => {
                if relations::of_variants(body).is_none_or(|tests| tests.is_empty()) {
                    return Ok(None);
                }
                let Some(shape) = self.derived_shape(f, body, binders, path)? else {
                    return Ok(None);
                };
                let shape = Shape {
                    answer: Answer::Prop,
                    ..shape
                };
                shape.compare().map(|(parts, value)| Derived {
                    shape: Some(shape),
                    parts,
                    value,
                })
            }
            _ if let (Some(law), Some(_)) = (Law::named(member), &f.body) => {
                let proof = self.derived_law(f, law, r#impl, binders)?;
                return Ok(proof.map(|(parts, value)| Derived {
                    shape: None,
                    parts,
                    value,
                }));
            }
            _ => return Ok(None),
        };
        match built {
            Some(d) => Ok(Some(d)),
            None => unsupported(node, "a derived `DecidableEq` at this type"),
        }
    }

    /// The type that `same`, `f`, compares, and by what each field, from
    /// its generated body.
    fn derived_shape(
        &self,
        f: &t::FnDecl,
        body: &t::Block,
        binders: &[(String, Tm)],
        path: &str,
    ) -> R<Option<Shape>> {
        let node = self.d.node;
        let Some(a) = f.params.first() else {
            return unsupported(node, "a derived `same` without parameters");
        };
        let (name, adt, args) = self.adt_at(node, a.ty)?;
        let Some(tail) = &body.tail else {
            return unsupported(node, "a derived `same` of this form");
        };
        // a struct's is the one test
        let tests = relations::of_variants(body).unwrap_or_else(|| vec![&**tail]);
        if tests.len() != adt.ctors.len() {
            return unsupported(node, "a derived `same` of this form");
        }
        let at: Vec<(String, Tm)> = adt.params.iter().cloned().zip(args.clone()).collect();
        let mut ctors = vec![];
        for ((ctor, fields), test) in adt.ctors.iter().zip(tests) {
            let mut by = vec![];
            self.comparisons(test, &mut by)?;
            if by.len() != fields.len() {
                return Ok(None);
            }
            let fields = (fields.iter().zip(by))
                .map(|((_, ty), by)| Field {
                    ty: ty.subst(&at),
                    by,
                })
                .collect();
            ctors.push((ctor.clone(), fields));
        }
        Ok(Some(Shape {
            levels: self.env.adt_levels(name, &args),
            name: name.to_string(),
            args,
            ctors,
            binders: binders.to_vec(),
            answer: Answer::Bool,
            compares: (
                path.to_string(),
                binders.iter().map(|(x, _)| var(x)).collect(),
            ),
        }))
    }

    /// The comparisons in `test`, `x0 === y0 && x1 === y1 && ..`, in order.
    fn comparisons(&self, test: &t::Expr, out: &mut Vec<Compare>) -> R<()> {
        use t::ExprKind as K;
        match &test.kind {
            K::Decide(p) => self.comparisons(p, out)?,
            K::LogicOp {
                op: t::LogicOp::And,
                args,
            } => {
                for a in args {
                    self.comparisons(a, out)?;
                }
            }
            K::Lit(_) => {}
            K::LogicOp {
                op: t::LogicOp::StrictEq,
                args,
            } => {
                let [x, _] = &args[..] else {
                    return unsupported(test.node, "a derived comparison of this form");
                };
                // `true` as a proposition, of a variant without fields
                if let K::Lit(_) = x.kind {
                    return Ok(());
                }
                out.push(match self.model_sort(x.node, x.ty)? {
                    Sort::Nat => Compare::Nat,
                    Sort::Int => Compare::Int,
                    Sort::Bool => Compare::Bool,
                    _ => return unsupported(test.node, "a field with no decider"),
                });
            }
            K::Same { callee, .. } => out.push(self.compared_by(test.node, callee)?),
            // `==` where it is `===`, as on `Nat`
            K::LogicOp {
                op: t::LogicOp::Eq,
                args,
            } => {
                let [x, _] = &args[..] else {
                    return unsupported(test.node, "a derived comparison of this form");
                };
                if let t::Ty::Ptr(_) = self.d.ty(x.ty) {
                    return unsupported(
                        test.node,
                        "a comparison of pointers' addresses in a proof",
                    );
                }
                let ty = match self.model_sort(x.node, x.ty)? {
                    Sort::Other(ty) => self.logical_type(x.node, ty)?,
                    sort => super::logic::sort_type(sort),
                };
                out.push(Compare::Related(app(
                    at_levels("Eq", [self.scoped_level(&ty)]),
                    ty,
                )));
            }
            K::Call { callee, .. } => {
                let relation = self.member_head(test.node, callee)?;
                out.push(relation.map_or(Compare::Itself, Compare::Related));
            }
            _ => return unsupported(test.node, "a derived comparison of this form"),
        }
        Ok(())
    }

    fn compared_by(&self, node: t::NodeId, callee: &t::Callee) -> R<Compare> {
        let own = self.d.path_of(self.d.path);
        let path = self.d.path_of(callee.item);
        if let Some(member) = self.env.members.get(path)
            && self.own_member(own, member, callee)
        {
            return Ok(Compare::Itself);
        }
        let Some((owner, _)) = path.rsplit_once("::") else {
            return unsupported(node, "an equation decided by no trait");
        };
        Ok(Compare::By {
            decider: super::declared::equality_name(owner),
            at: self.generic_args(node, path, callee, None)?,
        })
    }
}

/// Stands where no field of the type itself is compared.
fn whole_same() -> Tm {
    var("$same")
}
