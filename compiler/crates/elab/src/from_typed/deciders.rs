//! The deciders that proof search reads (`logic.decide.decider`): a logic
//! fn to `bool` with a proof that it is `true` exactly where a proposition
//! holds.
//!
//! The decider `D` of `P` has the lemmas `D.sound`, `P` from
//! `D xs === true`, `D.refute`, `!P` from `D xs === false`, and
//! `D.complete`, `D xs === true` from `P`, each over the parameters `xs` of
//! `D` and then its one premise. [`read`] is the one place that tells
//! whether a `bool` is a decider's answer and of what, for a fact, for a
//! goal and for a part of a connective ([`super::decisions`]).

use super::holes::{instantiate, unshift};
use super::search::{bool_const, konst, spine};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::TmTree as Tm;
use proverb_core::chapter13::tree::{apps, eq};
use proverb_store::terms::Store;

/// A decider at its arguments.
pub(super) struct Decider<'t> {
    name: &'t str,
    args: Vec<&'t Tm>,
}

impl Decider<'_> {
    /// The proposition it decides, from `h : d === true`.
    pub fn sound(&self, h: Tm) -> Tm {
        self.lemma("sound", h)
    }

    /// The negation of that proposition, from `h : d === false`.
    pub fn refute(&self, h: Tm) -> Tm {
        self.lemma("refute", h)
    }

    /// `d === true`, from a proof of the proposition.
    pub fn complete(&self, p: Tm) -> Tm {
        self.lemma("complete", p)
    }

    /// The `bool` itself.
    pub fn term(&self) -> Tm {
        apps(konst(self.name), self.args.iter().map(|a| (*a).clone()))
    }

    fn lemma(&self, which: &str, premise: Tm) -> Tm {
        let args = self.args.iter().map(|a| (*a).clone());
        apps(
            konst(&format!("{}.{which}", self.name)),
            args.chain([premise]),
        )
    }
}

/// The call `d` of a decider.
pub(super) fn call(d: &Tm) -> Option<Decider<'_>> {
    let (name, _, args) = spine(d)?;
    Some(Decider { name, args })
}

/// The decider that the `bool` term `d` is a call of, and the proposition
/// it decides there. Only the name at the head of `d` tells: a call of the
/// `bool` fn that a decider is defined as is not one (`logic.decide.facts`).
pub(super) fn read<'t>(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    d: &'t Tm,
) -> Option<(Decider<'t>, Tm)> {
    let (name, levels, args) = spine(d)?;
    if !levels.is_empty() {
        return None;
    }
    let prop = match args.as_slice() {
        &[x, y] => number(name, x, y),
        _ => None,
    };
    let prop = match prop {
        Some(prop) => prop,
        None => declared(k, st, name, &args)?,
    };
    Some((Decider { name, args }, prop))
}

/// The proposition that a decider of the prelude decides, for numbers.
/// Search meets these most, so they are known without asking the kernel.
fn number(name: &str, x: &Tm, y: &Tm) -> Option<Tm> {
    let of = |name: &str| apps(konst(name), [x.clone(), y.clone()]);
    Some(match name {
        "Nat.ble" => of("Nat.le"),
        "Int.ble" => of("Int.le"),
        "Int.blt" => of("Int.lt"),
        "Nat.beq" => eq(konst("Nat"), x.clone(), y.clone()),
        "Int.beq" => eq(konst("Int"), x.clone(), y.clone()),
        _ => return None,
    })
}

/// The proposition that any other decider `name` decides at `args`: what
/// its lemma `name.sound` concludes from `name args === true`.
fn declared(k: &c::kernel::Kernel<'_>, st: &mut Store, name: &str, args: &[&Tm]) -> Option<Tm> {
    let lemma = k.statement(st, &format!("{name}.sound"))?;
    let mut says = c::tree::tree(st, lemma);
    for a in args {
        let Tm::Pi { body, .. } = says else {
            return None;
        };
        says = instantiate(&body, a);
    }
    let Tm::Pi { domain, body } = says else {
        return None;
    };
    let ("Eq", [1], premise) = spine(&domain)? else {
        return None;
    };
    let &[_, d, value] = premise.as_slice() else {
        return None;
    };
    let (head, _, at) = spine(d)?;
    if head != name || at != args || *value != bool_const(true) {
        return None;
    }
    unshift(&body, 1)
}

/// The decider that computes a comparison of numbers, `goal`: `Nat.le`,
/// `Int.le`, `Int.lt`, and `=` on `Nat` and `Int`.
pub(super) fn of(goal: &Tm) -> Option<Decider<'_>> {
    let (head, levels, args) = spine(goal)?;
    let (name, args) = match (head, args.as_slice()) {
        ("Nat.le", &[x, y]) => ("Nat.ble", vec![x, y]),
        ("Int.le", &[x, y]) => ("Int.ble", vec![x, y]),
        ("Int.lt", &[x, y]) => ("Int.blt", vec![x, y]),
        ("Eq", &[ty, x, y]) if levels == [1] => match spine(ty)? {
            ("Nat", _, a) if a.is_empty() => ("Nat.beq", vec![x, y]),
            ("Int", _, a) if a.is_empty() => ("Int.beq", vec![x, y]),
            _ => return None,
        },
        _ => return None,
    };
    Some(Decider { name, args })
}

#[cfg(test)]
mod tests {
    use super::super::search::{has_type, prop, solve};
    use super::*;
    use c::tree::{app, bool_ty, bound, var};

    fn pi(domain: Tm, body: Tm) -> Tm {
        Tm::Pi {
            domain: Box::new(domain),
            body: Box::new(body),
        }
    }

    fn lam(domain: Tm, body: Tm) -> Tm {
        Tm::Lam {
            domain: Box::new(domain),
            body: Box::new(body),
        }
    }

    fn is(d: Tm, value: bool) -> Tm {
        eq(bool_ty(), d, bool_const(value))
    }

    /// `test::small(n, h)`, for `h : 1 <= n`, says `n <= 9`, and
    /// `test::small::decide` decides it. `test::calls` is another name of
    /// the decider, with no lemma of its own.
    fn program() -> c::Program {
        let one = c::tree::nat(1);
        let nine = c::tree::nat(9);
        let positive = |n: u32| apps(konst("Nat.le"), [one.clone(), bound(n)]);
        // under `n` and `h`, and under the premise too
        let small = |n: u32| apps(konst("test::small"), [bound(n), bound(n - 1)]);
        let decide = |n: u32| apps(konst("test::small::decide"), [bound(n), bound(n - 1)]);
        let given = |ty: Tm| pi(konst("Nat"), pi(positive(0), ty));
        let fun = |body: Tm| lam(konst("Nat"), lam(positive(0), body));
        let ble = apps(konst("Nat.ble"), [bound(1), nine.clone()]);
        let by = |lemma: &str| apps(konst(lemma), [bound(2), nine.clone(), bound(0)]);
        let sort = Tm::Sort { u: 0 };
        let not = |p: Tm| pi(p, konst("False"));
        let definitions = [
            (
                "test::small",
                given(sort),
                fun(apps(konst("Nat.le"), [bound(1), nine.clone()])),
            ),
            ("test::small::decide", given(bool_ty()), fun(ble)),
            (
                "test::calls",
                given(bool_ty()),
                fun(apps(konst("test::small::decide"), [bound(1), bound(0)])),
            ),
            (
                "test::small::decide.sound",
                given(pi(is(decide(1), true), small(2))),
                fun(lam(is(decide(1), true), by("Nat.ble.sound"))),
            ),
            (
                "test::small::decide.refute",
                given(pi(is(decide(1), false), not(small(2)))),
                fun(lam(is(decide(1), false), by("Nat.ble.refute"))),
            ),
            (
                "test::small::decide.complete",
                given(pi(small(1), is(decide(2), true))),
                fun(lam(small(1), by("Nat.ble.complete"))),
            ),
        ];
        let mut program = c::prelude().clone();
        for (name, ty, value) in definitions {
            let lower = |t: &Tm| c::tree::lower_closed(t).expect("a closed term");
            program
                .definitions
                .push(proverb_core::proof_kernel::Definition {
                    name: name.into(),
                    r#type: lower(&ty),
                    value: lower(&value).into(),
                    opaque_body: false,
                });
        }
        program
    }

    /// A declared decider is read in a fact, in a goal and in a part of a
    /// connective, by its lemmas, and a call of the `bool` fn behind it is
    /// not.
    #[test]
    fn a_declared_decider_is_read_by_its_lemmas() {
        let program = program();
        let st = &mut c::new_store();
        let k = c::kernel::Kernel::new(st, &program);
        assert!(k.admission_error().is_none(), "{:?}", k.admission_error());
        let at = |name: &str| apps(konst(name), [var("n"), var("positive")]);
        let small = at("test::small");
        let decide = at("test::small::decide");
        let not_small = pi(small.clone(), konst("False"));
        let and = |b: Tm| apps(konst("Bool.and"), [decide.clone(), b]);
        let no = |b: Tm| app(konst("Bool.not"), b);

        let (_, prop_) = read(&k, st, &decide).expect("a decider");
        assert_eq!(prop_, small);
        assert!(read(&k, st, &at("test::calls")).is_none());
        // the name alone is not the decider's answer
        assert!(read(&k, st, &konst("test::small::decide")).is_none());

        let cases = [
            (is(decide.clone(), true), small.clone(), true),
            (is(decide.clone(), false), not_small.clone(), true),
            (is(no(decide.clone()), true), not_small.clone(), true),
            (is(and(var("b")), true), small.clone(), true),
            (small.clone(), is(decide.clone(), true), true),
            (not_small.clone(), is(decide.clone(), false), true),
            (small.clone(), is(and(no(no(decide.clone()))), true), true),
            (is(at("test::calls"), true), small.clone(), false),
        ];
        for (fact, goal, proved) in cases {
            let l = [
                ("n".to_string(), prop(st, &konst("Nat"))),
                (
                    "positive".to_string(),
                    prop(st, &apps(konst("Nat.le"), [c::tree::nat(1), var("n")])),
                ),
                ("b".to_string(), prop(st, &bool_ty())),
                ("h".to_string(), prop(st, &fact)),
            ];
            let ty = prop(st, &goal);
            let proof = solve(&k, st, &l, &ty);
            assert_eq!(proof.is_some(), proved, "{fact:?} gives {goal:?}");
            if let Some(proof) = proof {
                assert!(has_type(&k, st, &l, &proof, &ty));
            }
        }
    }
}
