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

use super::term::{Tm, bool_value, eq_at, eq_parts, konst, pi, spine, tm};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::terms::{instantiate, mk, unshift};
use proverb_store::terms::Store;

/// A decider at its arguments: the `bool` term that calls it.
#[derive(Clone, Copy)]
pub(super) struct Decider(Tm);

impl Decider {
    /// The call `d` of a decider.
    pub fn call(st: &Store, d: Tm) -> Option<Decider> {
        super::term::head_const(st, d).map(|_| Decider(d))
    }

    /// The proposition it decides, from `h : d === true`.
    pub fn sound(self, st: &mut Store, h: Tm) -> Tm {
        self.lemma(st, "sound", h)
    }

    /// The negation of that proposition, from `h : d === false`.
    pub fn refute(self, st: &mut Store, h: Tm) -> Tm {
        self.lemma(st, "refute", h)
    }

    /// `d === true`, from a proof of the proposition.
    pub fn complete(self, st: &mut Store, p: Tm) -> Tm {
        self.lemma(st, "complete", p)
    }

    /// The `bool` itself.
    pub fn term(self) -> Tm {
        self.0
    }

    fn lemma(self, st: &mut Store, which: &str, premise: Tm) -> Tm {
        let (head, args) = mk::spine(st, self.0);
        let name = mk::as_const(st, head).expect("a decider is a named fn");
        let lemma = konst(st, &format!("{name}.{which}"));
        mk::apps(st, lemma, args.into_iter().chain([premise]))
    }
}

/// The decider that the `bool` term `d` is a call of, and the proposition
/// it decides there. Only the name at the head of `d` tells: a call of the
/// `bool` fn that a decider is defined as is not one (`logic.decide.facts`).
pub(super) fn read(k: &c::kernel::Kernel<'_>, st: &mut Store, d: Tm) -> Option<(Decider, Tm)> {
    let (name, levels, args) = spine(st, d)?;
    if !levels.is_empty() {
        return None;
    }
    let name = name.to_owned();
    let prop = match args[..] {
        [x, y] => number(st, &name, x, y),
        _ => None,
    };
    let prop = match prop {
        Some(prop) => prop,
        None => declared(k, st, &name, d, &args)?,
    };
    Some((Decider(d), prop))
}

/// The proposition that a decider of the prelude decides, for numbers.
/// Search meets these most, so they are known without asking the kernel.
fn number(st: &mut Store, name: &str, x: Tm, y: Tm) -> Option<Tm> {
    Some(match name {
        "Nat.ble" => tm!(st, ["Nat.le" x y]),
        "Int.ble" => tm!(st, ["Int.le" x y]),
        "Int.blt" => tm!(st, ["Int.lt" x y]),
        "Nat.beq" => tm!(st, ["Eq" @[1] ["Nat"] x y]),
        "Int.beq" => tm!(st, ["Eq" @[1] ["Int"] x y]),
        _ => return None,
    })
}

/// The proposition that any other decider `name` decides in `d`, its call at
/// `args`: what its lemma `name.sound` concludes from `d === true`.
fn declared(
    k: &c::kernel::Kernel<'_>,
    st: &mut Store,
    name: &str,
    d: Tm,
    args: &[Tm],
) -> Option<Tm> {
    let mut says = k.statement(st, &format!("{name}.sound"))?;
    for &a in args {
        let (_, body) = pi(st, says)?;
        says = instantiate(st, body, a);
    }
    let (premise, prop) = pi(st, says)?;
    let (1, [_, tested, value]) = eq_at(st, premise)? else {
        return None;
    };
    if tested != d || bool_value(st, value) != Some(true) {
        return None;
    }
    unshift(st, prop, 1)
}

/// The decider that computes a comparison of numbers, `goal`: `Nat.le`,
/// `Int.le`, `Int.lt`, and `=` on `Nat` and `Int`.
pub(super) fn of(st: &mut Store, goal: Tm) -> Option<Decider> {
    let (name, [x, y]) = if let Some([ty, x, y]) = eq_parts(st, goal) {
        let name = match mk::as_const(st, ty)? {
            "Nat" => "Nat.beq",
            "Int" => "Int.beq",
            _ => return None,
        };
        (name, [x, y])
    } else {
        let (head, _, args) = spine(st, goal)?;
        let name = match head {
            "Nat.le" => "Nat.ble",
            "Int.le" => "Int.ble",
            "Int.lt" => "Int.blt",
            _ => return None,
        };
        (name, args[..].try_into().ok()?)
    };
    let d = konst(st, name);
    Some(Decider(tm!(st, [d x y])))
}

#[cfg(test)]
mod tests {
    use super::super::search::{check, has_type};
    use super::super::trees::prop;
    use super::*;
    use c::TmTree;
    use c::tree::{app, apps, bool_ty, bound, eq, id, var};
    use std::sync::Arc;

    fn named(name: &str) -> TmTree {
        c::tree::c(name, &[])
    }

    fn bool_const(value: bool) -> TmTree {
        named(if value { "Bool.true" } else { "Bool.false" })
    }

    fn arrow(domain: TmTree, body: TmTree) -> TmTree {
        TmTree::Pi {
            domain: Arc::new(domain),
            body: Arc::new(body),
        }
    }

    fn lam(domain: TmTree, body: TmTree) -> TmTree {
        TmTree::Lam {
            domain: Arc::new(domain),
            body: Arc::new(body),
        }
    }

    fn is(d: TmTree, value: bool) -> TmTree {
        eq(bool_ty(), d, bool_const(value))
    }

    /// `test::small(n, h)`, for `h : 1 <= n`, says `n <= 9`, and
    /// `test::small::decide` decides it. `test::calls` is another name of
    /// the decider, with no lemma of its own.
    fn program() -> c::Program {
        let one = c::tree::nat(1);
        let nine = c::tree::nat(9);
        let positive = |n: u32| apps(named("Nat.le"), [one.clone(), bound(n)]);
        // under `n` and `h`, and under the premise too
        let small = |n: u32| apps(named("test::small"), [bound(n), bound(n - 1)]);
        let decide = |n: u32| apps(named("test::small::decide"), [bound(n), bound(n - 1)]);
        let given = |ty: TmTree| arrow(named("Nat"), arrow(positive(0), ty));
        let fun = |body: TmTree| lam(named("Nat"), lam(positive(0), body));
        let ble = apps(named("Nat.ble"), [bound(1), nine.clone()]);
        let by = |lemma: &str| apps(named(lemma), [bound(2), nine.clone(), bound(0)]);
        let sort = TmTree::Sort { u: 0.into() };
        let not = |p: TmTree| arrow(p, named("False"));
        let definitions = [
            (
                "test::small",
                given(sort),
                fun(apps(named("Nat.le"), [bound(1), nine.clone()])),
            ),
            ("test::small::decide", given(bool_ty()), fun(ble)),
            (
                "test::calls",
                given(bool_ty()),
                fun(apps(named("test::small::decide"), [bound(1), bound(0)])),
            ),
            (
                "test::small::decide.sound",
                given(arrow(is(decide(1), true), small(2))),
                fun(lam(is(decide(1), true), by("Nat.ble.sound"))),
            ),
            (
                "test::small::decide.refute",
                given(arrow(is(decide(1), false), not(small(2)))),
                fun(lam(is(decide(1), false), by("Nat.ble.refute"))),
            ),
            (
                "test::small::decide.complete",
                given(arrow(small(1), is(decide(2), true))),
                fun(lam(small(1), by("Nat.ble.complete"))),
            ),
        ];
        let mut program = c::prelude().clone();
        for (name, ty, value) in definitions {
            let lower = |t: &TmTree| c::tree::lower_closed(t).expect("a closed term");
            program
                .definitions
                .push(proverb_core::proof_kernel::Definition {
                    level_params: 0,
                    name: name.into(),
                    r#type: lower(&ty),
                    value: lower(&value),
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
        let at = |name: &str| apps(named(name), [var("n"), var("positive")]);
        let small = at("test::small");
        let decide = at("test::small::decide");
        let not_small = arrow(small.clone(), named("False"));
        let and = |b: TmTree| apps(named("Bool.and"), [decide.clone(), b]);
        let no = |b: TmTree| app(named("Bool.not"), b);

        let [call, other, name] = [
            decide.clone(),
            at("test::calls"),
            named("test::small::decide"),
        ]
        .map(|t| id(st, &t));
        let (_, decided) = read(&k, st, call).expect("a decider");
        assert_eq!(decided, id(st, &small));
        assert!(read(&k, st, other).is_none());
        // the name alone is not the decider's answer
        assert!(read(&k, st, name).is_none());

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
                ("n".to_string(), prop(st, &named("Nat"))),
                (
                    "positive".to_string(),
                    prop(st, &apps(named("Nat.le"), [c::tree::nat(1), var("n")])),
                ),
                ("b".to_string(), prop(st, &bool_ty())),
                ("h".to_string(), prop(st, &fact)),
            ];
            let ty = prop(st, &goal);
            let proof = check(&k, st, &l, &ty, &mut None);
            assert_eq!(proof.is_some(), proved, "{fact:?} gives {goal:?}");
            if let Some(proof) = proof {
                assert!(has_type(&k, st, &l, proof, &ty));
            }
        }
    }
}
