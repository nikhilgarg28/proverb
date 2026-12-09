//! Elaboration's search for the proof of a hole (`elab.hole`). The checker
//! asks it at each hole and checks what it returns where the hole stands,
//! so the search proposes terms and never decides validity itself.
//!
//! Two procedures, in order:
//!
//! * facts: the newest fact in scope whose type converts to the goal;
//! * compute: a goal with no free variable that a decider of the prelude
//!   covers is proved by its reflection lemma applied to `Eq.refl true`
//!   (`Nat.ble.sound a b rfl : Nat.le a b`), so the kernel decides it by
//!   computing once, when it checks the term. A goal that is closed and
//!   false gets such a term too: nothing else could prove it, and the
//!   checker rejects it.

use proverb_core::chapter13 as c;
use proverb_core::chapter13::kernel::apps;

pub struct FactSearch;

impl c::check::Search for FactSearch {
    fn solve(
        &self,
        k: &c::kernel::Kernel<'_>,
        l: &[(String, c::LogicalTy)],
        a: &c::LogicalTy,
    ) -> Option<c::Tm> {
        let fact = l
            .iter()
            .rev()
            .find(|(_, b)| matches!(b, c::LogicalTy::Ty { .. }) && k.conv(l, b, a))
            .map(|(x, _)| c::Tm::Var { x: x.clone() });
        fact.or_else(|| match a {
            c::LogicalTy::Ty { r#type } if closed(r#type) => compute(r#type),
            _ => None,
        })
    }
}

/// No local and no hole: the goal's truth does not depend on the run.
fn closed(t: &c::Tm) -> bool {
    !t.any_var(&|_| true) && t.holes().is_empty()
}

fn konst(name: &str) -> c::Tm {
    c::kernel::c(name, &[])
}

/// `Eq.refl.{1} Bool true`, the certificate that a decider returned `true`.
fn decided() -> c::Tm {
    apps(
        c::kernel::c("Eq.refl", &[1]),
        [c::kernel::bool_ty(), konst("Bool.true")],
    )
}

/// The head constant of `t` and its arguments.
fn spine(t: &c::Tm) -> Option<(&str, &[u32], Vec<&c::Tm>)> {
    let mut args = Vec::new();
    let mut f = t;
    while let c::Tm::App { f: g, a } = f {
        args.push(&**a);
        f = g;
    }
    args.reverse();
    match f {
        c::Tm::Const { name, levels } => Some((name, levels, args)),
        _ => None,
    }
}

/// A proof of the closed proposition `goal` by its deciders, when the
/// prelude has one for its form: `True`, `And`, `Nat.le`, `Int.le`,
/// `Int.lt`, and `=` on `Nat` and `Int`.
fn compute(goal: &c::Tm) -> Option<c::Tm> {
    let (head, levels, args) = spine(goal)?;
    let lemma = |name: &str, x: &c::Tm, y: &c::Tm| {
        Some(apps(konst(name), [x.clone(), y.clone(), decided()]))
    };
    match (head, args.as_slice()) {
        ("True", []) => Some(konst("True.intro")),
        ("And", [p, q]) => Some(apps(
            konst("And.intro"),
            [(*p).clone(), (*q).clone(), compute(p)?, compute(q)?],
        )),
        ("Nat.le", [x, y]) => lemma("Nat.ble.sound", x, y),
        ("Int.le", [x, y]) => lemma("Int.ble.sound", x, y),
        ("Int.lt", [x, y]) => lemma("Int.blt.sound", x, y),
        ("Eq", [ty, x, y]) if levels == [1] => match spine(ty)? {
            ("Nat", _, a) if a.is_empty() => lemma("Nat.beq.sound", x, y),
            ("Int", _, a) if a.is_empty() => lemma("Int.beq.sound", x, y),
            _ => None,
        },
        _ => None,
    }
}
