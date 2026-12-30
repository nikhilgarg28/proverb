//! What the table proves, and that it forgets what left the scope. Each proof
//! is checked by the kernel before `prove` returns it.

use super::prove;
use crate::from_typed::readings::Entry;
use crate::from_typed::trees::{bool_const, prop};
use proverb_core::chapter13 as c;
use proverb_core::chapter13::TmTree as T;
use proverb_core::chapter13::tree::{
    and_prop, app, apps, bound, c as konst, eq, id, nat, nat_le, not_prop, or_prop, pi, var,
};
use proverb_store::terms::Store;

fn nats() -> T {
    konst("Nat", &[])
}

fn is(a: T, b: T) -> T {
    eq(nats(), a, b)
}

fn f(a: T) -> T {
    app(var("f"), a)
}

/// The scope that every test starts from: numbers, a function on them, a
/// predicate of them, two propositions and a `bool`.
fn start(st: &mut Store) -> Vec<Entry> {
    let sort = || T::Sort { u: 0 };
    [
        ("x", nats()),
        ("y", nats()),
        ("z", nats()),
        ("f", pi(nats(), nats())),
        ("p", pi(nats(), sort())),
        ("a", sort()),
        ("b", sort()),
        ("d", konst("Bool", &[])),
    ]
    .into_iter()
    .map(|(x, t)| (x.to_owned(), prop(st, &t)))
    .collect()
}

/// Whether the table proves `goal` from `facts`.
fn proves(k: &c::kernel::Kernel<'_>, st: &mut Store, facts: &[T], goal: &T) -> bool {
    let mut l = start(st);
    for (i, t) in facts.iter().enumerate() {
        l.push((format!("h{i}"), prop(st, t)));
    }
    let goal = id(st, goal);
    prove(k, st, &l, goal).is_some()
}

fn check(facts: &[T], goal: T, right: bool) {
    let st = &mut c::new_store();
    let k = c::kernel::Kernel::new(st, c::prelude());
    assert_eq!(proves(&k, st, facts, &goal), right, "{goal:?}");
}

/// `if d { yes } else { no }`
fn cond(yes: T, no: T) -> T {
    let motive = c::tree::lam(konst("Bool", &[]), nats());
    apps(konst("Bool.rec", &[1]), [motive, no, yes, var("d")])
}

fn d_is(value: bool) -> T {
    eq(konst("Bool", &[]), var("d"), bool_const(value))
}

#[test]
fn equal_arguments_give_equal_calls() {
    let (x, y, z) = (|| var("x"), || var("y"), || var("z"));
    check(
        &[is(x(), y()), is(z(), y())],
        is(f(f(x())), f(f(z()))),
        true,
    );
    check(&[is(x(), y())], is(f(x()), f(z())), false);
    // `f(x) = f(y)` says nothing of `x` and `y`
    check(&[is(f(x()), f(y()))], is(x(), y()), false);
}

#[test]
fn a_predicate_holds_of_what_is_equal() {
    let p = |a| app(var("p"), a);
    let same = || is(f(var("x")), var("y"));
    check(&[p(f(var("x"))), same()], p(var("y")), true);
    check(
        &[not_prop(p(var("y"))), same()],
        not_prop(p(f(var("x")))),
        true,
    );
    check(&[p(var("x"))], p(var("y")), false);
}

#[test]
fn constructors_are_equal_at_equal_fields_only() {
    let next = |a| app(konst("Nat.succ", &[]), a);
    check(
        &[is(next(var("x")), next(var("y")))],
        is(f(var("x")), f(var("y"))),
        true,
    );
    check(
        &[is(var("x"), nat(1)), is(var("x"), nat(2))],
        var("a"),
        true,
    );
}

#[test]
fn an_if_is_its_case_at_a_known_value() {
    let goal = |b| is(f(cond(var("x"), var("y"))), f(var(b)));
    check(&[d_is(true)], goal("x"), true);
    check(&[d_is(false)], goal("y"), true);
    check(&[d_is(true)], goal("y"), false);
    check(&[], goal("x"), false);
    // nothing fixes `d`: a goal by cases on it is proved in each
    let sort = c::tree::lam(konst("Bool", &[]), T::Sort { u: 0 });
    let by_d = |yes, no| apps(konst("Bool.rec", &[1]), [sort.clone(), no, yes, var("d")]);
    check(&[], by_d(d_is(true), d_is(false)), true);
    check(&[], by_d(d_is(true), d_is(true)), false);
}

#[test]
fn propositions_follow_from_others() {
    let (a, b) = (|| var("a"), || var("b"));
    check(&[pi(a(), b()), a()], b(), true);
    check(&[pi(a(), b()), b()], a(), false);
    check(&[pi(a(), b()), not_prop(b())], not_prop(a()), true);
    check(&[or_prop(a(), b()), not_prop(a())], b(), true);
    check(&[or_prop(a(), b())], a(), false);
    check(&[not_prop(and_prop(a(), b())), a()], not_prop(b()), true);
    check(&[a(), b()], and_prop(b(), a()), true);
}

/// `f(x) <= f(z)` from `x = y` and `f(y) + 1 <= f(z)`.
#[test]
fn arithmetic_reads_equal_terms_as_one() {
    let more = |a| c::tree::nat_op("Nat.add", a, nat(1));
    let facts = [
        is(var("x"), var("y")),
        nat_le(more(f(var("y"))), f(var("z"))),
    ];
    check(&facts, nat_le(f(var("x")), f(var("z"))), true);
    check(&facts, nat_le(f(var("z")), f(var("x"))), false);
}

/// A goal in a scope that holds `a` and `!a` is not proved, but for `False`
/// (`logic.unreachable.logic`).
#[test]
fn a_scope_that_cannot_be_proves_false_only() {
    let facts = [var("a"), not_prop(var("a"))];
    check(&facts, konst("False", &[]), true);
    check(&facts, var("b"), false);
    // a goal that supposes it holds of nothing
    check(&facts[1..], pi(var("a"), var("b")), true);
}

/// What the table says of a scope does not depend on the scopes before it.
#[test]
fn a_scope_is_read_as_if_it_were_the_first() {
    let st = &mut c::new_store();
    let kept = c::kernel::Kernel::new(st, c::prelude());
    let facts = [
        is(var("x"), var("y")),
        d_is(true),
        is(f(var("y")), var("z")),
        pi(var("a"), var("b")),
        var("a"),
        d_is(false),
        not_prop(var("b")),
    ];
    let goals = [
        is(f(var("x")), var("z")),
        is(f(cond(var("x"), var("z"))), f(var("y"))),
        var("b"),
        konst("False", &[]),
        pi(is(var("y"), var("z")), is(f(var("x")), var("x"))),
        pi(nats(), is(bound(0), bound(0))),
    ];
    // every choice of the facts, each after another that shares some
    for step in 0..1 << facts.len() {
        let chosen = step ^ (step >> 1);
        let some: Vec<T> = (facts.iter().enumerate())
            .filter(|(i, _)| chosen >> i & 1 == 1)
            .map(|(_, t)| t.clone())
            .collect();
        let new = c::kernel::Kernel::new(st, c::prelude());
        for goal in &goals {
            let first = proves(&new, st, &some, goal);
            assert_eq!(proves(&kept, st, &some, goal), first, "{chosen:b} {goal:?}");
        }
    }
}
