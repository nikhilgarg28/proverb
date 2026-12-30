//! Scopes a program declares itself (`ops.using`): what a wrong one, or a
//! wrong use of one, is rejected for. The programs start from the ones
//! `source-runs/user-scope-*.prvb` runs.
use proverb_testkit::litmus;

const KEYS: &str = include_str!("source-runs/user-scope-keys.prvb");
const TUPLES: &str = include_str!("source-runs/user-scope-tuples.prvb");

/// `source` with `item` before its `main`.
fn with(source: &str, item: &str) -> String {
    let (before, main) = source.split_once("fn main()").expect("a main");
    format!("{before}{item}\nfn main(){main}")
}

fn edited(source: &str, from: &str, to: &str) -> String {
    assert!(source.contains(from), "no `{from}`");
    source.replacen(from, to, 1)
}

fn accepted(source: &str) {
    if let Some(error) = litmus::report(source).all().next() {
        panic!("{}", error.rendered);
    }
}

fn rejected(source: &str, code: &str) {
    let report = litmus::report(source);
    let error = report
        .all()
        .next()
        .unwrap_or_else(|| panic!("accepted, not {code}:\n{source}"));
    assert_eq!(error.code, code, "{}", error.rendered);
}

/// What an implementation gives and takes is checked against the trait.
#[test]
fn an_implementation_keeps_the_promises_of_its_trait() {
    for (from, to, code) in [
        // the fact about what is inside is false
        ("(0, self.v) # (pass, _)", "(0, 7u32) # (pass, _)", "P0312"),
        // the permission is at another key than the one returned
        ("let pass: Pass<0>", "let pass: Pass<1>", "P0224"),
        // the permission taken back is left over
        ("{ let Pass { _s } = pass; }", "{ }", "P0311"),
    ] {
        rejected(&edited(TUPLES, from, to), code);
    }
}

/// The name of a block's key is that key where an argument names it too.
#[test]
fn a_call_may_name_the_key_of_its_block() {
    accepted(&with(
        KEYS,
        "fn f(l: &Lock) -> u32 { using<t> l as x { read<t>(&x) } }",
    ));
    accepted(
        "use std::lifetime::{Alive, Lend, Lifetime, Ref};
         fn read<k: Lifetime>(r: &Ref<k, u32>) -> u32 needs(_a: &Alive<k>) { r.get() }
         fn f(n: &u32) -> u32 { using<k> n.lend() as r { read<k>(&r) } }",
    );
}

/// A key may be any term, not only a name or a numeral.
#[test]
fn a_computed_key_is_itself() {
    let view = "pub struct View<k: Nat> { v: u32 }
        pub struct Pair<k: (Nat, Nat)> { v: u32 }
        logic fn next(n: Nat) -> Nat { n + 1 }\n";
    for f in [
        "fn f() -> (k: Nat, x: View<k>) { (0 + 1, View { v: 1u32 }) }",
        "fn f() -> (k: Nat, x: View<k>) { (next(0), View { v: 1u32 }) }",
        "fn f() -> (k: (Nat, Nat), x: Pair<k>) { ((0, 1), Pair { v: 1u32 }) }",
    ] {
        accepted(&format!("{view}{f}"));
    }
    rejected(
        &format!(
            "{view}fn f() -> (k: Nat, x: View<k>) {{ let x: View<0> = View {{ v: 1u32 }}; (0 + 1, x) }}"
        ),
        "P0200",
    );
}

/// What entering gives stays with its block and its key.
#[test]
fn a_block_keeps_its_key_and_its_permission() {
    for (item, code) in [
        (
            "fn eat<t: Turn>() needs(pass: Pass<t>) { let Pass { _s } = pass; }
             fn f(l: &Lock) -> u32 { using<t> l as x { eat<t>(); 1u32 } }",
            "P0316",
        ),
        (
            "fn f(l: &Lock, m: &Lock) -> u32 {
                using<s> l as x { using<t> m as y { read<t>(&x) } }
            }",
            "P0200",
        ),
        (
            "fn f(l: &Lock) -> u32 { let y; using l as x { y = x; } 1u32 }",
            "P0234",
        ),
        (
            "fn f(l: &Lock) -> u32 { let v = using l as x { x }; v.v }",
            "P0234",
        ),
        (
            "fn f(l: &Lock) -> (t: Turn, x: View<t>) gives(Pass<t>) { using<t> l as x { (t, x) } }",
            "P0224",
        ),
    ] {
        rejected(&with(KEYS, item), code);
    }
}

/// A value may leave as a dependent tuple with the key it names: its type
/// says only that there is one, and what is held at it stays behind.
#[test]
fn a_key_leaves_its_block_only_as_a_part_of_a_result() {
    let result = "fn f(l: &Lock) -> (t: Turn, x: View<t>)";
    for body in [
        "{ using<t> l as x { (t, x) } }",
        "{ using<t> l as x { return (t, x); } }",
    ] {
        accepted(&with(KEYS, &format!("{result} {body}")));
    }
    accepted(
        "use std::lifetime::{Lifetime, Ref};
         fn rename<k: Lifetime>(r: Ref<k, u32>) -> (j: Lifetime, x: Ref<j, u32>) { (k, r) }
         fn out(n: &u32) -> (j: Lifetime, x: Ref<j, u32>) { using n.lend() as r { rename(r) } }",
    );
    // without `Alive`, what left reads nothing
    rejected(
        "use std::lifetime::{Lifetime, Ref};
         fn out(n: &u32) -> (j: Lifetime, x: Ref<j, u32>) { using<k> n.lend() as r { (k, r) } }
         fn read(n: &u32) -> u32 { let (j, r) = out(&n); r.get() }",
        "P0224",
    );
}

/// A block may use its permission up, and holds one of that type again
/// wherever it is left (RFC 0109).
#[test]
fn a_block_holds_its_permission_again_at_every_exit() {
    let helpers = "fn eat<t: Turn>(go: bool) -> bool needs(p: Pass<t>) { let Pass { _s } = p; go }
        fn issue<t: Turn>() gives(Pass<t>) { let p: Pass<t> = Pass { _s: () }; () # (p) }
        fn relay<t: Turn>(go: bool) -> bool needs(p: Pass<t>) gives(Pass<t>) { go # (p) }\n";
    let program = |item: &str| with(KEYS, &format!("{helpers}{item}"));
    for body in [
        // the same one back, another one, and one under a name
        "let _ = relay<t>(go); read<t>(&x)",
        "let _ = eat<t>(go); issue<t>(); read<t>(&x)",
        "let _ = eat<t>(go); let () # p = issue<t>(); x.v",
        // on each path of a join, and on each turn of a loop
        "if eat<t>(go) { issue<t>(); } else { issue<t>(); } read<t>(&x)",
        "while relay<t>(go) {} read<t>(&x)",
        // an early exit with it in hand
        "if relay<t>(go) { return 1u32; } let _ = eat<t>(go); issue<t>(); x.v",
    ] {
        accepted(&program(&format!(
            "fn f(l: &Lock, go: bool) -> u32 {{ using<t> l as x {{ {body} }} }}"
        )));
    }
    for (body, code) in [
        (
            "let _ = eat<t>(go); if go { return 1u32; } issue<t>(); x.v",
            "P0316",
        ),
        ("while go { let _ = eat<t>(go); break; } x.v", "P0311"),
        ("if go { let _ = eat<t>(go); } x.v", "P0311"),
        (
            "let _ = eat<t>(go); let u = Turn { n: 1 }; issue<u>(); x.v",
            "P0316",
        ),
        // what was used up is not there to be read with
        (
            "let _ = eat<t>(go); let v = read<t>(&x); issue<t>(); v",
            "P0224",
        ),
    ] {
        rejected(
            &program(&format!(
                "fn f(l: &Lock, go: bool) -> u32 {{ using<t> l as x {{ {body} }} }}"
            )),
            code,
        );
    }
    // leaving through `?`
    rejected(
        &program(
            "fn f(l: &Lock, v: Option<u32>) -> Option<u32> {
                using<t> l as _x { let _ = eat<t>(true); let n = v?; issue<t>(); Some(n) }
            }",
        ),
        "P0316",
    );
}

/// An exclusive scope has its place to itself while it is entered.
#[test]
fn an_exclusive_scope_holds_its_place() {
    for (item, code) in [
        (
            "fn f(g: &mut Gate) -> u32 { using g as a { g.v } }",
            "P0307",
        ),
        (
            "fn f(g: &mut Gate) -> u32 { using g as a { using g as b { b } } }",
            "P0307",
        ),
        (
            "fn f(g: &mut Gate) -> u32 { using (g, g) as (_a, b) { b } }",
            "P0307",
        ),
        ("fn f(g: &Gate) -> u32 { using g as a { a } }", "P0210"),
        // `exit` may write it, so nothing known of it outlives the block
        (
            "fn f(g: &mut Gate) -> u32 {
                let n = g.v; using g as _a { } let m = g.v; prove!(m === n); 1u32
            }",
            "P0312",
        ),
    ] {
        rejected(&with(TUPLES, item), code);
    }
}

/// Only a block enters, and a tuple of scopes states each part's fact.
#[test]
fn a_tuple_of_scopes_is_its_parts() {
    for (item, code) in [
        (
            "fn f(d: &Door) -> u32 { let (_k, x) = d.enter(); x }",
            "P0229",
        ),
        (
            "fn f(d: &(Door, Door)) -> (r: u32) gives(@(r === d.0.v)) { using d as (_x, y) { y } }",
            "P0312",
        ),
        (
            "fn f(d: &(Door, Door)) -> u32 { using<(a, b, c)> d as (x, _y) { x } }",
            "P0200",
        ),
        (
            "fn f(d: &(Door, Door)) -> u32 { using<(a, b)> d as (x, _y) { needs_pass<0>(x) } }",
            "P0224",
        ),
    ] {
        rejected(&with(TUPLES, item), code);
    }
}

/// A result with a logical part has no place in a function pointer.
#[test]
fn a_function_with_a_logical_result_has_no_pointer() {
    rejected(
        "struct Tag<n: Nat> { v: u32 }
         fn f(a: u32) -> (n: Nat, s: Tag<n>) { (3, Tag { v: a }) }
         fn g() { let p: fn(u32) -> (Nat, u32) = f; }",
        "P0226",
    );
}

/// An implementation's index keeps its name apart from the one its trait's
/// member binds: a permission at one key is not one at another.
#[test]
fn an_implementation_index_is_not_the_members() {
    rejected(
        "use std::perm::Fungible;
         use std::marker::Phantom;
         #[derive(Phantom, !Discard)] struct Pass<k: Nat> { _s: () }
         impl<k: Nat> Fungible for Pass<k> {
             fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b)) { _ }
         }
         struct Foo<n: Nat> { v: u32 }
         trait Tr { type H: ?Discard + Fungible; fn conv<n: Nat>() needs(Pass<n>) gives(Self::H); }
         impl<n: Nat> Tr for Foo<n> {
             type H = Pass<n>;
             fn conv<m: Nat>() needs(h: Pass<m>) gives(Pass<m>) { () # (h) }
         }",
        "P0200",
    );
}

/// A value whose type names a block's key stays in the block, whichever way
/// it would leave and however the type names the key.
#[test]
fn what_names_a_key_stays_in_its_block() {
    let view = "struct V<k: Nat> { v: u32 }
        fn mk<k: Nat>(x: u32) -> V<k> { V { v: x } }";
    for item in [
        "fn f(l: &Lock) -> u32 { let y = loop { using l as x { break x; } }; y.v }",
        "fn f(l: &Lock) -> u32 { let y = loop { using<t> l as x { break (t, x); } }; y.1.v }",
        "fn f(l: &Lock) -> u32 { let y = using<t> l as _x { mk<{t.n}>(1u32) }; y.v }",
        "fn f(l: &Lock) { let p; using<t> l as _x { p = mk<{t.n}>(1u32); } let _q = p; }",
    ] {
        rejected(&with(KEYS, &format!("{view}\n{item}")), "P0234");
    }
    // a `break` out of a loop inside the block leaves nothing
    accepted(&with(
        KEYS,
        "fn f(l: &Lock) -> u32 { using l as x { let y = loop { break x; }; y.v } }",
    ));
}

/// A part of a result is at the key returned beside it.
#[test]
fn a_result_is_at_the_key_it_returns() {
    accepted(&with(
        KEYS,
        "fn f<S: Scope>(l: &S) -> (k: S::Key, x: S::Inside<{k}>) needs(&S::Needs, &mut S::NeedsMut, &mut S::Holds) { using<j> l as x { (j, x) } }",
    ));
    rejected(
        &with(
            KEYS,
            "fn f(l: &Lock) -> (t: Turn, x: View<t>) { using l as x { (Turn { n: 3 }, x) } }",
        ),
        "P0200",
    );
    rejected(
        "struct Sized<n: Nat> { v: u32 }
         fn two(v: u32) -> (n: Nat, s: Sized<n>) { (2, Sized { v: v }) }
         fn f() { let mut w = two(1u32); let z = two(2u32); w.1 = z.1; }",
        "P0200",
    );
}

#[test]
fn hiding_a_reference_does_not_hide_its_key() {
    let prelude = "
        use std::lifetime::{Lifetime, Ref};
        trait Peek {}
        impl Peek for u32 {}
        impl<k: Lifetime> Peek for Ref<k, u32> {}
        fn hide<T: Peek>(t: T) -> Some<|S: Peek| -> S> { t }
    ";
    for body in [
        "let m = using t.lend() as r { hide(r) };",
        "let m = using t.lend() as r { let y: Some<|S: Peek| -> S> = r; y };",
        "let m = using<k> t.lend() as r { let y: Any<|S: Peek| -> Ref<k, S>> = Any(r); y };",
        "let m; using t.lend() as r { m = hide(r); }",
        "let m = loop { using t.lend() as r { break hide(r); } };",
    ] {
        rejected(&format!("{prelude} fn f(t: &u32) {{ {body} }}"), "P0234");
    }
    accepted(&format!(
        "{prelude} fn f(t: &u32) {{ let m = using t.lend() as r {{ let x = hide(r); hide(1u32) }}; }}"
    ));
}
