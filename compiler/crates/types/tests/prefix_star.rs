//! A borrowed name is the borrow, and `*` its value (`refs.value`). Each
//! form that was read otherwise before is an error, whose edits give the
//! text that means the same now.

use proverb_resolve::{PackageSource, parse_all, resolve_beside};
use proverb_types::check_beside_prefix;
use proverb_types::readings::readings;

/// The program with each edit made, and how many errors it had.
fn moved(source: &str) -> (String, usize) {
    let target = proverb_target::Target::host();
    let std = proverb_resolve::StdPrefix::new(target, 0);
    let types = proverb_types::TypesPrefix::new(&std, 0);
    let sources = PackageSource::from_example(source);
    let resolved = resolve_beside(&std, sources.clone(), parse_all(&sources, 1), 1);
    assert_eq!(resolved.errors(), 0, "{}", resolved.render());
    let checked = check_beside_prefix(&types, &resolved, 1, true, target);
    let mut edits: Vec<_> = (readings(&resolved, &checked).into_iter())
        .flat_map(|r| r.edits)
        .collect();
    edits.sort_by_key(|(span, _)| (span.start, span.end));
    let mut new = source.to_string();
    for (span, text) in edits.into_iter().rev() {
        new.replace_range(span.start as usize..span.end as usize, &text);
    }
    (new, checked.errors())
}

#[test]
fn each_form_that_changes_is_found() {
    let cases = [
        // a name used as a value, also where no name is written for it
        ("fn f(x: &u32) -> u32 { x }", "fn f(x: &u32) -> u32 { *x }"),
        (
            "fn f(x: &u32) -> u64 { x as u64 }",
            "fn f(x: &u32) -> u64 { *x as u64 }",
        ),
        (
            "fn f(x: &mut u32) { x = 1; }",
            "fn f(x: &mut u32) { *x = 1; }",
        ),
        // Only a shared operand of a built-in operation is read implicitly.
        ("fn f(x: &i32) -> i32 { -x }", "fn f(x: &i32) -> i32 { -x }"),
        (
            "fn f(x: &mut bool) -> bool { !x }",
            "fn f(x: &mut bool) -> bool { !*x }",
        ),
        (
            "fn f(x: &mut u32, y: &u32) { x ^= y; }",
            "fn f(x: &mut u32, y: &u32) { *x ^= y; }",
        ),
        (
            "fn f(x: &mut u32, y: &mut u32) { *x += y; }",
            "fn f(x: &mut u32, y: &mut u32) { *x += *y; }",
        ),
        (
            "fn f(x: &mut u32, y: &u32) { *x = y; }",
            "fn f(x: &mut u32, y: &u32) { *x = *y; }",
        ),
        (
            "fn f(x: &u32) -> P { P { x } }",
            "fn f(x: &u32) -> P { P { x: *x } }",
        ),
        (
            "fn f(x: &Option<u32>) -> Option<u32> { Option::Some(x?) }",
            "fn f(x: &Option<u32>) -> Option<u32> { Option::Some((*x)?) }",
        ),
        // the result of a call
        (
            "fn f(p: &P) -> u32 { part(p) }",
            "fn f(p: &P) -> u32 { *part(p) }",
        ),
        // a dot follows a borrow by itself
        ("fn f(p: &P) -> u32 { p.x }", "fn f(p: &P) -> u32 { p.x }"),
        // `&x`, as an argument and elsewhere
        (
            "fn f(p: &P) -> &u32 { part(&p) }",
            "fn f(p: &P) -> &u32 { part(&p) }",
        ),
        (
            "fn f(x: &mut u32) { set(&mut x); }",
            "fn f(x: &mut u32) { set(x); }",
        ),
        (
            "fn f(p: &P) -> u32 { let q = &p; q.x }",
            "fn f(p: &P) -> u32 { let q = &*p; q.x }",
        ),
        // what a function returns by a borrow
        (
            "fn f(p: &P) -> &u32 { p.x }",
            "fn f(p: &P) -> &u32 { &p.x }",
        ),
        (
            "fn f(p: &mut P) -> &mut u32 { return p.x; }",
            "fn f(p: &mut P) -> &mut u32 { return &mut p.x; }",
        ),
        ("fn f(p: &P) -> &P { p }", "fn f(p: &P) -> &P { p }"),
        // logical code reads the value by the name itself
        (
            "logic fn keep(p: Nat -> Prop, h: @(p(0))) -> @(p(0)) { h }
fn f(x: &u32) -> u32 { let _h: @(x === x) = keep(|k: Nat| x === x, _); x }",
            "logic fn keep(p: Nat -> Prop, h: @(p(0))) -> @(p(0)) { h }
fn f(x: &u32) -> u32 { let _h: @(x === x) = keep(|k: Nat| x === x, _); *x }",
        ),
        // the proofs belong to the return
        (
            "fn f(x: &u32) -> (r: u32) gives(@(r === x)) { x # (_) }",
            "fn f(x: &u32) -> (r: u32) gives(@(r === x)) { *x # (_) }",
        ),
        (
            "fn f(p: &P) -> (r: &u32) gives(@(r === p.x)) { return p.x # (_); }",
            "fn f(p: &P) -> (r: &u32) gives(@(r === p.x)) { return &p.x # (_); }",
        ),
        // a name for a borrow is one too, and a pattern copies what is
        // behind a borrow
        (
            "fn f(x: &u32) -> u32 { let y: u32 = x; y }",
            "fn f(x: &u32) -> u32 { let y: u32 = *x; y }",
        ),
        (
            "fn f(x: &mut u32) -> u32 { let y: u32 = x; y }",
            "fn f(x: &mut u32) -> u32 { let y: u32 = *x; y }",
        ),
        (
            "fn f(x: &mut u32) -> u32 { let ((y)): u32 = x; y }",
            "fn f(x: &mut u32) -> u32 { let ((y)): u32 = *x; y }",
        ),
        (
            "fn f(p: &P) -> u32 { let q = p; q.x }",
            "fn f(p: &P) -> u32 { let q = p; q.x }",
        ),
        (
            "fn f(o: &O) -> u32 { match o.n { Option::Some(n) => n, Option::None => 0 } }",
            "fn f(o: &O) -> u32 { match o.n { Option::Some(n) => n, Option::None => 0 } }",
        ),
        // a tuple of borrows
        (
            "fn both(p: &mut Q) -> (&mut u32, &mut u32) { (p.x, p.y) }
fn f(p: &mut Q) { let (a, b) = &mut both(p); a = 1; *b = 2; }",
            "fn both(p: &mut Q) -> (&mut u32, &mut u32) { (&mut p.x, &mut p.y) }
fn f(p: &mut Q) { let (a, b) = both(p); *a = 1; *b = 2; }",
        ),
        // a contract reads as today
        (
            "fn f(x: &u32) -> (r: u32) gives(@(r === x)) { x }",
            "fn f(x: &u32) -> (r: u32) gives(@(r === x)) { *x }",
        ),
    ];
    let shared = "
struct P { x: u32 }
struct Q { x: u32, y: u32 }
struct O { n: Option<u32> }
fn part(p: &P) -> &u32 { &p.x }
fn set(x: &mut u32) { *x = 1; }
";
    for (was, is) in cases {
        let (new, errors) = moved(&format!("{was}{shared}"));
        assert_eq!(new, format!("{is}{shared}"));
        assert_eq!(errors == 0, was == is, "{was}");
        let (again, errors) = moved(&new);
        assert_eq!((again, errors), (new, 0), "it is refused once more");
    }
}
