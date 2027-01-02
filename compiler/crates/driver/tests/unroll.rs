//! RFC 0256 through source elaboration, proof checking and rendered P0312s.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

fn run(source: &str, accept: bool) -> String {
    let w = Workspace::new();
    w.write("range.prvb", source);
    let out = w.run(&["check", "--threads", "1", "range.prvb"]);
    let shown = String::from_utf8_lossy(&out.stderr).to_string();
    assert_eq!(
        out.status.code(),
        Some(i32::from(!accept)),
        "{source}\n{shown}"
    );
    shown
}

fn check(source: &str, accept: bool) -> String {
    let shown = run(source, accept);
    if !accept {
        assert!(shown.contains("error[P0312]"), "{shown}");
    }
    shown
}

macro_rules! litmus {
    ($file:literal) => {
        include_str!(concat!("../../../../litmus/logic-unroll/", $file, ".prvb"))
    };
}

#[test]
fn ranges() {
    for source in [
        litmus!("facts.accept"),
        litmus!("lower-bound.accept"),
        litmus!("empty.accept"),
        litmus!("nested.accept"),
        r#"use std::proof::Goal;
fn tail(t: [u32; 4]) needs(@(t[2] < 100), @(t[3] < 100)) {
    let both: @(forall |i: usize| 4 > i && i >= 1 + 1 ==> t[i] < 100) = prove!(_) by |g: Goal| g.unroll();
    let apart: @(forall |i: Nat| i < 2 + 2 ==> 2 <= i ==> t[i] < 100) = prove!(_) by unroll;
}"#,
        r#"logic fn signed(p: Int -> Prop, a: @(p(-1)), b: @(p(0)), c: @(p(1))) -> @(forall |i: Int| -1 <= i && i < 2 ==> p(i)) {
    prove!(_) by unroll
}"#,
        r#"logic fn empty(p: Int -> Prop) -> @(forall |i: Int| 0 <= i ==> i < -1 ==> p(i)) {
    prove!(_) by unroll
}"#,
        r#"logic fn extra(p: Nat -> Prop) -> @(forall |i: Nat| 1 <= i ==> i < 3 ==> p(i) ==> p(i)) {
    prove!(_) by unroll
}"#,
        r#"logic fn many(p: Prop, h: @(p)) -> @(forall |i: Nat| i < 1024 ==> i === i && p) {
    prove!(_) by unroll
}"#,
    ] {
        check(source, true);
    }
}

#[test]
fn updated_array_shows_the_index_without_the_update_history() {
    let source = r#"fn need(a: [u32; 3]) needs(@(forall |i: Nat| i < 3 ==> a[i] < 2)) {}
fn test() {
    let mut a: [u32; 3] = [1, 2, 3];
    a[0] = 1;
    need(a) # (prove!(_) by unroll);
}"#;
    let shown = check(source, false);
    assert!(
        shown.contains("`check` could not prove `_[1] < 2`"),
        "{shown}"
    );
    assert!(!shown.contains("List::"), "{shown}");
}

#[test]
fn failed_slot_test_shows_the_missing_element() {
    let source = r#"use std::heap::Slot;
fn need(a: [Slot<u32>; 3])
    needs(@(forall |i: Nat| i < 3 ==> matches!(snap!(a)[i], Slot::Init(_)))) {}
fn test(a: [Slot<u32>; 3])
    needs(@(matches!(snap!(a)[0], Slot::Init(_))), @(matches!(snap!(a)[2], Slot::Init(_)))) {
    need(a) # (prove!(_) by unroll);
}"#;
    let shown = check(source, false);
    assert!(
        shown.contains("`check` could not prove `matches!(a[1], Slot::Init(_))`"),
        "{shown}"
    );
    let empty = source.replacen("Slot::Init(_)", "Slot::Uninit", 1);
    let shown = check(&empty, false);
    assert!(
        shown.contains("`check` could not prove `matches!(a[0], Slot::Uninit)`"),
        "{shown}"
    );
    // Knowing that slot 0 is filled says nothing about its payload.
    let guarded = source.replacen("Slot::Init(_)", "Slot::Init(v) if v === 7", 1);
    let shown = check(&guarded, false);
    assert!(
        shown.contains("`check` could not prove `match a[0] { .. }`"),
        "{shown}"
    );
}

#[test]
fn first_unproved_case() {
    let shown = check(litmus!("facts.reject"), false);
    for phrase in [
        "`check` could not prove `t[1] < 100`",
        "t[0] < 100",
        "t[2] < 100",
    ] {
        assert!(shown.contains(phrase), "{shown}");
    }
    let shown = check(litmus!("nested.reject"), false);
    assert!(shown.contains("`check` could not prove `forall"), "{shown}");
    let shown = check(litmus!("parameter.reject"), false);
    assert!(
        shown.contains("`unroll` could not prove `forall"),
        "{shown}"
    );
}

#[test]
fn suggests_only_on_known_ranges() {
    let shown = check(litmus!("hole.reject"), false);
    assert!(shown.contains("write `prove!(_) by unroll`"), "{shown}");
    let shadow = format!("fn unroll() {{}}\n{}", litmus!("hole.reject"));
    let shown = check(&shadow, false);
    assert!(
        shown.contains("write `prove!(_) by std::proof::unroll`"),
        "{shown}"
    );
    let shown = check(
        "fn need(t: [u32; 3]) needs(@(forall |i: Nat| i < 3 ==> t[i] < 100)) {}\nfn caller(t: [u32; 3]) { need(t); }",
        false,
    );
    assert!(
        shown.contains("write `need(t) # (prove!(_) by unroll)`"),
        "{shown}"
    );
    let unknown = litmus!("parameter.reject").replace("prove!(_) by unroll", "_");
    let shown = check(&unknown, false);
    let help = shown.lines().find(|s| s.starts_with("help:")).unwrap();
    assert!(!help.contains("unroll"), "{shown}");
    let wrong = litmus!("hole.reject").replace("i < 3", "i <= 2");
    let shown = check(&wrong, false);
    let help = shown.lines().find(|s| s.starts_with("help:")).unwrap();
    assert!(!help.contains("unroll"), "{shown}");
}

#[test]
fn unroll_is_explicit_and_bounded() {
    let ordinary = format!(
        "use std::proof::Goal;\n{}",
        litmus!("facts.accept").replace("by unroll", "by |g: Goal| g.check()")
    );
    let shown = check(&ordinary, false);
    assert!(shown.contains("`check` could not prove `forall"), "{shown}");
    for bounds in ["0 < i && i < 3", "i <= 3"] {
        let wrong = format!(
            "logic fn wrong() -> @(forall |i: Nat| {bounds} ==> i === i) {{ prove!(_) by unroll }}"
        );
        let shown = check(&wrong, false);
        assert!(
            shown.contains("`unroll` could not prove `forall"),
            "{shown}"
        );
    }
    let signed = "logic fn signed(p: Int -> Prop, h: @(p(-2))) -> @(forall |i: Int| i < 2 ==> -2 <= i ==> p(i)) { prove!(_) by unroll }";
    let shown = check(signed, false);
    assert!(shown.contains("`check` could not prove `p(-1)`"), "{shown}");
    let huge = "logic fn many() -> @(forall |i: Nat| i < 1000000000000 ==> i === i) { prove!(_) by unroll }";
    let shown = run(huge, false);
    assert!(
        shown.contains("error[P0328]") && shown.contains("stopped after"),
        "{shown}"
    );
}

#[test]
fn contract_position() {
    let source = r#"fn need(n: u32, t: [u32; 3]) needs(@(n < 5), @(forall |i: Nat| i < 3 ==> t[i] < 100)) {}

fn caller(n: u32, t: [u32; 3]) needs(@(n < 5), @(t[0] < 100), @(t[1] < 100), @(t[2] < 100)) {
    need(n, t);
}"#;
    let shown = check(source, false);
    let suggestion = "need(n, t) # (_, prove!(_) by unroll)";
    assert!(shown.contains(&format!("write `{suggestion}`")), "{shown}");
    check(&source.replace("need(n, t)", suggestion), true);
    let first = source
        .replace("@(n < 5), @(forall", "@(forall")
        .replace("t[i] < 100))", "t[i] < 100), @(n < 5))");
    let suggestion = "need(n, t) # (prove!(_) by unroll, _)";
    let shown = check(&first, false);
    assert!(shown.contains(&format!("write `{suggestion}`")), "{shown}");
    check(&first.replace("need(n, t)", suggestion), true);
}

#[test]
fn inline_module_shadow() {
    let source = r#"mod inner {
    fn unroll() {}

    fn small(t: [u32; 3])
        needs(@(t[0] < 100), @(t[1] < 100), @(t[2] < 100))
    {
        let each: @(forall |i: Nat| i < 3 ==> t[i] < 100) = _;
    }
}"#;
    let shown = check(source, false);
    let proof = "prove!(_) by std::proof::unroll";
    assert!(shown.contains(&format!("write `{proof}`")), "{shown}");
    check(&source.replace("= _;", &format!("= {proof};")), true);
}

#[test]
fn guarantee_at_return() {
    let source = r#"fn seven() -> u32 { 7 }

fn keep(t: [u32; 3]) -> (r: u32)
    needs(@(t[0] < 100), @(t[1] < 100), @(t[2] < 100))
    gives(@(forall |i: Nat| i < 3 ==> t[i] < 100))
{
    seven()
}"#;
    for (value, result) in [("7", "7"), ("seven()", "(seven())")] {
        let source = source.replace("    seven()", &format!("    {value}"));
        let shown = check(&source, false);
        let entries = "# (prove!(_) by unroll)";
        let hint = if value == result {
            format!("write `{entries}` after the returned value")
        } else {
            format!("return `{result} {entries}`")
        };
        assert!(shown.contains(&hint), "{shown}");
        check(
            &source.replace(&format!("    {value}"), &format!("    {result} {entries}")),
            true,
        );
    }
}

#[test]
fn permission_entries_keep_their_places() {
    let source = r#"use std::perm::Heap;
fn req(t: [u32; 3]) needs(&Heap, @(forall |k: Nat| k < 3 ==> t[k] < 7)) {}
fn caller(t: [u32; 3]) needs(&Heap, @(t[0] < 7), @(t[1] < 7), @(t[2] < 7)) { req(t); }"#;
    let last = source
        .replace("needs(&Heap, @(forall", "needs(@(forall")
        .replace("t[k] < 7))", "t[k] < 7), &Heap)");
    for (program, edit) in [
        (source, "req(t) # (_, prove!(_) by unroll)"),
        (&last, "req(t) # (prove!(_) by unroll, _)"),
    ] {
        let shown = check(program, false);
        assert!(shown.contains(&format!("write `{edit}`")), "{shown}");
        check(&program.replace("req(t);", &format!("{edit};")), true);
    }
}

#[test]
fn local_shadow_at_the_call() {
    let source = r#"fn req(t: [u32; 3]) needs(a: @(t[0] < 7), b: @(forall |k: Nat| k < 3 ==> t[k] < 7), c: @(t[2] < 7)) {}
fn caller(unroll: u32, t: [u32; 3]) needs(@(t[0] < 7), @(t[1] < 7), @(t[2] < 7)) { req(t); }"#;
    let local = source
        .replace("unroll: u32, ", "")
        .replace("req(t);", "let unroll = 0u32; req(t);");
    for program in [source, &local] {
        let shown = check(program, false);
        let edit = "req(t) # (_, prove!(_) by std::proof::unroll, _)";
        assert!(shown.contains(&format!("write `{edit}`")), "{shown}");
        check(&program.replace("req(t);", &format!("{edit};")), true);
    }
}

#[test]
fn conditional_pattern_shadow_at_the_call() {
    for (body, strategy) in [
        ("if let Some(unroll) = v { req(t); }", "std::proof::unroll"),
        (
            "while let Some(unroll) = v { req(t); break; }",
            "std::proof::unroll",
        ),
        (
            "if let Some(unroll) = v && unroll < 4 { req(t); }",
            "std::proof::unroll",
        ),
        ("if let Some(unroll) = v {} else { req(t); }", "unroll"),
        ("if let Some(n) = v { req(t); }", "unroll"),
    ] {
        let program = format!(
            r#"fn req(t: [u32; 3]) needs(@(forall |k: Nat| k < 3 ==> t[k] < 7)) {{}}
fn caller(v: Option<u32>, t: [u32; 3])
    needs(@(t[0] < 7), @(t[1] < 7), @(t[2] < 7)) {{ {body} }}"#
        );
        let shown = check(&program, false);
        let edit = format!("req(t) # (prove!(_) by {strategy})");
        assert!(
            shown.contains(&format!("write `{edit}`")),
            "{body}\n{shown}"
        );
        check(&program.replace("req(t)", &edit), true);
    }
}

#[test]
fn guarantee_after_a_sum() {
    let source = r#"fn ret(t: [u32; 3]) -> (r: u32)
    needs(@(t[0] < 7), @(t[1] < 7), @(t[2] < 7))
    gives(@(t[0] < 7), @(forall |k: Nat| k < 3 ==> t[k] < 7), @(t[2] < 7))
{ 1u32 + 2u32 }"#;
    let shown = check(source, false);
    let edit = "(1u32 + 2u32) # (_, prove!(_) by unroll, _)";
    assert!(shown.contains(&format!("return `{edit}`")), "{shown}");
    check(&source.replace("1u32 + 2u32", edit), true);
}

#[test]
fn failed_index_shows_only_source_facts() {
    let source = r#"fn test(t: [u32; 3]) needs(@(t[0] < 7), @(t[1] < 7)) {
    let all: @(forall |k: usize| 1 + 2 > k ==> t[k] < 7) = prove!(_) by unroll;
}"#;
    let shown = check(source, false);
    assert!(
        shown.contains("`check` could not prove `t[2] < 7`"),
        "{shown}"
    );
    let facts = shown
        .lines()
        .find(|line| line.contains("known here"))
        .unwrap_or_else(|| panic!("{shown}"));
    assert!(
        facts.contains("t[0] < 7") && facts.contains("t[1] < 7"),
        "{shown}"
    );
    assert!(
        !facts.contains("forall") && !shown.contains("x4"),
        "{shown}"
    );
}
