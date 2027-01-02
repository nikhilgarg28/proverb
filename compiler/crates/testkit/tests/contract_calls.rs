use proverb_testkit::litmus;

fn check(source: &str, code: Option<&str>) -> String {
    let report = litmus::report(source);
    let first = report.all().next();
    let message = first.map_or_else(String::new, |e| e.rendered.clone());
    assert_eq!(first.map(|e| e.code.as_str()), code, "{source}\n{message}");
    message
}

#[test]
fn zero_needs_still_checks_positional_arity() {
    for entry in ["x", "p", "_"] {
        let source =
            format!("fn g(x: u32) {{}} fn f(x: u32) needs(p: @(x > 0)) {{ g(x) # ({entry}); }}");
        check(&source, Some("P0201"));
    }
    check("fn g(x: u32) {} fn f(x: u32) { g(x); }", None);
}

#[test]
fn named_entries_report_the_declared_needs() {
    for entries in ["wrong: p", "pos: p, pos: p", "pos: p"] {
        let source = format!(
            "fn g(x: u32) needs(pos: @(x > 0)) {{}} fn f(x: u32) needs(p: @(x > 0)) {{ g(x) # {{{entries}}}; }}"
        );
        let message = check(&source, (entries != "pos: p").then_some("P0224"));
        if entries == "wrong: p" {
            assert!(
                message.contains("pos") && message.contains("needs"),
                "{message}"
            );
        }
    }
}

#[test]
fn a_denied_conjunct_does_not_refute_its_sibling() {
    for (facts, goal, expected) in [
        ("h: @(p), a: @(q), n: @(!q)", "!p", Some("P0312")),
        ("h: @(p && q), n: @(!q)", "!p", Some("P0312")),
        ("n: @(!q), h: @(q && p)", "!p", Some("P0312")),
        ("h: @(p && q), n: @(!q)", "p ==> r", Some("P0312")),
        ("h: @(p && q), n: @(!q)", "r", Some("P0312")),
        ("h: @(p ==> q), n: @(!q), a: @(q)", "!p", None),
        ("h: @(!(p && q)), a: @(q), b: @(p)", "!p", None),
    ] {
        check(
            &format!("logic fn f(p: Prop, q: Prop, r: Prop, {facts}) -> @({goal}) {{ _ }}"),
            expected,
        );
    }
}

#[test]
fn a_checked_copy_survives_each_arrival_at_a_join() {
    let pre = "fn g(x: u32) needs(@(x > 0)) {} fn id(x: u32) -> u32 { x }
        fn f(n: u32, m: u32, c: bool) { let mut y: u32 = 0;";
    for (a, b) in [("n", "m"), ("id(n)", "id(m)")] {
        check(
            &format!(
                "{pre} if c {{ y = {a}; if y > 0 {{}} else {{ return; }} }}
            else {{ y = {b}; if y > 0 {{}} else {{ return; }} }} g(y); }}"
            ),
            None,
        );
        check(
            &format!(
                "{pre} loop {{ y = {b}; if y > 0 {{ break; }}
            y = {a}; if y > 0 {{ break; }} }} g(y); }}"
            ),
            None,
        );
    }
    for arg in ["n", "y", "z"] {
        check(
            &format!(
                "{pre} let mut z: u32 = 0;
            if c {{ y = n; if y > 0 {{}} else {{ return; }} }}
            else {{ z = n; if z > 0 {{}} else {{ return; }} }} g({arg}); }}"
            ),
            (arg != "n").then_some("P0312"),
        );
    }
    check(
        &format!(
            "{pre} if c {{ y = n; if y > 0 {{ y = m; }} else {{ return; }} }}
        else {{ y = m; if y > 0 {{}} else {{ return; }} }} g(y); }}"
        ),
        Some("P0312"),
    );
}

#[test]
fn a_copy_can_use_a_guard_before_the_branch() {
    check(
        "fn f(n: u32, c: bool, d: bool) -> u32 {
            let mut b = c;
            if b {} else { return 1; }
            if d { b = d; }
            if b { n } else { unreachable(_) }
        }",
        None,
    );
}

#[test]
fn listed_copies_are_read_together_at_exits() {
    let verify = |body: &str, expected| {
        let pre = "fn g(x: u32) needs(@(x > 0)) {}
                   fn l(x: u32, y: u32) needs(@(x < y)) {}";
        check(&format!("{pre}\n{body}"), expected);
    };
    // two places in one fact
    verify(
        "fn two_places(n: u32, m: u32, c: bool) -> u32 {
            let mut y: u32 = 0; let mut z: u32 = 0;
            if c { y = n; z = m; if y < z { } else { return 1; } }
            else { y = m; z = n; if y < z { } else { return 1; } }
            l(y, z); n
        }",
        None,
    );
    // a join inside an arm
    verify(
        "fn nested(n: u32, m: u32, c: bool, d: bool) -> u32 {
            let mut y: u32 = 0;
            if c { if d { y = n; } else { y = m; } if y > 0 { } else { return 1; } }
            else { y = m; if y > 0 { } else { return 1; } }
            g(y); n
        }",
        None,
    );
    // the test comes before the copy and names its source
    verify(
        "fn src_then_copy(n: u32, m: u32, c: bool) -> u32 {
            let mut y: u32 = 0;
            if c { if n > 0 { } else { return 1; } y = n; }
            else { if m > 0 { } else { return 1; } y = m; }
            g(y); n
        }",
        None,
    );
    // two places that hold one value, at two exits
    verify(
        "fn loop_three(n: u32, m: u32) -> u32 {
            let mut y: u32 = 0; let mut z: u32 = 0;
            loop { y = m; z = y; if z > 0 { break; } y = n; z = y; if y > 0 { break; } }
            g(z); g(y); n
        }",
        None,
    );
    // the copy is overwritten after the test
    verify(
        "fn stale_src(n: u32, m: u32, c: bool) -> u32 {
            let mut y: u32 = 0;
            if c { y = n; if y > 0 { } else { return 1; } y = m; }
            else { y = m; if y > 0 { } else { return 1; } }
            g(y); n
        }",
        Some("P0312"),
    );
    // each arm tests another place
    verify(
        "fn other_place(n: u32, m: u32, c: bool) -> u32 {
            let mut y: u32 = 0; let mut z: u32 = 0;
            if c { y = n; if y > 0 { } else { return 1; } }
            else { z = m; if z > 0 { } else { return 1; } }
            g(y); n
        }",
        Some("P0312"),
    );
}

#[test]
fn connective_origins_distinguish_given_from_built() {
    check(
        "logic fn or_left(p: Prop, q: Prop, s: Prop, a: @(p), b: @(!p), m: @((p || q) ==> s)) -> @(q) { _ }",
        Some("P0312"),
    );
    check(
        "logic fn or_right(p: Prop, q: Prop, s: Prop, a: @(q), b: @(!q), m: @((p || q) ==> s)) -> @(p) { _ }",
        Some("P0312"),
    );
    check(
        "logic fn imp_back(p: Prop, q: Prop, s: Prop, a: @(q), b: @(!q), m: @((p ==> q) ==> s)) -> @(!p) { _ }",
        Some("P0312"),
    );
    check(
        "logic fn imp_on(p: Prop, q: Prop, s: Prop, a: @(p), b: @(!p), m: @((p ==> q) ==> s)) -> @(q) { _ }",
        Some("P0312"),
    );
    check(
        "logic fn iff(p: Prop, q: Prop, s: Prop, a: @(q), b: @(!q), c: @(p), m: @((p <==> q) ==> s)) -> @(!p) { _ }",
        Some("P0312"),
    );
    check(
        "logic fn or_denied(p: Prop, q: Prop, s: Prop, a: @(q), b: @(!q), m: @((!p || !q) ==> s)) -> @(!p) { _ }",
        Some("P0312"),
    );
    check(
        "logic fn given_or(p: Prop, q: Prop, h: @(p || q), b: @(!p)) -> @(q) { _ }",
        None,
    );
    check(
        "logic fn given_imp(p: Prop, q: Prop, h: @(p ==> q), b: @(!q)) -> @(!p) { _ }",
        None,
    );
    check(
        "logic fn build_or(p: Prop, q: Prop, s: Prop, a: @(p), m: @((p || q) ==> s)) -> @(s) { _ }",
        None,
    );
    check(
        "logic fn build_imp(p: Prop, q: Prop, s: Prop, a: @(q), m: @((p ==> q) ==> s)) -> @(s) { _ }",
        None,
    );
    check(
        "logic fn late(p: Prop, q: Prop, s: Prop, a: @(p), b: @(!p), m: @((p || q) ==> s), h: @(p || q)) -> @(q) { _ }",
        None,
    );
    check(
        "logic fn late_imp(p: Prop, q: Prop, s: Prop, a: @(q), b: @(!q), m: @((p ==> q) ==> s), h: @(p ==> q)) -> @(!p) { _ }",
        None,
    );
    check(
        "logic fn lc2(p: Prop, q: Prop, t: Prop, a: @(p), b: @(!p), h: @(t ==> (p || q)), u: @(t)) -> @(q) { _ }",
        None,
    );
    check(
        "logic fn eq_two(p: Prop, q: Prop, t: Prop, a: @(p), b: @(!p), r: Prop, e: @(r === (p || q)), d: @(r === (p || t))) -> @(t) { _ }",
        Some("P0312"),
    );
    check(
        "logic fn other(p: Prop, q: Prop, u: Prop, w: Prop, a: @(p), e: @((p || q) === (u || w)), n: @(!u)) -> @(w) { _ }",
        None,
    );
    check(
        "logic fn unrelated(p: Prop, q: Prop, r: Prop, h: @(p), n: @(!p), o: @(q || r), m: @(!q)) -> @(r) { _ }",
        None,
    );
    check(
        "logic fn missing_denial(p: Prop, q: Prop, r: Prop, h: @(p), n: @(!p), o: @(q || r)) -> @(r) { _ }",
        Some("P0312"),
    );
}
