//! RFC 0223. Retaining a place defers the obligation to its ordinary exits.
#[path = "common/workspace.rs"]
mod workspace;

fn check(body: &str, expected: Option<&str>) {
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        format!(
            "#[derive(!Discard)]
struct Ticket {{ id: u32 }}
#[derive(!Discard)]
struct Pair {{ a: Ticket, b: Ticket }}
fn eat(t: Ticket) {{ let Ticket {{ id: _ }} = t; }}
{body}"
        ),
    );
    let out = w.run(&["check", "main.prvb"]);
    let errors = String::from_utf8_lossy(&out.stderr);
    match expected {
        None => assert!(out.status.success(), "{body}: {errors}"),
        Some(code) => {
            assert!(!out.status.success(), "{body}");
            assert!(errors.contains(code), "{body}: {errors}");
            for diagnostic in errors.lines().filter(|line| line.starts_with("error[")) {
                assert!(diagnostic.contains(code), "{body}: {errors}");
            }
        }
    }
}

#[test]
fn moving_a_sibling_leaves_the_other_field_available() {
    check(
        "fn f(p: Pair) { let Pair { a, .. } = p; eat(a); eat(p.b); }",
        None,
    );
    check(
        "fn f<T: ?Discard>(p: (Ticket, T)) -> T { let (a, _) = p; eat(a); p.1 }",
        None,
    );
}

#[test]
fn a_remaining_field_is_owed_on_every_exit() {
    check(
        "fn f(p: Pair) { let Pair { a, .. } = p; eat(a); }",
        Some("P0311"),
    );
    check(
        "fn f(p: Pair, c: bool) { let Pair { a, .. } = p; eat(a); if c { eat(p.b); } }",
        Some("P0305"),
    );
}

#[test]
fn a_temporary_does_not_retain_the_field() {
    check(
        "fn f(p: Pair) { let Pair { a, .. } = { p }; eat(a); }",
        Some("P0245"),
    );
}

#[test]
fn a_for_item_does_not_retain_the_field() {
    check(
        "use std::iter::Iterator;
fn f<I: Iterator<Item = Pair>>(xs: I) needs(&I::Needs, &mut I::NeedsMut) {
    for Pair { a, .. } in xs { eat(a); }
}",
        Some("P0245"),
    );
}

#[test]
fn moving_a_payload_consumes_the_other_variant_too() {
    check(
        "#[derive(!Discard)] enum E { A(Ticket), B(Ticket) }
fn f(e: E) { match e { E::A(t) => eat(t), E::B(_) => {} } }",
        Some("P0311"),
    );
}

#[test]
fn moving_a_nested_payload_loses_its_sibling() {
    check(
        "#[derive(!Discard)] enum E { A(Ticket, Ticket) }
fn f(p: (E, u32)) { match p { (E::A(t, _), _) => eat(t) } }",
        Some("P0245"),
    );
}

#[test]
fn a_nested_linear_record_opens_only_its_matched_fields() {
    check(
        "fn f(p: (Pair, Ticket)) {
    let (Pair { a, .. }, t) = p;
    eat(a); eat(t); eat(p.0.b);
}",
        None,
    );
    check(
        "fn f(p: (Pair, Ticket)) {
    let (Pair { a, .. }, t) = p;
    eat(a); eat(t);
}",
        Some("P0311"),
    );
}

#[test]
fn copying_a_field_allows_returning_the_whole_linear_record() {
    check(
        "#[derive(!Discard)] struct Envelope { n: u32, t: Ticket }
fn f(p: Envelope) -> Envelope { let Envelope { n: _n, .. } = p; p }",
        None,
    );
    check(
        "#[derive(!Discard)] struct Envelope { n: u32, t: Ticket }
fn f(p: (Envelope, u32)) -> Envelope { let (Envelope { n: _n, .. }, _) = p; p.0 }",
        None,
    );
}

#[test]
fn a_projected_record_keeps_its_unmoved_fields() {
    check(
        "fn f(p: (Pair, Ticket)) { let Pair { a, .. } = p.0; eat(a); eat((p.0).b); eat(p.1); }",
        None,
    );
    check(
        "fn f(p: (Pair, Ticket)) { let Pair { a, .. } = p.0; eat(a); eat(p.1); }",
        Some("P0311"),
    );
    // Field moves alone do not discharge Pair's enclosing obligation.
    check(
        "fn f(p: (Pair, Ticket)) { let a = (p.0).a; eat(a); eat((p.0).b); eat(p.1); }",
        Some("P0311"),
    );
}

#[test]
fn copying_a_payload_keeps_the_enum() {
    for guard in ["", " if n < 3"] {
        check(
            &format!(
                "#[derive(!Discard)] enum E {{ A(Ticket, u32), B(Ticket), C }}
fn f(e: E) -> E {{
    match e {{ E::A(_, n){guard} => {{}}, _ => {{}} }}
    e
}}"
            ),
            None,
        );
    }
}

#[test]
fn conditional_failure_keeps_the_unmatched_enum() {
    for (declaration, pattern, use_payload, finish) in [
        (
            "#[derive(!Discard)] enum E { A(u32), B }",
            "E::A(n)",
            "n",
            "match m { E::A(n) => n, E::B => 0 }",
        ),
        (
            "#[derive(!Discard)] enum E { A(Ticket), B(u32) }",
            "E::A(t)",
            "{ eat(t); 1 }",
            "match m { E::A(t) => { eat(t); 1 }, E::B(n) => n }",
        ),
    ] {
        for (fallback, expected) in [("end(m)", None), ("0", Some("P0311"))] {
            let prefix = format!(
                "{declaration}
fn end(m: E) -> u32 {{ {finish} }}"
            );
            for body in [
                format!("match m {{ {pattern} => {use_payload}, _ => {fallback} }}"),
                format!("if let {pattern} = m {{ {use_payload} }} else {{ {fallback} }}"),
                format!("let {pattern} = m else {{ return {fallback}; }}; {use_payload}"),
            ] {
                check(
                    &format!("{prefix}\nfn f(m: E) -> u32 {{ {body} }}"),
                    expected,
                );
            }
        }
    }
}

#[test]
fn conditional_failure_keeps_drop_payloads() {
    for body in [
        "if let E::A(t) = m { t.n } else { g(m) }",
        "let E::A(t) = m else { return g(m); }; t.n",
    ] {
        check(
            &format!(
                "struct R {{ n: u32 }}
impl Drop for R {{
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {{}}
}}
enum E {{ A(R), B(R), C }}
fn g(m: E) -> u32 {{ 0 }}
fn f(m: E) -> u32 {{ {body} }}"
            ),
            None,
        );
    }
}

#[test]
fn failed_patterns_account_for_remaining_variants() {
    for body in [
        "fn f(x: Option<Ticket>) { if let Some(t) = x { eat(t); } }",
        "fn f(x: Option<Ticket>) { let Some(t) = x else { return; }; eat(t); }",
        "fn f(x: Option<Ticket>) { match x { Some(t) => eat(t), _ => {} } }",
        "enum E<X: ?Discard> { A(X), B(u32), C } fn f(x: E<Ticket>) { if let E::A(t) = x { eat(t); } }",
        "fn f<X: ?Discard>(x: Option<X>) -> Option<X> { if let Some(t) = x { Some(t) } else { None } }",
    ] {
        check(body, None);
    }
    for body in [
        "enum Tri<X: ?Discard> { A(X), B(X), C } fn f(x: Tri<Ticket>) { if let Tri::A(t) = x { eat(t); } }",
        "fn f(x: Option<Ticket>, c: bool) { match x { Some(t) if c => eat(t), _ => {} } }",
        "fn f(x: Option<Ticket>, c: bool) { if let Some(t) = x && c { eat(t); } }",
        "fn f(x: Option<Option<Ticket>>) { if let Some(Some(t)) = x { eat(t); } }",
        "fn f(x: Option<Ticket>) { let mut m = x; if let Some(t) = m { eat(t); } else { m = Some(Ticket { id: 1 }); } }",
    ] {
        check(body, Some("P0311"));
    }
}

#[test]
fn shared_fallback_keeps_only_proved_exclusions() {
    check(
        "struct G { n: u32 }
impl Drop for G {
    type Needs = (); type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
enum M { A(G), B, C }
enum Left<X: ?Discard> { A(X), B(G), C }
fn remains(x: Left<Ticket>) { if let Left::A(t) = x { eat(t); } }
fn end(_t: G) {}
fn end_m(_y: M) {}
fn a(x: M, y: M) { match x { M::A(t) => end(t), _ => { end_m(y); } } }
fn b(x: M, c: bool) { match x { M::A(t) => end(t), _ => { if c { return; } } } }
fn c(x: M) { loop { match x { M::A(t) => { end(t); break; } _ => { break; } } } }
fn d(x: Option<G>) { loop { if let Some(t) = x { end(t); break; } else { break; } } }",
        None,
    );
}

#[test]
fn failed_pattern_break() {
    check(
        "fn f(x: Option<Ticket>) { loop { if let Some(t) = x { eat(t); break; } else { break; } } }",
        None,
    );
}

#[test]
fn replace_failed_pattern() {
    check("fn fin(x: Option<Ticket>) { match x { Some(t) => eat(t), None => {} } }
fn f(x: Option<Ticket>, t2: Ticket) { let mut m = x; if let Some(t) = m { eat(t); eat(t2); } else { m = Some(t2); fin(m); } }",None);
}

#[test]
fn successive_failed_patterns() {
    check(
        "enum Tri<X: ?Discard> { A(X), B(X), C }
fn f(x: Tri<Ticket>) { if let Tri::A(t) = x { eat(t); } else if let Tri::B(t) = x { eat(t); } }",
        None,
    );
}

#[test]
fn else_if_let_shares_the_fallback_in_core() {
    let size = |n: usize| {
        let w = workspace::Workspace::new();
        let params = (0..n)
            .map(|i| format!("x{i}: E<T>"))
            .collect::<Vec<_>>()
            .join(", ");
        let links = (0..n)
            .map(|i| format!("if let E::A(_t) = x{i} {{}}"))
            .collect::<Vec<_>>()
            .join(" else ");
        w.write(
            "main.prvb",
            format!("enum E<X> {{ A(X), B, C, D }} fn f<T>({params}) {{ {links} }}"),
        );
        let out = w.run(&["elab", "--core", "main.prvb"]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        out.stdout.len()
    };
    let six = size(6);
    let twelve = size(12);
    assert!(
        six > 0 && twelve < 4 * six,
        "6 links: {six}, 12 links: {twelve}"
    );
}

#[test]
fn while_let_keeps_the_enum_on_the_failing_test() {
    let prefix = "#[derive(!Discard)] enum L { A(Ticket), N }
fn finish(l: L) { match l { L::A(t) => eat(t), L::N => {} } }";
    for (after, expected) in [("", Some("P0311")), ("finish(m);", None)] {
        check(
            &format!(
                "{prefix}
fn f(l: L) {{
    let mut m = l;
    while let L::A(t) = m {{ eat(t); m = L::N; }}
    {after}
}}"
            ),
            expected,
        );
    }
}

#[test]
fn while_let_cleans_up_only_the_remaining_variants() {
    check(
        "fn f(x: Option<Ticket>) { let mut m = x; while let Some(t) = m { eat(t); m = None; } }",
        None,
    );
    check(
        "fn f(x: Option<Ticket>) { while let Some(t) = x { eat(t); break; } }",
        None,
    );
    check(
        "enum Tri<X: ?Discard> { A(X), B(X), C }
fn f(x: Tri<Ticket>) { let mut m = x; while let Tri::A(t) = m { eat(t); m = Tri::C; } }",
        Some("P0311"),
    );
}

#[test]
fn failed_enum_field_tests_keep_the_field() {
    for fallback in ["finish(s.0);", ""] {
        for body in [
            format!("match s.0 {{ L::A(t) => eat(t), _ => {{ {fallback} }} }}"),
            format!("if let L::A(t) = s.0 {{ eat(t); }} else {{ {fallback} }}"),
            format!("let L::A(t) = s.0 else {{ {fallback} return; }}; eat(t);"),
        ] {
            check(
                &format!(
                    "#[derive(!Discard)] enum L {{ A(Ticket), N }}
fn finish(l: L) {{ match l {{ L::A(t) => eat(t), L::N => {{}} }} }}
fn f(s: (L, u32)) {{ {body} }}"
                ),
                if !fallback.is_empty() {
                    None
                } else if body.starts_with("let ") {
                    Some("P0311")
                } else {
                    Some("P0305")
                },
            );
        }
    }
}

#[test]
fn enum_field_commits_preserve_siblings() {
    for body in [
        "match s.0 { L::A(t) => eat(t), L::N => {} }",
        "match s.0 { L::A(t) if pass => eat(t), _ => finish(s.0) }",
        "if let L::A(t) = s.0 { eat(t); } else { finish(s.0); }",
        "let L::A(t) = s.0 else { finish(s.0); eat(s.1); return; }; eat(t);",
    ] {
        check(
            &format!(
                "#[derive(!Discard)] enum L {{ A(Ticket), N }}
fn finish(l: L) {{ match l {{ L::A(t) => eat(t), L::N => {{}} }} }}
fn f(s: (L, Ticket), pass: bool) {{ {body} eat(s.1); }}"
            ),
            None,
        );
    }
}

#[test]
fn conditional_enum_record_field_is_still_available_in_else() {
    check(
        "struct R { n: u32 }
impl Drop for R {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
enum E { A(R), B(R) }
struct Holder { e: E, rest: R }
fn finish(_e: E) {}
fn f(s: Holder) -> u32 {
    if let E::A(_t) = s.e {} else { finish(s.e); }
    s.rest.n
}",
        None,
    );
}

#[test]
fn ordinary_field_joins() {
    check(
        "struct R { n: u32 }
impl Drop for R { type Needs = (); type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {} }
struct HO { o: Option<R>, n: u32 }
fn use_r(_r: R) -> u32 { 1u32 }
fn a(s: HO) -> u32 { if let Some(r) = s.o { use_r(r) } else { 0u32 } }
fn b(s: HO) -> u32 { match s.o { Some(r) => use_r(r), _ => 0u32 } }
fn c(s: HO) -> u32 { if let Some(r) = s.o { let _n = use_r(r); } s.n }
fn d(s: HO, c: bool) -> u32 { match s.o { Some(r) if c => use_r(r), _ => 0u32 } }
fn e<X>(s: (Option<X>, u32), g: X) -> X { if let Some(t) = s.0 { t } else { g } }
fn f(s: (Option<R>, u32)) -> u32 { if let Some(r) = s.0 { use_r(r) } else { s.1 } }
fn g(s: (Option<R>, u32)) -> u32 { match s.0 { Some(r) => use_r(r), _ => s.1 } }
fn h(s: (Option<R>, u32), c: bool) -> u32 { match s.0 { Some(r) if c => use_r(r), _ => s.1 } }
fn i(s: (Option<R>, u32)) -> u32 { if let Some(r) = s.0 { let _n = use_r(r); } s.1 }
struct S { a: R, b: R }
struct Outer { s: S, n: u32 }
fn take(_r: R) {}
fn both(s: S, c: bool) { if c { take(s.a); } else { take(s.b); } }
fn nested(x: Outer, c: bool) -> u32 { if c { take(x.s.a); } x.s.b.n }
fn take_s(_s: S) {}
fn successive(x: Outer, c: bool, d: bool) -> u32 {
    if c { take(x.s.a); }
    if d { take(x.s.b); }
    x.n
}
fn subtree(x: Outer, c: bool) -> u32 { if c { take(x.s.a); } else { take_s(x.s); } x.n }",
        None,
    );
}

#[test]
fn failed_linear_field_proofs() {
    check(
        "fn f<X: ?Discard>(s: (Option<X>, u32), g: X) -> X { if let Some(t) = s.0 { t } else { g } }",
        Some("P0311"),
    );
    check(
        "fn f<X: ?Discard>(s: (Option<X>, u32)) -> Option<X> { if let Some(t) = s.0 { Some(t) } else { None } }",
        None,
    );
    check(
        "fn f(s: (Option<Ticket>, u32)) { if let Some(t) = s.0 { eat(t); } }",
        None,
    );
    check(
        "fn f(s: (Option<Ticket>, u32), c: bool) { match s.0 { Some(t) if c => eat(t), _ => {} } }",
        Some("P0311"),
    );
}

#[test]
fn join_drops_follow_field_order_and_preserve_siblings() {
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }
struct R { tag: i32 }
impl Drop for R {
    type Needs = (); type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = putchar(self.tag); }
}
struct S { z: R, a: R }
fn take(_r: R) {}
fn branch(c: bool, p: (S, R)) {
    if c { take(p.0.a); take(p.0.z); } else { let _inner = R { tag: 68i32 }; }
    let _ = putchar(46i32);
    take(p.1);
}
fn choose(c: bool, s: S) {
    match c { true => take(s.z), false => take(s.a), }
    let _ = putchar(46i32);
}
fn pair() -> S { S { z: R { tag: 65i32 }, a: R { tag: 66i32 } } }
fn main() -> u32 {
    branch(true, (pair(), R { tag: 67i32 }));
    branch(false, (pair(), R { tag: 67i32 }));
    choose(true, pair());
    choose(false, pair());
    0
}"#,
    );
    for profile in ["dev", "release"] {
        let out = w.run(&["run", "--backend", "c", "--profile", profile, "main.prvb"]);
        assert!(
            out.status.success(),
            "{profile}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.stdout, b"BA.CDAB.CAB.BA.", "{profile}");
    }
}

#[test]
fn break_and_try_drops_run_before_the_exit() {
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }
struct G { tag: i32 }
impl Drop for G {
    type Needs = (); type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = putchar(self.tag); }
}
struct S { a: G, b: G }
fn pair() -> S { S { a: G { tag: 65i32 }, b: G { tag: 66i32 } } }
fn take(_g: G) {}
fn split(s: S, c: bool) {
    loop { if c { take(s.a); break; } break; }
    let _ = putchar(46i32);
    take(s.b);
}
fn opposite(s: S, c: bool) {
    loop { if c { take(s.a); break; } take(s.b); break; }
    let _ = putchar(46i32);
}
fn attempt(s: S, o: Option<u32>) {
    let _x: Option<u32> = try { let v = o?; take(s.a); v };
    let _ = putchar(46i32);
    take(s.b);
}
struct W { s: S, c: G }
fn wrap() -> W { W { s: pair(), c: G { tag: 67i32 } } }
fn nested(w: W, c: bool) {
    loop { loop { if c { take(w.s.a); } break; } break; }
    let _ = putchar(46i32);
    take(w.s.b);
    take(w.c);
}
fn tuple(s: (G, G), c: bool) {
    while c { take(s.0); break; }
    let _ = putchar(46i32);
    take(s.1);
}
fn reverse(s: S, c: bool) {
    loop { if c { take(s.b); take(s.a); break; } break; }
    let _ = putchar(46i32);
}
fn whole(_s: S) {}
fn subtree(w: W, c: bool) {
    loop { if c { take(w.s.a); break; } whole(w.s); break; }
    let _ = putchar(46i32);
    take(w.c);
}
fn again(mut s: S) {
    loop { take(s.a); break; }
    s.a = G { tag: 97i32 };
    loop { take(s.a); break; }
    let _ = putchar(46i32);
    take(s.b);
}
fn refill(mut s: S, c: bool) {
    take(s.a);
    if c { take(s.b); s.b = G { tag: 97i32 }; }
    take(s.b);
}
fn rounds(mut s: S) {
    take(s.a);
    let mut i = 0u32;
    while i < 2u32 { i = i + 1u32; take(s.b); s.b = G { tag: 97i32 }; }
}
fn deep(mut w: W, c: bool) {
    take(w.s.a);
    if c { take(w.s.b); w.s.b = G { tag: 97i32 }; }
    let mut i = 0u32;
    while i < 2u32 { i = i + 1u32; take(w.s.b); w.s.b = G { tag: 98i32 }; }
    take(w.s.b);
    take(w.c);
}
fn early(s: S, o: Option<u32>) {
    let _x: Option<u32> = try { take(s.a); let v = o?; v };
    let _ = putchar(46i32);
    take(s.b);
}
fn main() -> u32 {
    split(pair(), true);
    split(pair(), false);
    opposite(pair(), true);
    opposite(pair(), false);
    attempt(pair(), Some(1u32));
    attempt(pair(), None);
    nested(wrap(), true);
    nested(wrap(), false);
    tuple((G { tag: 65i32 }, G { tag: 66i32 }), true);
    tuple((G { tag: 65i32 }, G { tag: 66i32 }), false);
    reverse(pair(), true);
    reverse(pair(), false);
    subtree(wrap(), true);
    subtree(wrap(), false);
    again(pair());
    refill(pair(), true);
    refill(pair(), false);
    rounds(pair());
    deep(wrap(), true);
    deep(wrap(), false);
    early(pair(), Some(1u32));
    early(pair(), None);
    0
}"#,
    );
    for profile in ["dev", "release"] {
        let out = w.run(&["run", "--backend", "c", "--profile", profile, "main.prvb"]);
        assert!(
            out.status.success(),
            "{profile}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        // A dot marks the first statement after each exit.
        let expected = concat!(
            "A.BA.B",   // split
            "AB.BA.",   // opposite fields
            "A.BA.B",   // ? before the move
            "A.BCA.BC", // nested loops
            "A.BA.B",   // while, including zero iterations
            "BA.AB.",   // explicit moves vs declaration order
            "AB.CAB.C", // part vs whole
            "Aa.B",     // two exits, with a refill
            "ABaAB",    // refill with a missing sibling
            "ABaa",     // two back edges
            "ABabbC",   // nested refill and two back edges
            "ABbbC",    // nested back edges only
            "A.BA.B",   // ? after the move
        );
        assert_eq!(out.stdout, expected.as_bytes(), "{profile}");
    }
}

#[test]
fn break_shapes_preserve_only_surviving_fields() {
    check(
        "fn f(p: (Ticket, Ticket)) -> Ticket { loop { eat(p.0); break; } p.1 }",
        None,
    );
    check(
        "fn f(s: (Ticket, u32), c: bool) -> u32 { loop { if c { eat(s.0); break; } break; } s.1 }",
        Some("P0305"),
    );

    for (body, code) in [
        (
            "fn f(s: S) { loop { take(s.a); break; } take(s.a); }",
            "P0310",
        ),
        ("fn f(s: S) { loop { take(s.a); continue; } }", "P0305"),
        ("fn f(s: S, c: bool) { while c { take(s.a); } }", "P0305"),
        ("fn f(s: &mut S, c: bool) { if c { take(s.a); } }", "P0305"),
        (
            "fn f(s: S, c: bool) { if c { take(s.a); } take(s.a); }",
            "P0310",
        ),
    ] {
        check(
            &format!(
                "struct R {{ n: u32 }}
impl Drop for R {{ type Needs = (); type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {{}} }}
struct S {{ a: R, b: R }}
fn take(_r: R) {{}}
{body}"
            ),
            Some(code),
        );
    }
}

#[test]
fn replacing_a_conditionally_moved_field_before_the_back_edge() {
    for body in [
        "loop { if c { take(s.a); } s.a = g(90u32); }",
        "while run { if c { take(s.a); } s.a = g(90u32); }",
    ] {
        check(
            &format!(
                "struct G {{ tag: u32 }}
impl Drop for G {{ type Needs = (); type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {{}} }}
fn g(tag: u32) -> G {{ G {{ tag: tag }} }}
fn take(_x: G) {{}}
struct P {{ a: G, b: G }}
fn t(c: bool, run: bool, s0: P) {{ let mut s = s0; {body} }}"
            ),
            None,
        );
    }
}

#[test]
fn a_partial_join_must_preserve_the_type_of_a_proof_field() {
    for body in [
        "if c { take(v.a); } else { take(v.a); } take(v.b);",
        "match c { true => take(v.a), false => take(v.a) } take(v.b);",
        "if c { take(v.a); } take(v.b);",
        "loop { take(v.a); break; } take(v.b);",
        "if c { take(v.a); } else { take(v.a); } v.a = g(97i32);",
        "if c { take(v.a); } v.a = g(97i32);",
        "let mut w = V { d: dd(65i32) }; if c { take(w.d.a); } w.d.a = g(97i32);",
        "loop { take(v.a); break; } v.a = g(97i32);",
        "if c { take(v.a); } if c { } v.a = g(97i32);",
        "if c { take(v.a); } while c { } v.a = g(97i32);",
        "if c { take(v.a); } v = dd(66i32); take(v.a); v.a = g(97i32);",
    ] {
        check(
            &format!(
                "struct G {{ tag: i32 }}
impl Drop for G {{ type Needs = (); type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {{}} }}
fn g(tag: i32) -> G {{ G {{ tag: tag }} }}
fn take(_x: G) {{}}
struct D {{ a: G, n: u32, p: @(n < 10u32), b: G }}
struct V {{ d: D }}
fn dd(t: i32) -> D {{ D {{ a: g(t), n: 3u32, p: _, b: g(66i32) }} }}
fn t(c: bool) {{ let mut v = dd(65i32); {body} }}"
            ),
            None,
        );
    }
}

fn assert_drop_trace(body: &str, expected: &str) {
    let w = workspace::Workspace::new();
    let declarations = r#"import c "stdio.h" { trusted "C standard" fn putchar(c: i32) -> i32; }
struct G { tag: i32 }
impl Drop for G { type Needs = (); type NeedsMut = (); type Gives = ();
 fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = putchar(self.tag); } }
fn g(t: i32) -> G { G { tag: t } }
fn pc(t: i32) { let _ = putchar(t); }
fn eat(x: G) { let _ = putchar(40i32); }
fn eatf(x: F) { let _ = putchar(41i32); }
fn eatp(x: P) { let _ = putchar(42i32); }
fn eate(x: E) { let _ = putchar(43i32); }
enum F { X(G, G), Y(G), Z }
struct P { a: F, b: G }
enum E { A(F, G), B(P, G), C(G, F, G), D }
"#;
    w.write("main.prvb", format!("{declarations}{body}"));
    for profile in ["dev", "release"] {
        let out = w.run(&["run", "--backend", "c", "--profile", profile, "main.prvb"]);
        assert!(
            out.status.success(),
            "{profile}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), expected, "{profile}");
    }
}

#[test]
fn nested_enum_payloads_end_at_the_arm_exit() {
    assert_drop_trace(
        r#"fn m7(e: E) { let E::B(P { a: _, b: _ }, v1) = e else { pc(47i32); return; }; pc(46i32); }
fn m1(e: E) { let E::B(P { a: F::Z, b: _ }, v1) = e else { pc(47i32); return; }; pc(46i32); }
fn s389(e: E) { let E::B(P { a: F::X(_, _), b: _ }, v1) = e else { pc(47i32); return; }; eat(v1); pc(46i32); }

fn o1(e: E) { if let E::A(F::Y(v1), v2) = e { pc(45i32); } pc(46i32); }   // E::A(F::Y(A), B)

fn o5(e: E) { if let E::C(_, F::X(v1, _), _) = e { eat(v1); pc(45i32); } pc(46i32); }

fn o3(e: E) { match e { E::B(v1, v2) => { pc(48i32); } E::A(_, _) => { pc(45i32); } _ => { pc(47i32); } } pc(46i32); }   // E::A(F::Y(A), B)

fn os(e: E) { if let E::B(P { a: _, b: v2 }, v3) = e { pc(45i32); } pc(46i32); }
fn main() -> u32 {
    m7(E::B(P { a: F::Y(g(65i32)), b: g(66i32) }, g(67i32)));
    m1(E::B(P { a: F::Z, b: g(66i32) }, g(67i32)));
    s389(E::B(P { a: F::X(g(65i32), g(66i32)), b: g(67i32) }, g(68i32)));
    o1(E::A(F::Y(g(65i32)), g(66i32)));
    os(E::B(P { a: F::Z, b: g(65i32) }, g(66i32)));
    o5(E::C(g(65i32), F::X(g(66i32), g(67i32)), g(68i32)));
    o3(E::A(F::Y(g(65i32)), g(66i32)));
    0
}"#,
        concat!(".CAB", ".CB", "(D.ABC", "-BA.", "-BA.", "(B-ACD.", "-AB."),
    );
}

#[test]
fn alternative_payloads_end_after_the_shared_body() {
    assert_drop_trace(
        r#"fn wild(e: E) { match e { E::A(_, _) | E::B(_, _) => pc(45i32), E::C(v, _, _) => { eat(v); } E::D => {} } pc(46i32); }
fn named(e: E) { match e { E::A(_, v) | E::B(_, v) => { eat(v); pc(45i32); } E::C(v, _, _) => { eat(v); } E::D => {} } pc(46i32); }
fn main() -> u32 {
wild(E::A(F::Z, g(65i32)));
wild(E::B(P { a: F::Z, b: g(65i32) }, g(66i32)));
named(E::A(F::Y(g(65i32)), g(66i32)));
named(E::B(P { a: F::Z, b: g(65i32) }, g(66i32)));
 0
}"#,
        "-A.-AB.(B-A.(B-A.",
    );
}

#[test]
fn different_outer_variants_do_not_share_an_inner_test() {
    assert_drop_trace(
        r#"#[derive(!Discard)] struct L { n: i32 }
fn end(l: L) { let L { n } = l; pc(n); }
#[derive(!Discard)] enum Q { Y(L), Z }
#[derive(!Discard)] enum W { A(Q), B(G), C }

fn t(e: W) {
  match e {
    W::A(Q::Y(l)) => end(l),
    W::A(Q::Z) => pc(49i32),
    W::B(_) => pc(50i32),
    W::C => pc(51i32),
  }
  pc(46i32);
}

fn main() -> u32 {
t(W::A(Q::Y(L { n: 65i32 })));
t(W::A(Q::Z));
t(W::B(g(66i32)));
t(W::C);
 0
}"#,
        "A.1.2B.3.",
    );
}

#[test]
fn whole_fallback_keeps_the_scrutinee_after_a_failed_inner_test() {
    assert_drop_trace(
        r#"fn fallback(e: E) {
    match e {
        E::A(F::Y(v2), v3) => { eat(v2); }
        v4 => { eate(v4); }
    }
}

fn main() -> u32 {
fallback(E::A(F::Y(g(65i32)), g(66i32)));
fallback(E::A(F::X(g(65i32), g(66i32)), g(67i32)));
fallback(E::A(F::Z, g(65i32)));
fallback(E::B(P { a: F::Z, b: g(65i32) }, g(66i32)));
 0
}"#,
        "(AB+ABC+A+AB",
    );
}

#[test]
fn whole_fallback_survives_a_single_variant_test() {
    assert_drop_trace(
        r#"fn flat(e: E) {
    match e {
        E::C(_, _, _last) => pc(45i32),
        _rest => pc(48i32),
    }
    pc(46i32);
}
fn main() -> u32 {
    flat(E::C(g(65i32), F::X(g(66i32), g(67i32)), g(68i32)));
    flat(E::A(F::Z, g(65i32)));
    0
}"#,
        "-DABC.0A.",
    );
}

#[test]
fn repacked_field_ends_before_rejoining_an_open_sibling() {
    assert_drop_trace(
        r#"struct Pair { a: G, b: G }
fn d3(mut s: Pair, d: bool) { eat(s.a); if d { loop { s.a = g(97i32); break; } } eat(s.b); }
fn main() -> u32 {
d3(Pair { a: g(65i32), b: g(66i32) }, true);
d3(Pair { a: g(65i32), b: g(66i32) }, false);
 0
}"#,
        "(Aa(B(A(B",
    );
}

#[test]
fn nested_unnamed_alternatives_drop_at_each_arm_exit() {
    assert_drop_trace(
        r#"enum T { A(G), B(G, G), C(G, G, G), Z(G) }
fn nested(x: T, y: T) {
    match x {
        T::A(_) | T::B(_, _) | T::C(_, _, _) => {
            match y {
                T::A(_) | T::B(_, _) | T::C(_, _, _) => pc(45i32),
                T::Z(v) => eat(v),
            }
            pc(46i32);
        }
        T::Z(v) => eat(v),
    }
    pc(124i32);
}
fn main() -> u32 {
    nested(T::A(g(65i32)), T::B(g(66i32), g(67i32)));
    nested(T::B(g(65i32), g(66i32)), T::C(g(67i32), g(68i32), g(69i32)));
    nested(T::C(g(65i32), g(66i32), g(67i32)), T::A(g(68i32)));
    0
}"#,
        "-BC.A|-CDE.AB|-D.ABC|",
    );
}

#[test]
fn nested_unnamed_alternatives_share_the_body_in_core() {
    let size = |n: usize, consumes: bool| {
        let w = workspace::Workspace::new();
        let mut variants = vec![];
        let mut patterns = vec![];
        for i in 0..n {
            let fields = i % 3 + 1;
            variants.push(format!("V{i}({})", vec!["G"; fields].join(", ")));
            patterns.push(format!("T::V{i}({})", vec!["_"; fields].join(", ")));
        }
        // A move in the other arm forces the shared arm to take ownership.
        let (last, other) = if consumes {
            ("Z(G)", "T::Z(v) => { eat(v); }")
        } else {
            ("Z", "T::Z => {}")
        };
        let pat = patterns.join(" | ");
        let mut body = "r = r ^ 1u32;".to_owned();
        for i in 0..4 {
            body = format!("match e{i} {{ {pat} => {{ {body} }} {other} }}");
        }
        w.write(
            "main.prvb",
            format!(
                "struct G {{ n: u32 }}
impl Drop for G {{ type Needs = (); type NeedsMut = (); type Gives = ();
 fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {{ }} }}
fn eat(x: G) {{}}
enum T {{ {}, {last} }}
fn f(e0: T, e1: T, e2: T, e3: T) -> u32 {{ let mut r = 0u32; {body} r }}",
                variants.join(", ")
            ),
        );
        let out = w.run(&["elab", "--core", "main.prvb"]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        out.stdout.len()
    };
    for consumes in [false, true] {
        let four = size(4, consumes);
        let eight = size(8, consumes);
        assert!(
            four > 0 && eight < 3 * four,
            "consumes={consumes}, 4 alternatives: {four}, 8 alternatives: {eight}"
        );
    }
}

#[test]
fn nested_cleanup_uses_the_tag_tested_before_commit() {
    let program = "#[derive(!Discard)]
struct L { n: u32 }
fn end(l: L) { let L { n: _ } = l; }
enum R<T: ?Discard> { A(T), C }
enum O<T: ?Discard> { X(R<T>), Y(T) }
fn h(r: R<L>) { match r { R::A(t) => end(t), R::C => {} } }
fn f(o: O<L>) {
    match o {
        O::Y(t) => end(t),
        O::X(R::C) => {}
        O::X(r) => h(r),
    }
}";
    check(program, None);
    check(
        &program.replace("O::X(R::C)", "O::X(R::A(_))"),
        Some("P0311"),
    );
}

#[test]
fn nested_cleanup_keeps_the_tested_tag_beside_a_binding() {
    let program = "#[derive(!Discard)]
struct L { n: u32 }
fn end(l: L) { let L { n: _ } = l; }
enum R<T: ?Discard> { A(T), C }
enum O<T: ?Discard> { Z(R<T>, R<T>), Y(T) }
fn h(r: R<L>) { match r { R::A(t) => end(t), R::C => {} } }
fn f(o: O<L>) {
    match o {
        O::Y(t) => end(t),
        O::Z(R::C, b) => h(b),
        O::Z(a, b) => { h(a); h(b); }
    }
}";
    check(program, None);
    check(
        &program.replace("O::Z(R::C, b)", "O::Z(R::A(_), b)"),
        Some("P0245"),
    );
}

#[test]
fn payload_free_enum_ends_on_the_winning_path() {
    for body in [
        "fn f(x: U) { match x { U::A | U::B => {}, } }",
        "fn f(x: U, c: bool) { match x { U::A if c => {}, U::A => {}, U::B => {}, } }",
        "fn f(x: U) { match x { U::A => { return; }, U::B => {}, } }",
        "fn f(x: U) { loop { match x { U::A => {}, U::B => {}, } break; } }",
        "fn f(x: U) -> U { match &x { U::A => {}, U::B => {}, } x }",
    ] {
        check(
            &format!("#[derive(!Discard)] enum U {{ A, B }}\n{body}"),
            None,
        );
    }
    check(
        "#[derive(!Discard)] enum O { A } fn f(x: O) { let O::A = x; }",
        None,
    );
}

#[test]
fn payload_free_enum_unavailable_inside_the_arm() {
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        "#[derive(!Discard)] enum U { A, B } fn f(x: U) -> U { match x { U::A => x, U::B => x, } }",
    );
    let out = w.run(&["check", "main.prvb"]);
    let errors = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(
        errors.contains("P0310") && errors.contains("match &x"),
        "{errors}"
    );
}

#[test]
fn guarded_enum_consumes_the_winning_variant_before_its_body() {
    check(
        "#[derive(!Discard)] enum U { A, B }
fn fin(x: U) { match x { U::A => {}, U::B => {}, } }
fn f(x: U, c: bool) { match x { U::A if c => {}, U::A => {}, U::B => fin(x), } }",
        Some("P0310"),
    );
    check(
        "#[derive(!Discard)] enum U { A, B }
fn fin(x: U) { match x { U::A => {}, U::B => {}, } }
fn f(x: U, c: bool) { match x { U::A if c => {}, U::A => fin(x), U::B => {}, } }",
        Some("P0310"),
    );
}

#[test]
fn partial_join_dependent_fields() {
    let declarations = r#"struct G { n: u32 }
impl Drop for G {
    type Needs = ();
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
fn take(_x: G) {}
struct D { a: G, n: u32, p: @(n < 10u32), b: G }
fn make() -> D { D { a: G { n: 1u32 }, n: 3u32, p: _, b: G { n: 2u32 } } }
struct Q { a: G, p: @(a.n < 10u32), b: G }
fn mq() -> Q { Q { a: G { n: 1u32 }, p: _, b: G { n: 2u32 } } }
"#;
    for body in [
        "fn f(c: bool) {
    let mut v = make();
    if c { take(v.a); }
    v.a = G { n: 4u32 };
}",
        "struct W { d: D }
fn f(c: bool) {
    let mut w = W { d: make() };
    loop {
        if c { take(w.d.a); break; }
        break;
    }
    w.d.a = G { n: 4u32 };
}",
        "fn w(c: bool) { let mut v = make(); take(v.a); if c { v.n = 4u32; } take(v.b); }",
        "fn x(c: bool) { let q = mq(); if c { take(q.a); } take(q.b); }",
        "fn y(c: bool) { let mut q = mq(); if c { q = mq(); take(q.a); } take(q.b); }",
    ] {
        check(&format!("{declarations}{body}"), None);
    }
    let w = workspace::Workspace::new();
    w.write(
        "main.prvb",
        format!(
            "{declarations}{}",
            "fn f(c: bool) {
    let mut v = make();
    if c { take(v.a); v.n = 4u32; } else { take(v.a); }
    v.a = G { n: 4u32 };
}
"
        ),
    );
    let out = w.run(&["check", "main.prvb"]);
    let errors = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(
        errors.contains("P0200") && errors.contains("proof") && !errors.contains("P0907"),
        "{errors}"
    );
}

#[test]
fn rebuild_then_move_again_with_a_sibling_proof() {
    let declarations = r#"struct G { n: u32 }
impl Drop for G { type Needs = (); type NeedsMut = (); type Gives = (); fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {} }
fn take(_x: G) {}
struct D { a: G, n: u32, p: @(n < 10u32), b: G }
fn make() -> D { D { a: G { n: 1u32 }, n: 3u32, p: _, b: G { n: 2u32 } } }
"#;
    for (body, expected) in [
        (
            "fn f(c: bool) { let mut v = make(); take(v.a); if c { v = D { a: G { n: 1u32 }, n: 5u32, p: _, b: G { n: 2u32 } }; take(v.a); } take(v.b); }",
            None,
        ),
        (
            "fn f(c: bool) { let mut v = make(); take(v.a); loop { if c { v = D { a: G { n: 1u32 }, n: 5u32, p: _, b: G { n: 2u32 } }; take(v.a); break; } break; } take(v.b); }",
            None,
        ),
        (
            "fn f(c: bool, d: bool) { let mut v = make(); take(v.a); let mut c = c; while c { v = make(); take(v.a); c = d; } take(v.b); }",
            Some("P0305"),
        ),
    ] {
        check(&format!("{declarations}{body}"), expected);
    }
}
