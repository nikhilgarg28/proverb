#[path = "common/workspace.rs"]
mod workspace;

fn check(source: &str) -> String {
    let w = workspace::Workspace::new();
    w.write("main.prvb", source);
    let out = w.run(&["check", "main.prvb"]);
    if out.status.success() {
        String::new()
    } else {
        let errors = String::from_utf8(out.stderr).unwrap();
        assert!(errors.contains("error["), "{errors}");
        errors
    }
}

const HEADER: &str = "
struct G { n: u32 }
impl Drop for G {
    type Needs = (); type NeedsMut = (); type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) {}
}
struct P { a: G, b: G }
fn eat(g: G) {}
fn mk1(n: u32) -> G { G { n: n } }
";

#[test]
fn overwrite_sibling_then_refill() {
    let errors = check(&format!("{HEADER}
fn y4(c: bool, p: P) -> P {{ let mut p = p; if c {{ }} else {{ eat(p.a); p.b = mk1(2); p.a = mk1(1); }} p }}
fn x8(c: bool, p: P) -> P {{ let mut p = p; if c {{ }} else {{ p.b = p.a; p.a = mk1(1); }} p }}
fn y6(c: bool, p: P) -> P {{ let mut p = p; while c {{ p.b = p.a; p.a = mk1(1); }} p }}
"));
    assert!(errors.is_empty(), "{errors}");
}

#[test]
fn break_with_a_missing_field() {
    let errors = check(&format!("{HEADER}
fn f(c: bool, p: P) -> P {{ let mut p = p; loop {{ eat(p.a); if c {{ break; }} else {{ p.a = mk1(1); }} }} p }}
"));
    assert!(
        errors.contains("P0305") && !errors.contains("P0907"),
        "{errors}"
    );
}

const PLAIN: &str = "
struct M { n: u32 }
struct U { a: M, b: M }
fn em(m: M) {}
fn mm(n: u32) -> M { M { n: n } }
";

#[test]
fn a_plain_owner_can_end_or_be_reinitialized_after_a_partial_break() {
    let errors = check(&format!(
        "{PLAIN}
fn a(u: U) {{ loop {{ em(u.a); break; }} }}
fn b(u: U) -> u32 {{ let u = u; loop {{ em(u.a); break 3; }} }}
fn c(c: bool, u: U) {{ let mut u = u; loop {{ em(u.a); if c {{ break; }} u.a = mm(1); }} }}
fn d(u: U) -> U {{ let mut u = u; loop {{ em(u.a); break; }} u = U {{ a: mm(1), b: mm(2) }}; u }}
"
    ));
    assert!(errors.is_empty(), "{errors}");
}

#[test]
fn a_partial_break_neither_restores_the_owner_nor_ends_a_borrow() {
    for (source, code) in [
        (
            "fn use_after(u: U) -> U { loop { em(u.a); break; } u }",
            "P0310",
        ),
        (
            "fn borrowed(u: &mut U) { loop { em(u.a); break; } }",
            "P0305",
        ),
    ] {
        let errors = check(&format!("{PLAIN}{source}"));
        assert!(
            errors.contains(code) && !errors.contains("P0907"),
            "{errors}"
        );
    }
}

#[test]
fn the_back_edge_sees_the_whole_value_created_by_an_inner_join() {
    let errors = check(&format!("{HEADER}
fn e(c: bool, p: P) {{ let mut p = p; loop {{ eat(p.a); if c {{ return; }} else {{ p.a = mk1(1); }} }} }}
fn f(c: bool, p: P) {{ let mut p = p; loop {{ eat(p.a); if c {{ p.a = mk1(1); }} else {{ p.a = mk1(2); }} }} }}
"));
    assert!(errors.is_empty(), "{errors}");
}
