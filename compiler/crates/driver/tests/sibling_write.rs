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
