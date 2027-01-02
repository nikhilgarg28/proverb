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
fn h(n: u32, g: G) {}
fn reverse(g: G, n: u32) {}
";

#[test]
fn copied_field_before_move() {
    for fields in ["g: G, n: u32", "n: u32, g: G"] {
        let errors = check(&format!(
            "{HEADER}
struct H {{ {fields} }}
fn f(g: G) -> H {{ H {{ n: g.n, g: g }} }}
fn call(g: G) {{ h(g.n, g); }}
"
        ));
        assert!(errors.is_empty(), "{errors}");
    }
}

#[test]
fn move_before_copy_still_fails() {
    for body in ["let _h = H { g: g, n: g.n };", "reverse(g, g.n);"] {
        for fields in ["g: G, n: u32", "n: u32, g: G"] {
            let errors = check(&format!(
                "{HEADER} struct H {{ {fields} }} fn f(g: G) {{ {body} }}"
            ));
            assert!(
                errors.contains("P0310") || errors.contains("P0303"),
                "{errors}"
            );
        }
    }
}
