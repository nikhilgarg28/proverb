//! A borrowed array pattern binds places and needs no Copy implementation.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn borrow_non_copy_elements_and_reject_moves() {
    let w = Workspace::new();
    for (body, ok) in [
        ("let [x,y] = &a; if x.n == 1 { y.n } else { 0u32 }", true),
        ("let [_,y] = &mut a; y.n = 42; y.n", true),
        (
            "let [x,y] = &mut a; y.n = 42; if x.n == 1 { y.n } else { 0u32 }",
            true,
        ),
        ("let [x,y] = a; y.n", false),
        ("let x=a[0]; x.n", false),
    ] {
        w.write(
            "main.prvb",
            format!(
                "struct Item {{ n: u32 }}
            fn main() -> u32 {{
                let mut a = [Item {{n:1}}, Item {{n:42}}];
                {body}
            }}"
            ),
        );
        let out = w.run(&["check", "main.prvb"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() == ok && (ok || err.contains("P0314")) && !err.contains("P09"),
            "{body}: {err}"
        );
    }
}
