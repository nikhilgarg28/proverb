//! A borrowed array pattern binds places and needs no Copy implementation.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn borrow_non_copy_elements_and_reject_moves() {
    let w = Workspace::new();
    for (body, ok) in [
        ("let [x,y] = [1,2]; 42u32", true),
        ("let [x,y] = [1,2]; x", true),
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

#[test]
fn element_loans_work_in_patterns_and_proofs() {
    let w = Workspace::new();
    for body in [
        "match &mut a { [x, y] => { x.n = 41; y.n = 1; } }",
        "let mut h = H { a, k: 0 }; let H { a: [x, y], k: _ } = &mut h; x.n = 41; y.n = 1;",
        "let mut t = (a, 0u32); let ([x, y], _) = &mut t; x.n = 41; y.n = 1;",
        "let mut b = [a, items()]; let [[x, _], [_, y]] = &mut b; x.n = 41; y.n = 1;",
        "let mut b = [Some(Item { n: 1 }), Some(Item { n: 2 })]; if let [Some(x), Some(y)] = &mut b { x.n = 41; y.n = 1; }",
        "let [_, _] = a;",
        "let [Item { n: x }, _] = a; let _sum = x.wrapping_add(a[0].n);",
        "let [Item { n: _ }, _] = a;",
        "let [Item { n: x }, _] = items(); let _n = x;",
        "match a { [Item { n: x }, _] => { let _n = x; } }",
        "let mut b = [1u32, 2u32]; { let [x, y] = &mut b; x = 42; prove!(x === 42u32); y = 1; } prove!(b[0] === 42u32);",
    ] {
        w.write(
            "main.prvb",
            format!(
                "struct Item {{ n: u32 }}
struct H {{ a: [Item; 2], k: u32 }}
fn items() -> [Item; 2] {{ [Item {{ n: 1 }}, Item {{ n: 2 }}] }}
fn main() {{ let mut a = items(); {body} }}"
            ),
        );
        let out = w.run(&["check", "main.prvb"]);
        assert!(
            out.status.success(),
            "{body}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    w.write(
        "main.prvb",
        "struct Item { n: u32 }
fn set(a: &mut [Item; 2]) { match a { [x, y] => { x.n = 41; y.n = 1; } } }
fn main() -> u32 {
    let mut a = [Item { n: 0 }, Item { n: 0 }];
    set(&mut a);
    a[0].n.wrapping_add(a[1].n)
}",
    );
    let out = w.run(&["run", "main.prvb", "--backend", "c"]);
    assert_eq!(
        out.status.code(),
        Some(42),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
