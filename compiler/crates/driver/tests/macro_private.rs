//! A quoted constructor retains its defining module. Spliced arguments do not.
#[path = "common/workspace.rs"]
mod workspace;

#[test]
fn a_quoted_constructor_cannot_lend_its_visibility_to_an_argument() {
    let project = workspace::Workspace::new();
    let src = r#"mod inner {
    use std::macros::Expr;
    struct Secret { v: u32 }
    fn open(s: Secret) -> u32 { s.v }
    pub macro fn peek(e: Expr<u32>) -> Expr<u32> { `open(Secret { v: $e })` }
}
use self::inner::peek;
fn main() -> u32 { peek!(43u32) }"#;
    for (argument, code) in [
        ("43u32", 43),
        ("inner::Secret { v: 1u32 }.v", 1),
        ("42u32", 42),
    ] {
        project.write("main.prvb", &src.replace("43u32", argument));
        let out = project.run(&["run", "--threads", "1", "main.prvb"]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(code), "{err}");
        if code == 1 {
            assert!(
                err.contains("error[P0102]") && err.contains("Secret") && !err.contains("P0907"),
                "{err}"
            );
        }
    }
}

#[test]
fn private_constructors_keep_field_order_and_distinct_calls() {
    let project = workspace::Workspace::new();
    let src = r#"mod inner {
    use std::macros::Expr;
    struct Secret { ok: bool, v: u32 }
    fn open(s: Secret) -> u32 { if s.ok { s.v } else { 0u32 } }
    pub macro fn peek(e: Expr<u32>) -> Expr<u32> {
        `open(Secret { v: $e, ok: true })`
    }
}
use self::inner::peek;
fn main() -> u32 { peek!(40u32).wrapping_add(peek!(3u32)) }"#;
    project.write("main.prvb", src);
    let out = project.run(&["run", "--threads", "1", "main.prvb"]);
    assert_eq!(
        out.status.code(),
        Some(43),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn private_constructor_in_a_generic_caller_uses_the_callers_type() {
    let project = workspace::Workspace::new();
    let src = r#"mod inner {
    use std::macros::Expr;
    struct Secret<T> { v: T }
    fn open<T>(s: Secret<T>) -> T { s.v }
    pub macro fn peek<T>(e: Expr<T>) -> Expr<T> { `open(Secret { v: $e })` }
}
use self::inner::peek;
fn forward<T>(value: T) -> T { peek!(value) }
fn main() -> u32 { forward(43u32) }"#;
    project.write("main.prvb", src);
    let out = project.run(&["run", "--threads", "1", "main.prvb"]);
    assert_eq!(
        out.status.code(),
        Some(43),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
