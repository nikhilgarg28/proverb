//! Fixed expression templates through admission, erasure and a native run.
#[path = "common/workspace.rs"]
mod workspace;

use std::fs;
use workspace::Workspace;

fn expect(w: &Workspace, args: &[&str], result: i32, diagnostic: Option<&str>) {
    let output = w
        .command(args)
        .env("PROVERB_KV_DIR", w.0.join("kv"))
        .env("PROVERB_DAEMON_IDLE", "0")
        .output()
        .unwrap();
    let errors = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(result), "{errors}");
    if let Some(code) = diagnostic {
        assert!(errors.contains(&format!("error[{code}]")), "{errors}");
        assert_eq!(errors.matches("error[").count(), 1, "{errors}");
    }
}

#[test]
fn placement_retains_the_callers_effects_and_the_definitions_private_names() {
    let w = Workspace::new();
    for name in ["app", "dep"] {
        fs::create_dir_all(w.0.join(name).join("src")).unwrap();
    }
    w.write("dep/Proverb.toml", "[package]\nname = \"dep\"\n");
    w.write(
        "app/Proverb.toml",
        r#"[package]
name = "app"
[dependencies]
dep = { path = "../dep" }
"#,
    );
    let definitions = r#"use std::macros::Expr;
fn helper(n: u32) -> u32 { n.wrapping_add(2u32) }
pub macro fn apply(x: Expr<u32>) -> Expr<u32> { `helper($x)` }
pub macro fn twice(x: Expr<u32>) -> Expr<u32> { `$x.wrapping_add($x)` }
pub macro fn ignore(_x: Expr<u32>) -> Expr<u32> { `3u32` }
pub macro fn keep<T>(x: Expr<T>) -> Expr<T> { `$x` }
"#;
    w.write("dep/src/lib.prvb", definitions);
    w.write(
        "app/src/main.prvb",
        r#"use dep::apply;
use dep::twice;
use dep::ignore;
use dep::keep;
fn helper(n: u32) -> u32 { n.wrapping_add(3u32) }
fn main() -> u32 {
    let mut n = 0u32;
    let a = twice!(keep!({ n = n.wrapping_add(1u32); n }));
    let b = ignore!({ n = n.wrapping_add(1u32); n });
    if n != 2u32 || a != 3u32 || b != 3u32 { return 99u32; }
    apply!(helper(7u32))
}
"#,
    );
    let run = ["run", "app", "--backend", "cranelift"];
    expect(&w, &run, 12, None);
    // Change the definition under an unchanged caller, then revoke access.
    w.write(
        "dep/src/lib.prvb",
        definitions.replace("`helper($x)`", "`helper(helper($x))`"),
    );
    expect(&w, &run, 14, None);
    w.write(
        "dep/src/lib.prvb",
        definitions.replace("pub macro fn apply", "macro fn apply"),
    );
    expect(&w, &["check", "app"], 1, Some("P0103"));
}

#[test]
fn placement_preserves_move_and_overflow_obligations() {
    let w = Workspace::new();
    for (expression, definition) in [
        ("redeem(t).wrapping_add(redeem(t))", ""),
        (
            "twice!(t)",
            r#"use std::macros::Expr;
macro fn twice(x: Expr<Ticket>) -> Expr<u32> { `redeem($x).wrapping_add(redeem($x))` }"#,
        ),
    ] {
        let source = r#"DEFINITION
#[derive(!Discard)]
enum Ticket { Seat(u32) }
fn redeem(t: Ticket) -> u32 { match t { Ticket::Seat(n) => n } }
fn bad(t: Ticket) -> u32 { EXPRESSION }
"#
        .replace("DEFINITION", definition)
        .replace("EXPRESSION", expression);
        w.write("moves.prvb", source);
        expect(&w, &["check", "moves.prvb"], 1, Some("P0310"));
    }
    for (expression, definition) in [
        ("x * x", ""),
        (
            "square!(x)",
            "use std::macros::Expr; macro fn square(x: Expr<u32>) -> Expr<u32> { `$x * $x` }",
        ),
    ] {
        w.write(
            "multiply.prvb",
            format!("{definition}\nfn bad(x: u32) -> u32 {{ {expression} }}\n"),
        );
        expect(&w, &["check", "multiply.prvb"], 1, Some("P0312"));
    }
}

#[test]
fn argument_jumps_cross_the_loop_introduced_by_a_template() {
    let w = Workspace::new();
    w.write(
        "loops.prvb",
        r#"use std::macros::Expr;
macro fn under(x: Expr<u32>) -> Expr<u32> { `loop { break $x; }` }
fn leave(take: bool) -> u32 {
    loop {
        let x = under!({ if take { break 23u32; } 1u32 });
        break x.wrapping_add(100u32);
    }
}
fn repeat() -> u32 {
    let mut rounds = 0u32;
    let mut copies = 0u32;
    loop {
        rounds = rounds.wrapping_add(1u32);
        let x = under!({
            copies = copies.wrapping_add(1u32);
            if copies == 1u32 { continue; }
            3u32
        });
        break rounds.wrapping_add(x);
    }
}
fn main() -> u32 {
    if leave(true) != 23u32 || leave(false) != 101u32 { return 97u32; }
    if repeat() != 5u32 { return 98u32; }
    11u32
}
"#,
    );
    expect(
        &w,
        &["run", "loops.prvb", "--backend", "cranelift"],
        11,
        None,
    );
}
