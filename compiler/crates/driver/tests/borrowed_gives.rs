#[path = "common/workspace.rs"]
mod workspace;

use workspace::Workspace;

const DECLARATIONS: &str = r#"
use std::perm::Abort;
struct Held { n: u32, a: Abort }
fn look(h: &Held) -> u32 gives(pass: &Abort) { h.n # (h.a) }
fn look_mut(h: &mut Held) -> u32 gives(pass: &mut Abort) { h.n # (h.a) }
fn need(x: u32) -> u32 needs(&Abort) { x }
fn need_mut(x: u32) -> u32 needs(&mut Abort) { x }
fn plain(x: u32) -> u32 { x }
"#;

fn check(source: &str, error: Option<&str>) {
    let work = Workspace::new();
    work.write("case.prvb", source);
    let out = work.run(&["check", "case.prvb"]);
    let stderr = String::from_utf8_lossy(&out.stderr);
    match error {
        None => assert!(out.status.success(), "{stderr}"),
        Some(expected) => {
            assert!(!out.status.success(), "expected {expected}");
            assert!(stderr.contains(expected), "expected {expected}\n{stderr}");
        }
    }
}

fn case(body: &str, error: Option<&str>) {
    check(&format!("{DECLARATIONS}\n{body}"), error);
}

#[test]
fn keeps_a_borrowed_entry_under_an_explicit_borrow() {
    for body in [
        "let x # a = &look(&h); need(x) # (&a)",
        "let x # {pass: a} = &look(&h); need(x) # (&a)",
        "let x = &look(&h); need(x)",
        "let x # a = &look_mut(&mut h); need(x) # (&a)",
        "let x # a = &mut look_mut(&mut h); need_mut(x) # (&mut a)",
    ] {
        case(&format!("fn test(h: &mut Held) -> u32 {{ {body} }}"), None);
    }
}

#[test]
fn a_plain_call_releases_the_borrow() {
    case(
        "fn test(h: &Held) -> u32 { let x = look(&h); look(&h); plain(look(&h)); x }",
        None,
    );
    case(
        "fn test(h: &Held) -> u32 { let x = look(&h); need(x) }",
        Some("Abort"),
    );
    case(
        "fn test(h: &Held) -> u32 { let x # a = look(&h); x }",
        Some("this name needs an explicit borrow of the call"),
    );
}

#[test]
fn checks_the_mode_and_origin_of_borrowed_entries() {
    case(
        "fn test(h: &Held) -> u32 { let x # a = &mut look(&h); x }",
        Some("gives a shared place"),
    );
    case(
        "fn test(h: &mut Held) -> u32 { let x # a = &look(&h); h.n = 0; need(x) # (&a) }",
        Some("borrow"),
    );
    case(
        "fn bad(a: Abort) -> u32 gives(&Abort) { 0 # (a) }",
        Some("an accessor yielding a place it owns"),
    );
}

#[test]
fn borrowed_gives_package_examples() {
    for (json, error) in [
        (
            include_str!(
                "../../../../litmus-packages/contracts-as-parameters/borrowed-entry-given.accept.json"
            ),
            None,
        ),
        (
            include_str!(
                "../../../../litmus-packages/contracts-as-parameters/borrowed-entry-through-if.reject.json"
            ),
            Some("a borrowed entry does not leave"),
        ),
    ] {
        let fixture: serde_json::Value = serde_json::from_str(json).unwrap();
        check(
            fixture["files"]["app/src/lib.prvb"].as_str().unwrap(),
            error,
        );
    }
}

#[test]
fn trait_implementations_keep_the_entry_mode() {
    let source = r#"
trait Look { fn get(&mut self) -> u32 gives(&Abort); }
impl Look for Held {
    fn get(&mut self) -> u32 gives(&Abort) { self.n # (self.a) }
}
fn test(h: &mut Held) -> u32 {
    let n # a = &h.get();
    need(n) # (&a)
}
"#;
    case(source, None);
    case(
        &source.replace("gives(&Abort) {", "gives(&mut Abort) {"),
        Some("gives a permission"),
    );
}
