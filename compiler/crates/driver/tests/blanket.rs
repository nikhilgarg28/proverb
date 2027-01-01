//! RFC 0244 on generated impls and on an executable generic call.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn a_declared_method_wins() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        format!(
            "{}\nfn main() -> u32 {{ chosen() }}",
            include_str!("../../../../litmus/blanket/bound-method.accept.prvb")
        ),
    );
    let out = w.run(&["run", "main.prvb", "--backend", "c"]);
    assert_eq!(
        out.status.code(),
        Some(3),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn generated_closure_overlaps() {
    let w = Workspace::new();
    w.write(
        "main.prvb",
        r#"trait Step { fn apply(&self, n:u32) -> u32; }
impl<T> Step for T { fn apply(&self, n:u32) -> u32 { n } }
fn run<F: Step>(f:F) -> u32 { f.apply(2u32) }
fn main() -> u32 { run(|n| n) }
"#,
    );
    let out = w.run(&["check", "main.prvb"]);
    let text = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && text.contains("P0235") && text.contains("Step"),
        "{out:?}"
    );
}

#[test]
fn packages() {
    let w = Workspace::new();
    let fixtures =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../litmus-packages/blanket");
    let mut wrong = Vec::new();
    for name in [
        "module.accept",
        "sibling.reject",
        "ordinary-return.reject",
        "downstream.accept",
        "downstream-hit.reject",
        "uncovered.reject",
    ] {
        let case: serde_json::Value =
            serde_json::from_slice(&std::fs::read(fixtures.join(format!("{name}.json"))).unwrap())
                .unwrap();
        let files = serde_json::from_value(case["files"].clone()).unwrap();
        proverb_testkit::package_fixture::materialize(&w.0.join(name), "app", &files).unwrap();
        let out = w.run(&["check", &format!("{name}/app")]);
        let text = String::from_utf8_lossy(&out.stderr);
        let success = match case["error"]["contains"].as_str() {
            Some(why) => {
                !out.status.success() && text.contains(why) && text.contains("app/src/lib.prvb")
            }
            None => out.status.success(),
        };
        if !success {
            wrong.push(format!("{name}: {text}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
