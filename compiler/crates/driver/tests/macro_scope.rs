//! A template can hold a reference until placement. A completed block
//! does not put its bindings in scope in the next fragment.
#[path = "common/workspace.rs"]
mod workspace;

use std::fs;
use workspace::Workspace;

#[test]
fn an_imported_fragment_needs_a_live_binding_at_placement() {
    let project = Workspace::new();
    for package in ["tools", "app"] {
        fs::create_dir_all(project.0.join(package).join("src")).unwrap();
    }
    project.write("tools/Proverb.toml", "[package]\nname = \"tools\"\n");
    project.write(
        "app/Proverb.toml",
        r#"manifest-version = 1
[package]
name = "app"

[dependencies]
tools = { path = "../tools" }
"#,
    );
    let template = r#"use std::macros::{Expr, Var};
pub macro fn pick(e: Expr<u32>) -> Expr<u32> {
    let t: Var<u32> = Var::new("t");
    let inner: Expr<u32> = `{ let $t = $e; $t }`;
    let kept: Expr<u32> = `$t`;
    `{ let $t = $inner; $kept }`
}
"#;
    let expired = template.replace("let $t = $inner", "let _ = $inner");
    // A caller binding with the same spelling cannot supply the missing Var.
    project.write(
        "app/src/main.prvb",
        "use tools::pick;\nfn main() -> u32 { let t = 43u32; pick!(t) }\n",
    );
    // Keep the client unchanged across all four runs. The lifetime of
    // the binding in the provider determines whether the call succeeds.
    for (provider, want) in [(template, 43), (&expired, 1), (template, 43), (&expired, 1)] {
        project.write("tools/src/lib.prvb", provider);
        let output = project.run(&["run", "app", "--backend", "cranelift", "--threads", "1"]);
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(want), "{err}");
        if want == 1 {
            assert_eq!(err.matches("error[").count(), 1, "{err}");
            assert!(err.contains("error[P0272]"), "{err}");
            assert!(
                err.contains("variable t is outside the scope of its declaration"),
                "{err}"
            );
            assert!(err.contains("pick!(t)"), "{err}");
        }
    }
}
