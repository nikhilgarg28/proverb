use std::path::PathBuf;
use std::process::Command;

fn fixture(name: &str) -> String {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../litmus-core")
        .join(name)
        .display()
        .to_string()
}
fn run(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_proverb"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn stage_outputs_and_core_rejection() {
    let good = fixture("plain-values.accept.json");
    let out = run(&["erase", "--threads", "2", &good]);
    assert!(out.status.success());
    let ir: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(
        ir["functions"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["name"] == "main")
    );
    let out = run(&["emit-c", &good]);
    assert!(out.status.success());
    assert!(String::from_utf8(out.stdout).unwrap().contains("uint32_t"));
    let bad = fixture("arithmetic-on-bool-is-not-a-primitive.reject.json");
    let out = run(&["erase", &bad]);
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    assert_eq!(
        String::from_utf8(out.stderr).unwrap(),
        format!(
            "error[P0900]: core rejected the program: main: add: unsupported primitive or operand type\n  --> {bad}\nhelp: If this core was produced from source, this is a compiler bug; include the input file in a report.\n"
        )
    );
    let out = run(&["erase", "--json", &bad]);
    assert!(!out.status.success());
    assert!(out.stderr.is_empty());
    let e: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        e,
        serde_json::json!({"code":"P0900","file":bad,"message":"core rejected the program: main: add: unsupported primitive or operand type","help":"If this core was produced from source, this is a compiler bug; include the input file in a report."})
    );
}

#[test]
fn unbound_trusted_code_is_reported_in_both_renderings() {
    for code in ["P0900", "P0901"] {
        let explained = run(&["explain", code]);
        assert!(explained.status.success());
        assert!(
            String::from_utf8(explained.stdout)
                .unwrap()
                .starts_with(&format!("# {code}: "))
        );
    }
    let file = fixture("linear-value-consumed.accept.json");
    let out = run(&["emit-c", &file]);
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    assert_eq!(
        String::from_utf8(out.stderr).unwrap(),
        format!(
            "error[P0901]: mint: no trusted runtime binding was supplied\n  --> {file}\nhelp: Check the supported core fragment and trusted runtime bindings; use `proverb explain P0901`.\n"
        )
    );
    let out = run(&["emit-c", "--json", &file]);
    assert!(!out.status.success());
    assert!(out.stderr.is_empty());
    let e: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(
        e,
        serde_json::json!({"code":"P0901","file":file,"message":"mint: no trusted runtime binding was supplied","help":"Check the supported core fragment and trusted runtime bindings; use `proverb explain P0901`."})
    );
    assert!(!run(&["erase", "--threads", "bad", &file]).status.success());
}
