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

#[test]
fn foreign_headers_and_rejections_are_reported_before_erasure() {
    let good = fixture("a-standalone-published-struct-and-aliases.accept.json");
    let out = run(&["emit-header", &good]);
    assert!(out.status.success());
    let header = String::from_utf8(out.stdout).unwrap();
    assert!(
        header.contains("ProverbPair")
            && header.contains("ProverbAlias")
            && header.contains("ProverbCount")
    );
    assert!(!header.contains("pv_f"));
    let bad = fixture("an-extern-with-a-true-needs-proposition.reject.json");
    for command in ["erase", "emit-c", "emit-header"] {
        let text = run(&[command, &bad]);
        assert!(!text.status.success());
        assert!(text.stdout.is_empty());
        let expected = "core rejected the program: foreign_identity: defined extern functions cannot have a nonempty needs block";
        assert_eq!(
            String::from_utf8(text.stderr).unwrap(),
            format!(
                "error[P0900]: {expected}\n  --> {bad}\nhelp: If this core was produced from source, this is a compiler bug; include the input file in a report.\n"
            )
        );
        let json = run(&[command, "--json", &bad]);
        assert!(!json.status.success());
        let e: serde_json::Value = serde_json::from_slice(&json.stdout).unwrap();
        assert_eq!(e["code"], "P0900");
        assert_eq!(e["message"], expected);
        assert!(json.stderr.is_empty());
    }
}

#[test]
fn publication_errors_belong_to_the_backend() {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../testkit/tests/publication/duplicate-foreign-export-names.json")
        .display()
        .to_string();
    assert!(run(&["erase", &file]).status.success());
    for command in ["emit-c", "emit-header"] {
        let expected = "proverb_identity: foreign export name is duplicated";
        let out = run(&[command, &file]);
        assert!(!out.status.success());
        assert!(out.stdout.is_empty());
        assert_eq!(
            String::from_utf8(out.stderr).unwrap(),
            format!(
                "error[P0901]: {expected}\n  --> {file}\nhelp: Check the supported core fragment and trusted runtime bindings; use `proverb explain P0901`.\n"
            )
        );
        let out = run(&[command, "--json", &file]);
        assert!(!out.status.success());
        assert!(out.stderr.is_empty());
        let e: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(e["code"], "P0901");
        assert_eq!(e["message"], expected);
    }
}
