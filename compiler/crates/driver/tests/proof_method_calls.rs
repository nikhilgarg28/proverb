//! RFC 0182 baseline. Ordinary free lemmas must still require every
//! premise that a client will need when calling them as methods.

#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn proof_calls_preserve_strictness_intermediate_arguments_and_snapshots() {
    let workspace = Workspace::new();
    let good = include_str!("proof_method_calls.prvb");
    let check = |source: &str| {
        workspace.write("bounds.prvb", source);
        workspace.run(&["check", "--deny-warnings", "bounds.prvb"])
    };
    let result = check(good);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );

    for (change, expected, source) in [
        // A second occurrence of a duplicate key cannot be a lower bound.
        (
            "weak left comparison",
            "P0312",
            good.replace(
                "small: @(read_at(xs, i, _) < key)",
                "small: @(read_at(xs, i, _) <= key)",
            ),
        ),
        (
            "unrelated intermediate positions",
            "P0312",
            good.replace(", same: @(c === b)", ""),
        ),
        (
            "use after replacement",
            "P0200",
            good.replace("    let before = snap!(x);\n", "")
                .replace("y === u32::model(before)", "y === x"),
        ),
    ] {
        let result = check(&source);
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && error.starts_with(&format!("error[{expected}]")),
            "{change}: {error}"
        );
    }
}

#[test]
fn a_downstream_lower_bound_needs_both_public_lemmas_and_a_strict_cut() {
    let w = Workspace::new();
    for name in ["facts", "client"] {
        std::fs::create_dir_all(w.0.join(name).join("src")).unwrap();
    }
    w.write("facts/Proverb.toml", "[package]\nname = \"facts\"\n");
    w.write(
        "client/Proverb.toml",
        r#"[package]
name = "client"
[dependencies]
facts = { path = "../facts", public = true }
"#,
    );
    // Use the same proofs as the local control, across a public boundary.
    let source = include_str!("proof_method_calls.prvb");
    let (lib, calls) = source.split_at(source.find("pub logic fn certify").unwrap());
    let (certify, _) = calls.split_once("pub prop Link").unwrap();
    let client = format!(
        "use std::logical::{{List, length, read_at}};\nuse facts::{{Sorted, LowerBound, prefix_lt, suffix_ge}};\n{certify}"
    );
    let check = |lib: &str, app: &str, error: Option<&str>| {
        w.write("facts/src/lib.prvb", lib);
        w.write("client/src/lib.prvb", app);
        let result = w.run(&[
            "check",
            "--lib",
            "--manifest-path",
            "client/Proverb.toml",
            "--verify-incremental",
            "--deny-warnings",
            "--timings-json",
            "times.json",
        ]);
        let shown = String::from_utf8_lossy(&result.stderr);
        if let Some(code) = error {
            assert_eq!(result.status.code(), Some(1), "{shown}");
            assert!(shown.contains(&format!("error[{code}]")), "{shown}");
            return;
        }
        assert!(result.status.success(), "{shown}");
    };
    let recomputed = || {
        let report: serde_json::Value =
            serde_json::from_slice(&std::fs::read(w.0.join("times.json")).unwrap()).unwrap();
        report["stages"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["stage"] == "typed-body")
            .unwrap()["recomputed"]
            .as_u64()
            .unwrap()
    };
    check(lib, &client, None);
    assert!(recomputed() > 1);
    check(lib, &client, None);
    assert_eq!(recomputed(), 0);
    // The signature stays fixed. Only the edited body needs typing.
    let edited = lib.replace("pairs(i, j, _)", "let result = pairs(i, j, _);\n    result");
    check(&edited, &client, None);
    assert_eq!(recomputed(), 1);
    // Fix the arguments so the weakened claim fails proof checking.
    let bad = client
        .replace(
            "small: @(read_at(xs, i, _) < key)",
            "small: @(read_at(xs, i, _) <= key)",
        )
        .replace("prefix_lt(sorted", "prefix_lt<xs, i, key>(sorted");
    check(lib, &bad, Some("P0312"));
    check(
        &lib.replace("pub logic fn prefix_lt<", "logic fn prefix_lt<"),
        &client,
        Some("P0103"),
    );
    check(lib, &client, None);
}

#[test]
fn a_proof_can_authorize_a_read_but_cannot_supply_an_arbitrary_witness() {
    let w = Workspace::new();
    let source = include_str!("proof_method_value.prvb");
    let check = |program: &str, error: Option<&str>| {
        w.write("read.prvb", program);
        let out = w.run(&[
            "check",
            "read.prvb",
            "--verify-incremental",
            "--deny-warnings",
        ]);
        let shown = String::from_utf8_lossy(&out.stderr);
        if let Some(code) = error {
            assert_eq!(out.status.code(), Some(1), "{shown}");
            assert!(shown.starts_with(&format!("error[{code}]")), "{shown}");
        } else {
            assert!(out.status.success(), "{shown}");
        }
    };
    check(source, None);
    // The certificate is for this particular position.
    let read = "read_at(xs, i, bound)";
    check(
        &source.replace(read, "read_at(xs, i + 1, bound)"),
        Some("P0312"),
    );
    // The body still computes a Nat, but the caller proves the exact read.
    check(&source.replace(read, "0"), Some("P0312"));
    // The index x belongs to the type. The witness i only exists inside
    // the proof and two inhabitants need not have chosen the same one.
    let hidden = source.replace("    x\n}", "    let Present::At(i) @ _bound = h;\n    i\n}");
    check(&hidden, Some("P0232"));
    check(source, None);
}
