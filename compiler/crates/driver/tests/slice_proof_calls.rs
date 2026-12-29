//! RFC 0181. Check the std interface, then exercise the same source
//! across a mutable package boundary to test incremental invalidation.

#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn standard_range_lemmas_check_both_offsets_and_the_end_of_the_range() {
    let workspace = Workspace::new();
    let good = include_str!("slice_proof_calls.prvb");
    let check = |source: &str| {
        workspace.write("page.prvb", source);
        workspace.run(&["check", "--deny-warnings", "page.prvb"])
    };
    let result = check(good);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );

    // Pin the index explicitly when weakening the bound. Otherwise the
    // matcher rejects the argument before trying the actual obligation.
    let explicit = good.replace(
        "at(same, inside)",
        "at<Nat, a, 0, b, 0, n, i>(same, inside)",
    );
    let result = check(&explicit);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );

    for (change, source) in [
        (
            "wrong intermediate offset",
            good.replace("bc: @(RangeEq(b, 0,", "bc: @(RangeEq(b, 1,"),
        ),
        (
            "gap in the destination",
            good.replace(
                "next: @(RangeEq(a, m, b, m,",
                "next: @(RangeEq(a, m, b, m + 1,",
            ),
        ),
        (
            "one past the range",
            explicit.replace("inside: @(i < n)", "inside: @(i <= n)"),
        ),
        (
            "one past the slice",
            good.replace("bound: @(i < length", "bound: @(i <= length"),
        ),
        (
            "clipped destination cannot recover the requested count",
            good.replace("bf: @(w + n <= length(b))", "bf: @(w + n <= length(b) + 1)")
                .replace(
                    "from_sublist(ab, af, bf)",
                    "from_sublist<Nat, a, u, b, w, n>(ab, af, _)",
                ),
        ),
        (
            "different inner offsets",
            good.replace(
                "b.sublist(w, w + n).sublist(i, j)",
                "b.sublist(w, w + n).sublist(i + 1, j)",
            ),
        ),
    ] {
        assert_ne!(source, good, "{change} must exercise its edit");
        let result = check(&source);
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && error.starts_with("error[P0312]"),
            "{change}: {error}"
        );
    }
}

#[test]
fn downstream_range_calls_require_a_public_lemma_and_matching_offsets() {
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
    let source = include_str!("slice_proof_calls.prvb");
    let lib = include_str!("../../../../std/range_eq.prvb");
    let client = source.replace("std::logical::range_eq::", "facts::");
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
    let edited = lib.replace(
        "trans(sym(left), trans(cells(j, inside), right))",
        "let result = trans(sym(left), trans(cells(j, inside), right));\n    result",
    );
    check(&edited, &client, None);
    assert_eq!(recomputed(), 1);
    let bad = client.replace("bc: @(RangeEq(b, 0,", "bc: @(RangeEq(b, 1,");
    check(lib, &bad, Some("P0312"));
    check(
        &lib.replace("pub logic fn compose<", "logic fn compose<"),
        &client,
        Some("P0103"),
    );
    check(lib, &client, None);
}
