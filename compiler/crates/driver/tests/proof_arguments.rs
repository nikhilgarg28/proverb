//! RFC 0088. Keep the explicit calls as a reference for inferred forms.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn proof_arguments_preserve_order_scope_and_versions() {
    let w = Workspace::new();
    let source = include_str!("proof_arguments.prvb");
    w.write("proof.prvb", source);
    let good = w.run(&["check", "--deny-warnings", "proof.prvb"]);
    assert!(
        good.status.success(),
        "{}",
        String::from_utf8_lossy(&good.stderr)
    );

    for (before, after, expected) in [
        ("sym(hit(i, lo, _))", "sym(hit(1, lo, _))", "P0312"),
        ("let _ok: @Byte", "xs[0] = 0; let _ok: @Byte", "P0312"),
        ("sym<Nat>(first)", "sym<Nat>(first(_))", "P0312"),
        ("sym<Nat>(second(_))", "sym<Nat>(second)", "P0200"),
        ("sym<Nat>(third(_))", "sym<Nat>(third)", "P0200"),
        ("-> @(b === a)", "-> @(a === b)", "P0312"),
        ("_h: @(a == b)", "_h: @(a == a)", "P0312"),
        (
            "let copy # (h) = same(original);",
            "let mut copy # (h) = same(original);\n    copy = 0u32;",
            "P0200",
        ),
        ("left == right {", "left != right {", "P0200"),
        ("@(0 === xs[0])", "@(1 === xs[0])", "P0200"),
        ("prove!(0 === 0) by sym", "prove!(0 === 1) by sym", "P0200"),
        (
            "    exact<Nat>(p.same)",
            "    exact<Nat>(_other.same)",
            "P0312",
        ),
        (
            "= exact<Nat>(p.same);",
            "= exact<Nat>(_other.same);",
            "P0200",
        ),
        ("exact<Nat, a, b>({ h })", "exact(_)", "P0281"),
        (
            "None => {}",
            "None => { prove!(out[0] === byte); }",
            "P0312",
        ),
        ("out[0] = byte;", "out[0] = 0;", "P0200"),
        (
            "arbitrary<Nat>(identity(0))",
            "arbitrary(identity(0))",
            "P0312",
        ),
        (
            "None => return,",
            "None => { let _bad: @(byte === out[0]) = sym(prefix(0, _, _)); },",
            "P0200",
        ),
        (
            "let result # (_, prefix) = emit(byte, &mut out, enabled);",
            "let mut result # (_, prefix) = emit(byte, &mut out, enabled);\n    result = Some(1usize);",
            "P0200",
        ),
        (
            "let _selected:",
            "out[0] = 0;\n                let _selected:",
            "P0200",
        ),
        (
            "let result # (_, prefix)",
            "let result # (prefix, _)",
            "P0200",
        ),
        (
            "let _eq: @(byte === out[0])",
            "out[0] = 0;\n                let _eq: @(byte === out[0])",
            "P0200",
        ),
        (
            "let _direct: @(byte === out[0])",
            "out[0] = 0;\n                let _direct: @(byte === out[0])",
            "P0200",
        ),
        (
            "let _projected: @(byte === out[0])",
            "out[0] = 0;\n                let _projected: @(byte === out[0])",
            "P0200",
        ),
    ] {
        assert_eq!(source.matches(before).count(), 1, "{before}");
        w.write("proof.prvb", source.replace(before, after));
        let out = w.run(&["check", "--verify-incremental", "proof.prvb"]);
        let diagnostic = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && diagnostic.contains(&format!("error[{expected}]")),
            "{after}: {diagnostic}"
        );
    }
    // Return to the original file in the same cache after rejected edits.
    w.write("proof.prvb", source);
    let restored = w.run(&[
        "check",
        "--deny-warnings",
        "--verify-incremental",
        "proof.prvb",
    ]);
    assert!(
        restored.status.success(),
        "{}",
        String::from_utf8_lossy(&restored.stderr)
    );
}

#[test]
fn a_block_exports_its_claim_but_not_its_bindings() {
    let w = Workspace::new();
    let source = include_str!("proof_claims.prvb");
    let check = |text: &str, expected: Option<&str>| {
        w.write("claims.prvb", text);
        let out = w.run(&[
            "check",
            "--verify-incremental",
            "--deny-warnings",
            "claims.prvb",
        ]);
        let diagnostic = String::from_utf8_lossy(&out.stderr);
        if let Some(code) = expected {
            assert!(
                !out.status.success() && diagnostic.contains(&format!("error[{code}]")),
                "{diagnostic}"
            );
        } else {
            assert!(out.status.success(), "{diagnostic}");
        }
    };
    check(source, None);
    for (from, to, code) in [
        ("_h: @(a == b)", "_h: @(a == a)", "P0312"),
        ("h: @(next(n) === n + 1)", "h: @(n === n)", "P0312"),
        ("prove!(a == b) by h", "prove!(_) by h", "P0281"),
        (
            "with_evidence(a: Nat, b: Nat, h: @(a == b))",
            "with_evidence(a: Nat, b: Nat, h: @(a == a))",
            "P0200",
        ),
        (
            "let q: @(a == b) = h;",
            "let a = b; let q: @(a == a) = _;",
            "P0281",
        ),
        (
            "            prove!(a == b)",
            "            prove!(a == b);",
            "P0200",
        ),
    ] {
        assert_eq!(source.matches(from).count(), 1, "{from}");
        check(&source.replace(from, to), Some(code));
    }
    check(source, None);
}

#[test]
fn stated_signatures_cross_package_boundaries_and_keep_captured_values() {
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
    let lib = include_str!("proof_facts.prvb");
    let client = include_str!("proof_client.prvb");
    let check = |library: &str, caller: &str, error: Option<&str>| {
        w.write("facts/src/lib.prvb", library);
        w.write("client/src/lib.prvb", caller);
        let out = w.run(&[
            "check",
            "--lib",
            "--manifest-path",
            "client/Proverb.toml",
            "--verify-incremental",
            "--deny-warnings",
        ]);
        let shown = String::from_utf8_lossy(&out.stderr);
        if let Some(code) = error {
            assert_eq!(out.status.code(), Some(1), "{shown}");
            assert!(shown.contains(&format!("error[{code}]")), "{shown}");
        } else {
            assert!(out.status.success(), "{shown}");
        }
    };
    let edit = |source: &str, old: &str, new: &str| {
        assert_eq!(source.matches(old).count(), 1, "{old}");
        source.replace(old, new)
    };
    check(lib, client, None);
    check(lib, client, None);
    check(
        &edit(lib, "@(x == r)) {\n    x", "@(x == r)) {\n    let y = x; y"),
        client,
        None,
    );
    // The function still verifies with a weaker guarantee, its caller must fail.
    check(&edit(lib, "@(x == r)", "@(x == x)"), client, Some("P0200"));
    check(&edit(lib, "pub same:", "same:"), client, Some("P0204"));
    // The public contract now requires one more proof. The generated
    // guard already has the same domain. The old call must stop working.
    let premise = lib.replace(
        "0 < xs.len() && xs[0] === x",
        "0 < xs.len() && (0 < xs.len() ==> xs[0] === x)",
    );
    check(&premise, client, Some("P0200"));
    check(
        &premise,
        &edit(client, "sym<Nat>(hit)", "sym<Nat>(hit(_))"),
        None,
    );
    check(lib, client, None);
    for (old, new, diagnostic) in [
        ("@(x === xs[0])", "@(x === 42)", Some("P0200")),
        ("let _ok:", "xs[0] = 0; let _ok:", Some("P0200")),
        (
            "None => return,",
            "None => { let all = read(_); let _hit = right(all); },",
            Some("P0200"),
        ),
        (
            "let r # (read) = facts::peek(&xs);",
            "let mut r # (read) = facts::peek(&xs); r = Some(0u8);",
            Some("P0200"),
        ),
        ("-> @(b === a)", "-> @(a === b)", Some("P0312")),
        ("    exact(p.same)", "    exact(_other.same)", Some("P0312")),
        ("= exact(p.same);", "= exact(_other.same);", Some("P0200")),
        (
            "let value # (h) = copy(original);",
            "let mut value # (h) = copy(original); value = 0u32;",
            Some("P0200"),
        ),
        (
            "let value # (h) = copy(original);",
            "let value # (h) = copy(original); let _first: @(original === value) = exact(h); let value = 0u32;",
            Some("P0200"),
        ),
        (
            "branch(left: u32, right: u32) {\n    if h: left == right {",
            "branch(mut left: u32, right: u32) {\n    if h: left == right { left = 0u32;",
            Some("P0200"),
        ),
        (
            "branch(left: u32, right: u32)",
            "branch(left: i32, right: i32)",
            None,
        ),
        ("    exact(p.same)", "    exact({ p.same })", None),
        ("exact(give(b, a, h))", "exact({ give(b, a, h) })", None),
        ("sym(h(0))", "sym(h(1))", Some("P0200")),
        ("facts::step(_middle)", "facts::step(_other)", Some("P0200")),
        (
            "let _middle # (first) = facts::step(original);",
            "let mut _middle # (first) = facts::step(original); _middle = 0u32;",
            Some("P0200"),
        ),
    ] {
        check(lib, &edit(client, old, new), diagnostic);
    }
    check(lib, client, None);
}

#[test]
fn wide_signatures_keep_distinct_and_repeated_slots() {
    // Exercise the indexed lookup. Each proof mentions only its own
    // parameter. A final proof repeats the first and the last.
    let w = Workspace::new();
    let params = (0..16).map(|i| format!("x{i}: Nat")).collect::<Vec<_>>();
    let proofs = (0..16)
        .map(|i| format!("_p{i}: @(x{i} == x{i})"))
        .collect::<Vec<_>>();
    let args = (0..16)
        .map(|i| if i % 2 == 0 { "ha" } else { "hb" })
        .collect::<Vec<_>>();
    let source = format!(
        "logic fn wide<{}>({}, _last: @(x0 == x15)) -> @(true) {{ _ }}
         fn claim(x: u32) gives(@(x == x)) {{}}
         pub fn client(a: u32, b: u32) needs(h: @(a == b)) {{
             let () # (ha) = claim(a);
             let () # (hb) = claim(b);
             let _ok: @(true) = wide({}, h);
         }}",
        params.join(", "),
        proofs.join(", "),
        args.join(", ")
    );
    for (program, success) in [
        (&source, true),
        (&source.replace("hb, h);", "ha, h);"), false),
    ] {
        w.write("wide.prvb", program);
        let out = w.run(&[
            "check",
            "--verify-incremental",
            "--deny-warnings",
            "wide.prvb",
        ]);
        let diagnostic = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), success, "{diagnostic}");
        if !success {
            assert!(diagnostic.contains("error[P0200]"), "{diagnostic}");
        }
    }
}
