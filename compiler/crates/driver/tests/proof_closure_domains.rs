//! A quantified variable has its written domain before an operator needs it.
#[path = "common/workspace.rs"]
mod workspace;
use workspace::Workspace;

#[test]
fn direct_quantifiers_keep_their_domain_through_shadowing() {
    let ws = Workspace::new();
    let src = r#"pub logic fn shift(h: @(forall |j: Nat| j === j)) -> @(forall |n: Nat| n + 0 === n + 0) {
    |i| h(i + 0)
}

pub fn check() {
    let zero: @(forall |n: Nat| n === n) = |_n| _;
    let signed: @(forall |x: Int| x === x) = |_x| _;
    let _ok: @(forall |n: Nat| n + 0 === n + 0) = |i| {
        let _signed: @(forall |x: Int| x + 0 === x + 0) = |i| signed(i + 0);
        zero(i + 0)
    };
}"#;
    for (text, error) in [
        (src.to_owned(), None),
        (
            src.replace("|i| h(", "|i: Nat| h(")
                .replace("|i| {", "|i: Nat| {")
                .replace("|i| signed", "|i: Int| signed"),
            None,
        ),
        (src.replace("h(i + 0)", "h(i + 1)"), Some("P0312")),
        (src.replace("zero(i + 0)", "zero(i + 1)"), Some("P0200")),
        (src.replace("signed(i + 0)", "signed(i + 1)"), Some("P0200")),
        (src.to_owned(), None),
    ] {
        ws.write("client.prvb", text);
        let out = ws.run(&[
            "check",
            "--verify-incremental",
            "--deny-warnings",
            "client.prvb",
        ]);
        let diag = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), error.is_none(), "{diag}");
        if let Some(code) = error {
            assert!(diag.contains(&format!("error[{code}]")), "{diag}");
        }
    }
}

#[test]
fn constructor_part_tracks_the_quantifier_in_the_dependency() {
    let ws = Workspace::new();
    for name in ["facts", "client"] {
        std::fs::create_dir_all(ws.0.join(name).join("src")).unwrap();
    }
    ws.write("facts/Proverb.toml", "[package]\nname = \"facts\"\n");
    ws.write(
        "client/Proverb.toml",
        r#"[package]
name = "client"
[dependencies]
facts = { path = "../facts", public = true }
"#,
    );
    let lib = r#"pub prop P() {
    Step => {
        true && forall |i: Nat| i + 0 === i + 0
    }
}"#;
    let src = r#"use facts::P;
pub fn client() {
    let h: @(forall |i: Nat| i === i) = |_i| _;
    let _ok: @P() = P::Step @ (_, |i| h(i + 0));
}"#;
    let check = |library: &str, client: &str, pass: bool| {
        ws.write("facts/src/lib.prvb", library);
        ws.write("client/src/lib.prvb", client);
        let out = ws.run(&[
            "check",
            "--lib",
            "--manifest-path",
            "client/Proverb.toml",
            "--verify-incremental",
            "--deny-warnings",
        ]);
        let diag = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), pass, "{diag}");
        if !pass {
            assert!(diag.contains("error[P0200]"), "{diag}");
        }
    };
    check(lib, src, true);
    check(lib, &src.replace("h(i + 0)", "h(i + 1)"), false);
    let signed = lib.replace("Nat", "Int");
    check(&signed, src, false);
    check(&signed, &src.replace("Nat", "Int"), true);
    check(lib, src, true);
}
