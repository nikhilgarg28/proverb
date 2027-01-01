//! Compare the manifest compiler with Lean for public dependency rules.

use super::{Scratch, check, every, package, proverb, reference, rustc, write};
use serde_json::{Value, json};
use std::path::Path;

struct ExposureCase {
    label: String,
    app: &'static str,
    binary: bool,
    direct: bool,
    bridge: bool,
    forwarded: bool,
    model: Value,
    exposes_wire: bool,
}

impl ExposureCase {
    fn execute(&self, site: &Path) {
        package(
            &site.join("wire"),
            "wire",
            "",
            "#[derive(Copy)] pub extern struct Packet { pub value: u32 }\n
             pub logic fn claim(n: Nat) -> Prop { n === n }",
        );
        package(
            &site.join("bridge"),
            "bridge",
            &format!(
                "[dependencies]\nwire = {{ path = \"../wire\", public = {} }}\n",
                self.forwarded
            ),
            "pub fn marker() {}",
        );
        let app = site.join("app");
        let deps = format!(
            "[dependencies]\nwire = {{ path = \"../wire\", public = {} }}\n\
             bridge = {{ path = \"../bridge\", public = {} }}\n",
            self.direct, self.bridge,
        );
        package(&app, "app", &deps, if self.binary { "" } else { self.app });
        if self.binary {
            write(
                &app,
                "src/main.prvb",
                format!("{}\nfn main() {{}}", self.app),
            );
        }
        let out = proverb(
            &app,
            if self.binary {
                &["--bin", "app"]
            } else {
                &["--lib"]
            },
        );
        check(
            &self.label,
            "Proverb",
            &out,
            self.exposes_wire.then_some("P0105"),
        );
        if self.exposes_wire {
            let diag: Value = serde_json::from_slice(&out.stdout).unwrap();
            let message = diag["message"].as_str().unwrap();
            assert!(
                message.contains("private dependency"),
                "{}: {diag}",
                self.label
            );
            let notes = diag["notes"].as_array().unwrap();
            assert!(
                notes
                    .iter()
                    .filter_map(Value::as_str)
                    .any(|note| note.contains("`wire`")),
                "{}: {diag}",
                self.label
            );
            let file = Path::new(diag["file"].as_str().unwrap())
                .canonicalize()
                .unwrap();
            assert!(
                file.starts_with(app.canonicalize().unwrap()),
                "{}: {diag}",
                self.label
            );
        }
    }
}

fn cases() -> Vec<ExposureCase> {
    // Each tuple describes source, target, model roots/edges, an optional
    // associated implementation, and whether the source exposes wire.
    let modes = [
        (
            "signature",
            "pub fn identity(x: wire::Packet) -> wire::Packet { x }",
            false,
            false,
            vec!["entry"],
            vec![("entry", "packet")],
            false,
            true,
        ),
        (
            "private body",
            "pub fn entry() { let value = wire::Packet { value: 1u32 }; }",
            false,
            false,
            vec!["entry"],
            vec![],
            false,
            false,
        ),
        (
            "private field",
            "pub struct Holder { payload: wire::Packet }",
            false,
            false,
            vec!["holder"],
            vec![],
            false,
            false,
        ),
        (
            "inferred public field",
            "
            mod hidden {
                pub struct Holder { pub payload: wire::Packet }
                pub fn get(x: wire::Packet) -> Holder { Holder { payload: x } }
            }
            pub fn entry() -> hidden::Holder { hidden::get(wire::Packet { value: 1u32 }) }",
            false,
            false,
            vec!["entry"],
            vec![("entry", "holder"), ("holder", "packet")],
            false,
            true,
        ),
        (
            "private module without a public path",
            "
            mod hidden { pub fn f(x: wire::Packet) -> wire::Packet { x } }",
            false,
            false,
            vec![],
            vec![("entry", "packet")],
            false,
            false,
        ),
        (
            "named re-export",
            "pub use wire::Packet;",
            false,
            false,
            vec!["entry"],
            vec![("entry", "packet")],
            false,
            true,
        ),
        (
            "contract",
            "pub fn entry() needs(@(wire::claim(0))) {}",
            false,
            false,
            vec!["entry"],
            vec![("entry", "claim")],
            false,
            true,
        ),
        (
            "associated output",
            "
            pub trait Read { type Output; }
            mod hidden {
                pub struct Holder {}
                impl crate::Read for Holder { type Output = wire::Packet; }
            }
            pub use hidden::Holder;",
            false,
            false,
            vec!["holder", "trait"],
            vec![("impl", "packet")],
            true,
            true,
        ),
        (
            "unreachable associated output",
            "
            pub trait Read { type Output; }
            mod hidden {
                pub struct Holder {}
                impl crate::Read for Holder { type Output = wire::Packet; }
            }",
            false,
            false,
            vec!["trait"],
            vec![("impl", "packet")],
            true,
            false,
        ),
        (
            "ordinary executable API",
            "pub fn identity(x: wire::Packet) -> wire::Packet { x }",
            true,
            false,
            vec![],
            vec![("entry", "packet")],
            false,
            false,
        ),
        (
            "C executable API",
            "pub extern fn identity(x: wire::Packet) -> wire::Packet { x }",
            true,
            true,
            vec!["entry"],
            vec![("entry", "packet")],
            false,
            true,
        ),
        (
            "private field in a C layout",
            "#[derive(Copy)] pub extern struct Holder { payload: wire::Packet }",
            true,
            true,
            vec!["holder"],
            vec![("holder", "packet")],
            false,
            true,
        ),
        (
            "transitive private fields in a C layout",
            "#[derive(Copy)] extern struct Inner { packet: wire::Packet }
             #[derive(Copy)] pub extern struct Holder { inner: Inner }",
            true,
            true,
            vec!["holder"],
            vec![("holder", "inner"), ("inner", "packet")],
            false,
            true,
        ),
    ];
    let mut cases = Vec::new();
    for (mode, source, binary, foreign, roots, refs, implements, reaches_wire) in modes {
        for direct in [false, true] {
            for bridge in [false, true] {
                for forwarded in [false, true] {
                    cases.push(ExposureCase {
                        label: format!("{mode}, direct={direct}, bridge={bridge}, forwarded={forwarded}"),
                        app: source,
                        binary,
                        direct,
                        bridge,
                        forwarded,
                        exposes_wire: reaches_wire && !(direct || bridge && forwarded),
                        model: json!({
                            "kind":"exposure",
                            "origin":"app",
                            "owners":[["entry","app"],["holder","app"],["inner","app"],["trait","app"],["impl","app"],
                                      ["packet","wire"],["claim","wire"]],
                            "roots":roots,
                            "refs":refs.iter().map(|&(from,to)| json!({"declaring":from,"referenced":to})).collect::<Vec<_>>(),
                            "impls":implements.then(|| json!({"declaration":"impl","localInputs":["holder","trait"]}))
                                .into_iter().collect::<Vec<_>>(),
                            "foreign":foreign,
                            "edges":[{"source":"app","target":"wire","isPublic":direct},
                                     {"source":"app","target":"bridge","isPublic":bridge},
                                     {"source":"bridge","target":"wire","isPublic":forwarded}],
                        }),
                    });
                }
            }
        }
    }
    cases
}

#[test]
fn public_dependency_paths_and_exposure_are_enforced() {
    let scratch = Scratch::new();
    every(
        &cases(),
        |case| &case.label,
        |index, case| case.execute(&scratch.0.join(index.to_string())),
    );
}

#[test]
#[ignore = "requires the executable Lean reference"]
fn manifest_dependency_exposure_agrees_with_lean() {
    let scratch = Scratch::new();
    let cases = cases();
    let queries: Vec<_> = cases.iter().map(|c| &c.model).collect();
    for (index, (case, leaked)) in cases.iter().zip(reference(&queries, &scratch)).enumerate() {
        let expected = if case.exposes_wire {
            json!(["wire"])
        } else {
            json!([])
        };
        assert_eq!(leaked, expected, "{}: {}", case.label, case.model);
        case.execute(&scratch.0.join(index.to_string()));
    }
}

#[test]
fn private_dependency_exposure_is_an_intentional_rust_divergence() {
    let scratch = Scratch::new();
    let wire = scratch.0.join("wire");
    let app = scratch.0.join("app");
    let packet = "pub struct Packet {}";
    let api = "pub fn echo(p: wire::Packet) -> wire::Packet { p }";
    package(&wire, "wire", "", packet);
    package(
        &app,
        "app",
        "[dependencies]\nwire = { path = \"../wire\" }\n",
        api,
    );
    write(&wire, "src/lib.rs", packet);
    write(&app, "src/lib.rs", api);
    check("dependency", "rustc", &rustc(&wire, "wire", &[]), None);
    check(
        "public API returning a dependency type",
        "rustc",
        &rustc(&app, "app", &[("wire", &wire.join("libwire.rmeta"))]),
        None,
    );
    check(
        "public API returning a private dependency type",
        "Proverb",
        &proverb(&app, &[]),
        Some("P0105"),
    );
    package(
        &app,
        "app",
        "[dependencies]\nwire = { path = \"../wire\", public = true }\n",
        api,
    );
    check(
        "same API after public authorization",
        "Proverb",
        &proverb(&app, &[]),
        None,
    );
}

#[test]
fn authorization_follows_resolved_instances_through_aliases() {
    let scratch = Scratch::new();
    let a = scratch.0.join("a");
    let b = scratch.0.join("b");
    let app = scratch.0.join("app");
    for instance in [&a, &b] {
        package(instance, "wire", "", "pub struct Packet {}");
    }
    let source = "pub fn echo(p: second::Packet) -> first::Packet { p }";
    let deps = "[dependencies]\nfirst = { path = \"../a\", public = true }\n";
    for (path, expected) in [("b", Some("P0105")), ("a", None)] {
        // The graph still contains the same public edge to 'a'. Only the
        // identity of the private alias changes between these cases.
        package(
            &app,
            "app",
            &format!("{deps}second = {{ path = \"../{path}\" }}\n"),
            source,
        );
        check(
            "private alias uses the exact public instance",
            "Proverb",
            &proverb(&app, &[]),
            expected,
        );
    }
    package(
        &app,
        "app",
        &format!("{deps}second = {{ path = \"../b\", public = true }}\n"),
        source,
    );
    let rejected = proverb(&app, &[]);
    check(
        "equal spellings from distinct public instances",
        "Proverb",
        &rejected,
        Some("P0200"),
    );
    assert!(
        String::from_utf8_lossy(&rejected.stdout).contains("different resolved package instance")
    );
}
