//! File layout, cross-crate re-exports and dependency anchors.

use super::{Scratch, check, package, proverb, run, rustc, write};
use std::process::Command;

#[test]
fn exported_names_and_crate_privacy_agree_with_rustc() {
    let scratch = Scratch::new();
    let library = scratch.0.join("library");
    let source = "
        mod detail {
            pub fn exported() -> u32 { 7u32 }
            pub(crate) fn crate_only() {}
        }
        pub use crate::detail::exported;
    ";
    package(&library, "upstream", "", source);
    write(&library, "src/lib.rs", source);
    check(
        "library setup",
        "rustc",
        &rustc(&library, "upstream", &[]),
        None,
    );
    let metadata = library.join("libupstream.rmeta");
    for (index, (source, errors)) in [
        ("fn probe() -> u32 { upstream::exported() }", None),
        (
            "fn probe() -> u32 { upstream::detail::exported() }",
            Some(("E0603", "P0102")),
        ),
        (
            "fn probe() { upstream::detail::crate_only(); }",
            Some(("E0603", "P0102")),
        ),
        (
            "mod upstream { pub fn exported() -> bool { true } }\n
          use ::upstream::exported; fn probe() -> u32 { exported() }",
            None,
        ),
        (
            "mod upstream { pub fn exported() -> bool { true } }\n
          use crate::upstream::exported; fn probe() -> bool { exported() }",
            None,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let label = format!("cross-crate lookup {index}");
        let client = scratch.0.join(format!("client-{index}"));
        package(
            &client,
            "client",
            "[dependencies]\nupstream = { path = \"../library\" }\n",
            source,
        );
        write(&client, "src/lib.rs", source);
        check(
            &label,
            "rustc",
            &rustc(&client, "client", &[("upstream", &metadata)]),
            errors.map(|(rust, _)| rust),
        );
        check(
            &label,
            "Proverb",
            &proverb(&client, &[]),
            errors.map(|(_, proverb)| proverb),
        );
    }
    // A crate-only item is accessible to the library's own root, but even a
    // public module path cannot make it accessible to another crate.
    let source = "pub mod detail { pub(crate) fn f() {} } fn probe() { detail::f(); }";
    package(&library, "upstream", "", source);
    write(&library, "src/lib.rs", source);
    check(
        "crate-private inside",
        "rustc",
        &rustc(&library, "upstream", &[]),
        None,
    );
    check(
        "crate-private inside",
        "Proverb",
        &proverb(&library, &[]),
        None,
    );
    let client = scratch.0.join("crate-private-outside");
    let source = "fn probe() { upstream::detail::f(); }";
    package(
        &client,
        "client",
        "[dependencies]\nupstream = { path = \"../library\" }\n",
        source,
    );
    write(&client, "src/lib.rs", source);
    check(
        "crate-private outside",
        "rustc",
        &rustc(&client, "client", &[("upstream", &metadata)]),
        Some("E0603"),
    );
    check(
        "crate-private outside",
        "Proverb",
        &proverb(&client, &[]),
        Some("P0102"),
    );
}

#[test]
fn module_files_agree_with_rustc() {
    let scratch = Scratch::new();
    for (index, (source, paths, errors)) in [
        (
            "mod detail; fn probe() -> u32 { detail::f() }",
            &["detail"][..],
            None,
        ),
        (
            "mod detail; fn probe() -> u32 { detail::f() }",
            &["detail/mod"][..],
            None,
        ),
        (
            "mod detail;",
            &["detail", "detail/mod"][..],
            Some(("E0761", "P0903")),
        ),
        ("mod detail;", &[][..], Some(("E0583", "P0903"))),
        (
            "#[path = \"picked.EXT\"] mod detail; fn probe() -> u32 { detail::f() }",
            &["picked", "detail"][..],
            None,
        ),
        (
            "#[path = \"picked.EXT\"] mod detail;",
            &["detail"][..],
            Some(("missing explicit module file", "P0903")),
        ),
        ("#[cfg(any())] mod detail;", &[][..], None),
    ]
    .into_iter()
    .enumerate()
    {
        let root = scratch.0.join(index.to_string());
        let label = format!("module file choice {index}");
        package(&root, "fixture", "", &source.replace("EXT", "prvb"));
        write(&root, "src/lib.rs", source.replace("EXT", "rs"));
        for path in paths {
            let result = if *path == "detail" && paths.contains(&"picked") {
                "bool { true }"
            } else {
                "u32 { 7u32 }"
            };
            let file = format!("pub fn f() -> {result}");
            write(&root, &format!("src/{path}.rs"), &file);
            write(&root, &format!("src/{path}.prvb"), &file);
        }
        check(
            &label,
            "rustc",
            &rustc(&root, "fixture", &[]),
            errors.map(|(rust, _)| rust),
        );
        check(
            &label,
            "Proverb",
            &proverb(&root, &[]),
            errors.map(|(_, proverb)| proverb),
        );
    }
}

/// A closure becomes a type in this crate, which names the types of what the
/// closure captures and takes.
#[test]
fn closures_use_types_of_other_crates() {
    let scratch = Scratch::new();
    package(
        &scratch.0.join("library"),
        "upstream",
        "",
        "pub mod counts { pub struct Count<T> { pub n: T } }
         pub struct Limit { pub n: u32 }",
    );
    for (index, call) in [
        "each([&mut c] |x| { c.n = x.n; })",
        "each([l] |x| { let _ = l.n; })",
        "each([] |x| {})",
    ]
    .into_iter()
    .enumerate()
    {
        let client = scratch.0.join(format!("client-{index}"));
        let source = format!(
            "use upstream::counts::Count;
             use upstream::Limit;
             fn each(f: |&Count<u32>|) {{ let c = Count {{ n: 3u32 }}; f(&c); }}
             pub(crate) fn probe(l: Limit) -> u32 {{
                 let mut c = Count {{ n: 1u32 }};
                 {call};
                 c.n
             }}"
        );
        let dependency = "[dependencies]\nupstream = { path = \"../library\" }\n";
        package(&client, "client", dependency, &source);
        // `typecheck` stops before it reports a closure left as it stood
        let output = run(Command::new(env!("CARGO_BIN_EXE_proverb"))
            .current_dir(&client)
            .args(["check", "--json", "--threads", "1"]));
        check(call, "Proverb", &output, None);
    }
}
