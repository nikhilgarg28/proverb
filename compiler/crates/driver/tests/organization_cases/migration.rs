//! Historic source-organization cases, rewritten as manifest builds. The
//! package cases themselves are replayed by `tests/package_cases.rs`.

use super::{Scratch, check, package, proverb, write};

#[test]
fn historical_file_privacy_cases_use_module_boundaries_in_manifest_builds() {
    let scratch = Scratch::new();
    let app = &scratch.0;
    package(app, "app", "", "mod owner; mod sibling;");
    write(
        app,
        "src/owner.prvb",
        "pub(crate) struct Point { x: u32 }\n\
         impl Point { fn get(&self) -> u32 { self.x } }\n\
         fn helper() -> u32 { 1u32 }\nmod child;\n",
    );
    write(
        app,
        "src/owner/child.prvb",
        "fn probe(p: &super::Point) -> u32 { assert(p.get() == p.x); super::helper() }",
    );
    write(
        app,
        "src/sibling.prvb",
        "fn helper() -> u32 { 2u32 }\nfn probe() -> u32 { helper() }",
    );
    check(
        "descendant and same-named helpers",
        "Proverb",
        &proverb(app, &[]),
        None,
    );
    for (label, source) in [
        (
            "private construction",
            "fn probe() -> super::owner::Point { super::owner::Point { x: 3u32 } }",
        ),
        (
            "private method",
            "fn probe(p: &super::owner::Point) -> u32 { p.get() }",
        ),
    ] {
        write(app, "src/sibling.prvb", source);
        check(label, "Proverb", &proverb(app, &[]), Some("P0204"));
    }

    write(app, "src/sibling.prvb", "");
    write(
        app,
        "src/lib.prvb",
        "struct Hidden {} pub fn leak() -> Hidden { Hidden {} }",
    );
    check(
        "private type in public signature",
        "Proverb",
        &proverb(app, &[]),
        Some("P0105"),
    );
}
