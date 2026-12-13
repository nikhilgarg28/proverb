//! The standard library is checked once, as a package, on the chapter 13
//! path: every declaration that does not elaborate, or that the chapter 13
//! checker rejects (a proof the search does not find), is listed in
//! `src/std_not_covered.txt` with why, and nothing else is. A listed
//! declaration that now elaborates, or stops for another reason, fails
//! this test; `BLESS=1` rewrites the list. The list only shrinks: a new
//! line is a declaration the path stopped covering, and says so in review.

use proverb_elab::from_source::std_declarations;
use proverb_elab::std_coverage::LIST;
use proverb_resolve::{PackageSource, resolve};
use proverb_types::check_with_locals;

fn expected() -> String {
    let resolved = resolve(PackageSource::from_example("fn main() {}"));
    assert_eq!(resolved.errors(), 0, "the standard library resolves");
    let checked = check_with_locals(&resolved, 1);
    assert_eq!(checked.errors(), 0, "the standard library type checks");
    let mut out = String::new();
    for (path, outcome) in std_declarations(&resolved, &checked, 64)
        .expect("the covered standard library is one program")
    {
        if let Err((stage, why)) = outcome {
            let why = why.replace(['\n', '\t'], " ");
            out.push_str(&format!("{path}\t{stage}: {why}\n"));
        }
    }
    out
}

#[test]
fn every_standard_declaration_elaborates_or_is_listed() {
    let actual = expected();
    if std::env::var_os("BLESS").is_some() {
        let file = concat!(env!("CARGO_MANIFEST_DIR"), "/src/std_not_covered.txt");
        std::fs::write(file, &actual).expect("the list is written");
        return;
    }
    if actual != LIST {
        let listed: std::collections::BTreeSet<&str> = LIST.lines().collect();
        let now: std::collections::BTreeSet<&str> = actual.lines().collect();
        let mut msg = String::new();
        for l in listed.difference(&now) {
            msg.push_str(&format!("listed, but no longer stops so: {l}\n"));
        }
        for l in now.difference(&listed) {
            msg.push_str(&format!("stops, and is not listed so: {l}\n"));
        }
        panic!(
            "the list of standard declarations the chapter 13 path does not cover is stale (BLESS=1 rewrites it):\n{msg}"
        );
    }
}

/// Every line names a declaration and a reason.
#[test]
fn the_list_is_well_formed() {
    for line in LIST.lines() {
        let (path, why) = line.split_once('\t').expect("a path, a tab and why");
        assert!(
            ["type ", "trait ", "impl ", "prop ", "perm ", "fn "]
                .iter()
                .any(|k| path.strip_prefix(k).is_some_and(|p| p.starts_with("std::"))),
            "{line}"
        );
        assert!(!why.is_empty(), "{line}");
    }
}
