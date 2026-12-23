//! A production can change without introducing a new syntax kind.
//! Check the PR diff as well as the executable grammar's kind coverage.
use std::path::Path;

const GRAMMAR: &str = "compiler/crates/syntax/GRAMMAR.md";

fn parser_source(path: &str) -> bool {
    let Some(file) = path.strip_prefix("compiler/crates/syntax/src/") else {
        return false;
    };
    // Include new parser modules by default.
    file.ends_with(".rs")
        && !matches!(
            file,
            "codes.rs" | "diag.rs" | "expansion.rs" | "hash.rs" | "identity.rs"
        )
}

fn examples(doc: &str) -> impl Iterator<Item = &str> {
    doc.split("\n```proverb")
        .skip(1)
        .filter(|s| s.starts_with('\n') || s.starts_with("-loose\n"))
        .filter_map(|s| s.split_once("\n```").map(|(code, _)| code))
}

pub fn pr_check(root: &Path, base: &str, changed: &[(char, String)], errors: &mut Vec<String>) {
    let mut args = vec![
        "log",
        "--no-merges",
        "--format=%(trailers:key=No-fmt-impact,valueonly)",
    ];
    let range = format!("{base}..HEAD");
    args.extend([range.as_str(), "--"]);
    let paths = args.len();
    for (status, path) in changed {
        if parser_source(path) {
            args.push(path);
        }
        if *status != 'D' && path.starts_with("compiler/crates/fmt/tests/") && path.ends_with(".rs")
        {
            return;
        }
    }
    if args.len() == paths {
        return;
    }
    let read = |rev: &str| super::git(root, &["show", &format!("{rev}:{GRAMMAR}")]);
    if let (Some(before), Some(after)) = (read(base), read("HEAD"))
        && examples(&after).any(|new| !examples(&before).any(|old| old == new))
    {
        return;
    }
    if super::git(root, &args).is_some_and(|reasons| !reasons.trim().is_empty()) {
        return;
    }
    errors.push(format!(
        "{} changed. Update a checked example in {GRAMMAR} or add a formatter regression test. \
         For parser work that leaves accepted syntax and layout unchanged, explain why in a \
         'No-fmt-impact: <reason>' trailer on a commit touching the parser.",
        args[paths]
    ));
}

#[test]
fn syntax_fmt_inputs() {
    assert!(parser_source("compiler/crates/syntax/src/exprs.rs"));
    assert!(parser_source("compiler/crates/syntax/src/new.rs"));
    assert!(!parser_source("compiler/crates/syntax/src/diag.rs"));
    assert!(!parser_source("compiler/crates/syntax/tests/parser.rs"));
    let doc = "text\n```proverb-other\nignored\n```\n```\nproduction\n```\n```proverb\nx\n```\n```proverb-loose\ny\n```";
    assert_eq!(examples(doc).collect::<Vec<_>>(), ["\nx", "-loose\ny"]);
}
