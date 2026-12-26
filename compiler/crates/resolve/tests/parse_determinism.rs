//! The parse stage is a pure function of each file's text: parsing every
//! source in the repository on one thread and on many gives the same trees
//! and the same diagnostics, in the same order.

use proverb_resolve::{PackageSource, parse_all};
use std::fs;
use std::path::{Path, PathBuf};

fn sources(dir: &Path, out: &mut Vec<(String, String)>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            sources(&path, out);
        } else if path.extension().is_some_and(|e| e == "prvb") {
            let text = fs::read_to_string(&path).unwrap();
            out.push((path.display().to_string(), text));
        }
    }
}

fn corpus() -> Vec<PackageSource> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let mut files = Vec::new();
    for dir in [
        "litmus",
        "std",
        "examples",
        "compiler/crates/syntax/tests/ui",
    ] {
        let dir = root.join(dir);
        if dir.is_dir() {
            sources(&dir, &mut files);
        }
    }
    assert!(files.len() > 100, "the corpus has {} files", files.len());
    // Several packages, so that work is split across package boundaries too.
    files
        .chunks(37)
        .enumerate()
        .map(|(i, chunk)| PackageSource {
            layout: Default::default(),
            name: format!("corpus{i}"),
            standard: false,
            shown_under: String::new(),
            files: chunk
                .iter()
                .map(|(n, t)| (n.clone(), t.clone().into()))
                .collect(),
        })
        .collect()
}

fn printed(sources: &[PackageSource], threads: usize) -> Vec<String> {
    let texts = sources.iter().flat_map(|p| p.files.iter());
    parse_all(sources, threads)
        .iter()
        .zip(texts)
        .map(|(parsed, (path, text))| {
            format!(
                "{path}\n{}{:?}\n{:?}",
                parsed.tree.dump(text),
                parsed.diags,
                parsed.comments
            )
        })
        .collect()
}

#[test]
fn parsing_on_one_thread_and_on_many_gives_the_same_trees() {
    let sources = corpus();
    let one = printed(&sources, 1);
    for threads in [2, 8] {
        let many = printed(&sources, threads);
        assert_eq!(one.len(), many.len());
        for (a, b) in one.iter().zip(&many) {
            assert!(
                a == b,
                "{threads} threads parse differently:\n{a}\n---\n{b}"
            );
        }
    }
}

/// The module-aware parser that package builds use, run on threads of its
/// own, agrees with itself run in order.
#[test]
fn module_parsing_on_one_thread_and_on_many_gives_the_same_trees() {
    let files: Vec<(String, proverb_syntax::SourceText)> =
        corpus().into_iter().flat_map(|p| p.files).collect();
    let print = |(path, text): &(String, proverb_syntax::SourceText)| {
        let parsed = proverb_syntax::parse_module(text);
        format!("{path}\n{}{:?}", parsed.tree.dump(text), parsed.diags)
    };
    let one: Vec<String> = files.iter().map(print).collect();
    let many: Vec<String> = std::thread::scope(|scope| {
        let workers: Vec<_> = files
            .chunks(files.len().div_ceil(8))
            .map(|chunk| scope.spawn(move || chunk.iter().map(print).collect::<Vec<_>>()))
            .collect();
        workers
            .into_iter()
            .flat_map(|w| w.join().unwrap())
            .collect()
    });
    assert_eq!(one, many);
}
