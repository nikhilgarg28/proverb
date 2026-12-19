//! The grammar is also the formatter's per-kind regression suite.
use proverb_fmt::{SourceKind, format_source};
use proverb_syntax::Kind;
use std::collections::HashSet;

#[test]
fn grammar_examples_cover_clean_syntax() {
    let grammar = include_str!("../../syntax/GRAMMAR.md");
    let mut lines = grammar.lines().enumerate();
    let mut covered = HashSet::new();
    let mut modes = [false; 2];
    while let Some((line, fence)) = lines.next() {
        let mode = match fence {
            "```proverb" => SourceKind::Module,
            "```proverb-loose" => SourceKind::Loose,
            _ => continue,
        };
        modes[usize::from(matches!(mode, SourceKind::Loose))] = true;
        let location = format!("GRAMMAR.md:{} ({mode:?})", line + 1);
        let mut source = String::new();
        loop {
            let (_, text) = lines
                .next()
                .unwrap_or_else(|| panic!("{location}: missing closing fence"));
            if text == "```" {
                break;
            }
            source.push_str(text);
            source.push('\n');
        }
        let parsed = mode.parse(&source);
        assert!(parsed.diags.is_empty(), "{location}: {:?}", parsed.diags);
        covered.extend(parsed.tree.all().map(|n| n.kind()));
        // Exercise both the canonical source and a real rewrite. Additional
        // blank lines before the file would invalidate script headers.
        let unindented = source.replace("\n    ", "\n");
        for input in [&source, &unindented] {
            let output = format_source(input, mode).unwrap_or_else(|e| panic!("{location}: {e:?}"));
            assert_eq!(output, source, "{location}: unexpected layout");
        }
    }
    assert_eq!(
        modes,
        [true, true],
        "include both module and loose examples"
    );
    // EOF is a sentinel. Invalid tokens, reserved spellings, error nodes and
    // the old `perm` declaration (one error since RFC 0080) cannot occur in
    // a clean parse. Check the exact difference so a newly
    // accepted spelling also has to leave this list.
    let missing: Vec<_> = Kind::ALL
        .iter()
        .copied()
        .filter(|k| !covered.contains(k))
        .collect();
    use Kind::*;
    assert_eq!(
        missing,
        [
            Unknown,
            Eof,
            Export,
            OldImport,
            OldInterface,
            Error,
            PermItem,
            PermWord
        ],
        "add a formatted example for each uncovered kind to syntax/GRAMMAR.md"
    );
}
