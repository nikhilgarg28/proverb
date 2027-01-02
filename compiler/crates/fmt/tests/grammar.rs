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
    // Explicit modules support direct captures. Loose source keeps the
    // earlier array and binary-operator interpretation.
    let src = "fn f() { [x] |y| y }";
    let loose = proverb_syntax::parse(src);
    assert!(loose.diags.is_empty());
    for kind in [Kind::CaptureList, Kind::Capture] {
        assert!(covered.contains(&kind));
        assert!(!loose.tree.all().any(|n| n.kind() == kind));
    }
    // EOF is a sentinel. Invalid tokens, reserved spellings and error nodes
    // cannot occur in a clean parse. Check the exact difference so a newly
    // accepted spelling also has to leave this list.
    let missing: Vec<_> = Kind::ALL
        .iter()
        .copied()
        .filter(|k| !covered.contains(k))
        .collect();
    use Kind::*;
    // RFC 0080 leaves these nodes only for reporting retired syntax.
    // Exercise both recovery paths separately from the clean corpus.
    for (src, kind) in [
        ("perm Own(p: Ptr);", PermItem),
        ("perm Access(p: Ptr) { own: Own<p> }", PermWord),
    ] {
        let parsed = SourceKind::Module.parse(src);
        assert_eq!(parsed.diags.len(), 1, "{src}: {:?}", parsed.diags);
        assert_eq!(parsed.diags[0].code, proverb_syntax::codes::OLD_SPELLING);
        assert!(parsed.tree.all().any(|n| n.kind() == kind));
        assert!(missing.contains(&kind));
    }
    // `x.*` is read so that the type checker can say what to write
    // (`ops.deref.written`).
    let postfix = SourceKind::Module.parse("fn f(x: &u32) -> u32 { x.* }");
    assert!(postfix.diags.is_empty(), "{:?}", postfix.diags);
    assert!(missing.contains(&DotStar));
    let missing: Vec<_> = missing
        .into_iter()
        .filter(|k| !matches!(k, PermItem | PermWord | DotStar))
        .collect();
    assert_eq!(
        missing,
        [
            Unknown,
            Eof,
            Export,
            OldInterface,
            OldRewrite,
            Error,
            // made by configuration, never by the parser
            LeftOut,
        ],
        "add a formatted example for each uncovered kind to syntax/GRAMMAR.md"
    );
}
