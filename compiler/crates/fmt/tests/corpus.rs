use proverb_fmt::{FormatError, SourceKind, format_source};
use std::{fs, path::Path};

fn visit(dir: &Path, check: &mut impl FnMut(&Path)) {
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        let kind = entry.file_type().unwrap();
        if kind.is_dir()
            && !matches!(
                entry.file_name().to_str(),
                Some("target" | ".git" | ".lake" | "node_modules")
            )
        {
            visit(&path, check);
        } else if kind.is_file() && path.extension().is_some_and(|ext| ext == "prvb") {
            check(&path);
        }
    }
}

#[test]
fn corpus() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let (mut total, mut invalid, mut clean, mut failed) = (0, 0, 0, 0);
    visit(&root, &mut |path| {
        total += 1;
        let source = fs::read_to_string(path).unwrap();
        let mut valid = false;
        for mode in [SourceKind::Module, SourceKind::Loose] {
            let original = mode.parse(&source);
            let result = format_source(&source, mode);
            if !original.diags.is_empty() {
                assert!(matches!(result, Err(FormatError::Syntax(_))));
                continue;
            }
            valid = true;
            let Ok(output) = result else {
                eprintln!("failure {} {mode:?} {result:?}", path.display());
                failed += 1;
                continue;
            };
            let parsed = mode.parse(&output);
            assert!(parsed.diags.is_empty());
            assert_eq!(
                normalized(&original.tree.dump(&source)),
                normalized(&parsed.tree.dump(&output)),
                "{}",
                path.display()
            );
            // The syntax dump omits comments and offsets. Independently
            // check both the annotations and their physical source lines.
            let comments = |s: &str, tree: &proverb_syntax::Parsed| {
                tree.comments
                    .iter()
                    .map(|span| s[span.start as usize..span.end as usize].to_owned())
                    .collect::<Vec<_>>()
            };
            let original_comments = comments(&source, &original);
            assert_eq!(
                original_comments,
                comments(&output, &parsed),
                "{}",
                path.display()
            );
            if original_comments
                .iter()
                .any(|c| c.starts_with("//~^") || c.starts_with("//~ error"))
            {
                let lines = |s: &str| {
                    s.trim_end()
                        .lines()
                        .map(|line| {
                            line.chars()
                                .filter(|c| !c.is_whitespace())
                                .collect::<String>()
                        })
                        .collect::<Vec<_>>()
                };
                assert_eq!(lines(&source), lines(&output), "{}", path.display());
            }
            let again = format_source(&output, mode).unwrap();
            if output != again {
                eprintln!(
                    "unstable {} {mode:?} {:?}",
                    path.display(),
                    output.lines().zip(again.lines()).find(|(a, b)| a != b)
                );
                failed += 1;
            }
            clean += 1;
        }
        if !valid {
            invalid += 1;
        }
    });
    eprintln!(
        "{total} files, {invalid} rejected by both parsers, {clean} successful file/mode pairs, {failed} failures"
    );
    assert!(total >= 1600 && clean >= 1500);
    assert_eq!(failed, 0);
}

// Independent of the printer's allowlist. Internal commas, tuple node
// kinds, expression nesting and every other token must still match.
fn normalized(dump: &str) -> String {
    let mut lines = dump.lines().peekable();
    let mut result = String::new();
    while let Some(line) = lines.next() {
        if line.trim_start().starts_with("Comma ")
            && lines.peek().is_some_and(|next| {
                matches!(
                    next.split_whitespace().next(),
                    Some("RParen" | "RBrace" | "RBracket" | "Gt" | "Pipe")
                )
            })
        {
            continue;
        }
        result.push_str(line);
        result.push('\n');
    }
    result
}
