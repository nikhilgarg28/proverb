//! Archived programs, kept byte for byte as they were captured, read in
//! today's spelling.

/// `source` with each `using` after a rewrite replaced by what the parser's
/// own fix writes (`by`, RFC 0086), and nothing else changed. The archived
/// programs predate `rewrite t => u by p;`.
pub fn rewrite_proofs_after_by(source: &str) -> String {
    let mut edits: Vec<_> = proverb_syntax::parse(source)
        .diags
        .into_iter()
        .filter(|d| {
            d.code == proverb_syntax::codes::OLD_SPELLING
                && d.message == "a rewrite takes its proof after `by`"
        })
        .flat_map(|d| d.help.into_iter().flat_map(|h| h.edits))
        .collect();
    edits.sort_by_key(|e| std::cmp::Reverse(e.span.start));
    let mut out = source.to_owned();
    for e in edits {
        out.replace_range(e.span.start as usize..e.span.end as usize, &e.replacement);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::rewrite_proofs_after_by;

    #[test]
    fn only_a_rewrites_using_changes() {
        let old = "logic fn f(n: Nat, h: @(n === n)) -> @(n === n) {\n    rewrite n => n using prove!(n === n) by h;\n    using x = y;\n    _\n}\n";
        let new = rewrite_proofs_after_by(old);
        assert_eq!(
            new,
            "logic fn f(n: Nat, h: @(n === n)) -> @(n === n) {\n    rewrite n => n by (prove!(n === n) by h);\n    using x = y;\n    _\n}\n"
        );
        assert_eq!(rewrite_proofs_after_by(&new), new);
    }
}
