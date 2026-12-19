//! Keep the original token boundaries around a replacement. A complete,
//! clean function ending at the same closing brace leaves the lexer and
//! parser in the same state at the start of the unchanged suffix.
use crate::{Kind, Parsed, Tree, parse_module};

/// Try a single top-level function edit. The caller pairs a raw module
/// parse with its exact source. Selection and expansion must run afterwards.
pub fn reparse_module(before: &str, old: &Parsed, after: &str) -> Option<Parsed> {
    if old.ordinals.is_some() || !old.diags.is_empty() || old.tree.is_empty() {
        return None;
    }
    let delta =
        i64::from(u32::try_from(after.len()).ok()?) - i64::from(u32::try_from(before.len()).ok()?);
    let first = before
        .bytes()
        .zip(after.bytes())
        .position(|(a, b)| a != b)?;
    let item = old
        .tree
        .root()
        .children()
        .find(|n| n.span().end as usize > first)?;
    let span = item.span();
    let body_node = item.child(Kind::Block)?;
    let body = body_node.span();
    if item.kind() != Kind::FnItem || body.start as usize >= first || body.end != span.end {
        return None;
    }
    let shift = |n: u32| u32::try_from(i64::from(n) + delta).ok();
    let end = shift(span.end)? as usize;
    if after.get(end.checked_sub(1)?..)? != before.get(span.end as usize - 1..)? {
        return None;
    }
    let fragment = after.get(span.start as usize..end)?;
    let new = parse_module(fragment);
    let mut children = new.tree.root().children();
    let replacement = children.next()?;
    if !new.diags.is_empty()
        || children.next().is_some()
        || replacement.kind() != Kind::FnItem
        || replacement.span().start != 0
        || replacement.child(Kind::Block)?.span().end as usize != fragment.len()
    {
        return None;
    }
    let start = item.index();
    let stop = item.end_index();
    // Keep the exact array only for an edit confined to an integer
    // expression. This excludes attributes, names and configuration
    // predicates. The fresh parse checks lexical boundaries and grouping.
    if delta == 0
        && new.tree.len() - 1 == (stop - start) as usize
        && item
            .elements()
            .iter()
            .zip(replacement.elements())
            .all(|(a, b)| {
                a.kind == b.kind
                    && a.start - span.start == b.start
                    && a.end - span.start == b.end
                    && a.next - start == b.next - 1
            })
        && (body_node.index()..body_node.end_index()).any(|i| {
            let node = old.tree.node(i);
            node.kind() == Kind::Lit
                && node.child(Kind::Int).is_some_and(|token| {
                    let token = token.span();
                    token.start as usize <= first
                        && first < token.end as usize
                        && before.as_bytes()[token.end as usize..end]
                            == after.as_bytes()[token.end as usize..end]
                })
        })
    {
        return Some(old.clone());
    }
    let len = old
        .tree
        .len()
        .checked_sub((stop - start) as usize)?
        .checked_add(new.tree.len() - 1)?;
    let mut elems = Vec::with_capacity(len);
    elems.extend_from_slice(&old.tree.elems[..start as usize]);
    elems[0].end = shift(elems[0].end)?;
    elems[0].next = u32::try_from(len).ok()?;
    elems.extend_from_slice(&new.tree.elems[1..]);
    for e in &mut elems[start as usize..] {
        e.next += start - 1;
        e.start += span.start;
        e.end += span.start;
    }
    let next = elems.len() as u32;
    for mut e in old.tree.elems[stop as usize..].iter().copied() {
        e.next = next + (e.next - stop);
        e.start = shift(e.start)?;
        e.end = shift(e.end)?;
        elems.push(e);
    }
    let mut comments = Vec::new();
    comments.extend(
        old.comments
            .iter()
            .copied()
            .take_while(|c| c.end <= span.start),
    );
    for mut c in new.comments {
        c.start += span.start;
        c.end += span.start;
        comments.push(c);
    }
    for mut c in old.comments.iter().copied().filter(|c| c.start >= span.end) {
        c.start = shift(c.start)?;
        c.end = shift(c.end)?;
        comments.push(c);
    }
    Some(Parsed {
        tree: Tree {
            elems: elems.into(),
        },
        comments,
        diags: Vec::new(),
        ordinals: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn share_layout_only_for_a_stable_integer_expression() {
        let text = "fn f(n: u32) -> u32 { n + 12u32 }";
        let old = parse_module(text);
        for (next, shared) in [
            (text.replace("12", "99"), true),
            (text.replace("12", "101"), false),
            (text.replace("n +", "m +"), false),
            (text.replace("12", "13").replace("+", "-"), false),
            (text.replace("12u32", "true "), false),
        ] {
            let mut updated = reparse_module(text, &old, &next).unwrap();
            assert_eq!(old.tree.shares_layout(&updated.tree), shared);
            assert_eq!(
                updated.encode_clean().unwrap(),
                parse_module(&next).encode_clean().unwrap()
            );
            updated
                .tree
                .append_items(&parse_module("fn g() {}").tree, next.len() as u32);
            assert_eq!(old.encode_clean(), parse_module(text).encode_clean());
        }
    }

    #[test]
    fn only_clean_raw_parses_can_supply_the_prefix_and_suffix() {
        let before = "fn f() { 42u32 }";
        let after = "fn f() { 7u32 }";
        let mut old = parse_module(before);
        assert!(reparse_module(before, &old, after).is_some());
        old.ordinals = Some(vec![]);
        assert!(reparse_module(before, &old, after).is_none());
        let broken = "fn f() { 42u32 } fn";
        assert!(
            reparse_module(broken, &parse_module(broken), &broken.replace("42", "7")).is_none()
        );
    }

    #[test]
    fn splice_matches_raw_module_including_comments_and_successor_offsets() {
        let mut text =
            "// α\nfn a() {}\n#[test] fn b() -> u32 { 12u32 } // end\nfn c() {}\n".to_owned();
        let mut old = parse_module(&text);
        let mut prev = "12u32";
        for body in ["13u32", "// β\n let x = 4u32; x", "0u32", "{ 42u32 }"] {
            let next = text.replace(prev, body);
            let parsed = reparse_module(&text, &old, &next).unwrap();
            assert_eq!(
                parsed.encode_clean().unwrap(),
                parse_module(&next).encode_clean().unwrap()
            );
            old = parsed;
            text = next;
            prev = body;
        }
        for next in [
            text.replace("fn b", "fn d"),
            text.replace(prev, "1u32 } fn d() {"),
            text.replace(prev, "//"),
            text.replace(prev, "let ="),
            text.replace("fn c", "fn d").replace(prev, "3u32"),
        ] {
            assert!(reparse_module(&text, &old, &next).is_none());
        }
    }
}
