//! Keep the original token boundaries around a replacement. A complete,
//! clean function ending at the same closing brace leaves the lexer and
//! parser in the same state at the start of the unchanged suffix.
use crate::{Kind, Parsed, Tree, parse_module};

/// Try a single top-level function edit. The caller pairs a raw module
/// parse with its exact source. Selection and expansion must run afterwards.
pub fn reparse_module(before: &str, old: &Parsed, after: &str) -> Option<Parsed> {
    let first = before
        .bytes()
        .zip(after.bytes())
        .position(|(a, b)| a != b)?;
    reparse_module_at(before, old, after, first)
}

/// Reparse from a known replacement boundary. Check the prefix even if
/// the producer already constructed the new revision from its parent.
pub fn reparse_module_at(before: &str, old: &Parsed, after: &str, first: usize) -> Option<Parsed> {
    if before.as_bytes().get(..first)? != after.as_bytes().get(..first)? {
        return None;
    }
    if old.tree.addressed()
        || old.ordinals.is_some()
        || !old.diags.is_empty()
        || old.tree.is_empty()
    {
        return None;
    }
    let delta =
        i64::from(u32::try_from(after.len()).ok()?) - i64::from(u32::try_from(before.len()).ok()?);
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
    // Validate a literal replacement against a fresh function parse.
    // Compare source outside the token as well as every extent and edge
    // inside the declaration. The suffix was checked above.
    let integer = (body_node.index()..body_node.end_index()).find_map(|i| {
        let node = old.tree.node(i);
        if node.kind() != Kind::Lit {
            return None;
        }
        let token = node.child(Kind::Int)?.span();
        let new_end = shift(token.end)?;
        ((token.start as usize) <= first
            && first <= token.end as usize
            && new_end > token.start
            && before.get(token.end as usize..span.end as usize)?
                == after.get(new_end as usize..end)?)
        .then_some(crate::tree::TokenEdit {
            old: token,
            end: new_end,
        })
    });
    if let Some(edit) = integer
        && new.tree.len() - 1 == (stop - start) as usize
        && (start..stop).all(|i| {
            let a = old.tree.node(i);
            let b = new.tree.node(i - start + 1);
            let moved = edit.span(a.span());
            a.kind() == b.kind()
                && moved.start - span.start == b.span().start
                && moved.end - span.start == b.span().end
                && a.end_index() - start == b.end_index() - 1
        })
    {
        if delta == 0 {
            return Some(old.clone());
        }
        if let Some(tree) = old.tree.project_edit(edit) {
            return Some(Parsed {
                tree,
                comments: old.comments.iter().map(|&s| edit.span(s)).collect(),
                diags: Vec::new(),
                ordinals: None,
            });
        }
    }
    let len = old
        .tree
        .len()
        .checked_sub((stop - start) as usize)?
        .checked_add(new.tree.len() - 1)?;
    let mut elems = Vec::with_capacity(len);
    elems.extend_from_slice(&old.tree.flat()[..start as usize]);
    elems[0].end = shift(elems[0].end)?;
    elems[0].next = u32::try_from(len).ok()?;
    elems.extend_from_slice(&new.tree.elems[1..]);
    for e in &mut elems[start as usize..] {
        e.next += start - 1;
        e.start += span.start;
        e.end += span.start;
    }
    let next = elems.len() as u32;
    for mut e in old.tree.flat()[stop as usize..].iter().copied() {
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
    let mut tree = Tree {
        slots: None,
        body_parent: None,
        offsets: None,
        elems: elems.into(),
    };
    let fresh = replacement.child(Kind::Block)?;
    // Selection, ordinal assignment and import discovery cannot be skipped
    // for an edit that introduces or removes a declaration or attribute.
    if fresh.span().start + span.start == body.start
        && fresh.index() - 1 == body_node.index() - start
        && fresh.end_index() == replacement.end_index()
        && body_node.end_index() == stop
        && [body_node, fresh].into_iter().all(|n| {
            !crate::configuration::needs_selection(n)
                && !n.subtree().any(|item| {
                    crate::identity::is_declaration(item.kind())
                        || matches!(item.kind(), Kind::UseItem | Kind::Vis)
                })
        })
    {
        tree.record_body(&old.tree, body_node, next, end as u32);
    }
    Some(Parsed {
        tree,
        comments,
        diags: Vec::new(),
        ordinals: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shifted_layout_survives_alternating_edits_and_structural_fallback() {
        let mut source = "// α\nfn a() -> u32 { 1u32 } // β\nfn b() -> u32 { 2u32 }".to_owned();
        let base = parse_module(&source);
        let mut prior = base.clone();
        for i in 0..40 {
            let offset = if i % 2 == 0 {
                source.find("{ ").unwrap()
            } else {
                source.rfind("{ ").unwrap()
            } + 2;
            let end = offset + source[offset..].find("u32").unwrap();
            let value = if i % 4 < 2 { "12345" } else { "8" };
            let mut next = source.clone();
            next.replace_range(offset..end, value);
            let parsed = reparse_module_at(&source, &prior, &next, offset).unwrap();
            if i == 0 {
                assert!(parsed.tree.edit_since(&prior.tree).is_some());
                assert!(!parsed.tree.shares_layout(&prior.tree));
            }
            let fresh = parse_module(&next);
            assert_eq!(parsed.tree.dump(&next), fresh.tree.dump(&next));
            assert_eq!(parsed.encode_clean(), fresh.encode_clean());
            assert_eq!(
                parsed.tree.all().map(|n| n.span()).collect::<Vec<_>>(),
                fresh.tree.all().map(|n| n.span()).collect::<Vec<_>>()
            );
            prior = parsed;
            source = next;
        }
        let next = source.replacen("8u32", "8u32 + 1u32", 1);
        let parsed = reparse_module(&source, &prior, &next).unwrap();
        assert_eq!(parsed.encode_clean(), parse_module(&next).encode_clean());
        assert!(parsed.tree.edit_since(&prior.tree).is_none());
        assert!(reparse_module_at(&source, &prior, &next, source.len()).is_none());
    }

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
