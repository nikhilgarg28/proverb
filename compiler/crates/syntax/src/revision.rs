//! Keep the original token boundaries around a replacement. A complete,
//! clean function ending at the same closing brace leaves the lexer and
//! parser in the same state at the start of the unchanged suffix.
use crate::{Kind, Parsed, parse_direct_captures};

/// Try a single function or impl method edit. The caller pairs a raw parse
/// of a manifest source, by `parse_direct_captures`, with its exact source. Selection and expansion must run afterwards.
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
    reparse_region(
        old,
        first,
        before.len(),
        after.len(),
        None,
        |r| before.get(r),
        |r| after.get(r),
    )
}

/// Only SourceText can establish the unchanged prefix and suffix.
pub fn reparse_revision(
    before: &crate::SourceText,
    old: &Parsed,
    after: &crate::SourceText,
) -> Option<Parsed> {
    let edit = after.change_since(before)?;
    reparse_region(
        old,
        edit.start,
        before.len(),
        after.len(),
        Some(edit.end),
        |r| before.slice(r),
        |r| after.slice(r),
    )
}

fn reparse_region<'a>(
    old: &Parsed,
    first: usize,
    old_len: usize,
    new_len: usize,
    changed_end: Option<usize>,
    before: impl Fn(std::ops::Range<usize>) -> Option<&'a str>,
    after: impl Fn(std::ops::Range<usize>) -> Option<&'a str>,
) -> Option<Parsed> {
    if old.tree.addressed()
        || old.ordinals.is_some()
        || !old.diags.is_empty()
        || old.tree.is_empty()
    {
        return None;
    }
    let delta = i64::from(u32::try_from(new_len).ok()?) - i64::from(u32::try_from(old_len).ok()?);
    let (item, _) = old.tree.function_at(first as u32)?;
    let span = item.span();
    let body_node = item.child(Kind::Block)?;
    let body = body_node.span();
    if !matches!(item.kind(), Kind::FnItem | Kind::MacroItem)
        || body.start as usize >= first
        || body.end != span.end
    {
        return None;
    }
    let shift = |n: u32| u32::try_from(i64::from(n) + delta).ok();
    let end = shift(span.end)? as usize;
    if changed_end.is_some_and(|stop| stop >= span.end as usize)
        || (changed_end.is_none()
            && after(end.checked_sub(1)?..new_len)? != before(span.end as usize - 1..old_len)?)
    {
        return None;
    }
    let fragment = after(span.start as usize..end)?;
    let new = parse_direct_captures(fragment);
    let mut children = new.tree.root().children();
    let replacement = children.next()?;
    if !new.diags.is_empty()
        || children.next().is_some()
        || replacement.kind() != item.kind()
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
            && before(token.end as usize..span.end as usize)? == after(new_end as usize..end)?)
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
    let next = start.checked_add(u32::try_from(new.tree.len() - 1).ok()?)?;
    let mut elems = new.tree.flat()[1..].to_vec();
    for e in &mut elems {
        e.next += start - 1;
        e.start += span.start;
        e.end += span.start;
    }
    let mut tree = old.tree.replace(item, elems, None)?;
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
    let fresh = replacement.child(Kind::Block)?;
    // Selection, ordinal assignment and import discovery cannot be skipped
    // for an edit that introduces or removes a declaration or attribute.
    if fresh.span().start + span.start == body.start
        && fresh.index() - 1 == body_node.index() - start
        && fresh.end_index() == replacement.end_index()
        && body_node.end_index() == stop
        && [body_node, fresh].into_iter().all(|n| {
            // A flat slice of the old block would pack the entire file.
            !n.subtree().any(|item| {
                crate::configuration::selection_kind(item.kind())
                    || crate::identity::is_declaration(item.kind())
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
    fn alternating_regions_share_the_base_and_only_replace_the_edited_function() {
        let mut text =
            String::from("struct S {} impl S { fn a() -> u32 { 1u32 } fn b() -> u32 { 2u32 } }\n");
        for i in 0..256 {
            text.push_str(&format!("fn f{i}() -> u32 {{ 3u32 }}\n"));
        }
        let base = parse_direct_captures(&text);
        let mut previous = base.clone();
        let mut addressed = base.tree.clone();
        addressed.address_functions();
        let addresses = |tree: &crate::Tree| {
            tree.all()
                .filter(|n| n.kind() == Kind::FnItem)
                .map(|n| n.index())
                .collect::<Vec<_>>()
        };
        let expected = addresses(&addressed);
        for (i, head) in [
            "fn a(", "fn f255(", "fn b(", "fn a(", "fn f127(", "fn f255(", "fn b(", "fn a(",
        ]
        .iter()
        .enumerate()
        {
            let start = text.find(head).unwrap();
            let left = start + text[start..].find("{ ").unwrap() + 2;
            let right = left + text[left..].find(" }").unwrap();
            let mut after = text.clone();
            after.replace_range(
                left..right,
                if i < 3 {
                    "let n = 42u32; n"
                } else if i == 4 || i == 7 {
                    "12345u32"
                } else {
                    "8u32"
                },
            );
            let parsed = reparse_module_at(&text, &previous, &after, left).unwrap();
            assert!(std::sync::Arc::ptr_eq(
                base.tree.elems.base().unwrap(),
                parsed.tree.elems.base().unwrap()
            ));
            let mut tree = parsed.tree.clone();
            tree.address_functions();
            assert!(tree.shares_addresses(&addressed));
            assert_eq!(addresses(&tree), expected);
            let fresh = parse_direct_captures(&after);
            assert_eq!(tree.len(), fresh.tree.len());
            for (j, (n, dense)) in tree.all().zip(fresh.tree.all()).enumerate() {
                assert_eq!(n.kind(), dense.kind());
                assert_eq!(n.span(), dense.span());
                assert_eq!(tree.address(j as u32), n.index());
                assert_eq!(tree.node(n.index()).span(), dense.span());
                assert!(
                    n.children()
                        .map(|c| (c.kind(), c.span()))
                        .eq(dense.children().map(|c| (c.kind(), c.span())))
                );
            }
            assert_eq!(tree.region_work(), ([1, 2, 3, 3, 4, 4, 4, 4][i], false));
            assert_eq!(parsed.encode_clean(), fresh.encode_clean());
            previous = parsed;
            text = after;
        }
    }
    #[test]
    fn method_splices_preserve_sibling_addresses_and_project_ancestors() {
        let text = "#[derive(Copy)] struct A { x: u32 } impl A { fn f(&self) -> u32 { self.x } fn g(&self) -> u32 { self.f() } } enum B { C } fn h() {}";
        let old = parse_direct_captures(text);
        let suffix = parse_direct_captures("fn wrapper() {}");
        let mut target = old.tree.clone();
        target.append_items(&suffix.tree, text.len() as u32);
        let mut prior = target.clone();
        prior.address_functions();
        assert!(prior.addressed());
        for body in ["let y = self.x; y", "0u32"] {
            let new = text.replace("self.x", body);
            let patch = reparse_module(text, &old, &new).unwrap();
            let fresh = parse_direct_captures(&new);
            assert_eq!(patch.encode_clean().unwrap(), fresh.encode_clean().unwrap());
            let mut projected = patch.tree.project_body(&old.tree, &target).unwrap();
            let mut expected = fresh.tree;
            expected.append_items(&suffix.tree, new.len() as u32);
            projected.address_functions();
            assert!(projected.addressed());
            let mut count = 0;
            for (i, (n, d)) in projected.all().zip(expected.all()).enumerate() {
                assert_eq!((n.kind(), n.span()), (d.kind(), d.span()));
                assert_eq!(n.index(), projected.address(i as u32));
                assert_eq!(projected.node(n.index()).span(), n.span());
                for child in n.children() {
                    assert!(child.end_index() <= n.end_index());
                    assert_eq!(projected.node(child.index()).span(), child.span());
                }
                if n.span().start >= new.find("fn g").unwrap() as u32 {
                    let p = prior.node(n.index());
                    assert_eq!(n.kind(), p.kind());
                    assert_eq!(n.end_index(), p.end_index());
                }
                count += 1;
            }
            assert_eq!(count, expected.len());
        }
        assert!(reparse_module(text, &old, &text.replace("&self", "self")).is_none());
    }

    #[test]
    fn generated_suffix_retains_dense_addresses_across_slots() {
        let mut t = parse_direct_captures("struct A {} impl A { fn m(&self) {} }").tree;
        t.address_functions();
        let written = t.len();
        let suffix = parse_direct_captures(&"fn generated() {} ".repeat(900));
        t.append_items(&suffix.tree, 100);
        let start = t.address(written as u32);
        let tail = t.all().skip(written);
        for (i, n) in tail.enumerate() {
            assert_eq!(n.index(), start + i as u32);
            assert_eq!(t.node(n.index()).span(), n.span());
        }
    }
    #[test]
    fn shifted_layout_survives_alternating_edits_and_structural_fallback() {
        let mut source = "// α\nfn a() -> u32 { 1u32 } // β\nfn b() -> u32 { 2u32 }".to_owned();
        let base = parse_direct_captures(&source);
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
            let fresh = parse_direct_captures(&next);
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
        assert_eq!(
            parsed.encode_clean(),
            parse_direct_captures(&next).encode_clean()
        );
        assert!(parsed.tree.edit_since(&prior.tree).is_none());
        assert!(reparse_module_at(&source, &prior, &next, source.len()).is_none());
    }

    #[test]
    fn callbacks_are_found_as_in_a_whole_file_after_each_edit() {
        let mut text = "fn f(x: u32) { g(x) }\nfn g(x: u32) { x; }\nfn h(x: u32) {}\n".to_owned();
        let mut parsed = parse_direct_captures(&text);
        assert!(!parsed.tree.has_callbacks());
        // Add a callback, edit another function, remove the first callback,
        // then do the same to a file parsed with a callback in it.
        for (from, to, found) in [
            ("g(x)", "g(|y| y)", true),
            ("x;", "x; x;", true),
            ("g(|y| y)", "g(x)", false),
            ("x; x;", "k(|z| z);", true),
        ] {
            let next = text.replacen(from, to, 1);
            parsed = reparse_module(&text, &parsed, &next).unwrap();
            assert_eq!(parsed.tree.has_callbacks(), found, "{next}");
            text = next;
        }
        parsed = parse_direct_captures(&text);
        assert!(parsed.tree.has_callbacks());
        for (from, to, found) in [("g(x)", "g(1u32)", true), ("k(|z| z);", "x;", false)] {
            let next = text.replacen(from, to, 1);
            parsed = reparse_module(&text, &parsed, &next).unwrap();
            assert_eq!(parsed.tree.has_callbacks(), found, "{next}");
            text = next;
        }
    }

    #[test]
    fn trait_value_binders_do_not_request_callback_expansion() {
        assert!(
            parse_direct_captures("type F = Wrap<|u32| -> u32>;")
                .tree
                .has_callbacks()
        );
        for ty in ["Some<|S: Show| -> S>", "Any<|S: Show| -> Ptr<S>>"] {
            let text = format!("fn f() -> {ty} {{ g(1) }}");
            let parsed = parse_direct_captures(&text);
            assert!(!parsed.tree.has_callbacks(), "{text}");
            let next = text.replace("g(1)", "g(|x| x)");
            let changed = reparse_module(&text, &parsed, &next).unwrap();
            assert_eq!(changed.tree.root().callbacks().count(), 1);
        }
        assert!(
            parse_direct_captures("fn f(k: |u32| -> u32) {}")
                .tree
                .has_callbacks()
        );
    }

    #[test]
    fn closures_in_logic_are_no_callbacks() {
        let logic = [
            "logic fn f() -> Nat { g(|y: Nat| y) }",
            "pub logic fn f(p: |Nat| -> Nat) -> Nat { p(1) }",
            "fn f() { let h: @(p) = prove!(_) by |g: Goal| g.check(); }",
            "impl S { fn a() {} logic fn f() -> Nat { g(|y: Nat| y) } }",
        ];
        for text in logic {
            assert!(!parse_direct_captures(text).tree.has_callbacks(), "{text}");
            let mut parsed = parse_direct_captures(&format!("{text} fn k() {{ }}"));
            let mut before = format!("{text} fn k() {{ }}");
            for (body, found) in [("m(|y| y)", true), ("m(1u32)", false)] {
                let next = format!("{text} fn k() {{ {body} }}");
                parsed = reparse_module(&before, &parsed, &next).unwrap();
                let tree = &parsed.tree;
                assert_eq!(tree.has_callbacks(), found, "{next}");
                assert_eq!(
                    tree.root().callbacks().count(),
                    usize::from(found),
                    "{next}"
                );
                before = next;
            }
        }
    }

    #[test]
    fn captures_in_an_edited_body_parse_as_in_a_whole_file() {
        let text = "fn f(x: u32) { g(x) }\nfn g(x: u32) {}\n";
        let old = parse_direct_captures(text);
        let next = text.replace("g(x)", "g([&x] |y| x)");
        let patch = reparse_module(text, &old, &next).unwrap();
        assert!(patch.tree.all().any(|n| n.kind() == Kind::CaptureList));
        assert_eq!(
            patch.encode_clean().unwrap(),
            parse_direct_captures(&next).encode_clean().unwrap()
        );
    }

    #[test]
    fn edits_reparse_templates_in_the_locals_written_category() {
        let text = "macro fn f() -> Expr<u32> {
            let mut v: Stmts = Stmts::new();
            v += `let item = 12u32;`;
            `{ $v 43u32 }`
        }
        fn untouched() {}";
        let old = parse_direct_captures(text);
        assert!(old.diags.is_empty());
        for next in [
            text.replace("12u32", "123u32"),
            text.replace("v +=", "v ="),
            text.replace("Stmts = Stmts::new()", "Expr<u32> = `0u32`")
                .replace("v += `let item = 12u32;`", "v = `12u32`"),
        ] {
            let patch = reparse_module(text, &old, &next).unwrap();
            assert_eq!(
                patch.encode_clean().unwrap(),
                parse_direct_captures(&next).encode_clean().unwrap()
            );
        }
        let wrong = text.replace("let item = 12u32;", "12u32");
        assert!(reparse_module(text, &old, &wrong).is_none());
    }

    #[test]
    fn share_layout_only_for_a_stable_integer_expression() {
        let text = "fn f(n: u32) -> u32 { n + 12u32 }";
        let old = parse_direct_captures(text);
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
                parse_direct_captures(&next).encode_clean().unwrap()
            );
            updated
                .tree
                .append_items(&parse_direct_captures("fn g() {}").tree, next.len() as u32);
            assert_eq!(
                old.encode_clean(),
                parse_direct_captures(text).encode_clean()
            );
        }
    }

    #[test]
    fn only_clean_raw_parses_can_supply_the_prefix_and_suffix() {
        let before = "fn f() { 42u32 }";
        let after = "fn f() { 7u32 }";
        let mut old = parse_direct_captures(before);
        assert!(reparse_module(before, &old, after).is_some());
        old.ordinals = Some([].into());
        assert!(reparse_module(before, &old, after).is_none());
        let broken = "fn f() { 42u32 } fn";
        assert!(
            reparse_module(
                broken,
                &parse_direct_captures(broken),
                &broken.replace("42", "7")
            )
            .is_none()
        );
    }

    #[test]
    fn splice_matches_raw_module_including_comments_and_successor_offsets() {
        let mut text =
            "// α\nfn a() {}\n#[test] fn b() -> u32 { 12u32 } // end\nfn c() {}\n".to_owned();
        let mut old = parse_direct_captures(&text);
        let mut prev = "12u32";
        for body in ["13u32", "// β\n let x = 4u32; x", "0u32", "{ 42u32 }"] {
            let next = text.replace(prev, body);
            let parsed = reparse_module(&text, &old, &next).unwrap();
            assert_eq!(
                parsed.encode_clean().unwrap(),
                parse_direct_captures(&next).encode_clean().unwrap()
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
