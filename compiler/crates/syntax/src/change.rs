//! What an edit left of a file.
//!
//! Two revisions of a file are compared declaration by declaration. When
//! both hold the same ones, and only function bodies and the text between
//! declarations differ, every node outside those bodies keeps its address
//! and only its position moves.

use crate::tree::Slot;
use crate::{Kind, Node, SourceText, Span, Tree, identity};
use std::borrow::Cow;

/// The edit that made one revision of a file from another, with the same
/// declarations in both.
#[derive(Clone, Debug, Default)]
pub struct Change {
    /// Each replaced part of the text and what stands there now, in order.
    /// Everything between two of them only moved.
    parts: Vec<(Span, Span)>,
    /// The address of every function with another body, in order.
    bodies: Vec<u32>,
}

impl Change {
    /// Whether anything outside the replaced parts stands somewhere else.
    pub fn moves(&self) -> bool {
        self.parts.iter().any(|(old, new)| old.end != new.end)
    }

    pub fn is_empty(&self) -> bool {
        self.parts.is_empty()
    }

    /// The address of every function with another body, in order.
    pub fn bodies(&self) -> &[u32] {
        &self.bodies
    }

    /// Where a range that holds or avoids each replaced part stands now.
    /// None when it starts or ends inside a part, as what it marked is gone.
    pub fn span(&self, span: Span) -> Option<Span> {
        let start = self.moved(span.start, |part| part.end <= span.start)?;
        let end = self.moved(span.end, |part| part.start < span.end)?;
        Some(Span::new(start, end.max(start)))
    }

    /// A range starts after the text inserted there, and ends before it.
    fn moved(&self, at: u32, before: impl Fn(&Span) -> bool) -> Option<u32> {
        let n = self.parts.partition_point(|(old, _)| before(old));
        let start = match n.checked_sub(1).map(|i| &self.parts[i]) {
            Some((old, new)) => new.end + at.checked_sub(old.end)?,
            None => at,
        };
        let next = self.parts.get(n);
        next.is_none_or(|(old, _)| at <= old.start).then_some(start)
    }

    /// Note that `old` became `new`, but for the bytes both begin and end
    /// with.
    fn replace(&mut self, texts: [&SourceText; 2], old: Span, new: Span) -> Option<()> {
        let [before, after] = [part(texts[0], old)?, part(texts[1], new)?];
        if before == after {
            return Some(());
        }
        let first = (before.bytes().zip(after.bytes()))
            .take_while(|(a, b)| a == b)
            .count();
        let limit = before.len().min(after.len()) - first;
        let last = (before.bytes().rev().zip(after.bytes().rev()))
            .take(limit)
            .take_while(|(a, b)| a == b)
            .count();
        let inner = |span: Span| Span::new(span.start + first as u32, span.end - last as u32);
        self.parts.push((inner(old), inner(new)));
        Some(())
    }
}

/// None for a range that runs backwards, as between two declarations that
/// do not stand in the order of the text.
fn part(text: &SourceText, span: Span) -> Option<Cow<'_, str>> {
    text.part(span.start as usize..span.end as usize)
}

/// How one declaration, or the head of one that holds members, compares
/// with the one that stood in its place.
enum Fate {
    Same,
    /// The text between the braces of a function differs.
    Body(Span, Span),
    Other,
}

impl Tree {
    /// Number the declarations of this revision as `old` numbers them, and
    /// tell what changed. None, and no change to this tree, when the
    /// declarations are not the same ones, or when a body that changed
    /// declares something of its own.
    pub fn follow(
        &mut self,
        old: &Tree,
        before: &SourceText,
        after: &SourceText,
    ) -> Option<Change> {
        let mut change = Change::default();
        if self.shares_nodes(old) && after.same(before) {
            self.number_as(old)?;
            return Some(change);
        }
        let texts = [before, after];
        let (from, to) = (old.slots()?, self.slots()?);
        if from.len() != to.len() {
            return None;
        }
        let mut last = [0, 0];
        for (from, to) in from.zip(to) {
            let gap = |i: usize, slot: Slot<'_>| Span::new(last[i], slot.text().start);
            change.replace(texts, gap(0, from), gap(1, to))?;
            match compare(from, before, to, after) {
                Fate::Same => {}
                Fate::Body(old, new) => {
                    change.replace(texts, old, new)?;
                    // Two bodies that differ in nothing but how they parse
                    // cannot stand under equal heads.
                    change.bodies.push(from.node().index());
                }
                Fate::Other => return None,
            }
            last = [from.text().end, to.text().end];
        }
        let tail = |i: usize| Span::new(last[i], texts[i].len() as u32);
        change.replace(texts, tail(0), tail(1))?;
        self.number_as(old)?;
        Some(change)
    }
}

fn compare(from: Slot<'_>, before: &SourceText, to: Slot<'_>, after: &SourceText) -> Fate {
    let same = |a: Span, b: Span| {
        let (a, b) = (part(before, a), part(after, b));
        a.is_some() && a == b
    };
    if from.same_nodes(to) && same(from.text(), to.text()) {
        return Fate::Same;
    }
    let (Some(x), Some(y)) = (body(from.node()), body(to.node())) else {
        return Fate::Other;
    };
    let head = |slot: Slot<'_>, block: Node<'_>| Span::new(slot.text().start, block.span().start);
    let declares = |block: Node<'_>| block.subtree().any(|n| identity::is_declaration(n.kind()));
    if !from.before(x).same_nodes(to.before(y))
        || !same(head(from, x), head(to, y))
        || declares(x)
        || declares(y)
    {
        return Fate::Other;
    }
    // Rewritten blocks leave the line breaks that they had to the function.
    let inside =
        |slot: Slot<'_>, block: Node<'_>| Span::new(block.span().start + 1, slot.text().end - 1);
    Fate::Body(inside(from, x), inside(to, y))
}

/// The block that a function ends with.
fn body(item: Node<'_>) -> Option<Node<'_>> {
    let block = item.child(Kind::Block)?;
    (item.kind() == Kind::FnItem && block.ends(item)).then_some(block)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{parse_direct_captures, reparse_module};

    /// The revision after an edit, numbered as the one before it.
    fn follow(old: &Tree, before: &str, after: &str) -> Option<(Tree, Change)> {
        let mut tree = parse_direct_captures(after).tree;
        let change = tree.follow(old, &before.into(), &after.into())?;
        Some((tree, change))
    }

    const TEXT: &str = "// first
use std::a; const N: u32 = 1u32; // gap
fn f() -> u32 { 1u32 }
trait T { fn d(&self) -> u32 { 2u32 } fn e(&self); }
impl T for S { fn e(&self) { } }   struct S { x: u32 }fn g() { h() }
// last";

    fn numbered(text: &str) -> Tree {
        let mut tree = parse_direct_captures(text).tree;
        tree.address_functions();
        tree
    }

    #[test]
    fn nodes_outside_changed_bodies_keep_their_addresses_and_move_with_the_text() {
        let edits = [
            ("", ""),
            ("1u32 }", "10u32 }"),
            ("1u32 }", "9u32 }"),
            ("{ 1u32 }", "{}"),
            ("{ 2u32 }", "{ let x = 1u32; x }"),
            ("{ }", "{ f(); }"),
            ("// gap", ""),
            ("// gap\n", "// a longer gap\n\n"),
            ("// first\n", ""),
            ("   struct", "struct"),
            ("}fn g", "} // apart\n fn g"),
            ("// last", ""),
            ("h()", "h() // β\n"),
        ];
        let old = numbered(TEXT);
        // each alone, and each with every other one
        for (a, b) in edits.iter().flat_map(|a| edits.iter().map(move |b| (a, b))) {
            let after = TEXT.replacen(a.0, a.1, 1).replacen(b.0, b.1, 1);
            assert!(parse_direct_captures(&after).diags.is_empty());
            let (tree, change) = follow(&old, TEXT, &after).unwrap();
            assert_eq!(change.is_empty(), after == TEXT);
            let changed: Vec<_> = change
                .bodies()
                .iter()
                .map(|&at| body(old.node(at)).unwrap())
                .collect();
            for &at in change.bodies() {
                assert_ne!(old.node(at).text(TEXT), tree.node(at).text(&after));
            }
            let mut kept = 0;
            for n in old.all() {
                let within = |b: &Node<'_>| b.index() < n.index() && n.index() < b.end_index();
                if changed.iter().any(within) {
                    continue;
                }
                let now = tree.node(n.index());
                assert_eq!(n.kind(), now.kind());
                if n.index() != 0 {
                    assert_eq!(change.span(n.span()), Some(now.span()), "{after}");
                }
                kept += 1;
            }
            let inside = changed
                .iter()
                .map(|b| b.subtree().count() - 1)
                .sum::<usize>();
            assert_eq!(kept + inside, old.len());
            let moved = |n: Node<'_>| tree.node(n.index()).span() != n.span();
            let ends = |n: Node<'_>| !changed.iter().any(|b| b.index() == n.index());
            if !change.moves() {
                assert!(!old.root().children().filter(|&n| ends(n)).any(moved));
            }
        }
    }

    #[test]
    fn other_declarations_are_not_followed() {
        let old = numbered(TEXT);
        for (from, to) in [
            ("use std::a;", "use std::b;"),
            ("const N", "const M"),
            ("f()", "f( )"),
            ("-> u32 { 1", "-> u32  { 1"),
            ("{ 1u32 }", "{ fn f() {} 1u32 }"),
            ("{ x: u32 }", "{ x: u32, }"),
            ("fn e(&self); }", "}"),
            ("fn g() { h() }", ""),
            ("// last", "fn i() {}"),
            ("impl T for S", "impl T for  S"),
        ] {
            assert!(
                follow(&old, TEXT, &TEXT.replacen(from, to, 1)).is_none(),
                "{to}"
            );
        }
    }

    #[test]
    fn a_revision_of_the_same_parse_shares_its_numbers() {
        let base = parse_direct_captures(TEXT);
        let old = numbered(TEXT);
        let after = TEXT.replace("2u32", "let x = 1u32; x");
        let mut tree = reparse_module(TEXT, &base, &after).unwrap().tree;
        assert_eq!(
            tree.follow(&old, &TEXT.into(), &after.as_str().into())
                .unwrap()
                .bodies()
                .len(),
            1
        );
        let next = after.replace("h()", "h(); h()").replace("1u32 }", "3u32 }");
        let (third, change) = follow(&tree, &after, &next).unwrap();
        assert_eq!(change.bodies().len(), 2);
        assert!(
            third
                .all()
                .zip(tree.all())
                .take(12)
                .all(|(a, b)| a.index() == b.index())
        );
    }

    #[test]
    fn a_body_that_outgrows_its_addresses_is_not_followed() {
        let old = numbered(TEXT);
        let long = format!("{{ {} }}", "h(); ".repeat(20_000));
        assert!(follow(&old, TEXT, &TEXT.replace("{ h() }", &long)).is_none());
    }
}
