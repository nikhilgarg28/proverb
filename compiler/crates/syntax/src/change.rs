//! What an edit left of a file.
//!
//! Two revisions of a file are compared declaration by declaration. When
//! both hold the same ones, and only function bodies and the text between
//! declarations differ, every node outside those bodies keeps its address
//! and only its position moves. When some were added, removed or written
//! differently, the others still keep their addresses.

use crate::tree::Slot;
use crate::{Kind, Node, SourceText, Span, Tree, identity};
use std::borrow::Cow;
use std::collections::{HashMap, VecDeque};

/// The edit that made one revision of a file from another. A declaration is
/// one of the file, or a member of an implementation or a trait there, and
/// each list holds addresses in the order of the text.
#[derive(Clone, Debug, Default)]
pub struct Change {
    /// Each replaced part of the text and what stands there now, in order.
    /// Everything between two of them only moved.
    parts: Vec<(Span, Span)>,
    /// The functions that differ in nothing but their bodies.
    bodies: Vec<u32>,
    /// The other declarations that differ from what they were. One that
    /// holds members is only its head here.
    changed: Vec<u32>,
    /// Those that the last revision did not have.
    added: Vec<u32>,
    /// Those that are gone, by the address that they had.
    removed: Vec<u32>,
}

impl Change {
    /// Whether anything outside the replaced parts stands somewhere else.
    pub fn moves(&self) -> bool {
        self.parts.iter().any(|(old, new)| old.end != new.end)
    }

    pub fn is_empty(&self) -> bool {
        self.parts.is_empty()
    }

    /// The functions that differ in nothing but their bodies.
    pub fn bodies(&self) -> &[u32] {
        &self.bodies
    }

    /// The other declarations that differ from what they were. One that
    /// holds members is only its head here.
    pub fn changed(&self) -> &[u32] {
        &self.changed
    }

    /// The declarations that the last revision did not have. An
    /// implementation with another head is another one, with its members.
    pub fn added(&self) -> &[u32] {
        &self.added
    }

    /// The declarations that are gone, by the address that they had.
    pub fn removed(&self) -> &[u32] {
        &self.removed
    }

    /// Whether both revisions hold the same declarations, and only bodies
    /// of functions differ.
    pub fn keeps_declarations(&self) -> bool {
        self.changed.is_empty() && self.added.is_empty() && self.removed.is_empty()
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

    /// Go on to a declaration that stands in both, and note what became of
    /// the text before it. `last` is where the one before it ends in each.
    fn pass(
        &mut self,
        texts: [&SourceText; 2],
        last: &mut [u32; 2],
        slots: [Slot<'_>; 2],
    ) -> Option<()> {
        let [old, new] = slots.map(|slot| slot.text());
        let before = (last[0], last[1]);
        *last = [old.end, new.end];
        self.replace(
            texts,
            Span::new(before.0, old.start),
            Span::new(before.1, new.start),
        )
    }

    /// Note what became of the text after the last declaration.
    fn end(&mut self, texts: [&SourceText; 2], last: [u32; 2]) -> Option<()> {
        let [old, new] = [0, 1].map(|i| Span::new(last[i], texts[i].len() as u32));
        self.replace(texts, old, new)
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
    /// Number the declarations of this revision, each that `old` has too as
    /// it is numbered there, and tell what changed. None, and no change to
    /// this tree, when `old` has no numbers or this file is too large.
    pub fn follow(
        &mut self,
        old: &Tree,
        before: &SourceText,
        after: &SourceText,
    ) -> Option<Change> {
        if self.shares_nodes(old) && after.same(before) {
            self.number_as(old)?;
            return Some(Change::default());
        }
        let same = self.compare_bodies(old, [before, after]);
        if let Some(change) = same.filter(|_| self.number_as(old).is_some()) {
            return Some(change);
        }
        self.follow_declarations(old, [before, after])
    }

    /// What changed, if only bodies did.
    fn compare_bodies(&self, old: &Tree, texts: [&SourceText; 2]) -> Option<Change> {
        let (from, to) = (old.slots()?, self.slots()?);
        if from.len() != to.len() {
            return None;
        }
        let mut change = Change::default();
        let mut last = [0, 0];
        for (from, to) in from.zip(to) {
            change.pass(texts, &mut last, [from, to])?;
            match compare(from, texts[0], to, texts[1]) {
                Fate::Same => {}
                Fate::Body(old, new) => {
                    change.replace(texts, old, new)?;
                    // Two bodies that differ in nothing but how they parse
                    // cannot stand under equal heads.
                    change.bodies.push(from.node().index());
                }
                Fate::Other => return None,
            }
        }
        change.end(texts, last)?;
        Some(change)
    }

    fn follow_declarations(&mut self, old: &Tree, texts: [&SourceText; 2]) -> Option<Change> {
        let from: Vec<_> = old.slots()?.collect();
        let to: Vec<_> = self.slots()?.collect();
        let same = align(&keys(&from, texts[0])?, &keys(&to, texts[1])?);
        // A member stays only in the block that it stood in.
        let (old_holders, holders) = (holders(&from), holders(&to));
        let stays = |i: usize| {
            let slot = same[i]?;
            let holder = holders[i].map(|holder| same[holder]);
            (holder == old_holders[slot as usize].map(|old| Some(old as u32))).then_some(slot)
        };
        let mut kept: Vec<_> = (0..to.len()).map(stays).collect();
        let mut numbered = self.clone();
        numbered.number_after(old, &mut kept, &holders)?;
        let change = numbered.change_from(old, texts)?;
        *self = numbered;
        Some(change)
    }

    /// What changed since `old`, where a declaration that both have has one
    /// address. None if one of them does not stand in the order of the text.
    pub fn change_from(&self, old: &Tree, texts: [&SourceText; 2]) -> Option<Change> {
        let mut change = Change::default();
        if self.shares_nodes(old) && texts[1].same(texts[0]) {
            return Some(change);
        }
        let mut last = [0, 0];
        let mut before = old.slots()?.peekable();
        for to in self.slots()? {
            let at = to.node().index();
            while let Some(gone) = before.next_if(|slot| slot.node().index() < at) {
                change.removed.push(gone.node().index());
            }
            let Some(from) = before.next_if(|slot| slot.node().index() == at) else {
                change.added.push(at);
                continue;
            };
            change.pass(texts, &mut last, [from, to])?;
            match compare(from, texts[0], to, texts[1]) {
                Fate::Same => {}
                Fate::Body(old, new) => {
                    change.replace(texts, old, new)?;
                    change.bodies.push(at);
                }
                Fate::Other => {
                    change.replace(texts, from.text(), to.text())?;
                    change.changed.push(at);
                }
            }
        }
        change
            .removed
            .extend(before.map(|slot| slot.node().index()));
        change.end(texts, last)?;
        Some(change)
    }
}

/// What tells a declaration from the others of its file: what it stands in,
/// its kind, and its name, or its text if it has none.
#[derive(PartialEq, Eq, Hash)]
struct Key<'t> {
    holder: Option<Cow<'t, str>>,
    kind: Kind,
    name: Cow<'t, str>,
}

/// The slot of the implementation or trait that each slot's nodes are a
/// member of.
fn holders(slots: &[Slot<'_>]) -> Vec<Option<usize>> {
    let mut holder: Option<(usize, u32)> = None;
    let holders = slots.iter().enumerate().map(|(i, slot)| {
        let node = slot.node();
        holder.take_if(|(_, end)| *end <= node.span().start);
        let found = holder.map(|(slot, _)| slot);
        if node.members().is_some() {
            holder = Some((i, node.span().end));
        }
        found
    });
    holders.collect()
}

fn keys<'t>(slots: &[Slot<'t>], text: &'t SourceText) -> Option<Vec<Key<'t>>> {
    let named = |slot: &Slot<'t>| {
        let node = slot.node();
        let named = identity::is_declaration(node.kind())
            && !matches!(
                node.kind(),
                Kind::ImplItem | Kind::ForeignBlock | Kind::PermItem
            );
        let name = node.child(Kind::Ident).filter(|_| named);
        part(text, name.map_or_else(|| slot.text(), |name| name.span()))
    };
    let names: Vec<_> = slots.iter().map(named).collect::<Option<_>>()?;
    let keys = holders(slots)
        .into_iter()
        .enumerate()
        .map(|(i, holder)| Key {
            holder: holder.map(|holder| names[holder].clone()),
            kind: slots[i].node().kind(),
            name: names[i].clone(),
        });
    Some(keys.collect())
}

/// Which of the old slots each new one was, with both in the same order.
fn align(old: &[Key<'_>], new: &[Key<'_>]) -> Vec<Option<u32>> {
    let same = |(a, b): &(&Key<'_>, &Key<'_>)| a == b;
    let first = old.iter().zip(new).take_while(same).count();
    let rest = old.len().min(new.len()) - first;
    let ends = old.iter().rev().zip(new.iter().rev()).take(rest);
    let last = ends.take_while(same).count();
    let mut kept: Vec<Option<u32>> = (0..new.len() as u32)
        .map(|i| (i < first as u32).then_some(i))
        .collect();
    for i in 1..=last {
        kept[new.len() - i] = Some((old.len() - i) as u32);
    }
    // Between the two, each key stands for its slots in turn. The most of
    // these that keep their order stay.
    let mut slots = HashMap::<_, VecDeque<_>>::new();
    for (i, key) in (first as u32..).zip(&old[first..old.len() - last]) {
        slots.entry(key).or_default().push_back(i);
    }
    // the last slot of the best row of each length, and the row before it
    let mut rows: Vec<(u32, usize)> = Vec::new();
    let mut before = vec![usize::MAX; new.len()];
    for i in first..new.len() - last {
        let Some(slot) = slots.get_mut(&new[i]).and_then(VecDeque::pop_front) else {
            continue;
        };
        let n = rows.partition_point(|(last, _)| *last < slot);
        before[i] = n.checked_sub(1).map_or(usize::MAX, |n| rows[n].1);
        match rows.get_mut(n) {
            Some(row) => *row = (slot, i),
            None => rows.push((slot, i)),
        }
        kept[i] = Some(slot);
    }
    let mut row = vec![];
    let mut at = rows.last().map_or(usize::MAX, |row| row.1);
    while at != usize::MAX {
        row.push(at);
        at = before[at];
    }
    let end = new.len() - last;
    for (i, slot) in (first..end).zip(&mut kept[first..end]) {
        if row.last() == Some(&i) {
            row.pop();
        } else {
            *slot = None;
        }
    }
    kept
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
    if (from.node().kind() == Kind::MacroItem
        && !crate::macros::has_expression_body(from.node(), before))
        || !from.before(x).same_nodes(to.before(y))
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
    (matches!(item.kind(), Kind::FnItem | Kind::MacroItem) && block.ends(item)).then_some(block)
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
    fn an_expression_macro_edit_keeps_the_signature_and_following_declarations() {
        let text =
            "macro fn add(x: Expr<u32>) -> Expr<u32> { `$x + 1u32` }\nfn f() -> u32 { add!(2) }";
        let old = numbered(text);
        let at = old.root().child(Kind::MacroItem).unwrap().index();
        let caller = old.root().child(Kind::FnItem).unwrap().index();
        for replacement in ["99u32", "($x + 1u32)"] {
            let edited = text.replace("1u32", replacement);
            let (tree, change) = follow(&old, text, &edited).unwrap();
            assert!(change.keeps_declarations());
            assert_eq!(change.bodies(), &[at]);
            assert_eq!(tree.node(caller).text(&edited), old.node(caller).text(text));
            let raw = parse_direct_captures(text);
            let changed = reparse_module(text, &raw, &edited).unwrap();
            let fresh = parse_direct_captures(&edited);
            assert!(changed.diags.is_empty());
            assert!(
                changed
                    .tree
                    .all()
                    .map(|n| (n.kind(), n.span(), n.end_index()))
                    .eq(fresh
                        .tree
                        .all()
                        .map(|n| (n.kind(), n.span(), n.end_index())))
            );
        }
        let (_, signature) = follow(&old, text, &text.replace("u32", "u64")).unwrap();
        assert!(!signature.keeps_declarations());
        assert!(signature.bodies().is_empty());
    }

    #[test]
    fn closed_macro_edits_replace_a_declaration_even_at_equal_width() {
        for (result, before, after) in [("Pat<bool>", "true", "1u32"), ("Type", "bool", "&u32")] {
            let src = format!("macro fn m() -> {result} {{ `{before}` }}");
            let original = numbered(&src);
            let edited = src.replace(&format!("`{before}`"), &format!("`{after}`"));
            let (tree, delta) = follow(&original, &src, &edited).unwrap();
            let (_, repair) = follow(&tree, &edited, &src).unwrap();
            for change in [delta, repair] {
                assert!(!change.moves());
                assert!(!change.keeps_declarations());
                assert!(change.bodies().is_empty());
            }
        }
        let text = "macro fn m() -> Result<Expr<u32>, Error> { Ok(`1u32`) }";
        let (_, change) = follow(&numbered(text), text, &text.replace("1u32", "2u32")).unwrap();
        assert!(change.keeps_declarations());
        assert_eq!(change.bodies().len(), 1);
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

    /// The declarations after an edit, each with its text: those that are
    /// the same ones have the addresses that they had.
    fn declarations(old: &Tree, before: &str, after: &str) -> (Tree, Vec<Vec<String>>) {
        let (tree, found) = follow(old, before, after).unwrap();
        let texts = |tree: &Tree, text: &str, list: &[u32]| -> Vec<String> {
            let texts = list.iter().map(|&at| tree.node(at).text(text).to_string());
            texts.collect()
        };
        let differ = [&found.removed, &found.changed, &found.bodies];
        for node in old.root().subtree().filter(|n| n.index() != 0) {
            let within = |list: &&Vec<u32>| {
                (list.iter())
                    .map(|&at| old.node(at))
                    .any(|d| d.index() <= node.index() && node.index() < d.end_index())
            };
            // The end of an implementation follows its last member.
            if differ.iter().any(within) || node.kind().holds_members() {
                continue;
            }
            let now = tree.node(node.index());
            assert_eq!(
                (node.kind(), node.text(before)),
                (now.kind(), now.text(after))
            );
            assert_eq!(found.span(node.span()), Some(now.span()));
        }
        let mut last = 0;
        for node in tree.root().subtree().skip(1) {
            assert!(last < node.index());
            last = node.index();
            assert_eq!(tree.node(last).span(), node.span());
        }
        let first: Vec<_> = tree.slots().unwrap().map(|s| s.node().index()).collect();
        assert!(!found.removed.iter().any(|at| first.contains(at)));
        let now = [&found.added, &found.changed, &found.bodies];
        let mut lists = vec![texts(old, before, &found.removed)];
        lists.extend(now.map(|list| texts(&tree, after, list)));
        (tree, lists)
    }

    #[test]
    fn other_declarations_leave_the_rest_where_they_are() {
        let old = numbered(TEXT);
        for (from, to, removed, added, changed) in [
            (
                "fn g()",
                "fn new() {} fn g()",
                vec![],
                vec!["fn new() {}"],
                vec![],
            ),
            ("// last", "fn i() {}", vec![], vec!["fn i() {}"], vec![]),
            ("// first", "fn i() {}", vec![], vec!["fn i() {}"], vec![]),
            (
                "fn f() -> u32 { 1u32 }",
                "",
                vec!["fn f() -> u32 { 1u32 }"],
                vec![],
                vec![],
            ),
            ("fn e(&self); }", "}", vec!["fn e(&self);"], vec![], vec![]),
            (
                "fn f()",
                "fn z()",
                vec!["fn f() -> u32 { 1u32 }"],
                vec!["fn z() -> u32 { 1u32 }"],
                vec![],
            ),
            (
                "f() -> u32 { 1",
                "f(x: u32) -> u32 { 1",
                vec![],
                vec![],
                vec!["fn f(x: u32) -> u32 { 1u32 }"],
            ),
            (
                "{ x: u32 }",
                "{ x: u32, }",
                vec![],
                vec![],
                vec!["struct S { x: u32, }"],
            ),
            (
                "use std::a;",
                "use std::b;",
                vec!["use std::a;"],
                vec!["use std::b;"],
                vec![],
            ),
            (
                "{ 1u32 }",
                "{ fn f() {} 1u32 }",
                vec![],
                vec![],
                vec!["fn f() -> u32 { fn f() {} 1u32 }"],
            ),
        ] {
            let after = TEXT.replacen(from, to, 1);
            let (_, lists) = declarations(&old, TEXT, &after);
            assert_eq!(lists, [removed, added, changed, vec![]], "{to}");
        }
        // an implementation with another head is another one
        let (_, lists) = declarations(&old, TEXT, &TEXT.replace("impl T for S", "impl T for Q"));
        assert_eq!(lists[0].len(), 4);
        assert_eq!(lists[1].len(), 4);
        // two that change places: one of them is new
        let swapped = "fn a() {} fn b() {}";
        let old = numbered(swapped);
        let (_, lists) = declarations(&old, swapped, "fn b() {} fn a() {}");
        assert_eq!((lists[0].len(), lists[1].len()), (1, 1));
        // a member that goes to another block with the same head
        let blocks = "impl S { fn a() {} fn b() {} } impl S { fn c() {} }";
        let old = numbered(blocks);
        let moved = "impl S { } impl S { fn a() {} fn b() {} fn c() {} }";
        let (_, lists) = declarations(&old, blocks, moved);
        assert_eq!(lists[0], lists[1][lists[1].len() - lists[0].len()..]);
    }

    #[test]
    fn many_declarations_are_added_in_one_place() {
        // before a function and after one, in an implementation, and at
        // either end of the file
        let places: [fn(&str, &str) -> String; 5] = [
            |text, new| text.replace("fn g()", &format!("{new} fn g()")),
            |text, new| text.replace("trait T", &format!("{new} trait T")),
            |text, new| text.replace("fn e(&self) { }", &format!("fn e(&self) {{ }} {new}")),
            |text, new| format!("{new} {text}"),
            |text, new| format!("{text}\n{new}"),
        ];
        for add in places {
            let mut text = TEXT.to_string();
            let mut tree = numbered(TEXT);
            let mut moved = 0;
            for i in 0..100 {
                let after = add(&text, &format!("fn new{i}() {{}}"));
                let (next, lists) = declarations(&tree, &text, &after);
                assert!(lists[1].contains(&format!("fn new{i}() {{}}")));
                assert_eq!(lists[1].len(), lists[0].len() + 1);
                moved += lists[0].len();
                (text, tree) = (after, next);
            }
            assert!(moved < 1000, "{moved}");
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
    fn a_body_that_outgrows_its_addresses_takes_those_of_the_next_ones() {
        let old = numbered(TEXT);
        let long = format!("{{ {} }}", "h(); ".repeat(80_000));
        let (_, lists) = declarations(&old, TEXT, &TEXT.replace("{ 1u32 }", &long));
        assert_eq!(lists[0], lists[1]);
        assert!(lists[0][0].starts_with("trait T"));
        assert_eq!(lists[3].len(), 1);
    }
}
