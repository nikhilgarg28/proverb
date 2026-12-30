//! Follow edits that add, remove or change declarations of an expanded file.
//! The declarations that stay keep their expansion. A function that changed
//! goes back to its source, and the items generated for it are dropped.
//! Expanding the result again then has only that function to do.
use super::{Edited, Rewritten};
use crate::pipeline::callbacks;
use crate::testing::ReportWrapper;
use proverb_syntax::{Kind, Node, Parsed, SourceText, Span, expansion::Assembly, identity};
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

/// One revision of a file.
#[derive(Clone, Copy)]
pub(super) struct File<'a> {
    pub(super) parsed: &'a Parsed,
    pub(super) text: &'a SourceText,
}

impl<'a> File<'a> {
    pub(super) fn items(self) -> Vec<Node<'a>> {
        self.parsed.tree.root().children().collect()
    }

    fn read(self, span: Span) -> &'a str {
        &self.text[span.start as usize..span.end as usize]
    }

    pub(super) fn text(self, node: Node<'_>) -> &'a str {
        self.read(node.span())
    }

    /// What tells an item from the others of the file.
    fn key(self, item: Node<'a>) -> (Kind, Cow<'a, str>) {
        (item.kind(), identity::head(item, self.text))
    }

    /// The generated names of an item: its own, or those in the head of an
    /// implementation.
    fn names(self, item: Node<'_>) -> impl Iterator<Item = &'a str> {
        let own = item.child(Kind::Ident).map(|name| self.text(name));
        let head = own.is_none().then(|| {
            let end = members(item).map_or(item.span().end, |list| list.span().start);
            callbacks::generated(self.read(Span::new(item.span().start, end)))
        });
        own.into_iter().chain(head.into_iter().flatten())
    }
}

/// How the declarations of a new revision come from the old one.
pub(super) struct Changes<'a> {
    items: Vec<(Node<'a>, Origin<'a>)>,
    /// Those with callbacks that are gone or written again.
    dropped: Vec<Kept<'a>>,
}

#[derive(Clone, Copy)]
struct Kept<'a> {
    old: Node<'a>,
    /// Where what follows it in the same list starts in the old revision.
    next: u32,
}

enum Origin<'a> {
    Written,
    Kept(Kept<'a>),
    /// An implementation with the same head, and its members.
    Members(Node<'a>, Vec<(Node<'a>, Origin<'a>)>),
}

/// The list of members, where it ends the declaration.
fn members(item: Node<'_>) -> Option<Node<'_>> {
    let list = item.child(Kind::ItemList)?;
    (list.end_index() == item.end_index()).then_some(list)
}

/// Pair equal texts, wherever they stand.
fn align(old: &[&str], new: &[&str]) -> Vec<Option<usize>> {
    let head = old.iter().zip(new).take_while(|(a, b)| a == b).count();
    let mut places: HashMap<&str, Vec<usize>> = HashMap::new();
    for i in (head..old.len()).rev() {
        places.entry(old[i]).or_default().push(i);
    }
    let rest = new[head..].iter();
    let rest = rest.map(|text| places.get_mut(text).and_then(Vec::pop));
    (0..head).map(Some).chain(rest).collect()
}

struct Differ<'a> {
    old: File<'a>,
    new: File<'a>,
    open: &'a HashSet<u32>,
    dropped: Vec<Kept<'a>>,
}

impl<'a> Changes<'a> {
    /// Compare two revisions of a file. The declarations of the new one that
    /// start at the places in `open` are written again even if they are the
    /// same. None where an edit can reach how other functions expand in a
    /// way that what they read does not tell.
    pub(super) fn between(old: File<'a>, new: File<'a>, open: &'a HashSet<u32>) -> Option<Self> {
        let clean = |f: File<'_>| f.parsed.diags.is_empty() && !callbacks::crowds(f.text);
        if !clean(old) || !clean(new) {
            return None;
        }
        let mut differ = Differ {
            old,
            new,
            open,
            dropped: Vec::new(),
        };
        let end = old.text.len() as u32;
        let items = differ.list(&old.items(), &new.items(), end)?;
        Some(Self {
            items,
            dropped: differ.dropped,
        })
    }
}

impl<'a> Differ<'a> {
    /// Compare two lists of siblings, the old one ending before `end`.
    fn list(
        &mut self,
        old: &[Node<'a>],
        new: &[Node<'a>],
        end: u32,
    ) -> Option<Vec<(Node<'a>, Origin<'a>)>> {
        let texts = |file: File<'a>, nodes: &[Node<'a>]| {
            let texts = nodes.iter().map(|n| file.text(*n));
            texts.collect::<Vec<_>>()
        };
        let pairs = align(&texts(self.old, old), &texts(self.new, new));
        let kept = |i: usize| Kept {
            old: old[i],
            next: old.get(i + 1).map_or(end, |n| n.span().start),
        };
        let paired: HashSet<usize> = pairs.iter().flatten().copied().collect();
        // What is left of the old list, by what tells siblings apart.
        let mut gone: HashMap<_, Vec<usize>> = HashMap::new();
        for (i, node) in old.iter().enumerate().rev() {
            if !paired.contains(&i) {
                let head = identity::head(*node, self.old.text);
                gone.entry((node.kind(), head)).or_default().push(i);
            }
        }
        let mut items = Vec::with_capacity(new.len());
        for (node, pair) in new.iter().zip(pairs) {
            let span = node.span();
            let opens = |at: &u32| (span.start..span.end).contains(at);
            let before = match pair {
                Some(i) if !self.open.iter().any(opens) => {
                    items.push((*node, Origin::Kept(kept(i))));
                    continue;
                }
                Some(i) => Some(i),
                None => {
                    let head = (node.kind(), identity::head(*node, self.new.text));
                    gone.get_mut(&head).and_then(Vec::pop)
                }
            };
            let origin = match before.and_then(|i| self.members(old[i], *node)) {
                Some(lists) => {
                    let [from, to] = lists.map(|list| list.children().collect::<Vec<_>>());
                    let end = lists[0].span().end;
                    Origin::Members(old[before?], self.list(&from, &to, end)?)
                }
                None => {
                    // Callers read no more of a function than its head.
                    let same = before.is_some_and(|i| self.same_head(old[i], *node));
                    if !same && (offers(*node) || before.is_some_and(|i| offers(old[i]))) {
                        return None;
                    }
                    if let Some(i) = before {
                        self.drop(kept(i));
                    }
                    Origin::Written
                }
            };
            items.push((*node, origin));
        }
        for i in gone.into_values().flatten() {
            if offers(old[i]) {
                return None;
            }
            self.drop(kept(i));
        }
        Some(items)
    }

    /// The members of an implementation, where only these differ.
    fn members(&self, old: Node<'a>, new: Node<'a>) -> Option<[Node<'a>; 2]> {
        let list = |item: Node<'a>| members(item).filter(|_| item.kind() == Kind::ImplItem);
        let (from, to) = (list(old)?, list(new)?);
        let head = |file: File<'a>, item: Node<'_>, list: Node<'_>| {
            file.read(Span::new(item.span().start, list.span().start))
        };
        (head(self.old, old, from) == head(self.new, new, to)).then_some([from, to])
    }

    /// Whether two functions differ only in their bodies.
    fn same_head(&self, old: Node<'a>, new: Node<'a>) -> bool {
        let head = |file: File<'a>, item: Node<'a>| {
            let end = body(item)?.span().start;
            Some(file.read(Span::new(item.span().start, end)))
        };
        let old = head(self.old, old);
        old.is_some() && old == head(self.new, new)
    }

    fn drop(&mut self, kept: Kept<'a>) {
        if has_callbacks(kept.old) {
            self.dropped.push(kept);
        }
    }
}

fn body(item: Node<'_>) -> Option<Node<'_>> {
    let function = item.kind() == Kind::FnItem;
    function.then(|| item.child(Kind::Block)).flatten()
}

/// Whether a declaration has the type of a callback outside of a body, as a
/// function has that takes one. Expansion changes how others see it.
pub(super) fn offers(item: Node<'_>) -> bool {
    let body = body(item).map(Node::index);
    let mut types = item.callbacks().filter(|n| n.kind() == Kind::ClosureType);
    types.any(|n| body.is_none_or(|body| n.index() < body))
}

/// Whether a declaration writes a callback or the type of one.
pub(super) fn has_callbacks(item: Node<'_>) -> bool {
    item.callbacks().next().is_some()
}

/// A declaration of the new source, and what was copied for it.
struct Piece<'a> {
    new: Node<'a>,
    kept: Option<Node<'a>>,
    index: u32,
    /// How far text in it that no expansion touched has moved, from the new
    /// source and from the old expansion.
    from_new: i64,
    from_to: i64,
    /// How far the text between it and the next piece has moved, from the
    /// new source.
    after: i64,
}

struct Splicer<'a> {
    old: File<'a>,
    new: File<'a>,
    to: File<'a>,
    /// Where each declaration of the old source starts in its expansion.
    old_places: &'a [(u32, u32)],
    out: Assembly,
    pieces: Vec<Piece<'a>>,
    places: Vec<(u32, u32)>,
    /// Where declarations of the old source were, and how far they moved.
    moves: Vec<(Span, i64)>,
}

fn moved(at: u32, by: i64) -> u32 {
    (i64::from(at) + by) as u32
}

fn moved_span(span: Span, by: i64) -> Span {
    Span::new(moved(span.start, by), moved(span.end, by))
}

fn distance(from: u32, to: u32) -> i64 {
    i64::from(to) - i64::from(from)
}

/// Where a place in a kept declaration of the old source is now. The moves
/// are in the order of the old source.
fn source(moves: &[(Span, i64)], old: Span) -> Option<Span> {
    let i = moves.partition_point(|(from, _)| from.start <= old.start);
    let (from, by) = moves[i.checked_sub(1)?];
    (old.end <= from.end).then(|| moved_span(old, by))
}

/// The nodes that start in a range, of siblings in order.
fn starting<'a, 'b>(nodes: &'b [Node<'a>], from: u32, to: u32) -> &'b [Node<'a>] {
    let before = |at: u32| nodes.partition_point(|n| n.span().start < at);
    &nodes[before(from)..before(to)]
}

impl<'a> Splicer<'a> {
    fn place(&self, old: u32) -> Option<u32> {
        let i = self.old_places.binary_search_by_key(&old, |&(at, _)| at);
        Some(self.old_places[i.ok()?].1)
    }

    /// Where a kept declaration stands in the old expansion.
    fn expanded(&self, kept: Kept<'_>) -> Option<Span> {
        let span = kept.old.span();
        let start = self.place(span.start)?;
        if kept.old.is_token() {
            return Some(Span::new(start, start + (span.end - span.start)));
        }
        let gap = kept.next - span.end;
        Some(Span::new(start, self.place(kept.next)? - gap))
    }

    /// Copy a list and the text between its nodes. `at` is where the text
    /// that is not copied yet starts in the new source.
    fn list(
        &mut self,
        items: &[(Node<'a>, Origin<'a>)],
        siblings: &[Node<'a>],
        at: &mut u32,
    ) -> Option<()> {
        for (node, origin) in items {
            let span = node.span();
            self.out.copy(self.new.text, *at..span.start, []);
            match origin {
                Origin::Written => self.written(*node),
                Origin::Kept(kept) => self.kept(*node, *kept, siblings)?,
                Origin::Members(old, items) => {
                    let (index, start) = self.out.end();
                    self.places.push((span.start, start));
                    let by = distance(old.span().start, span.start);
                    self.moves.push((old.span(), by));
                    let place = self.place(old.span().start)?;
                    let i = siblings.binary_search_by_key(&place, |n| n.span().start);
                    let list = members(*node)?;
                    let siblings = members(siblings[i.ok()?])?.children().collect::<Vec<_>>();
                    self.pieces.push(Piece {
                        new: *node,
                        kept: None,
                        index,
                        from_new: distance(span.start, start),
                        from_to: 0,
                        after: distance(span.start, start),
                    });
                    self.out.open(*node);
                    let head = node.children().take_while(|n| n.index() != list.index());
                    let bytes = span.start..list.span().start;
                    self.out.copy(self.new.text, bytes, head);
                    self.out.open(list);
                    *at = list.span().start;
                    self.list(items, &siblings, at)?;
                    self.out.close();
                    self.out.close();
                }
            }
            *at = span.end;
        }
        Some(())
    }

    fn written(&mut self, node: Node<'a>) {
        let span = node.span();
        let (index, start) = self.out.end();
        let from_new = distance(span.start, start);
        let places = declarations(node).map(|n| n.span().start);
        self.places
            .extend(places.map(|at| (at, moved(at, from_new))));
        self.pieces.push(Piece {
            new: node,
            kept: None,
            index,
            from_new,
            from_to: 0,
            after: from_new,
        });
        self.out.copy(self.new.text, span.start..span.end, [node]);
    }

    fn kept(&mut self, node: Node<'a>, kept: Kept<'a>, siblings: &[Node<'a>]) -> Option<()> {
        let span = self.expanded(kept)?;
        let (index, start) = self.out.end();
        let from_to = distance(span.start, start);
        let from_old = distance(kept.old.span().start, node.span().start);
        let first = (self.old_places).partition_point(|&(at, _)| at < kept.old.span().start);
        let places = self.old_places[first..].iter();
        let places = places.take_while(|&&(at, _)| at < kept.old.span().end);
        self.places
            .extend(places.map(|&(at, place)| (moved(at, from_old), moved(place, from_to))));
        self.pieces.push(Piece {
            new: node,
            kept: Some(kept.old),
            index,
            from_new: distance(node.span().start, start),
            from_to,
            after: distance(node.span().end, moved(span.end, from_to)),
        });
        self.moves.push((kept.old.span(), from_old));
        let nodes = starting(siblings, span.start, span.end);
        let nodes = nodes.iter().copied();
        let place = |source| Some(moved_span(source, from_old));
        self.out
            .keep(self.to.text, span.start..span.end, nodes, place)
    }

    /// The declaration of the new source around a position.
    fn piece(&self, at: u32) -> Option<&Piece<'a>> {
        let i = (self.pieces).partition_point(|p| p.new.span().start <= at);
        self.pieces.get(i.checked_sub(1)?)
    }

    /// Where a declaration of the new source starts now.
    fn declaration(&self, at: u32) -> Option<u32> {
        if let Ok(i) = self.places.binary_search_by_key(&at, |&(at, _)| at) {
            return Some(self.places[i].1);
        }
        // The text of modules written in the file is not in its items.
        let Some(piece) = self.piece(at) else {
            return Some(at);
        };
        if at >= piece.new.span().end {
            return Some(moved(at, piece.after));
        }
        let Some(old) = piece.kept else {
            return Some(moved(at, piece.from_new));
        };
        // One inside a function. The expansion lists the same ones.
        let at = moved(at, distance(piece.new.span().start, old.span().start));
        let (from, to) = (&self.old.parsed.ordinals, &self.to.parsed.ordinals);
        let i = (from.as_ref()?).binary_search_by_key(&at, |&(at, _)| at);
        Some(moved(to.as_ref()?.get(i.ok()?)?.0, piece.from_to))
    }
}

/// The declarations that an edit keeps or replaces as a whole, and the ends
/// of their lists.
pub(super) fn declarations<'a>(item: Node<'a>) -> impl Iterator<Item = Node<'a>> {
    let list = (item.kind() == Kind::ImplItem)
        .then(|| members(item))
        .flatten();
    std::iter::once(item).chain(list.into_iter().flat_map(Node::children))
}

/// A new revision of an expanded file, with every callback literal of the
/// functions that changed. `places` are those of the old revision.
pub(super) fn splice(
    file: &Edited<'_>,
    places: &[(u32, u32)],
    wrappers: &[ReportWrapper],
) -> Option<Rewritten> {
    let (new, to, changes) = (file.new, file.to, &file.changes);
    let mut splicer = Splicer {
        old: file.old,
        new,
        to,
        old_places: places,
        out: Assembly::new(new.parsed.tree.root()),
        pieces: Vec::new(),
        places: Vec::with_capacity(places.len()),
        moves: Vec::new(),
    };
    let siblings = to.items();
    let mut at = 0;
    splicer.list(&changes.items, &siblings, &mut at)?;
    let len = new.text.len() as u32;
    splicer.out.copy(new.text, at..len, []);
    splicer.moves.sort_unstable_by_key(|(from, _)| from.start);
    let end = splicer.out.end().1;
    splicer.places.push((len, end));
    let generated = starting(&siblings, places.last()?.1, to.text.len() as u32);
    let dropped = (changes.dropped.iter())
        .map(|kept| Some(to.read(splicer.expanded(*kept)?)))
        .collect::<Option<Vec<_>>>()?;
    let stays = Generated::new(to, generated).without(dropped);
    let mut left = Vec::new();
    for (item, stays) in generated.iter().zip(stays) {
        let (span, out) = (item.span(), &mut splicer.out);
        out.space("\n");
        let start = out.end().1;
        if stays {
            let place = |old| source(&splicer.moves, old);
            out.keep(to.text, span.start..span.end, [*item], place)?;
        } else {
            // Its source is gone, and nothing is ever reported about it.
            out.keep(to.text, span.start..span.end, [*item], Some)?;
            left.push(Span::new(start, out.end().1));
        }
    }
    let left = Left::new(left, splicer.out.end().1);
    let ordinals = match &new.parsed.ordinals {
        Some(ordinals) => Some(
            (ordinals.iter())
                .map(|&(at, ordinal)| Some((splicer.declaration(at)?, ordinal)))
                .collect::<Option<_>>()?,
        ),
        None => None,
    };
    let wrappers = (wrappers.iter())
        .map(|wrapper| {
            let (test, bridge) = wrapper.sites();
            let test = splicer.pieces.iter().find(|p| p.new.index() == test)?;
            Some(wrapper.placed(test.index, splicer.piece(bridge)?.from_new))
        })
        .collect::<Option<Vec<_>>>()?;
    let (tree, text, map) = splicer.out.finish();
    Some(Rewritten {
        parsed: Parsed {
            tree,
            diags: Vec::new(),
            comments: Vec::new(),
            ordinals,
        },
        text: new.text.rewritten(text, map),
        wrappers: wrappers.into(),
        places: splicer.places.into(),
        left,
    })
}

/// The items of a file that were generated for functions which are back in
/// their source.
#[derive(Clone)]
pub(super) struct Left {
    items: Vec<Span>,
    /// Where the file ends. What the next round generates follows.
    end: u32,
}

impl Left {
    fn new(items: Vec<Span>, end: u32) -> Option<Self> {
        (!items.is_empty()).then_some(Self { items, end })
    }

    /// In the order of the text.
    pub(super) fn items(&self) -> &[Span] {
        &self.items
    }

    pub(super) fn moved(&mut self, translate: &dyn Fn(u32) -> u32) {
        for span in &mut self.items {
            *span = Span::new(translate(span.start), translate(span.end));
        }
        self.end = translate(self.end);
    }

    /// Put each item that the last round generated again where the one that
    /// it replaces stands, so that all of them keep their order. Drop the
    /// others that name something which is new, or every one that is left
    /// if `all`. The generated items of the file begin at `start`.
    pub(super) fn settle(
        self,
        parsed: &mut Parsed,
        text: &mut SourceText,
        start: u32,
        all: bool,
    ) -> Option<Self> {
        let file = File { parsed, text };
        let items = file.items();
        let len = file.text.len() as u32;
        let new = starting(&items, self.end, len);
        if new.is_empty() && !all {
            return Some(self);
        }
        let names = new.iter().flat_map(|item| item.child(Kind::Ident));
        let declared: HashSet<_> = names.map(|name| file.text(name)).collect();
        let mut again: HashMap<_, Vec<_>> = HashMap::new();
        for item in new.iter().rev() {
            again.entry(file.key(*item)).or_default().push(*item);
        }
        let mut placed = HashSet::new();
        let mut order = Vec::with_capacity(items.len());
        for item in starting(&items, start, self.end) {
            let at = item.span().start;
            if self.items.binary_search_by_key(&at, |s| s.start).is_err() {
                order.push((*item, false));
            } else if let Some(new) = again.get_mut(&file.key(*item)).and_then(Vec::pop) {
                placed.insert(new.index());
                order.push((new, false));
            } else if !all && !file.names(*item).any(|name| declared.contains(name)) {
                order.push((*item, true));
            }
        }
        let rest = new.iter().filter(|item| !placed.contains(&item.index()));
        order.extend(rest.map(|item| (*item, false)));

        let mut out = Assembly::new(file.parsed.tree.root());
        let source = starting(&items, 0, start);
        out.copy(file.text, 0..start, source.iter().copied());
        let mut left = Vec::new();
        for (item, is_left) in order {
            out.space("\n");
            let (span, start) = (item.span(), out.end().1);
            out.copy(file.text, span.start..span.end, [item]);
            if is_left {
                left.push(Span::new(start, out.end().1));
            }
        }
        let end = out.end().1;
        let (tree, whole, map) = out.finish();
        *text = text.rewritten(whole, map);
        parsed.tree = tree;
        Self::new(left, end)
    }
}

/// The generated items of a file, by what they are called.
pub(super) struct Generated<'a> {
    items: &'a [Node<'a>],
    texts: Vec<&'a str>,
    declared: HashMap<&'a str, usize>,
    /// An implementation belongs to the items that its head names.
    heads: Vec<Vec<usize>>,
}

impl<'a> Generated<'a> {
    pub(super) fn new(file: File<'a>, items: &'a [Node<'a>]) -> Self {
        let mut declared = HashMap::new();
        for (i, item) in items.iter().enumerate() {
            if let Some(name) = item.child(Kind::Ident) {
                declared.insert(file.text(name), i);
            }
        }
        let head = |item: &Node<'a>| {
            if item.child(Kind::Ident).is_some() {
                return Vec::new();
            }
            let names = file.names(*item);
            names.filter_map(|n| declared.get(n).copied()).collect()
        };
        Self {
            items,
            texts: items.iter().map(|item| file.text(*item)).collect(),
            heads: items.iter().map(head).collect(),
            declared,
        }
    }

    /// Mark what the texts use, directly or not.
    fn mark(&self, found: &mut [bool], mut texts: Vec<&'a str>) {
        while !texts.is_empty() {
            while let Some(text) = texts.pop() {
                for name in callbacks::generated(text) {
                    if let Some(&i) = self.declared.get(name)
                        && !std::mem::replace(&mut found[i], true)
                    {
                        texts.push(self.texts[i]);
                    }
                }
            }
            for (i, head) in self.heads.iter().enumerate() {
                if !found[i] && !head.is_empty() && head.iter().all(|&i| found[i]) {
                    found[i] = true;
                    texts.push(self.texts[i]);
                }
            }
        }
    }

    /// The item that is around a place.
    pub(super) fn position(&self, at: u32) -> Option<usize> {
        let next = self.items.partition_point(|item| item.span().start <= at);
        let i = next.checked_sub(1)?;
        (at < self.items[i].span().end).then_some(i)
    }

    /// Which of the items a text uses.
    pub(super) fn used(&self, text: &'a str) -> Vec<bool> {
        let mut used = vec![false; self.items.len()];
        self.mark(&mut used, vec![text]);
        used
    }

    /// Which of the items stay without `dropped`: all but those that only it
    /// uses. A function whose items another one uses is never dropped alone.
    fn without(&self, dropped: Vec<&'a str>) -> Vec<bool> {
        let mut unused = vec![false; self.items.len()];
        self.mark(&mut unused, dropped);
        let mut used = unused.iter().map(|unused| !unused).collect::<Vec<_>>();
        let texts = self
            .texts
            .iter()
            .zip(&unused)
            .filter(|(_, unused)| !**unused);
        self.mark(&mut used, texts.map(|(text, _)| *text).collect());
        used
    }
}
