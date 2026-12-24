//! Follow edits that add, remove or change declarations of an expanded file.
//! The declarations that stay keep their expansion. A function that changed
//! goes back to its source, and the items generated for it are dropped.
//! Expanding the result again then has only that function to do.
use super::{Edited, Rewritten, Trace};
use crate::pipeline::callbacks;
use crate::testing::ReportWrapper;
use proverb_syntax::{Kind, Node, Parsed, SourceText, Span, expansion::Assembly, identity};
use std::collections::{HashMap, HashSet};

/// One revision of a file.
#[derive(Clone, Copy)]
pub(super) struct File<'a> {
    pub(super) parsed: &'a Parsed,
    pub(super) text: &'a SourceText,
}

impl<'a> File<'a> {
    fn items(self) -> Vec<Node<'a>> {
        self.parsed.tree.root().children().collect()
    }

    fn read(self, span: Span) -> &'a str {
        &self.text[span.start as usize..span.end as usize]
    }

    fn text(self, node: Node<'_>) -> &'a str {
        self.read(node.span())
    }
}

/// How the declarations of a new revision come from the old one.
pub(super) struct Changes<'a> {
    items: Vec<(Node<'a>, Origin<'a>)>,
    /// The names that stand for something else now, or for nothing. Whatever
    /// expansion read without meeting one of them reads the same again.
    pub(super) names: HashSet<&'a str>,
    /// Where each function starts that was added or changed.
    pub(super) written: HashSet<u32>,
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
    trace: &'a Trace,
    old: File<'a>,
    new: File<'a>,
    names: HashSet<&'a str>,
    written: HashSet<u32>,
    dropped: Vec<Kept<'a>>,
}

impl<'a> Changes<'a> {
    /// None where an edit can change how other functions expand in a way
    /// that the names of the changed declarations do not tell.
    pub(super) fn between(trace: &'a Trace, old: File<'a>, new: File<'a>) -> Option<Self> {
        let clean = |f: File<'_>| f.parsed.diags.is_empty() && !callbacks::crowds(f.text);
        if !clean(old) || !clean(new) {
            return None;
        }
        let mut differ = Differ {
            trace,
            old,
            new,
            names: HashSet::new(),
            written: HashSet::new(),
            dropped: Vec::new(),
        };
        let end = old.text.len() as u32;
        let items = differ.list(&old.items(), &new.items(), end, None)?;
        Some(Self {
            items,
            names: differ.names,
            written: differ.written,
            dropped: differ.dropped,
        })
    }
}

impl<'a> Differ<'a> {
    /// Compare two lists of siblings, the old one ending before `end`. The
    /// members of an implementation of a trait keep their signatures.
    fn list(
        &mut self,
        old: &[Node<'a>],
        new: &[Node<'a>],
        end: u32,
        owner: Option<bool>,
    ) -> Option<Vec<(Node<'a>, Origin<'a>)>> {
        let texts = |file: File<'a>, nodes: &[Node<'a>]| {
            let texts = nodes.iter().map(|n| file.text(*n));
            texts.collect::<Vec<_>>()
        };
        let pairs = align(&texts(self.old, old), &texts(self.new, new));
        let next = |i: usize| old.get(i + 1).map_or(end, |n| n.span().start);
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
            if let Some(i) = pair {
                let next = next(i);
                items.push((*node, Origin::Kept(Kept { old: old[i], next })));
                continue;
            }
            let head = (node.kind(), identity::head(*node, self.new.text));
            let before = gone.get_mut(&head).and_then(Vec::pop);
            let origin = match (node.kind(), before) {
                (Kind::ImplItem, Some(i)) if owner.is_none() => {
                    let (from, to) = (members(old[i])?, members(*node)?);
                    // Generated items can lead to any part of the head.
                    let head = |file: File<'a>, item: Node<'_>, list: Node<'_>| {
                        file.read(Span::new(item.span().start, list.span().start))
                    };
                    if head(self.old, old[i], from) != head(self.new, *node, to) {
                        return None;
                    }
                    let nodes = |list: Node<'a>| list.children().collect::<Vec<_>>();
                    let interface = node.child(Kind::For).is_some();
                    let end = from.span().end;
                    let members = self.list(&nodes(from), &nodes(to), end, Some(interface))?;
                    Origin::Members(old[i], members)
                }
                (Kind::FnItem, before) => {
                    self.function(before.map(|i| old[i]), *node, owner)?;
                    if let Some(i) = before {
                        let (old, next) = (old[i], next(i));
                        self.dropped.push(Kept { old, next });
                    }
                    self.written.insert(node.span().start);
                    Origin::Written
                }
                (_, None) if owner.is_none() => {
                    self.declared(self.new, *node)?;
                    Origin::Written
                }
                _ => return None,
            };
            items.push((*node, origin));
        }
        for i in gone.into_values().flatten() {
            if old[i].kind() == Kind::FnItem {
                if owner == Some(true) {
                    return None;
                }
                self.expandable(self.old, old[i])?;
                self.name(self.old, old[i])?;
                let (old, next) = (old[i], next(i));
                self.dropped.push(Kept { old, next });
            } else {
                if owner.is_some() {
                    return None;
                }
                self.declared(self.old, old[i])?;
            }
        }
        Some(items)
    }

    fn function(
        &mut self,
        old: Option<Node<'a>>,
        new: Node<'a>,
        owner: Option<bool>,
    ) -> Option<()> {
        self.expandable(self.new, new)?;
        let signature = |file: File<'a>, item: Node<'a>| {
            let body = item.child(Kind::Block).map(Node::span);
            let end = body.map_or(item.span().end, |body| body.start);
            file.read(Span::new(item.span().start, end))
        };
        if let Some(old) = old {
            self.expandable(self.old, old)?;
            if signature(self.old, old) == signature(self.new, new) {
                return Some(());
            }
        }
        if owner == Some(true) {
            return None;
        }
        self.name(self.new, new)
    }

    /// Whether only the function's own callbacks depend on its text.
    fn expandable(&self, file: File<'_>, item: Node<'_>) -> Option<()> {
        let shared = item.subtree().any(|n| match n.kind() {
            Kind::ClosureType => true,
            Kind::Ident => self.trace.shares(file.text(n)),
            _ => false,
        });
        (!shared).then_some(())
    }

    fn name(&mut self, file: File<'a>, item: Node<'a>) -> Option<()> {
        self.names.insert(file.text(item.child(Kind::Ident)?));
        Some(())
    }

    /// A declaration other than a function, which is there in only one of
    /// the revisions. What it declares or imports can be reached by name.
    fn declared(&mut self, file: File<'a>, item: Node<'a>) -> Option<()> {
        self.expandable(file, item)?;
        if item.subtree().any(|n| n.kind() == Kind::ClosureExpr) {
            return None;
        }
        match item.kind() {
            Kind::StructItem
            | Kind::EnumItem
            | Kind::TypeItem
            | Kind::ConstItem
            | Kind::StaticItem => self.name(file, item),
            Kind::UseItem => {
                self.names.extend(imported(file, item));
                Some(())
            }
            _ => None,
        }
    }
}

/// The names that an import gives to something.
pub(super) fn imported<'a>(file: File<'a>, item: Node<'a>) -> impl Iterator<Item = &'a str> {
    let named = |n: &Node<'a>| n.kind() == Kind::Ident;
    let trees = item.subtree().filter(|n| n.kind() == Kind::UseTree);
    let given = trees.flat_map(move |tree| {
        // `self` in a list is called what the path before the list ends in.
        let list = tree.child(Kind::ImportList);
        let lists_itself = list.is_some_and(|list| {
            let mut trees = list.children().filter(|n| n.kind() == Kind::UseTree);
            trees.any(|n| n.child(Kind::SelfLower).is_some())
        });
        let named = (list.is_none() || lists_itself).then(|| tree.children().filter(named).last());
        named.flatten()
    });
    given.map(move |name| file.text(name))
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
        let piece = self.piece(at)?;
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
    for item in Generated::new(to, generated).without(dropped) {
        let span = item.span();
        splicer.out.space("\n");
        let place = |old| source(&splicer.moves, old);
        (splicer.out).keep(to.text, span.start..span.end, [item], place)?;
    }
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
    })
}

/// The generated items of a file, by what they are called.
struct Generated<'a> {
    items: &'a [Node<'a>],
    texts: Vec<&'a str>,
    declared: HashMap<&'a str, usize>,
    /// An implementation belongs to the items that its head names.
    heads: Vec<Vec<usize>>,
}

impl<'a> Generated<'a> {
    fn new(file: File<'a>, items: &'a [Node<'a>]) -> Self {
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
            let end = members(*item).map_or(item.span().end, |list| list.span().start);
            let head = file.read(Span::new(item.span().start, end));
            let names = callbacks::generated(head).filter_map(|name| declared.get(name).copied());
            names.collect()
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

    /// The items without those that only `dropped` uses. A function whose
    /// items another one uses is never dropped alone.
    fn without(&self, dropped: Vec<&'a str>) -> Vec<Node<'a>> {
        let mut unused = vec![false; self.items.len()];
        self.mark(&mut unused, dropped);
        let mut used = unused.iter().map(|unused| !unused).collect::<Vec<_>>();
        let texts = self
            .texts
            .iter()
            .zip(&unused)
            .filter(|(_, unused)| !**unused);
        self.mark(&mut used, texts.map(|(text, _)| *text).collect());
        let items = self.items.iter().zip(used).filter(|(_, used)| *used);
        items.map(|(item, _)| *item).collect()
    }
}
