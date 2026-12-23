//! The syntax tree.
//!
//! A tree is one array of elements in the order of the source: a node is
//! followed by everything inside it, and a token is an element with nothing
//! inside. Each element records where the next element after it and all its
//! contents is, so the children of a node are found by hopping. Every token
//! of the source is in the tree, in order, including those the parser could
//! not place (inside `Error` nodes); only white space and comments are not.

use crate::diag::Span;
use crate::kind::Kind;
use std::sync::{Arc, OnceLock, Weak};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Elem {
    pub kind: Kind,
    pub start: u32,
    pub end: u32,
    /// the index of the first element that is not this one or inside it
    pub(crate) next: u32,
}

/// Where a tree reads its elements. Every read of a node starts here. A
/// parsed file is an array one pointer away, and the bounds check of that
/// array is also the test for the representations that need more work.
#[derive(Clone)]
pub(crate) struct Elements {
    /// Empty exactly when the elements are `stored`.
    rows: Arc<[Elem]>,
    stored: Option<Stored>,
}

#[derive(Clone)]
enum Stored {
    /// Functions replaced in a parsed file.
    Edited(Arc<Edited>),
    /// Shipped syntax, read by node address. Traversing a whole file or
    /// editing it may still request a contiguous array.
    Image(Arc<Image>),
}

pub(crate) struct Image {
    rows: bytes::Bytes,
    flat: OnceLock<Vec<Elem>>,
}

impl Elem {
    pub(crate) fn read(row: &[u8; 13]) -> Option<Self> {
        Some(Self {
            kind: Kind::from_tag(row[0])?,
            start: u32::from_le_bytes(row[1..5].try_into().unwrap()),
            end: u32::from_le_bytes(row[5..9].try_into().unwrap()),
            next: u32::from_le_bytes(row[9..13].try_into().unwrap()),
        })
    }
}

impl Image {
    fn len(&self) -> usize {
        self.rows.len() / 13
    }
    fn element(&self, i: u32) -> Elem {
        Elem::read(&self.rows.as_chunks::<13>().0[i as usize]).expect("validated syntax row")
    }
    fn flat(&self) -> &[Elem] {
        self.flat
            .get_or_init(|| (0..self.len() as u32).map(|i| self.element(i)).collect())
    }
}

impl Elements {
    fn live(rows: Arc<[Elem]>) -> Self {
        assert!(!rows.is_empty(), "a tree has a root");
        Self { rows, stored: None }
    }

    fn stored(stored: Stored) -> Self {
        Self {
            rows: Arc::default(),
            stored: Some(stored),
        }
    }

    /// Whether both read the same revision of the same allocation.
    pub(crate) fn same(&self, other: &Self) -> bool {
        match (&self.stored, &other.stored) {
            (None, None) => Arc::ptr_eq(&self.rows, &other.rows),
            (Some(Stored::Edited(a)), Some(Stored::Edited(b))) => Arc::ptr_eq(a, b),
            (Some(Stored::Image(a)), Some(Stored::Image(b))) => Arc::ptr_eq(a, b),
            _ => false,
        }
    }

    /// The parsed file that functions are replaced in.
    pub(crate) fn base(&self) -> Option<&Arc<[Elem]>> {
        match &self.stored {
            None => Some(&self.rows),
            Some(Stored::Edited(edited)) => Some(&edited.base),
            Some(Stored::Image(_)) => None,
        }
    }

    fn edited(&self) -> Option<&Arc<Edited>> {
        match &self.stored {
            Some(Stored::Edited(edited)) => Some(edited),
            _ => None,
        }
    }
}

#[derive(Clone)]
pub struct Tree {
    shared: Arc<Shared>,
    pub(crate) elems: Elements,
    pub(crate) body_parent: Option<Arc<BodyParent>>,
    pub(crate) slots: Option<Arc<Vec<u32>>>,
}

/// Provenance for a single body splice. Weak references keep history bounded.
pub(crate) struct BodyParent {
    elems: Prior,
    edit: BodyEdit,
}

/// The identity of an earlier revision. It never keeps that revision alive.
enum Prior {
    Live(Weak<[Elem]>),
    Edited(Weak<Edited>),
}

impl Prior {
    fn of(elems: &Elements) -> Option<Self> {
        match &elems.stored {
            None => Some(Self::Live(Arc::downgrade(&elems.rows))),
            Some(Stored::Edited(edited)) => Some(Self::Edited(Arc::downgrade(edited))),
            // The shipped library is never edited.
            Some(Stored::Image(_)) => None,
        }
    }

    fn is(&self, elems: &Elements) -> bool {
        match (self, &elems.stored) {
            (Self::Live(a), None) => std::ptr::addr_eq(a.as_ptr(), Arc::as_ptr(&elems.rows)),
            (Self::Edited(a), Some(Stored::Edited(b))) => a.as_ptr() == Arc::as_ptr(b),
            _ => false,
        }
    }
}

#[derive(Clone, Copy)]
pub struct BodyEdit {
    bytes: TokenEdit,
    start: u32,
    stop: u32,
    next: u32,
}

impl BodyEdit {
    pub fn bytes(self) -> TokenEdit {
        self.bytes
    }
    /// Project a packed index outside the replaced block.
    pub fn index(self, index: u32) -> u32 {
        if index < self.start {
            index
        } else {
            self.next + (index - self.stop)
        }
    }
}

/// The byte boundary after one edited integer token in consecutive layouts.
#[derive(Clone, Copy, Debug)]
pub struct TokenEdit {
    pub(crate) old: Span,
    pub(crate) end: u32,
}

fn shifted(at: u32, by: i64) -> Option<u32> {
    u32::try_from(i64::from(at) + by).ok()
}

impl TokenEdit {
    /// The same edit of a copy that stands `by` bytes further on.
    pub fn moved(self, by: i64) -> Option<Self> {
        Some(Self {
            old: Span::new(shifted(self.old.start, by)?, shifted(self.old.end, by)?),
            end: shifted(self.end, by)?,
        })
    }
    pub fn old(self) -> Span {
        self.old
    }
    pub fn end(self) -> u32 {
        self.end
    }
    fn map(self, p: u32) -> u32 {
        if p < self.old.end {
            p
        } else {
            p - self.old.end + self.end
        }
    }
    pub fn span(self, span: Span) -> Span {
        Span::new(self.map(span.start), self.map(span.end))
    }
}

/// The base tree and its address directory are immutable. Every replaced
/// function has one current, declaration-relative slice. No patch points
/// to an older slice or requires walking a chain of revisions.
#[derive(Clone)]
struct Region {
    base: u32,
    start: u32,
    byte: u32,
    elems: Arc<[Elem]>,
    nodes_after: i64,
    bytes_after: i64,
}

/// What is asked again of every revision of one parsed file, found once in
/// the array that its revisions share.
#[derive(Default)]
pub(crate) struct Shared {
    directory: OnceLock<Directory>,
    /// The packed indices of callback literals and callback types.
    callbacks: OnceLock<Vec<u32>>,
}

struct Directory {
    functions: Vec<(u32, Option<[u32; 2]>)>,
    starts: Option<Arc<Vec<u32>>>,
}

pub(crate) struct Edited {
    base: Arc<[Elem]>,
    parent: Prior,
    last: Option<TokenEdit>,
    regions: Vec<Region>,
    flat: OnceLock<Vec<Elem>>,
}

fn moved(n: u32, delta: i64) -> u32 {
    // Projection validates both ends of the file before publication.
    u32::try_from(i64::from(n) + delta).expect("position within validated layout")
}

impl Edited {
    fn after(&self, base: u32) -> (i64, i64) {
        let n = self.regions.partition_point(|r| r.base < base);
        self.regions[..n]
            .last()
            .map_or((0, 0), |r| (r.nodes_after, r.bytes_after))
    }
    /// Whether an element of the base is inside a function replaced since.
    fn replaces(&self, base: u32) -> bool {
        let n = self.regions.partition_point(|r| r.base <= base);
        self.regions[..n]
            .last()
            .is_some_and(|r| base < self.base[r.base as usize].next)
    }
    fn base_index(&self, index: u32) -> u32 {
        let n = self.regions.partition_point(|r| r.start <= index);
        match self.regions[..n].last() {
            Some(r) if index - r.start < r.elems.len() as u32 => r.base,
            Some(r) => moved(index, -r.nodes_after),
            None => index,
        }
    }
    fn element(&self, index: u32) -> Elem {
        let n = self.regions.partition_point(|r| r.start <= index);
        let (nodes, bytes) = if let Some(r) = self.regions[..n].last() {
            if let Some(e) = r.elems.get((index - r.start) as usize) {
                return Elem {
                    start: r.byte + e.start,
                    end: r.byte + e.end,
                    next: r.start + e.next,
                    ..*e
                };
            }
            (r.nodes_after, r.bytes_after)
        } else {
            (0, 0)
        };
        let e = self.base[moved(index, -nodes) as usize];
        // An enclosing impl, member list or file can straddle many
        // replacements. Its end follows the last enclosed region.
        let (end_nodes, end_bytes) = if self.regions.get(n).is_some_and(|r| r.base < e.next) {
            self.after(e.next)
        } else {
            (nodes, bytes)
        };
        Elem {
            start: moved(e.start, bytes),
            end: moved(e.end, end_bytes),
            next: moved(e.next, end_nodes),
            ..e
        }
    }
}

/// A node or token of a tree.
#[derive(Clone, Copy)]
pub struct Node<'t> {
    tree: &'t Tree,
    index: u32,
    // External address minus the packed preorder index.
    bias: u32,
}

/// The nodes at increasing packed indices inside one node. A monotone walk
/// may skip entire methods. It consumes each crossed region once, without
/// searching the address table for every child.
struct Cursor<'t> {
    tree: &'t Tree,
    bias: u32,
    slot: u32,
}

impl<'t> Cursor<'t> {
    /// No address changes in this walk, as in every tree of a clean build.
    const PLAIN: u32 = u32::MAX;

    #[inline]
    fn at(&mut self, index: u32) -> Node<'t> {
        if self.slot != Self::PLAIN {
            (self.slot, self.bias) = Self::cross(self.tree, self.slot, self.bias, index);
        }
        Node {
            tree: self.tree,
            index,
            bias: self.bias,
        }
    }

    /// The slot after `index` and the bias at it. State passes by value so
    /// that a walk without addresses stays in registers.
    #[cold]
    fn cross(tree: &Tree, mut slot: u32, mut bias: u32, index: u32) -> (u32, u32) {
        let starts = tree.slots.as_deref().expect("an addressed tree");
        while let Some(&start) = starts.get(slot as usize) {
            let start = tree.packed(start);
            if start > index {
                return (slot, bias);
            }
            bias = 1 + slot * STRIDE - start;
            slot += 1;
        }
        (Self::PLAIN, bias)
    }
}

/// The nodes and tokens directly inside a node.
struct Children<'t> {
    /// Every element of a tree that is one array without reserved
    /// addresses, as each tree of a clean build is. Empty for any other, so
    /// that the bounds check is the only test a step makes.
    rows: &'t [Elem],
    cursor: Cursor<'t>,
    at: u32,
    end: u32,
}

impl<'t> Iterator for Children<'t> {
    type Item = Node<'t>;

    #[inline]
    fn next(&mut self) -> Option<Node<'t>> {
        let index = self.at;
        if index >= self.end {
            return None;
        }
        if let Some(elem) = self.rows.get(index as usize) {
            self.at = elem.next;
            return Some(Node {
                tree: self.cursor.tree,
                index,
                bias: self.cursor.bias,
            });
        }
        let child = self.cursor.at(index);
        self.at = child.next();
        Some(child)
    }
}

// Reserve *addresses*, never elements. Larger declarations and files
// retain packed numbering and ordinary replay.
const STRIDE: u32 = 4096;

impl Tree {
    /// A tree with an address for each packed index and no history.
    pub(crate) fn new(elems: Vec<Elem>) -> Self {
        Self::over(Elements::live(elems.into()))
    }

    /// Validated rows of 13 bytes, as `Elem::read` takes them.
    pub(crate) fn image(rows: bytes::Bytes) -> Self {
        Self::over(Elements::stored(Stored::Image(Arc::new(Image {
            rows,
            flat: OnceLock::new(),
        }))))
    }

    fn over(elems: Elements) -> Self {
        Self {
            shared: Default::default(),
            elems,
            body_parent: None,
            slots: None,
        }
    }

    /// Equal token kinds, nesting and source offsets by construction.
    /// Token text lives in the source file, outside this shared array.
    pub fn shares_layout(&self, other: &Self) -> bool {
        self.slots.is_some() == other.slots.is_some() && self.elems.same(&other.elems)
    }

    /// Equal nodes and addresses, in one allocation or in two.
    pub fn same_layout(&self, other: &Self) -> bool {
        self.shares_layout(other) || self.slots == other.slots && self.flat() == other.flat()
    }

    pub(crate) fn record_body(&mut self, old: &Tree, block: Node<'_>, next: u32, end: u32) {
        let Some(elems) = Prior::of(&old.elems) else {
            return;
        };
        self.body_parent = Some(Arc::new(BodyParent {
            elems,
            edit: BodyEdit {
                bytes: TokenEdit {
                    old: block.span(),
                    end,
                },
                start: block.index,
                stop: block.next(),
                next,
            },
        }));
    }

    pub fn body_since(&self, old: &Self) -> Option<BodyEdit> {
        let parent = self.body_parent.as_ref()?;
        parent.elems.is(&old.elems).then_some(parent.edit)
    }

    /// Splice into a selection or generated suffix of the same previous
    /// source. Selection can change the header and the list of siblings.
    pub fn project_body(&self, old: &Tree, target: &Tree) -> Option<Tree> {
        self.project_body_by(old, target, 0)
    }

    /// `project_body` into a rewriting of the previous source that copied
    /// the edited function as it was, `by` bytes further on.
    pub fn project_body_by(&self, old: &Tree, target: &Tree, by: i64) -> Option<Tree> {
        let change = self.body_since(old)?;
        if self.addressed() || old.addressed() || target.addressed() {
            return None;
        }
        if by == 0 && old.shares_layout(target) {
            return Some(self.clone());
        }
        let bytes = change.bytes.moved(by)?;
        let (item, _) = target.function_at(bytes.old.start)?;
        let block = item.child(Kind::Block)?;
        if item.kind() != Kind::FnItem
            || block.span() != bytes.old
            || item.end_index() != block.end_index()
        {
            return None;
        }
        let start = block.index();
        let next = start.checked_add(change.next - change.start)?;
        let mut elems = Vec::with_capacity((next - item.index()) as usize);
        for i in item.index()..start {
            let e = target.element(i);
            elems.push(if i == item.index() {
                Elem {
                    next,
                    end: bytes.end,
                    ..e
                }
            } else {
                e
            });
        }
        for i in change.start..change.next {
            let e = self.element(i);
            elems.push(Elem {
                next: start + (e.next - change.start),
                start: shifted(e.start, by)?,
                end: shifted(e.end, by)?,
                ..e
            });
        }
        let mut tree = target.replace(item, elems, None)?;
        tree.record_body(target, block, next, bytes.end);
        Some(tree)
    }

    pub fn edit_since(&self, old: &Self) -> Option<TokenEdit> {
        let edited = self.elems.edited()?;
        edited.parent.is(&old.elems).then_some(edited.last)?
    }

    /// Project a validated integer edit onto a selected declaration.
    pub fn project_edit(&self, edit: TokenEdit) -> Option<Self> {
        let Some((item, _)) = self.function_at(edit.old.start) else {
            // Selection can remove the edited declaration completely.
            // There is then no function to anchor a replacement to. Keep
            // the selected structure but give the result a new identity.
            let tree = Self::new(
                self.flat()
                    .iter()
                    .map(|e| Elem {
                        start: edit.map(e.start),
                        end: edit.map(e.end),
                        ..*e
                    })
                    .collect(),
            );
            return Some(tree);
        };
        if edit.old.end > item.span().end {
            return None;
        }
        let elems = item
            .subtree()
            .map(|n| {
                let e = n.elem();
                Elem {
                    start: edit.map(e.start),
                    end: edit.map(e.end),
                    ..e
                }
            })
            .collect();
        self.replace(item, elems, Some(edit))
    }

    /// Take a single complete function in current file coordinates.
    pub(crate) fn replace(
        &self,
        item: Node<'_>,
        mut elems: Vec<Elem>,
        last: Option<TokenEdit>,
    ) -> Option<Self> {
        let start = item.index;
        let byte = item.span().start;
        let rows = self.elems.base()?;
        let edited = self.elems.edited();
        let base = edited.map_or(start, |m| m.base_index(start));
        let original = rows[base as usize];
        if original.kind != Kind::FnItem {
            return None;
        }
        let mut regions = edited.map(|m| m.regions.clone()).unwrap_or_default();
        for e in &mut elems {
            e.next = e.next.checked_sub(start)?;
            e.start = e.start.checked_sub(byte)?;
            e.end = e.end.checked_sub(byte)?;
        }
        let i = regions.partition_point(|r| r.base < base);
        let region = Region {
            base,
            start,
            byte,
            elems: elems.into(),
            nodes_after: 0,
            bytes_after: 0,
        };
        if regions.get(i).is_some_and(|r| r.base == base) {
            regions[i] = region;
        } else {
            regions.insert(i, region);
        }
        let (mut nodes, mut bytes) = regions[..i]
            .last()
            .map_or((0, 0), |p| (p.nodes_after, p.bytes_after));
        for r in &mut regions[i..] {
            let old = rows[r.base as usize];
            r.start = moved(r.base, nodes);
            r.byte = moved(old.start, bytes);
            nodes += r.elems.len() as i64 - i64::from(old.next - r.base);
            bytes += i64::from(r.elems[0].end) - i64::from(old.end - old.start);
            r.nodes_after = nodes;
            r.bytes_after = bytes;
        }
        u32::try_from(rows.len() as i64 + nodes).ok()?;
        u32::try_from(i64::from(rows[0].end) + bytes).ok()?;
        Some(Self {
            elems: Elements::stored(Stored::Edited(Arc::new(Edited {
                base: rows.clone(),
                parent: Prior::of(&self.elems)?,
                last,
                regions,
                flat: OnceLock::new(),
            }))),
            shared: self.shared.clone(),
            slots: None,
            body_parent: None,
        })
    }

    /// Part of an element. Asking for only the part keeps the common path
    /// to one load, whatever the other representations return.
    #[inline]
    fn read<T>(&self, i: u32, part: impl Fn(&Elem) -> T) -> T {
        match self.elems.rows.get(i as usize) {
            Some(elem) => part(elem),
            None => self.read_stored(i, part),
        }
    }

    #[cold]
    #[inline(never)]
    fn read_stored<T>(&self, i: u32, part: impl Fn(&Elem) -> T) -> T {
        match &self.elems.stored {
            None => panic!("no element {i} in a tree of {}", self.len()),
            Some(Stored::Edited(edited)) => part(&edited.element(i)),
            Some(Stored::Image(image)) => part(&image.element(i)),
        }
    }

    fn element(&self, i: u32) -> Elem {
        self.read(i, |e| *e)
    }

    fn packed(&self, base: u32) -> u32 {
        self.elems
            .edited()
            .map_or(base, |m| moved(base, m.after(base).0))
    }

    /// Number of retained replacement functions and whether a bulk
    /// consumer has already requested a packed copy of this revision.
    pub fn region_work(&self) -> (usize, bool) {
        self.elems
            .edited()
            .map_or((0, false), |m| (m.regions.len(), m.flat.get().is_some()))
    }

    /// Only bulk consumers need a contiguous copy.
    pub(crate) fn flat(&self) -> &[Elem] {
        match &self.elems.stored {
            None => &self.elems.rows,
            Some(Stored::Edited(edited)) => edited
                .flat
                .get_or_init(|| (0..self.len() as u32).map(|i| edited.element(i)).collect()),
            Some(Stored::Image(image)) => image.flat(),
        }
    }

    fn directory(&self) -> &Directory {
        self.shared.directory.get_or_init(|| {
            // Always describe the original array, including when the first
            // lookup is on a selected projection of a later revision.
            let base = Self::over(match self.elems.base() {
                Some(rows) => Elements::live(rows.clone()),
                None => self.elems.clone(),
            });
            let mut starts = Vec::new();
            let mut functions = Vec::new();
            let mut eligible = true;
            for item in base.root().children() {
                starts.push(item.index);
                match item.kind() {
                    Kind::FnItem => functions.push((item.index, None)),
                    Kind::ImplItem => {
                        let Some(list) = item.child(Kind::ItemList) else {
                            eligible = false;
                            continue;
                        };
                        for n in list.children() {
                            starts.push(n.index);
                            if n.kind() == Kind::FnItem {
                                functions.push((n.index, Some([item.index, list.index])));
                            }
                        }
                    }
                    Kind::StructItem | Kind::EnumItem => {}
                    _ => eligible = false,
                }
            }
            eligible &= starts.len() <= ((u32::MAX - 1) / STRIDE) as usize
                && starts.iter().enumerate().all(|(i, &s)| {
                    starts.get(i + 1).copied().unwrap_or(base.len() as u32) - s <= STRIDE
                });
            Directory {
                functions,
                starts: eligible.then(|| Arc::new(starts)),
            }
        })
    }

    /// Whether the tree has a callback literal or a callback type. A new
    /// revision looks only at the functions that were replaced.
    pub fn has_callbacks(&self) -> bool {
        let callback = |e: &Elem| matches!(e.kind, Kind::ClosureExpr | Kind::ClosureType);
        let Some(base) = self.elems.base() else {
            return self.flat().iter().any(callback);
        };
        let found = self.shared.callbacks.get_or_init(|| {
            (0..)
                .zip(base.iter())
                .filter(|(_, e)| callback(e))
                .map(|(i, _)| i)
                .collect()
        });
        match self.elems.edited() {
            None => !found.is_empty(),
            Some(edited) => {
                edited.regions.iter().any(|r| r.elems.iter().any(callback))
                    || found.iter().any(|&i| !edited.replaces(i))
            }
        }
    }

    /// Where each top-level function and direct method starts, in order.
    pub fn function_starts(&self) -> impl Iterator<Item = u32> {
        let functions = self.directory().functions.iter();
        functions.map(|&(base, _)| self.element(self.packed(base)).start)
    }

    /// Find a top-level function or direct method in source order.
    pub fn function_at(&self, byte: u32) -> Option<(Node<'_>, Option<[u32; 2]>)> {
        let functions = &self.directory().functions;
        let i =
            functions.partition_point(|&(base, _)| self.element(self.packed(base)).start <= byte);
        let &(base, parents) = functions[..i].last()?;
        let address = |i| self.address(self.packed(i));
        let item = self.node(address(base));
        (byte < item.span().end).then(|| (item, parents.map(|p| p.map(address))))
    }

    pub fn address_functions(&mut self) {
        if self.slots.is_none()
            && self
                .elems
                .edited()
                .is_none_or(|m| m.regions.iter().all(|r| r.elems.len() <= STRIDE as usize))
        {
            self.slots = self.directory().starts.clone();
        }
    }

    pub fn addressed(&self) -> bool {
        self.slots.is_some()
    }

    /// Convert a packed index saved before finalization.
    pub fn address(&self, dense: u32) -> u32 {
        let Some(starts) = &self.slots else {
            return dense;
        };
        if dense == 0 {
            return 0;
        }
        let base = self.elems.edited().map_or(dense, |m| m.base_index(dense));
        let slot = starts.partition_point(|&i| i <= base) - 1;
        1 + slot as u32 * STRIDE + (dense - self.packed(starts[slot]))
    }

    pub fn root(&self) -> Node<'_> {
        Node {
            tree: self,
            index: 0,
            bias: 0,
        }
    }

    /// The node at an address that Node::index gave.
    pub fn node(&self, address: u32) -> Node<'_> {
        let index = match &self.slots {
            Some(starts) if address != 0 => {
                let slot = ((address - 1) / STRIDE) as usize;
                let start = self.packed(starts[slot]);
                let i = start + (address - 1) % STRIDE;
                assert!(
                    i < starts
                        .get(slot + 1)
                        .copied()
                        .map(|s| self.packed(s))
                        .unwrap_or(self.len() as u32)
                );
                i
            }
            _ => address,
        };
        assert!((index as usize) < self.len());
        Node {
            tree: self,
            index,
            bias: address - index,
        }
    }

    /// How many nodes and tokens the tree has.
    pub fn len(&self) -> usize {
        match &self.elems.stored {
            None => self.elems.rows.len(),
            Some(Stored::Edited(edited)) => self.packed(edited.base.len() as u32) as usize,
            Some(Stored::Image(image)) => image.len(),
        }
    }

    /// Stored rows and rows copied for a whole-file view.
    pub fn image_work(&self) -> (usize, usize) {
        match &self.elems.stored {
            Some(Stored::Image(image)) => (image.len(), image.flat.get().map_or(0, Vec::len)),
            _ => (0, 0),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Every token, in order.
    pub fn tokens(&self) -> impl Iterator<Item = &Elem> {
        self.flat().iter().filter(|e| e.kind.is_token())
    }

    /// Every node and token, in order.
    pub fn all(&self) -> impl Iterator<Item = Node<'_>> {
        self.root().subtree()
    }

    /// Project the direct declarations of a source or inline module.
    /// Module declarations are handled by the loader before name resolution.
    pub fn module_items(&self, node: Node<'_>) -> Tree {
        // A physical leaf module is already the projection. Keeping the
        // parsed allocation also preserves the parent of a body splice
        // when the loader has to rediscover a multi-file package.
        if node.index() == 0
            && node.kind() == Kind::File
            && node
                .children()
                .all(|n| !n.is_token() && !n.kind().is_module_declaration())
        {
            return node.tree.clone();
        }
        let mut elems = vec![Elem {
            kind: Kind::File,
            start: node.span().start,
            end: node.span().end,
            next: 0,
        }];
        for item in node
            .children()
            .filter(|n| !n.is_token() && !n.kind().is_module_declaration())
        {
            item.append_to(&mut elems);
        }
        elems[0].next = elems.len() as u32;
        Tree::new(elems)
    }

    /// Append separately parsed declarations to a module. Original indices
    /// and source spans stay stable. The suffix is placed at `offset` in text.
    pub fn append_items(&mut self, suffix: &Tree, offset: u32) {
        self.append_all(&[(suffix, offset)]);
    }

    /// Append several parses in one copy of the module's elements.
    pub fn append_all(&mut self, suffixes: &[(&Tree, u32)]) {
        let len = self.len();
        let added = suffixes
            .iter()
            .map(|(tree, _)| tree.len() - 1)
            .sum::<usize>();
        // Comparison derives run after name collection. Preserve all
        // published addresses and give the generated suffix a contiguous
        // tail, even for a generated implementation larger than a slot.
        // Expanded files do not participate in live body replay.
        if let Some(starts) = &self.slots {
            let end = u32::try_from(len + added).expect("module too large");
            let starts: Vec<_> = starts
                .iter()
                .map(|&start| self.packed(start))
                .chain((len as u32..end).step_by(STRIDE as usize))
                .collect();
            assert!(
                starts.len() <= ((u32::MAX - 1) / STRIDE) as usize,
                "module too large"
            );
            self.slots = Some(Arc::new(starts));
        }
        let mut elems = Vec::with_capacity(len + added);
        elems.extend_from_slice(self.flat());
        for &(suffix, offset) in suffixes {
            let base = elems.len() as u32 - 1;
            let suffix = suffix.flat();
            elems.extend(suffix[1..].iter().map(|elem| Elem {
                start: elem.start + offset,
                end: elem.end + offset,
                next: elem.next + base,
                ..*elem
            }));
            elems[0].end = suffix[0].end + offset;
        }
        elems[0].next = elems.len() as u32;
        self.elems = Elements::live(elems.into());
        self.shared = Default::default();
        self.body_parent = None;
    }

    /// The tree printed one element to a line, indented by depth, with the
    /// text of each token.
    pub fn dump(&self, text: &str) -> String {
        let mut out = String::new();
        // the ends of the nodes we are inside
        let mut open: Vec<u32> = Vec::new();
        for (i, e) in self.flat().iter().enumerate() {
            while open.last().is_some_and(|end| *end <= i as u32) {
                open.pop();
            }
            for _ in 0..open.len() {
                out.push_str("  ");
            }
            out.push_str(e.kind.name());
            if e.kind.is_token() {
                out.push_str(&format!(" {:?}", &text[e.start as usize..e.end as usize]));
            } else {
                open.push(e.next);
            }
            out.push('\n');
        }
        out
    }
}

impl<'t> Node<'t> {
    #[inline]
    pub fn index(self) -> u32 {
        self.index + self.bias
    }

    /// Exclusive address bound. Functions have dense ranges even inside an impl.
    pub fn end_index(self) -> u32 {
        if self.index == 0
            && let Some(slots) = &self.tree.slots
        {
            return 1 + slots.len() as u32 * STRIDE;
        }
        if self.tree.addressed() && matches!(self.kind(), Kind::ImplItem | Kind::ItemList) {
            return self.tree.address(self.next() - 1) + 1;
        }
        self.next() + self.bias
    }

    /// Stable exclusive bound for classifying dependencies on a top-level body.
    pub fn declaration_limit(self) -> u32 {
        if self.tree.addressed() && self.index != 0 {
            if self.next() == self.tree.len() as u32 {
                self.tree.root().end_index()
            } else {
                self.tree.address(self.next())
            }
        } else {
            self.end_index()
        }
    }

    #[inline]
    fn cursor(self) -> Cursor<'t> {
        Cursor {
            tree: self.tree,
            bias: self.bias,
            slot: match &self.tree.slots {
                None => Cursor::PLAIN,
                Some(_) => Self::first_slot(self.tree, self.index, self.bias),
            },
        }
    }

    /// The first slot that a walk of this node's contents can cross into.
    #[cold]
    fn first_slot(tree: &Tree, index: u32, bias: u32) -> u32 {
        if index == 0 {
            0
        } else if matches!(
            tree.read(index, |e| e.kind),
            Kind::ImplItem | Kind::ItemList
        ) {
            (index + bias - 1) / STRIDE + 1
        } else {
            Cursor::PLAIN
        }
    }

    /// Iterate allocated nodes, including the root, skipping address gaps.
    #[inline]
    pub fn subtree(self) -> impl Iterator<Item = Node<'t>> {
        let mut cursor = self.cursor();
        (self.index..self.next()).map(move |i| cursor.at(i))
    }

    #[inline]
    fn elem(self) -> Elem {
        self.tree.element(self.index)
    }

    /// The packed index of the first element after this one's contents.
    #[inline]
    fn next(self) -> u32 {
        self.tree.read(self.index, |e| e.next)
    }

    pub(crate) fn elements(self) -> &'t [Elem] {
        &self.tree.flat()[self.index as usize..self.next() as usize]
    }

    /// Copy this entire subtree while preserving source positions. The
    /// output may have grown or shrunk since the previous source item.
    pub(crate) fn append_to(self, output: &mut Vec<Elem>) {
        let base = output.len() as u32;
        let elems = self.elements();
        if base == self.index {
            output.extend_from_slice(elems);
        } else {
            output.extend(elems.iter().map(|e| Elem {
                next: e.next - self.index + base,
                ..*e
            }));
        }
    }

    /// Copy this entire subtree into a file where its text stands `by`
    /// bytes further on.
    pub(crate) fn append_moved(self, output: &mut Vec<Elem>, by: i64) {
        let base = output.len() as u32;
        output.extend((self.index..self.next()).map(|i| {
            let e = self.tree.element(i);
            Elem {
                kind: e.kind,
                start: (i64::from(e.start) + by) as u32,
                end: (i64::from(e.end) + by) as u32,
                next: e.next - self.index + base,
            }
        }));
    }

    #[inline]
    pub fn kind(self) -> Kind {
        self.tree.read(self.index, |e| e.kind)
    }

    #[inline]
    pub fn span(self) -> Span {
        self.tree.read(self.index, |e| Span::new(e.start, e.end))
    }

    #[inline]
    pub fn is_token(self) -> bool {
        self.kind().is_token()
    }

    /// Skip grouping before inspecting a written type. A comma or a
    /// named component gives the tuple its own meaning.
    pub fn unparenthesized_type(mut self) -> Self {
        while let Some(inner) = self.paren_type() {
            self = inner;
        }
        self
    }

    /// The proof annotation on a declaration, binding or contract entry.
    /// A tuple containing a proof does not itself count as a proof here.
    pub fn proof_annotation(self) -> Option<Self> {
        self.children()
            .find(|c| c.kind().is_type_node())
            .map(Self::unparenthesized_type)
            .filter(|c| c.kind() == Kind::ProofType)
    }

    /// The type a parenthesized type `(T)` stands for: a tuple type with
    /// one unnamed component and no comma. `(T,)` is a tuple of one
    /// (`syntax.type.tuple.dependent`).
    pub fn paren_type(self) -> Option<Node<'t>> {
        if self.kind() != Kind::TupleType || self.children().any(|c| c.kind() == Kind::Comma) {
            return None;
        }
        let mut parts = self.children().filter(|c| !c.is_token());
        let only = parts.next()?;
        (parts.next().is_none() && only.kind() != Kind::Param).then_some(only)
    }

    pub fn text(
        self,
        source: &'t (impl std::ops::Index<std::ops::Range<usize>, Output = str> + ?Sized),
    ) -> &'t str {
        let span = self.span();
        &source[span.start as usize..span.end as usize]
    }

    /// Declarations whose nearest enclosing declaration is this node
    /// (or the file). Skip each declaration's contents so nested items
    /// belong to their own parent. Blocks introduce no identity layer.
    pub fn declarations(self) -> impl Iterator<Item = Node<'t>> {
        let mut at = self.index + 1;
        let end = self.next();
        let mut cursor = self.cursor();
        std::iter::from_fn(move || {
            while at < end {
                let child = cursor.at(at);
                if crate::identity::is_declaration(child.kind()) {
                    at = child.next();
                    return Some(child);
                }
                at += 1;
            }
            None
        })
    }

    /// The nodes and tokens directly inside this node.
    #[inline]
    pub fn children(self) -> impl Iterator<Item = Node<'t>> {
        Children {
            rows: match &self.tree.slots {
                None => &self.tree.elems.rows,
                Some(_) => &[],
            },
            cursor: self.cursor(),
            at: self.index + 1,
            end: self.next(),
        }
    }

    /// The first child of a kind.
    pub fn child(self, kind: Kind) -> Option<Node<'t>> {
        self.children().find(|c| c.kind() == kind)
    }

    /// The condition, body, and optional else arm of an if or while.
    /// The condition itself may be a block or another conditional.
    pub fn conditional_parts(self) -> Option<(Self, Self, Option<Self>)> {
        if !matches!(self.kind(), Kind::IfExpr | Kind::WhileExpr) {
            return None;
        }
        // a loop's `gives` stands between the condition and the body
        // (`ops.loop.gives`)
        let mut nodes = self
            .children()
            .filter(|child| !child.is_token() && child.kind() != Kind::Gives);
        Some((nodes.next()?, nodes.next()?, nodes.next()))
    }

    /// Whether an `Error` node is this node or inside it.
    pub fn has_error(self) -> bool {
        let rows = &self.tree.elems.rows;
        if rows.is_empty() {
            return self.subtree().any(|n| n.kind() == Kind::Error);
        }
        let start = self.index as usize;
        rows[start..rows[start].next as usize]
            .iter()
            .any(|e| e.kind == Kind::Error)
    }
}

#[cfg(test)]
mod tests {
    use crate::parse_module;

    #[test]
    fn live_addresses_are_dense_inside_a_function_and_stable_after_it() {
        let mut last = None;
        for body in ["1u32", "let n = 2u32; n", "g()"] {
            let source = format!("fn f() -> u32 {{ {body} }} fn g() -> u32 {{ 3u32 }}");
            let mut tree = parse_module(&source).tree;
            let dense = tree.clone();
            tree.address_functions();
            assert!(tree.addressed());
            assert_eq!(tree.dump(&source), dense.dump(&source));
            assert_eq!(tree.all().count(), dense.len());
            for (i, n) in tree.all().enumerate() {
                assert_eq!(tree.address(i as u32), n.index());
                let found = tree.node(n.index());
                assert_eq!((found.span(), found.kind()), (n.span(), n.kind()));
            }
            let mut declarations = tree.root().declarations();
            let f = declarations.next().unwrap();
            let g = declarations.next().unwrap();
            assert_eq!(f.declaration_limit(), g.index());
            assert!(f.subtree().map(|n| n.index()).eq(f.index()..f.end_index()));
            assert_eq!(*last.get_or_insert(g.index()), g.index());
        }
        let body = "let x = 2u32; ".repeat(1100);
        let mut tree = parse_module(&format!("fn huge() -> u32 {{ {body} x }}")).tree;
        tree.address_functions();
        assert!(!tree.addressed());
    }
}
