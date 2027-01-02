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

/// The bytes of a stored element: the kind's tag, then the three numbers.
pub(crate) const ROW: usize = 14;

impl Elem {
    pub(crate) fn read(row: &[u8; ROW]) -> Option<Self> {
        Some(Self {
            kind: Kind::from_tag([row[0], row[1]])?,
            start: u32::from_le_bytes(row[2..6].try_into().unwrap()),
            end: u32::from_le_bytes(row[6..10].try_into().unwrap()),
            next: u32::from_le_bytes(row[10..14].try_into().unwrap()),
        })
    }
}

impl Image {
    fn len(&self) -> usize {
        self.rows.len() / ROW
    }
    fn element(&self, i: u32) -> Elem {
        Elem::read(&self.rows.as_chunks::<ROW>().0[i as usize]).expect("validated syntax row")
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
    slots: Option<Arc<Slots>>,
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

/// The callback literals and callback types among some rows, in order. A
/// closure in logic is a function or a proof there, and never a callback.
fn callbacks(row: impl Fn(u32) -> Elem, rows: std::ops::Range<u32>) -> impl Iterator<Item = u32> {
    let mut at = rows.start;
    std::iter::from_fn(move || {
        while at < rows.end {
            let (i, e) = (at, row(at));
            at = if is_logic(&row, i, e) { e.next } else { i + 1 };
            // Some and Any use a closure-shaped type as their first
            // generic argument. This is a binder, not a callback parameter.
            // Continue walking it to find actual nested callbacks.
            if e.kind == Kind::ClosureType
                && i >= rows.start + 2
                && row(i - 2).kind == Kind::GenericArgs
                && row(i - 1).kind == Kind::Lt
                && i + 4 < e.next
                && row(i + 2).kind == Kind::Param
                && row(i + 3).kind == Kind::Ident
                && row(i + 4).kind == Kind::Colon
            {
                continue;
            }
            if matches!(e.kind, Kind::ClosureExpr | Kind::ClosureType) {
                return Some(i);
            }
        }
        None
    })
}

/// Whether everything in the node at `i` is logic, whatever stands around it.
fn is_logic(row: impl Fn(u32) -> Elem, i: u32, e: Elem) -> bool {
    match e.kind {
        Kind::ProofType
        | Kind::ProveExpr
        | Kind::AssumeExpr
        | Kind::UnfoldExpr
        | Kind::QuantExpr => true,
        // `logic` stands before the keyword of the declaration
        Kind::FnItem | Kind::ConstItem => {
            let children = std::iter::successors(Some(i + 1), |&at| Some(row(at).next));
            let mut children = children
                .take_while(|&at| at < e.next)
                .map(|at| row(at).kind);
            children.find(|kind| matches!(kind, Kind::Logic | Kind::Fn | Kind::Const))
                == Some(Kind::Logic)
        }
        _ => false,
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
    /// Parent indices within this replacement. Its root uses the base tree.
    parents: Arc<[u32]>,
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
    starts: Arc<[u32]>,
    slots: OnceLock<Option<Arc<Slots>>>,
    parents: Vec<ParentRange>,
}

impl Directory {
    fn slots(&self, len: u32) -> Option<&Arc<Slots>> {
        self.slots
            .get_or_init(|| Slots::new(self.starts.clone(), len).map(Arc::new))
            .as_ref()
    }
}

/// One declaration or the portion of a container between its members.
/// Links are packed base indices. Only queries below the first node need
/// to build them.
struct ParentRange {
    start: u32,
    around: u32,
    links: OnceLock<Box<[u32]>>,
}

impl ParentRange {
    fn new(start: u32, around: u32) -> Self {
        Self {
            start,
            around,
            links: OnceLock::new(),
        }
    }
}

/// Recover the immediate parent of each preorder row in one pass.
fn parent_indices(
    rows: std::ops::Range<u32>,
    around: u32,
    end: impl Fn(u32) -> u32,
) -> impl Iterator<Item = u32> {
    let mut open = Vec::new();
    rows.map(move |index| {
        while open.last().is_some_and(|&(_, end)| end <= index) {
            open.pop();
        }
        let parent = open.last().map_or(around, |&(parent, _)| parent);
        let end = end(index);
        if end > index + 1 {
            open.push((index, end));
        }
        parent
    })
}

/// The addresses of a file's declarations. Every declaration of the file,
/// and every member of an implementation or a trait, has a slot: a range
/// of addresses of its own, with room to grow. An edit inside one leaves
/// the address of every node outside it unchanged. The slots stand in the
/// order of the source, so an implementation's range holds its members'.
#[derive(PartialEq)]
struct Slots {
    /// The packed index where each slot starts, in the parsed file.
    starts: Arc<[u32]>,
    /// Revisions with the same declarations share their numbering.
    numbers: Arc<Numbers>,
}

#[derive(PartialEq)]
struct Numbers {
    /// The first stride of each slot.
    first: Vec<u32>,
    /// The slot that holds each stride.
    of: Vec<u32>,
}

impl Numbers {
    /// Each slot has the strides up to the next one's first.
    fn new(first: Vec<u32>, len: u32) -> Self {
        let mut of = Vec::with_capacity(len as usize);
        for i in 0..first.len() as u32 {
            of.resize(first.get(i as usize + 1).map_or(len, |&n| n) as usize, i);
        }
        Self { first, of }
    }
}

impl Slots {
    /// The packed length each slot starts with decides its room.
    fn new(starts: Arc<[u32]>, len: u32) -> Option<Self> {
        let strides = |spare: u32| {
            let ends = starts.iter().skip(1).copied().chain([len]);
            // room for one before the first, too
            let mut next = spare - 1;
            let mut first = Vec::with_capacity(starts.len());
            for (&start, end) in starts.iter().zip(ends) {
                first.push(next);
                next = next.checked_add((end - start).div_ceil(STRIDE).max(1) * spare)?;
            }
            (next <= STRIDES).then_some((first, next))
        };
        let (first, len) = [ROOM, 8, 2, 1].into_iter().find_map(strides)?;
        let numbers = Arc::new(Numbers::new(first, len));
        Some(Self { starts, numbers })
    }

    /// Slots that keep their numbers from `old` where `kept` says which one
    /// they were, in order. The others share the room that they find after
    /// the slot before them. Where that is too little, the next slot is not
    /// kept either, with the members that `holders` says are its.
    fn after(
        old: &Self,
        starts: Arc<[u32]>,
        len: u32,
        kept: &mut [Option<u32>],
        holders: &[Option<usize>],
    ) -> Option<Self> {
        assert_eq!(starts.len(), kept.len());
        let count = starts.len();
        let length = |i: usize| starts.get(i + 1).unwrap_or(&len) - starts[i];
        let need = |i: usize| length(i).div_ceil(STRIDE).max(1);
        let before = &old.numbers;
        let taken = |at: &u32| before.first.binary_search(at).is_ok();
        let first_of = |slot: Option<u32>| slot.map(|slot| before.first[slot as usize]);
        let mut first: Vec<u32> = Vec::with_capacity(count);
        let mut len = before.of.len() as u32;
        // Each run is a kept slot, or the start of the file, and the slots
        // after it that are not kept.
        while first.len() < count {
            let i = first.len();
            let own = first_of(kept[i]);
            let start = own.unwrap_or(0);
            let mut next = i;
            let mut needed = 0;
            let mut enough = 1;
            loop {
                needed += need(next);
                next += 1;
                if next < count && kept[next].is_none() {
                    continue;
                }
                let end = if next == count {
                    len = len.max(start.checked_add(needed.checked_mul(ROOM)?)?);
                    len
                } else {
                    first_of(kept[next])?
                };
                let run = || {
                    let spare = (end - start).checked_sub(needed)?;
                    if next == i + 1 && own.is_some() {
                        return Some(vec![start]);
                    }
                    let spare = spare / ((next - i) as u32 + u32::from(own.is_none()));
                    let mut found = Vec::with_capacity(next - i);
                    let (mut free, mut at) = (start, own.unwrap_or(start + spare));
                    for (i, kept) in (i..).zip(&kept[i..next]) {
                        let mut first = at.max(free);
                        // No address stands for two declarations in two
                        // revisions that follow each other.
                        while kept.is_none() && taken(&first) {
                            first += 1;
                        }
                        found.push(first);
                        free = first + need(i);
                        at += need(i) + spare;
                    }
                    (spare >= enough && free <= end).then_some(found)
                };
                if let Some(run) = run() {
                    first.extend(run);
                    break;
                }
                // The more of them move, the more room they leave between
                // them, so that this one spot can take more declarations.
                enough = (enough + 4).min(ROOM / 2);
                let moved = next;
                kept[moved] = None;
                let members = holders[moved + 1..].iter().zip(moved + 1..);
                for (_, member) in members.take_while(|(holder, _)| **holder == Some(moved)) {
                    kept[member] = None;
                }
            }
        }
        let numbers = (len <= STRIDES).then(|| Arc::new(Numbers::new(first, len)))?;
        Some(Self { starts, numbers })
    }

    fn end(&self) -> u32 {
        1 + self.numbers.of.len() as u32 * STRIDE
    }

    /// The address of a slot's first node.
    fn address(&self, slot: u32) -> u32 {
        1 + self.numbers.first[slot as usize] * STRIDE
    }

    /// How many nodes a slot can hold.
    fn room(&self, slot: u32) -> u32 {
        let Numbers { first, of } = &*self.numbers;
        let next = first.get(slot as usize + 1);
        (next.map_or(of.len() as u32, |&n| n) - first[slot as usize]) * STRIDE
    }

    /// The slot of an address other than the root's.
    #[inline]
    fn at(&self, address: u32) -> u32 {
        self.numbers.of[((address - 1) / STRIDE) as usize]
    }

    /// The slot of a packed index of the parsed file other than the root's.
    fn holding(&self, base: u32) -> u32 {
        self.starts.partition_point(|&i| i <= base) as u32 - 1
    }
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
    fn region_before(&self, index: u32) -> Option<&Region> {
        let n = self.regions.partition_point(|r| r.start <= index);
        self.regions[..n].last()
    }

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
        match self.region_before(index) {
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

/// The nodes of one declaration, or those of one that holds members up to
/// the first of these.
#[derive(Clone, Copy)]
pub(crate) struct Slot<'t> {
    tree: &'t Tree,
    start: u32,
    end: u32,
}

impl<'t> Slot<'t> {
    pub(crate) fn node(self) -> Node<'t> {
        self.tree.node(self.tree.address(self.start))
    }

    /// The nodes that stand before one inside.
    pub(crate) fn before(self, node: Node<'_>) -> Self {
        Self {
            end: node.index,
            ..self
        }
    }

    /// The text of the nodes. One that goes on after the slot counts with
    /// where it starts.
    pub(crate) fn text(self) -> Span {
        let first = self.tree.element(self.start);
        if first.next == self.end {
            return Span::new(first.start, first.end);
        }
        let last = self.tree.element(self.end - 1);
        let end = if last.next > self.end {
            last.start
        } else {
            last.end
        };
        Span::new(first.start, end)
    }

    /// Whether both hold the same kinds of nodes with the same nesting, at
    /// the same places from where each slot starts.
    pub(crate) fn same_nodes(self, other: Self) -> bool {
        let place = |slot: Self, i: u32, first: &Elem| {
            let e = slot.tree.element(slot.start + i);
            let inside = e.next <= slot.end;
            let end = inside.then(|| (e.next - slot.start, e.end - first.start));
            (e.kind, e.start - first.start, end)
        };
        let first = [self, other].map(|slot| slot.tree.element(slot.start));
        self.end - self.start == other.end - other.start
            && (0..self.end - self.start)
                .all(|i| place(self, i, &first[0]) == place(other, i, &first[1]))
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
        let slots = tree.slots.as_deref().expect("an addressed tree");
        while let Some(&start) = slots.starts.get(slot as usize) {
            let start = tree.packed(start);
            if start > index {
                return (slot, bias);
            }
            bias = slots.address(slot) - start;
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

// Reserve *addresses*, never elements. A slot is a run of strides, so that
// finding the slot of an address takes no search.
const STRIDE: u32 = 4096;
/// How many strides a file can have, so that every address fits.
const STRIDES: u32 = (u32::MAX - 1) / STRIDE;
/// How many times its first length a declaration can grow to in its slot.
/// A file with too many declarations for that has less room, or none.
const ROOM: u32 = 64;

impl Tree {
    /// A tree with an address for each packed index and no history.
    pub(crate) fn new(elems: Vec<Elem>) -> Self {
        Self::over(Elements::live(elems.into()))
    }

    /// Validated rows of [`ROW`] bytes, as `Elem::read` takes them.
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
        if !matches!(item.kind(), Kind::FnItem | Kind::MacroItem)
            || item.kind() != old.function_at(change.bytes.old.start)?.0.kind()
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
        if !matches!(original.kind, Kind::FnItem | Kind::MacroItem)
            || original.kind != elems.first()?.kind
        {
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
            parents: parent_indices(0..elems.len() as u32, 0, |i| elems[i as usize].next).collect(),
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

    fn base_parent(&self, index: u32) -> u32 {
        let ranges = &self.directory().parents;
        let after = ranges.partition_point(|range| range.start <= index);
        let range = &ranges[after - 1];
        if index == range.start {
            return range.around;
        }
        range.links.get_or_init(|| {
            let stop = ranges
                .get(after)
                .map_or_else(|| self.base_len(), |next| next.start);
            let rows = range.start..stop;
            match self.elems.base() {
                Some(base) => {
                    parent_indices(rows, range.around, |i| base[i as usize].next).collect()
                }
                None => parent_indices(rows, range.around, |i| self.read(i, |e| e.next)).collect(),
            }
        })[(index - range.start) as usize]
    }

    /// Address a parent, which can be in an earlier slot than its child.
    fn parent_bias(&self, parent: u32, child: Node<'_>) -> u32 {
        let Some(slots) = &self.slots else {
            return 0;
        };
        let child_slot = slots.at(child.index());
        if parent >= slots.starts[child_slot as usize] {
            return child.bias;
        }
        let slot = slots.holding(parent);
        slots.address(slot) - self.packed(slots.starts[slot as usize])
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
            let mut parents = Vec::new();
            for item in base.root().children() {
                starts.push(item.index);
                parents.push(ParentRange::new(item.index, 0));
                if matches!(item.kind(), Kind::FnItem | Kind::MacroItem) {
                    functions.push((item.index, None));
                } else {
                    let members = item.members();
                    let list = members.or_else(|| {
                        (item.kind() == Kind::ForeignBlock)
                            .then(|| item.child(Kind::ItemList))
                            .flatten()
                    });
                    if let Some(list) = list {
                        for n in list.children() {
                            parents.push(ParentRange::new(n.index, list.index));
                            if members.is_some() {
                                starts.push(n.index);
                                if n.kind() == Kind::FnItem {
                                    functions.push((n.index, Some([item.index, list.index])));
                                }
                            }
                        }
                        if list.next() < item.next() {
                            parents.push(ParentRange::new(list.next(), item.index));
                        }
                    }
                }
            }
            Directory {
                functions,
                starts: starts.into(),
                slots: OnceLock::new(),
                parents,
            }
        })
    }

    /// Whether the tree has a callback literal or a callback type. A new
    /// revision looks only at the functions that were replaced.
    pub fn has_callbacks(&self) -> bool {
        let any = |rows: &[Elem]| callbacks(|i| rows[i as usize], 0..rows.len() as u32).next();
        let Some(base) = self.elems.base() else {
            return any(self.flat()).is_some();
        };
        let found = self.shared.callbacks.get_or_init(|| {
            let rows = 0..base.len() as u32;
            callbacks(|i| base[i as usize], rows).collect()
        });
        match self.elems.edited() {
            None => !found.is_empty(),
            Some(edited) => {
                edited.regions.iter().any(|r| any(&r.elems).is_some())
                    || found.iter().any(|&i| !edited.replaces(i))
            }
        }
    }

    /// Start offsets of functions, expression macros and direct methods, in order.
    pub fn function_starts(&self) -> impl Iterator<Item = u32> {
        let functions = self.directory().functions.iter();
        functions.map(|&(base, _)| self.element(self.packed(base)).start)
    }

    /// Find a top-level function, expression macro or direct method in source order.
    pub fn function_at(&self, byte: u32) -> Option<(Node<'_>, Option<[u32; 2]>)> {
        let functions = &self.directory().functions;
        let i =
            functions.partition_point(|&(base, _)| self.element(self.packed(base)).start <= byte);
        let &(base, parents) = functions[..i].last()?;
        let address = |i| self.address(self.packed(i));
        let item = self.node(address(base));
        (byte < item.span().end).then(|| (item, parents.map(|p| p.map(address))))
    }

    /// Give every declaration a slot of addresses. A function that has
    /// outgrown its slot leaves the file with packed numbering.
    pub fn address_functions(&mut self) {
        if self.slots.is_none() {
            let slots = self.directory().slots(self.base_len()).cloned();
            self.slots = slots.filter(|slots| self.fits(slots));
        }
    }

    fn fits(&self, slots: &Slots) -> bool {
        self.elems.edited().is_none_or(|m| {
            (m.regions.iter()).all(|r| r.elems.len() as u32 <= slots.room(slots.holding(r.base)))
        })
    }

    /// Give every declaration the addresses of the one that `old` has in
    /// its place. None if one has outgrown them.
    pub fn number_as(&mut self, old: &Self) -> Option<()> {
        let slots = old.slots.as_ref()?;
        if Arc::ptr_eq(&self.shared, &old.shared) {
            self.slots = Some(slots.clone()).filter(|slots| self.fits(slots));
            return self.slots.as_ref().map(|_| ());
        }
        let numbers = slots.numbers.clone();
        let starts = self.directory().slots(self.base_len())?.starts.clone();
        let slots = Slots { starts, numbers };
        // The parsed file is this revision, or one whose replaced functions
        // are looked at on their own.
        let ends = (slots.starts.iter().skip(1).copied()).chain([self.base_len()]);
        let roomy = slots.starts.len() == slots.numbers.first.len()
            && (0..)
                .zip(slots.starts.iter().zip(ends))
                .all(|(i, (start, end))| end - start <= slots.room(i));
        self.slots = (roomy && self.fits(&slots)).then(|| Arc::new(slots));
        self.slots.as_ref().map(|_| ())
    }

    /// Give the declarations addresses, those that `old` has where `kept`
    /// says which of its slots each one was. Where the others find too
    /// little room between them, some of these are not kept.
    pub(crate) fn number_after(
        &mut self,
        old: &Self,
        kept: &mut [Option<u32>],
        holders: &[Option<usize>],
    ) -> Option<()> {
        let slots = old.slots.as_ref()?;
        let starts = self.directory().slots(self.base_len())?.starts.clone();
        let slots = Slots::after(slots, starts, self.base_len(), kept, holders)?;
        self.slots = Some(Arc::new(slots)).filter(|slots| self.fits(slots));
        self.slots.as_ref().map(|_| ())
    }

    /// How many elements the parsed file has that this is a revision of.
    fn base_len(&self) -> u32 {
        self.elems.base().map_or(self.len(), |rows| rows.len()) as u32
    }

    /// The declarations of the file, and the members of those that hold
    /// some, in order.
    pub(crate) fn slots(&self) -> Option<impl ExactSizeIterator<Item = Slot<'_>>> {
        let slots = self.directory().slots(self.base_len())?;
        Some((0..slots.starts.len()).map(move |i| {
            let next = slots.starts.get(i + 1);
            Slot {
                tree: self,
                start: self.packed(slots.starts[i]),
                end: next.map_or(self.len() as u32, |&next| self.packed(next)),
            }
        }))
    }

    /// The declarations of the file, and the members of the implementations
    /// and traits among them, in order. None if they have no addresses.
    pub fn declarations(&self) -> Option<impl ExactSizeIterator<Item = Node<'_>>> {
        let slots = self.slots().filter(|_| self.addressed())?;
        Some(slots.map(|slot| slot.node()))
    }

    /// Whether both have the same nodes in one allocation, however they
    /// are numbered.
    pub fn shares_nodes(&self, other: &Self) -> bool {
        self.elems.same(&other.elems)
    }

    pub fn addressed(&self) -> bool {
        self.slots.is_some()
    }

    /// Whether both number the same declarations alike: every node outside
    /// the functions that were replaced has one address in both.
    pub fn shares_addresses(&self, other: &Self) -> bool {
        match (&self.slots, &other.slots) {
            (Some(a), Some(b)) => Arc::ptr_eq(a, b),
            _ => false,
        }
    }

    /// Convert a packed index saved before finalization.
    pub fn address(&self, dense: u32) -> u32 {
        let Some(slots) = &self.slots else {
            return dense;
        };
        if dense == 0 {
            return 0;
        }
        let base = self.elems.edited().map_or(dense, |m| m.base_index(dense));
        let slot = slots.holding(base);
        slots.address(slot) + (dense - self.packed(slots.starts[slot as usize]))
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
            Some(slots) if address != 0 => {
                let slot = slots.at(address);
                let i = self.packed(slots.starts[slot as usize]) + (address - slots.address(slot));
                let next = slots.starts.get(slot as usize + 1);
                assert!(i < next.map_or(self.len() as u32, |&s| self.packed(s)));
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

    /// Generated module functions and methods are independently editable
    /// through their templates. Reserve a stride per declaration when
    /// the file uses addresses and the generated batch fits.
    pub fn append_generated(&mut self, suffix: &Tree, offset: u32) {
        self.append(&[(suffix, offset)], true);
    }

    /// Append several parses in one copy of the module's elements.
    pub fn append_all(&mut self, suffixes: &[(&Tree, u32)]) {
        self.append(suffixes, false);
    }

    fn append(&mut self, suffixes: &[(&Tree, u32)], separate: bool) {
        let len = self.len();
        let added = suffixes
            .iter()
            .map(|(tree, _)| tree.len() - 1)
            .sum::<usize>();
        // Comparison derives run after name collection. Preserve all
        // published addresses and give the generated suffix a contiguous
        // tail, even for a generated implementation larger than a slot. It
        // starts at a power of two, to stay there when the module grows.
        if let Some(slots) = &self.slots {
            let end = u32::try_from(len + added).expect("module too large");
            let mut starts: Vec<_> = slots.starts.iter().map(|&s| self.packed(s)).collect();
            let Numbers { first, of } = &*slots.numbers;
            let (mut first, mut of) = (first.clone(), of.clone());
            let tail = (of.len() + 1).next_power_of_two();
            if let Some(&last) = of.last()
                && tail + (end - len as u32).div_ceil(STRIDE) as usize <= STRIDES as usize
            {
                of.resize(tail, last);
            }
            // A change inside the first generated body must not
            // renumber later declarations. Use a compact tail when
            // independent slots would exhaust the address space.
            let layout = if separate {
                suffixes[0].0.directory().slots(suffixes[0].0.base_len())
            } else {
                None
            };
            let begin = of.len();
            let mut reserve = |start: u32, limit: u32| {
                first.push(of.len() as u32);
                let count = (limit - start).div_ceil(STRIDE);
                of.resize(of.len() + count as usize, starts.len() as u32);
                starts.push(start);
            };
            if let Some(layout) = layout.filter(|layout| {
                layout.starts.first() == Some(&1)
                    && begin + layout.starts.len() + added / STRIDE as usize <= STRIDES as usize
            }) {
                let mut next = layout
                    .starts
                    .iter()
                    .map(|&at| len as u32 + at - 1)
                    .peekable();
                while let Some(start) = next.next() {
                    reserve(start, next.peek().copied().unwrap_or(end));
                }
            } else {
                for start in (len as u32..end).step_by(STRIDE as usize) {
                    reserve(start, end.min(start.saturating_add(STRIDE)));
                }
            }
            assert!(of.len() <= STRIDES as usize, "module too large");
            let numbers = Arc::new(Numbers { first, of });
            self.slots = Some(Arc::new(Slots {
                starts: starts.into(),
                numbers,
            }));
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
    /// Where this element is in its tree. With `Tree::node` it is a way to
    /// keep hold of an element without borrowing the tree.
    #[inline]
    pub fn index(self) -> u32 {
        self.index + self.bias
    }

    /// The index in the tree as it was parsed, before its declarations got
    /// addresses. `Tree::address` is the inverse.
    pub fn dense(self) -> u32 {
        self.index
    }

    /// Exclusive address bound. Functions have dense ranges even inside an impl.
    #[inline]
    pub fn end_index(self) -> u32 {
        if self.index == 0
            && let Some(slots) = &self.tree.slots
        {
            return slots.end();
        }
        if self.tree.addressed() && self.kind().holds_members() {
            return self.tree.address(self.next() - 1) + 1;
        }
        self.next() + self.bias
    }

    /// Whether nothing of `outer` stands after this node.
    #[inline]
    pub(crate) fn ends(self, outer: Self) -> bool {
        self.next() == outer.next()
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
        } else if tree.read(index, |e| e.kind).holds_members() {
            let slots = tree.slots.as_deref().expect("an addressed tree");
            slots.at(index + bias) + 1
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

    /// The callback literals and callback types in this node, in order.
    pub fn callbacks(self) -> impl Iterator<Item = Node<'t>> {
        let mut cursor = self.cursor();
        let row = move |i| self.tree.element(i);
        callbacks(row, self.index..self.next()).map(move |i| cursor.at(i))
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

    /// The single name in an entry of a capture list, a local's or a type's
    /// (`fn.capture.entry`).
    pub fn captured_name(self) -> Option<Self> {
        if let Some(receiver) = self.child(Kind::SelfLower) {
            return Some(receiver);
        }
        let path = self.child(Kind::PathType)?;
        let mut parts = path.children();
        let (segment, None) = (parts.next()?, parts.next()) else {
            return None;
        };
        let mut parts = segment.children();
        let (name, None) = (parts.next()?, parts.next()) else {
            return None;
        };
        (name.kind() == Kind::Ident).then_some(name)
    }

    /// The proof annotation on a declaration, binding or contract entry.
    /// A tuple containing a proof does not itself count as a proof here.
    pub fn proof_annotation(self) -> Option<Self> {
        self.children()
            .find(|c| c.kind().is_type_node())
            .map(Self::unparenthesized_type)
            .filter(|c| c.kind() == Kind::ProofType)
    }

    /// Whether a parameter's bound can only be a type, never a trait:
    /// `<S as Scope>::Key`, or a tuple type such as `()`. The parameter is
    /// a logical value of that type (`types.param.logical`).
    pub fn is_type_bound(self) -> bool {
        self.children().any(|c| {
            c.kind() == Kind::QualifiedType
                || c.kind() == Kind::TupleType && c.unparenthesized_type().kind() != Kind::PathType
        })
    }

    /// The type a parameter's bound names where the parameter is a logical
    /// value: `k: Lifetime`, `k: <S as Scope>::Key`, `k: ()`.
    pub fn bound_type(self) -> Option<Node<'t>> {
        self.children()
            .find(|c| {
                matches!(
                    c.kind(),
                    Kind::PathType | Kind::QualifiedType | Kind::TupleType
                )
            })
            .map(Node::unparenthesized_type)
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

    /// The words in the branches that configuration left out of this node
    /// (`cfg.helpers`).
    pub fn left_out_words(
        self,
        source: &'t (impl std::ops::Index<std::ops::Range<usize>, Output = str> + ?Sized),
    ) -> impl Iterator<Item = &'t str> {
        let left_out = self.subtree().filter(|n| n.kind() == Kind::LeftOut);
        left_out.flat_map(move |n| {
            let text = n.text(source);
            text.split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .filter(|word| !word.is_empty())
        })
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

    /// The members of an implementation or a trait, in their braces.
    pub fn members(self) -> Option<Self> {
        matches!(self.kind(), Kind::ImplItem | Kind::TraitItem)
            .then(|| self.child(Kind::ItemList))?
    }

    /// The whole file that this node is in, which is the root of its tree.
    pub fn file(self) -> Node<'t> {
        self.tree.root()
    }

    /// The node directly around this one.
    pub fn parent(self) -> Option<Node<'t>> {
        if self.index == 0 {
            return None;
        }
        let tree = self.tree;
        let mut base = self.index;
        if let Some(region) = tree
            .elems
            .edited()
            .and_then(|m| m.region_before(self.index))
        {
            let local = self.index - region.start;
            if local == 0 {
                base = region.base;
            } else if let Some(&parent) = region.parents.get(local as usize) {
                return Some(Self {
                    index: region.start + parent,
                    ..self
                });
            } else {
                base = moved(self.index, -region.nodes_after);
            }
        }
        let parent = tree.base_parent(base);
        if parent == 0 {
            return Some(tree.root());
        }
        Some(Self {
            tree,
            index: tree.packed(parent),
            bias: tree.parent_bias(parent, self),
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

    /// The one node or token directly inside this node, if there is just one.
    #[inline]
    pub fn only_child(self) -> Option<Node<'t>> {
        let (first, end) = (self.index + 1, self.next());
        if first == end {
            return None;
        }
        let child = self.cursor().at(first);
        (child.next() == end).then_some(child)
    }

    /// The first child of a kind.
    #[inline]
    pub fn child(self, kind: Kind) -> Option<Node<'t>> {
        let rows = &self.tree.elems.rows;
        if self.tree.slots.is_some() || rows.is_empty() {
            return self.children().find(|c| c.kind() == kind);
        }
        // In one array, a row tells both what it is and where the next is.
        let end = rows[self.index as usize].next;
        let mut index = self.index + 1;
        while index < end {
            let row = &rows[index as usize];
            if row.kind == kind {
                return Some(Self { index, ..self });
            }
            index = row.next;
        }
        None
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
    use super::ROOM;
    use crate::{parse_direct_captures, parse_module, reparse_module};

    #[test]
    fn parents_follow_nested_blocks_across_body_edits() {
        let source = r#"
            struct S {}
            impl S { fn f(&self) { { let x = 1; x }; } fn g(&self) {} }
            import c "math.h" { fn abs(x: i32) -> i32; fn labs(x: i64) -> i64; }
            fn h() {}
        "#;
        let parsed = parse_direct_captures(source);
        let check = |tree: &super::Tree| {
            assert!(tree.root().parent().is_none());
            let mut links = 0;
            for node in tree.all() {
                for child in node.children() {
                    let parent = child.parent().unwrap();
                    assert_eq!(parent.index(), node.index(), "child {:?}", child.span());
                    assert_eq!(parent.span(), node.span());
                    links += 1;
                }
            }
            assert_eq!(links + 1, tree.len());
        };
        check(&parsed.tree);
        let mut original = parsed.tree.clone();
        original.address_functions();
        check(&original);
        let image =
            crate::Parsed::decode_library(source, parsed.encode_clean().unwrap().into()).unwrap();
        check(&image.tree);
        assert_eq!(image.tree.image_work(), (original.len(), 0));

        let edited = source.replace("let x = 1; x", "{ let y = 123; y }");
        let mut edited = reparse_module(source, &parsed, &edited).unwrap().tree;
        edited.address_functions();
        assert!(edited.shares_addresses(&original));
        check(&edited);
        check(&original);
        assert!(std::ptr::eq(original.directory(), edited.directory()));
        assert_eq!(edited.region_work(), (1, false));

        // A generated function can cross an address slot in the middle of
        // its body. Its parent ranges still follow the syntax.
        let tail = format!("fn generated() {{ {} }}", "{ 1 }; ".repeat(1700));
        let tail = parse_direct_captures(&tail);
        edited.append_items(&tail.tree, edited.root().span().end);
        check(&edited);
    }

    #[test]
    fn fresh_layout_indexes_only_the_declaration_queried() {
        use std::fmt::Write;

        for count in [32, 1024] {
            let mut source = String::new();
            for i in 0..count {
                writeln!(source, "fn f{i}() {{ let x = 1; x; }}").unwrap();
            }
            let edited = source.rsplit_once("let x = 1; x;").unwrap();
            let edited = format!("{}{{ let y = 12; y; }}{}", edited.0, edited.1);
            let work = |tree: &super::Tree| {
                tree.directory()
                    .parents
                    .iter()
                    .filter_map(|range| range.links.get())
                    .map(|links| links.len() as u32)
                    .sum::<u32>()
            };
            let mut original = parse_direct_captures(&source).tree;
            original.address_functions();
            assert_eq!(work(&original), 0);
            let mut tree = parse_direct_captures(&edited).tree;
            tree.number_as(&original).unwrap();

            let last = tree.root().children().last().unwrap();
            assert_eq!(last.parent().unwrap().index(), 0);
            assert_eq!(work(&tree), 0);
            let body = last.child(crate::Kind::Block).unwrap();
            assert_eq!(body.parent().unwrap().index(), last.index());
            let last_rows = last.next() - last.index;
            assert_eq!(work(&tree), last_rows);

            let first = tree.root().children().next().unwrap();
            let body = first.child(crate::Kind::Block).unwrap();
            assert_eq!(body.parent().unwrap().index(), first.index());
            assert_eq!(work(&tree), last_rows + first.next() - first.index);
            assert_eq!(work(&original), 0);
        }
    }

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
    }

    #[test]
    fn generated_siblings_keep_addresses_when_a_method_grows() {
        let written = "struct Builder {}";
        let mut base = parse_module(written).tree;
        base.address_functions();
        let old = base.root().declarations().next().unwrap().index();
        let mut last = None;
        for body in ["1u32", "let n = 43u32; n", "2u32"] {
            let source = format!(
                "impl Builder {{ fn a() -> u32 {{ {body} }} fn b() -> u32 {{ 3u32 }} }} fn c() {{}}"
            );
            let suffix = parse_module(&source).tree;
            let mut tree = base.clone();
            tree.append_generated(&suffix, written.len() as u32);
            let text = format!("{written}{source}");
            assert_eq!(tree.dump(&text), parse_module(&text).tree.dump(&text));
            assert_eq!(tree.root().declarations().next().unwrap().index(), old);
            let before = tree
                .function_at(text.find("fn b").unwrap() as u32)
                .unwrap()
                .0
                .index();
            let after = tree
                .function_at(text.find("fn c").unwrap() as u32)
                .unwrap()
                .0
                .index();
            assert_eq!(*last.get_or_insert((before, after)), (before, after));
        }
    }

    /// A declaration longer than a stride, and every kind of declaration
    /// around the ones that change.
    #[test]
    fn every_declaration_keeps_its_addresses_across_an_edit_of_another() {
        let long = "let x = 2u32; ".repeat(1100);
        let text = format!(
            "use std::option::Option as O; const N: u32 = 3u32; static S: u32 = 4u32;
             trait T {{ type A; fn a(&self) -> u32 {{ 1u32 }} fn b(&self) -> u32; }}
             fn huge() -> u32 {{ {long} x }} type U = u32;
             impl T for u32 {{ type A = u32; fn b(&self) -> u32 {{ 2u32 }} }}
             struct D {{ x: u32 }} enum E {{ F(u32), G }} fn last() -> u32 {{ N }}"
        );
        let old = parse_direct_captures(&text);
        let mut before = old.tree.clone();
        before.address_functions();
        assert!(before.addressed());
        let nodes = |tree: &crate::Tree, skip: crate::Span| {
            tree.all()
                .filter(|n| n.span().end <= skip.start || n.span().start >= skip.end)
                .map(|n| (n.index(), n.kind()))
                .collect::<Vec<_>>()
        };
        for (body, new) in [
            ("{ 1u32 }", "{ let x = 1u32; x }".to_owned()),
            ("{ 2u32 }", "{ let x = 1u32; x }".to_owned()),
            (" x }", format!(" {long} x }}")),
            ("{ N }", "{ N.wrapping_add(N) }".to_owned()),
        ] {
            let after = text.replace(body, &new);
            let mut tree = reparse_module(&text, &old, &after).unwrap().tree;
            tree.address_functions();
            let fresh = parse_direct_captures(&after).tree;
            for (i, (n, d)) in tree.all().zip(fresh.all()).enumerate() {
                assert_eq!((n.kind(), n.span()), (d.kind(), d.span()));
                assert_eq!(tree.address(i as u32), n.index());
                assert_eq!(tree.node(n.index()).span(), n.span());
                assert!(n.children().all(|c| c.end_index() <= n.end_index()));
            }
            assert_eq!(tree.len(), fresh.len());
            assert!(tree.root().parent().is_none());
            // the nodes around names, which are few and stand everywhere
            for n in tree.all().filter(|n| n.kind() == crate::Kind::Ident) {
                let around = n.parent().unwrap();
                assert!(around.children().any(|c| c.index() == n.index()));
            }
            let at = text.find(body).unwrap() as u32;
            let inside = |len: usize| crate::Span::new(at, at + len as u32);
            assert_eq!(
                nodes(&before, inside(body.len())),
                nodes(&tree, inside(new.len()))
            );
        }
        let beyond = long.repeat(2 * ROOM as usize);
        let after = text.replace(" x }", &format!(" {beyond} x }}"));
        let mut tree = reparse_module(&text, &old, &after).unwrap().tree;
        tree.address_functions();
        assert!(!tree.addressed());
    }
}
