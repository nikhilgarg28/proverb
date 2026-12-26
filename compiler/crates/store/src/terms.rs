//! A hash-consed store of terms (`Kernel.Store` in the Lean model).
//!
//! A term is an [`Id`]: the number of a 16-byte node, whose children are
//! ids made before it. Building a node that is already in the store returns
//! the id it has, so equal terms have equal ids, every repeated subterm is
//! held once, and comparing two terms for being the same is comparing two
//! numbers. Names and numerals are interned strings ([`Sym`]); universe
//! level lists, and the children of Core nodes with many, are interned
//! lists of numbers ([`List`]). Core terms and the snapshot shapes they
//! name share the node space with kernel terms (`tag`).
//!
//! A store may sit over a frozen one ([`Frozen`]): a store read in place
//! from a file, shared by every thread. Its ids, names and lists keep their
//! numbers; a store over it numbers what it adds after them, and finds what
//! the frozen store already holds through the frozen store's own index.
//!
//! # Stored form
//!
//! All numbers little-endian. A header of eight `u32`:
//!
//! ```text
//! names, name bytes, lists, list items, nodes,
//! log2 of the node index's size, of the name index's, of the list index's
//! ```
//!
//! then, each starting at a multiple of 16: the end offset of each name in
//! the name bytes (`u32` each); the name bytes (UTF-8); the end of each list
//! in the list items (`u32` each); the list items (`u32` each); the nodes
//! (16 bytes each: tag, then three operands, `u32` each); then three
//! open-addressing indexes (`u32` each, `u32::MAX` for an empty slot) from
//! the FNV-1a hash of a node's 16 bytes, a name's bytes and a list's items'
//! bytes, probing linearly. Every index's size is the least power of two
//! above twice what it indexes.
//!
//! Reading checks the whole form in one pass without allocating per node:
//! every tag is known and every operand is of its kind and in range, every
//! child id is below its parent's (so the store is acyclic) and names a
//! node of the sort the operand takes (a term, a shape or a shape's part), names are
//! UTF-8 and numerals are decimal digits, padding
//! is zero, the length is exactly what the header says, and every node,
//! name and list sits in its index where inserting everything in id order
//! puts it, with no two equal. So a store that passes is exactly the bytes
//! that writing its terms gives, and means exactly the terms its nodes
//! unfold to.

use crate::bytes::{Bytes, pad16, u32_at};
use crate::fx::{FxHasher, FxMap as HashMap};
use hashbrown::HashTable;
use hashbrown::hash_table::Entry;
use smallvec::SmallVec;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// A term: the number of its node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Id(pub u32);

/// An interned name or numeral.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Sym(pub u32);

/// An interned list of numbers (universe levels).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct List(pub u32);

/// The arguments of a call, where the store has them: [`Store::args`] reads
/// them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(clippy::len_without_is_empty)] // a call has at least one
pub struct Args {
    call: Id,
    len: u32,
}

impl Args {
    pub fn len(self) -> usize {
        self.len as usize
    }
}

/// A short list, kept in place while it is short.
pub type Few<T> = SmallVec<[T; 8]>;

/// A few ids, such as a call's arguments read from the store.
pub type Ids = Few<Id>;

/// The node kinds. Kernel terms take the first ten; Core terms (the
/// kernel's eight and their own) number theirs from 32, and the snapshot
/// shapes Core terms name from 48.
pub mod tag {
    pub const SORT: u32 = 1;
    pub const BOUND: u32 = 2;
    pub const CONSTANT: u32 = 3;
    pub const APP: u32 = 4;
    pub const LAM: u32 = 5;
    pub const PI: u32 = 6;
    pub const LET_E: u32 = 7;
    pub const NAT: u32 = 8;
    /// A variable in the scope of a judgement, without and with a value.
    /// It is never written to a file.
    pub const LOCAL: u32 = 9;
    pub const LOCAL_LET: u32 = 10;
    // Core terms
    pub const VAR: u32 = 32;
    pub const FIELD: u32 = 33;
    pub const SET_FIELD: u32 = 34;
    pub const RECORD: u32 = 35;
    pub const VARIANT: u32 = 36;
    pub const IS_BOOL: u32 = 37;
    pub const SHAPE_TY: u32 = 38;
    pub const CASES: u32 = 39;
    pub const MODEL: u32 = 40;
    pub const UNREPRESENTED: u32 = 41;
    pub const HOLE: u32 = 42;
    pub const NOW: u32 = 43;
    // shapes, and a shape's named part
    pub const SHAPE_SCALAR: u32 = 48;
    pub const SHAPE_RECORD: u32 = 49;
    pub const SHAPE_NAMED: u32 = 50;
    pub const SHAPE_PART: u32 = 51;
    pub const SHAPE_PROOF: u32 = 52;
}

/// What a node is: a term, a shape, or a shape's named part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Term,
    Shape,
    Part,
}

/// The sort of a node of `tag`, if `tag` is known.
pub fn sort(tag: u32) -> Option<Sort> {
    match tag {
        1..=10 | 32..=43 => Some(Sort::Term),
        48..=50 | 52 => Some(Sort::Shape),
        51 => Some(Sort::Part),
        _ => None,
    }
}

/// Whether nodes of `tag` are of the kernel's own terms.
pub fn kernel_tag(tag: u32) -> bool {
    (1..=10).contains(&tag)
}

/// What each operand of a node of a tag is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    Unused,
    Num,
    /// 0 or 1.
    Bool,
    /// A node made before this one, of this sort.
    Id(Sort),
    Sym,
    /// A list of numbers.
    List,
    /// A list of nodes made before this one, of this sort.
    Ids(Sort),
}

/// The binders of a node of tag `t` that its operand `i` is under, the
/// `j`th of its list where the operand is one: the variable of a `lam`, `pi`
/// or `let` in its body, and the fields before it in a field of a record's
/// shape.
fn binds(t: u32, i: usize, j: u32) -> u32 {
    match (t, i) {
        (tag::LAM | tag::PI, 1) | (tag::LET_E, 2) => 1,
        (tag::SHAPE_RECORD, 1) => j,
        _ => 0,
    }
}

fn ops(t: u32) -> Option<[Op; 3]> {
    use Op::*;
    const T: Op = Id(Sort::Term);
    const S: Op = Id(Sort::Shape);
    Some(match t {
        tag::SORT | tag::BOUND => [Num, Unused, Unused],
        tag::CONSTANT => [Sym, List, Unused],
        tag::APP | tag::LAM | tag::PI => [T, T, Unused],
        tag::LET_E => [T, T, T],
        tag::NAT => [Sym, Unused, Unused],
        tag::LOCAL => [Num, T, Unused],
        tag::LOCAL_LET => [Num, T, T],
        tag::VAR | tag::UNREPRESENTED => [Sym, Unused, Unused],
        tag::FIELD => [T, Sym, Unused],
        tag::SET_FIELD => [T, Sym, T],
        tag::RECORD => [S, Ids(Sort::Term), Unused],
        tag::VARIANT => [S, Sym, Ids(Sort::Term)],
        tag::IS_BOOL => [T, Bool, Unused],
        tag::SHAPE_TY => [S, Unused, Unused],
        tag::SHAPE_SCALAR | tag::SHAPE_PROOF => [T, Unused, Unused],
        tag::CASES => [S, T, Ids(Sort::Term)],
        tag::MODEL => [T, T, Unused],
        tag::HOLE => [Num, Unused, Unused],
        tag::NOW => [Num, Sym, Unused],
        tag::SHAPE_RECORD => [Sym, Ids(Sort::Part), Unused],
        tag::SHAPE_NAMED => [Sym, Ids(Sort::Term), Unused],
        tag::SHAPE_PART => [Sym, S, Unused],
        _ => return None,
    })
}

/// A node: a tag and three operands, unused ones zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Node {
    pub tag: u32,
    pub ops: [u32; 3],
}

/// The in-memory index of the nodes a store adds, by their ids alone: a
/// node is hashed and compared where it stands, in the store's own array.
/// Four bytes for each slot instead of a node's sixteen and its id keep four
/// times as many slots in the processor's cache.
#[derive(Clone, Default)]
struct NodeIndex(HashTable<u32>);

impl NodeIndex {
    fn hash(n: &Node) -> u64 {
        let mut h = FxHasher::default();
        n.hash(&mut h);
        h.finish()
    }

    /// The id of `n` among `nodes`, of which the first has the id `base`.
    fn get(&self, nodes: &[Node], base: u32, n: &Node) -> Option<u32> {
        let same = |&i: &u32| nodes[(i - base) as usize] == *n;
        self.0.find(Self::hash(n), same).copied()
    }

    /// [`Self::get`], or `None` once `n` is indexed as the next of `nodes`,
    /// where the caller puts it.
    fn get_or_add(&mut self, nodes: &[Node], base: u32, n: &Node) -> Option<u32> {
        let at = |i: u32| &nodes[(i - base) as usize];
        let entry = (self.0).entry(Self::hash(n), |&i| at(i) == n, |&i| Self::hash(at(i)));
        match entry {
            Entry::Occupied(at) => Some(*at.get()),
            Entry::Vacant(slot) => {
                slot.insert(base + nodes.len() as u32);
                None
            }
        }
    }

    /// Indexes the `nodes` from the `from`th on, none of which is in it.
    fn extend(&mut self, nodes: &[Node], base: u32, from: usize) {
        let hash = |&i: &u32| Self::hash(&nodes[(i - base) as usize]);
        self.0.reserve(nodes.len() - from, hash);
        for i in (base + from as u32)..(base + nodes.len() as u32) {
            self.0.insert_unique(hash(&i), i, hash);
        }
    }
}

/// Whether `n`'s operands are of the kinds that [`ops`] gives and among the
/// first `counts` nodes, names and lists. Nearly every node made is one of the
/// kernel's, and those are not worth a walk over the table.
fn fits(n: &Node, counts: (u32, u32, u32)) -> bool {
    let ((len, names, lists), [a, b, c]) = (counts, n.ops);
    match n.tag {
        tag::APP | tag::LAM | tag::PI => a < len && b < len && c == 0,
        tag::LET_E => a < len && b < len && c < len,
        tag::CONSTANT => a < names && b < lists && c == 0,
        tag::VAR | tag::NAT => a < names && b == 0 && c == 0,
        _ => fits_table(n, counts),
    }
}

/// [`fits`], by the table alone.
fn fits_table(n: &Node, (len, names, lists): (u32, u32, u32)) -> bool {
    let Some(kinds) = ops(n.tag) else {
        return false;
    };
    kinds.iter().zip(n.ops).all(|(k, o)| match k {
        Op::Id(_) => o < len,
        Op::Sym => o < names,
        Op::List | Op::Ids(_) => o < lists,
        Op::Bool => o <= 1,
        Op::Unused => o == 0,
        Op::Num => true,
    })
}

impl Node {
    fn from_bytes(b: &[u8; 16]) -> Node {
        let word = |i: usize| u32::from_le_bytes([b[i], b[i + 1], b[i + 2], b[i + 3]]);
        Node {
            tag: word(0),
            ops: [word(4), word(8), word(12)],
        }
    }

    fn bytes(&self) -> [u8; 16] {
        let mut b = [0; 16];
        b[0..4].copy_from_slice(&self.tag.to_le_bytes());
        for (i, o) in self.ops.iter().enumerate() {
            b[4 + 4 * i..8 + 4 * i].copy_from_slice(&o.to_le_bytes());
        }
        b
    }
}

/// What a node's term holds, worked out once when the node is made: whether
/// a Core variable, a hole, a capture or a variable in a scope of the
/// kernel occurs in it, and its loose bound
/// range, one more than the greatest index of a bound variable that no
/// binder inside the term binds (0 for a closed term). Walks that change
/// only variables, holes, captures or loose bound variables skip a subterm
/// that has none.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Info(u32);

impl Info {
    const VAR: u32 = 1 << 31;
    const HOLE: u32 = 1 << 30;
    const NOW: u32 = 1 << 29;
    const OTHER_CORE: u32 = 1 << 28;
    const LOCAL: u32 = 1 << 27;
    const RANGE: u32 = (1 << 27) - 1;

    /// Whether a Core variable occurs.
    pub fn has_var(self) -> bool {
        self.0 & Info::VAR != 0
    }
    /// Whether a hole occurs.
    pub fn has_hole(self) -> bool {
        self.0 & Info::HOLE != 0
    }
    /// Whether a capture (`now`) occurs.
    pub fn has_now(self) -> bool {
        self.0 & Info::NOW != 0
    }
    /// Whether a variable in a scope of the kernel occurs (`tag::LOCAL`).
    pub fn has_local(self) -> bool {
        self.0 & Info::LOCAL != 0
    }
    /// Whether a node of Core occurs (a tag the kernel does not have): a
    /// term with none is a kernel term as it stands.
    pub fn has_core(self) -> bool {
        self.has_var() || self.has_other_core()
    }
    /// Core syntax apart from named variables. A graph with only kernel
    /// nodes and variables can be lowered at a given binder depth without
    /// consulting the shapes of those binders.
    pub fn has_other_core(self) -> bool {
        self.0 & Info::OTHER_CORE != 0
    }
    /// Whether a term with this information may have a part with the
    /// information `part`, by the kinds of node in each.
    pub fn may_hold(self, part: Info) -> bool {
        part.0 & !Info::RANGE & !self.0 == 0
    }
    /// The loose bound range, capped at 2^27 - 1.
    pub fn loose(self) -> u32 {
        self.0 & Info::RANGE
    }
    /// Whether the term is closed: no loose bound variable.
    pub fn closed(self) -> bool {
        self.loose() == 0
    }
    fn join(self, o: Info) -> Info {
        let flags = (self.0 | o.0) & !Info::RANGE;
        Info(flags | self.loose().max(o.loose()))
    }
    /// Under one binder: its body's range, one less.
    fn under(self) -> Info {
        Info((self.0 & !Info::RANGE) | self.loose().saturating_sub(1))
    }
    /// Under `n` binders.
    fn under_n(self, n: u32) -> Info {
        Info((self.0 & !Info::RANGE) | self.loose().saturating_sub(n))
    }

    /// The information of node `n`, from that of its children.
    fn of(n: &Node, child: impl Fn(u32) -> Info, items: impl Fn(u32) -> Vec<u32>) -> Info {
        let i = Info::of_parts(n, child, items);
        if kernel_tag(n.tag) || n.tag == tag::VAR {
            i
        } else {
            Info(i.0 | Info::OTHER_CORE)
        }
    }

    fn of_parts(n: &Node, child: impl Fn(u32) -> Info, items: impl Fn(u32) -> Vec<u32>) -> Info {
        let [a, b, c] = n.ops;
        match n.tag {
            tag::BOUND => Info(a.saturating_add(1).min(Info::RANGE)),
            tag::VAR => Info(Info::VAR),
            tag::HOLE => Info(Info::HOLE),
            tag::NOW => Info(Info::NOW),
            tag::LOCAL | tag::LOCAL_LET => Info(Info::LOCAL),
            tag::APP => child(a).join(child(b)),
            tag::LAM | tag::PI => child(a).join(child(b).under()),
            tag::LET_E => child(a).join(child(b)).join(child(c).under()),
            // a record's field is under a binder for each field before it
            tag::SHAPE_RECORD => items(b)
                .into_iter()
                .enumerate()
                .fold(Info::default(), |i, (j, x)| {
                    i.join(child(x).under_n(j as u32))
                }),
            t => {
                let Some(kinds) = ops(t) else {
                    return Info::default();
                };
                let mut i = Info::default();
                for (k, o) in kinds.iter().zip(n.ops) {
                    match k {
                        Op::Id(_) => i = i.join(child(o)),
                        Op::Ids(_) => {
                            for x in items(o) {
                                i = i.join(child(x));
                            }
                        }
                        _ => {}
                    }
                }
                i
            }
        }
    }
}

/// A term's head, with its parts as ids, names and lists. The variants
/// and fields are those of `proof_kernel::Term`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum View {
    Sort {
        level: u32,
    },
    Bound {
        index: u32,
    },
    Constant {
        name: Sym,
        levels: List,
    },
    /// A call: a function that is not a call itself, with all the arguments
    /// it is given ([`Store::args`]).
    App {
        r#fn: Id,
        args: Args,
    },
    Lam {
        domain: Id,
        body: Id,
    },
    Pi {
        domain: Id,
        body: Id,
    },
    LetE {
        r#type: Id,
        value: Id,
        body: Id,
    },
    Nat {
        value: Sym,
    },
    /// A variable in scope: its level, its type, and its value when a `let`
    /// binds it (`tag::LOCAL`).
    Local {
        level: u32,
        r#type: Id,
        value: Option<Id>,
    },
}

impl View {
    /// The node of a head that is not a call.
    fn node(self) -> Option<Node> {
        let n = |tag, ops| Node { tag, ops };
        Some(match self {
            View::App { .. } => return None,
            View::Sort { level } => n(tag::SORT, [level, 0, 0]),
            View::Bound { index } => n(tag::BOUND, [index, 0, 0]),
            View::Constant { name, levels } => n(tag::CONSTANT, [name.0, levels.0, 0]),
            View::Lam { domain, body } => n(tag::LAM, [domain.0, body.0, 0]),
            View::Pi { domain, body } => n(tag::PI, [domain.0, body.0, 0]),
            View::LetE {
                r#type,
                value,
                body,
            } => n(tag::LET_E, [r#type.0, value.0, body.0]),
            View::Nat { value } => n(tag::NAT, [value.0, 0, 0]),
            View::Local {
                level,
                r#type,
                value: None,
            } => n(tag::LOCAL, [level, r#type.0, 0]),
            View::Local {
                level,
                r#type,
                value: Some(value),
            } => n(tag::LOCAL_LET, [level, r#type.0, value.0]),
        })
    }

    /// The head that is node `n`, which is not a call's.
    fn of(n: Node) -> Option<View> {
        let [a, b, c] = n.ops;
        Some(match n.tag {
            tag::SORT => View::Sort { level: a },
            tag::BOUND => View::Bound { index: a },
            tag::CONSTANT => View::Constant {
                name: Sym(a),
                levels: List(b),
            },
            tag::LAM => View::Lam {
                domain: Id(a),
                body: Id(b),
            },
            tag::PI => View::Pi {
                domain: Id(a),
                body: Id(b),
            },
            tag::LET_E => View::LetE {
                r#type: Id(a),
                value: Id(b),
                body: Id(c),
            },
            tag::NAT => View::Nat { value: Sym(a) },
            tag::LOCAL | tag::LOCAL_LET => View::Local {
                level: a,
                r#type: Id(b),
                value: (n.tag == tag::LOCAL_LET).then_some(Id(c)),
            },
            _ => return None,
        })
    }
}

const EMPTY: u32 = u32::MAX;
const HEADER: usize = 32;

/// FNV-1a, 64-bit.
fn fnv(bytes: impl IntoIterator<Item = u8>) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn list_hash(items: &[u32]) -> u64 {
    fnv(items.iter().flat_map(|i| i.to_le_bytes()))
}

/// The base-2 logarithm of an index's size for `n` entries: the least
/// power of two above `2n`.
fn index_bits(n: usize) -> u32 {
    let mut bits = 0;
    while (1usize << bits) <= 2 * n {
        bits += 1;
    }
    bits
}

/// Where each section of a stored store lies.
#[derive(Clone, Debug)]
struct Layout {
    names: usize,
    name_bytes: usize,
    lists: usize,
    list_items: usize,
    nodes: usize,
    bits: [u32; 3],
    name_ends: usize,
    name_data: usize,
    list_ends: usize,
    list_data: usize,
    node_data: usize,
    indexes: [usize; 3],
    end: usize,
}

impl Layout {
    fn new(counts: [usize; 5], bits: [u32; 3]) -> Option<Layout> {
        let [names, name_bytes, lists, list_items, nodes] = counts;
        let up = |x: usize| x.checked_add(15).map(|y| y & !15);
        let mut at = HEADER;
        let mut next = |len: usize| -> Option<usize> {
            let here = at;
            at = up(here.checked_add(len)?)?;
            Some(here)
        };
        let name_ends = next(names.checked_mul(4)?)?;
        let name_data = next(name_bytes)?;
        let list_ends = next(lists.checked_mul(4)?)?;
        let list_data = next(list_items.checked_mul(4)?)?;
        let node_data = next(nodes.checked_mul(16)?)?;
        let mut indexes = [0; 3];
        for (i, b) in bits.iter().enumerate() {
            if *b > 31 {
                return None;
            }
            indexes[i] = next((1usize << b).checked_mul(4)?)?;
        }
        Some(Layout {
            names,
            name_bytes,
            lists,
            list_items,
            nodes,
            bits,
            name_ends,
            name_data,
            list_ends,
            list_data,
            node_data,
            indexes,
            end: at,
        })
    }
}

/// A store read in place from its stored form.
pub struct Frozen {
    bytes: Bytes,
    start: usize,
    l: Layout,
    /// Each node's [`Info`], worked out while the store is checked.
    infos: Vec<Info>,
    serial: u64,
}

/// Whether `s` is a numeral as stored: decimal digits, as written.
pub fn numeral(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit())
}

impl std::fmt::Debug for Frozen {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Frozen({} nodes)", self.l.nodes)
    }
}

impl Frozen {
    fn b(&self) -> &[u8] {
        &self.bytes[self.start..]
    }
    fn word(&self, at: usize) -> u32 {
        u32_at(self.b(), at).expect("checked when read")
    }
    pub fn len(&self) -> u32 {
        self.l.nodes as u32
    }
    pub fn is_empty(&self) -> bool {
        self.l.nodes == 0
    }
    pub fn names(&self) -> u32 {
        self.l.names as u32
    }
    pub fn lists(&self) -> u32 {
        self.l.lists as u32
    }
    fn node(&self, i: u32) -> Node {
        let at = self.start + self.l.node_data + 16 * i as usize;
        let node = self.bytes[at..].first_chunk().expect("checked when read");
        Node::from_bytes(node)
    }
    fn name_range(&self, i: u32) -> std::ops::Range<usize> {
        let end = self.word(self.l.name_ends + 4 * i as usize) as usize;
        let start = if i == 0 {
            0
        } else {
            self.word(self.l.name_ends + 4 * (i as usize - 1)) as usize
        };
        self.l.name_data + start..self.l.name_data + end
    }
    fn name(&self, i: u32) -> &str {
        std::str::from_utf8(&self.b()[self.name_range(i)]).expect("checked when read")
    }
    fn list_range(&self, i: u32) -> std::ops::Range<usize> {
        let end = self.word(self.l.list_ends + 4 * i as usize) as usize;
        let start = if i == 0 {
            0
        } else {
            self.word(self.l.list_ends + 4 * (i as usize - 1)) as usize
        };
        start..end
    }
    fn list(&self, i: u32) -> Vec<u32> {
        self.list_range(i)
            .map(|k| self.word(self.l.list_data + 4 * k))
            .collect()
    }
    /// Probe index `which` for an entry `is` accepts, from `hash`.
    fn probe(&self, which: usize, hash: u64, is: impl Fn(u32) -> bool) -> Option<u32> {
        let mask = (1usize << self.l.bits[which]) - 1;
        let mut slot = hash as usize & mask;
        loop {
            let e = self.word(self.l.indexes[which] + 4 * slot);
            if e == EMPTY {
                return None;
            }
            if is(e) {
                return Some(e);
            }
            slot = (slot + 1) & mask;
        }
    }
    fn find_node(&self, n: &Node) -> Option<u32> {
        self.probe(0, fnv(n.bytes()), |i| self.node(i) == *n)
    }
    fn find_name(&self, s: &str) -> Option<u32> {
        self.probe(1, fnv(s.bytes()), |i| self.name(i) == s)
    }
    fn find_list(&self, items: &[u32]) -> Option<u32> {
        self.probe(2, list_hash(items), |i| self.list(i) == items)
    }

    /// The hash of entry `i` of index `which`.
    fn hash(&self, which: usize, i: u32) -> u64 {
        match which {
            0 => fnv(self.node(i).bytes()),
            1 => fnv(self.name(i).bytes()),
            _ => list_hash(&self.list(i)),
        }
    }

    /// Whether entries `a` and `b` of index `which` hold the same thing.
    fn same(&self, which: usize, a: u32, b: u32) -> bool {
        match which {
            0 => self.node(a) == self.node(b),
            1 => self.name(a) == self.name(b),
            _ => {
                self.list_range(a).len() == self.list_range(b).len() && self.list(a) == self.list(b)
            }
        }
    }

    /// The store stored in `bytes[within]`, checked whole (see the
    /// module's documentation), or why it is refused.
    pub fn open(bytes: Bytes, within: std::ops::Range<usize>) -> Result<Frozen, String> {
        let start = within.start;
        let b = bytes
            .get(within)
            .ok_or("the store lies past the file's end")?;
        let w = |i: usize| u32_at(b, 4 * i).ok_or("the store's header is cut short");
        let counts = [w(0)?, w(1)?, w(2)?, w(3)?, w(4)?].map(|c| c as usize);
        let bits = [w(5)?, w(6)?, w(7)?];
        let l = Layout::new(counts, bits).ok_or("the store's sizes are out of range")?;
        if l.end != b.len() {
            return Err("the store's length is not what its header says".into());
        }
        // padding: every byte between the parts is zero
        let parts = [
            (0, HEADER),
            (l.name_ends, l.names * 4),
            (l.name_data, l.name_bytes),
            (l.list_ends, l.lists * 4),
            (l.list_data, l.list_items * 4),
            (l.node_data, l.nodes * 16),
            (l.indexes[0], 4 << l.bits[0]),
            (l.indexes[1], 4 << l.bits[1]),
            (l.indexes[2], 4 << l.bits[2]),
        ];
        for w in parts.windows(2) {
            let (at, len) = w[0];
            if b[at + len..w[1].0].iter().any(|&x| x != 0) {
                return Err("the store's padding is not zero".into());
            }
        }
        let (at, len) = parts[parts.len() - 1];
        if b[at + len..].iter().any(|&x| x != 0) {
            return Err("the store's padding is not zero".into());
        }
        for (which, n) in [l.nodes, l.names, l.lists].into_iter().enumerate() {
            if l.bits[which] != index_bits(n) {
                return Err("an index of the store is not of its size".into());
            }
        }
        let f = Frozen {
            bytes: bytes.clone(),
            start,
            l,
            infos: Vec::new(),
            serial: next_serial(),
        };
        let l = &f.l;
        let mut infos: Vec<Info> = Vec::with_capacity(l.nodes);
        // names: ends rise within the bytes, each is UTF-8
        let mut prev = 0;
        for i in 0..l.names {
            let end = f.word(l.name_ends + 4 * i) as usize;
            if end < prev || end > l.name_bytes {
                return Err("a name lies outside the name bytes".into());
            }
            if std::str::from_utf8(&f.b()[l.name_data + prev..l.name_data + end]).is_err() {
                return Err("a name is not UTF-8".into());
            }
            prev = end;
        }
        if prev != l.name_bytes {
            return Err("the name bytes hold more than the names".into());
        }
        let mut prev = 0;
        for i in 0..l.lists {
            let end = f.word(l.list_ends + 4 * i) as usize;
            if end < prev || end > l.list_items {
                return Err("a list lies outside the list items".into());
            }
            prev = end;
        }
        if prev != l.list_items {
            return Err("the list items hold more than the lists".into());
        }
        // nodes: known tags, operands of their kind and in range, children first
        for i in 0..l.nodes as u32 {
            let n = f.node(i);
            let kinds = ops(n.tag).ok_or("a node has an unknown tag")?;
            for (k, o) in kinds.iter().zip(n.ops) {
                let ok = match k {
                    Op::Unused => o == 0,
                    Op::Num => true,
                    Op::Bool => o <= 1,
                    Op::Id(s) => o < i && sort(f.node(o).tag) == Some(*s),
                    Op::Sym => (o as usize) < l.names,
                    Op::List => (o as usize) < l.lists,
                    Op::Ids(s) => {
                        (o as usize) < l.lists
                            && f.list_range(o).all(|k| {
                                let c = f.word(l.list_data + 4 * k);
                                c < i && sort(f.node(c).tag) == Some(*s)
                            })
                    }
                };
                if !ok {
                    return Err("a node's operand is out of range".into());
                }
            }
            if matches!(n.tag, tag::LOCAL | tag::LOCAL_LET) {
                return Err("a variable in scope is in the file".into());
            }
            if n.tag == tag::NAT && !numeral(f.name(n.ops[0])) {
                return Err("a numeral is not decimal digits".into());
            }
            if n.tag == tag::CASES && f.list_range(n.ops[2]).is_empty() {
                return Err("a case analysis has no type".into());
            }
            let info = Info::of(&n, |c| infos[c as usize], |o| f.list(o));
            infos.push(info);
        }
        // indexes: each entry in range, and each thing where inserting
        // everything in id order puts it: its probe passes only things made
        // before it and none equal to it. So nothing is held twice, and the
        // stored form is the one writing these terms gives.
        for (which, n) in [l.nodes, l.names, l.lists].into_iter().enumerate() {
            let mut used = 0;
            for slot in 0..1usize << l.bits[which] {
                let e = f.word(l.indexes[which] + 4 * slot);
                if e == EMPTY {
                    continue;
                }
                if e as usize >= n {
                    return Err("an index names nothing in the store".into());
                }
                used += 1;
            }
            if used != n {
                return Err("an index does not name everything once".into());
            }
            for i in 0..n as u32 {
                let hash = f.hash(which, i);
                let mask = (1usize << l.bits[which]) - 1;
                let mut slot = hash as usize & mask;
                loop {
                    let e = f.word(l.indexes[which] + 4 * slot);
                    if e == i {
                        break;
                    }
                    if e == EMPTY || e > i || f.same(which, e, i) {
                        return Err("the store holds something twice or out of its place".into());
                    }
                    slot = (slot + 1) & mask;
                }
            }
        }
        let mut f = f;
        f.infos = infos;
        Ok(f)
    }
}

/// One layer of a store's lineage: which store it is, and how many nodes,
/// names and lists the store and those under it hold. A store only grows,
/// so what was made under a layer keeps its id while the layer is in a
/// store's lineage: a cache kept by id is good for the layers it shares
/// with the store it is used with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layer {
    pub serial: u64,
    pub counts: (u32, u32, u32),
}

/// Whether everything made under the lineage `old` keeps its meaning under
/// `new`: `old`'s top layer is one of `new`'s, and a store only grows.
pub fn grown(old: &[Layer], new: &[Layer]) -> bool {
    old.last().is_some_and(|top| {
        new.get(old.len() - 1)
            .is_some_and(|l| l.serial == top.serial)
    })
}

/// How many nodes, names and lists made under the lineage `old` keep their
/// meaning under `new`: those of the layers the two share from the bottom.
/// What a cache keyed by id holds past these counts names something else.
///
/// A store only grows. So when `old`'s top layer is in `new`, everything
/// made under `old` is still there, whatever was added since, and all of
/// that layer as `new` sees it is kept. A shared layer below `old`'s top
/// may have grown after the layers above it were let go, so only what
/// `old` saw of it is kept.
pub fn kept(old: &[Layer], new: &[Layer]) -> (u32, u32, u32) {
    let mut cut = (0, 0, 0);
    for (i, (a, b)) in old.iter().zip(new).enumerate() {
        if a.serial != b.serial {
            break;
        }
        if i + 1 == old.len() {
            return b.counts;
        }
        if a.counts != b.counts {
            let m = |x: u32, y: u32| x.min(y);
            return (
                m(a.counts.0, b.counts.0),
                m(a.counts.1, b.counts.1),
                m(a.counts.2, b.counts.2),
            );
        }
        cut = b.counts;
    }
    cut
}

/// Whether everything made under the lineage `old` keeps its meaning under
/// `new`.
pub fn keeps_all(old: &[Layer], new: &[Layer]) -> bool {
    let (nodes, names, lists) = kept(old, new);
    old.last().is_none_or(|top| {
        let (n, s, l) = top.counts;
        n <= nodes && s <= names && l <= lists
    })
}

static NEXT_SERIAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

fn next_serial() -> u64 {
    NEXT_SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

/// What a store sits over: a library's file, then stores sealed in memory
/// (a program's terms, one declaration's), each over all before it.
#[derive(Clone, Default)]
struct Below {
    file: Option<Arc<Frozen>>,
    sealed: Vec<Arc<Store>>,
    /// How many nodes, names and lists these hold.
    counts: (u32, u32, u32),
}

/// Where the thing of a number is: at a place in a store sealed in memory, or
/// in the file.
enum At<'a> {
    Sealed(&'a Store, usize),
    File(&'a Frozen),
}

impl Below {
    /// Where the `i`th of the things that `of` counts is, one of these.
    fn at(&self, i: u32, of: impl Fn(&(u32, u32, u32)) -> u32) -> At<'_> {
        for s in self.sealed.iter().rev() {
            if let Some(i) = i.checked_sub(of(&s.below.counts)) {
                return At::Sealed(s, i as usize);
            }
        }
        At::File(self.file.as_ref().expect("an id of this store"))
    }

    /// The node `n`. It is not under its parts, and nearly every node that a
    /// program makes has a new one, so few are looked up in the file.
    fn find_node(&self, n: &Node) -> Option<u32> {
        let mut counts = self.counts;
        for s in self.sealed.iter().rev() {
            if !fits(n, counts) {
                return None;
            }
            counts = s.below.counts;
            if let Some(i) = s.index.get(&s.nodes, counts.0, n) {
                return Some(i);
            }
        }
        (self.file.as_ref().filter(|_| fits(n, counts)))?.find_node(n)
    }

    fn find_name(&self, name: &str) -> Option<u32> {
        let mut sealed = self.sealed.iter().rev();
        sealed
            .find_map(|s| s.name_index.get(name).copied())
            .or_else(|| self.file.as_ref()?.find_name(name))
    }

    fn find_list(&self, items: &[u32]) -> Option<u32> {
        let mut sealed = self.sealed.iter().rev();
        sealed
            .find_map(|s| s.list_index.get(items).copied())
            .or_else(|| self.file.as_ref()?.find_list(items))
    }
}

/// What [`Store::copy`] has copied from one store into another: the
/// counts of nodes, names and lists the two share, and what each copied
/// one became.
pub struct Copying {
    shared: (u32, u32, u32),
    nodes: HashMap<u32, u32>,
    names: HashMap<u32, u32>,
    lists: HashMap<u32, u32>,
}

impl Copying {
    /// For copying from `from` into `into`.
    pub fn new(from: &Store, into: &Store) -> Copying {
        Copying {
            shared: kept(&from.lineage(), &into.lineage()),
            nodes: HashMap::default(),
            names: HashMap::default(),
            lists: HashMap::default(),
        }
    }
}

/// A store: what the store under it holds, and what it adds.
pub struct Store {
    /// Which store this is ([`Layer`]).
    serial: u64,
    below: Below,
    /// The layers that this one took in when it was sealed ([`Store::seal`]).
    merged: Vec<Layer>,
    nodes: Vec<Node>,
    /// Each added node's [`Info`].
    infos: Vec<Info>,
    index: NodeIndex,
    names: Vec<Box<str>>,
    name_index: HashMap<Box<str>, u32>,
    lists: Vec<Box<[u32]>>,
    list_index: HashMap<Box<[u32]>, u32>,
}

impl Default for Store {
    fn default() -> Store {
        Store {
            serial: next_serial(),
            below: Below::default(),
            merged: Vec::new(),
            nodes: Vec::new(),
            infos: Vec::new(),
            index: NodeIndex::default(),
            names: Vec::new(),
            name_index: HashMap::default(),
            lists: Vec::new(),
            list_index: HashMap::default(),
        }
    }
}

impl Store {
    pub fn new() -> Store {
        Store::default()
    }

    /// Which store this is: no other has the same number. A store only
    /// grows, so an id made while it had this number keeps its meaning for
    /// as long as it has it.
    pub fn serial(&self) -> u64 {
        self.serial
    }

    /// The layers of this store, bottom first, this store's own last.
    pub fn lineage(&self) -> Vec<Layer> {
        let file = self.below.file.iter().map(|f| Layer {
            serial: f.serial,
            counts: (f.len(), f.names(), f.lists()),
        });
        let sealed = self.below.sealed.iter().map(|s| &**s);
        let own = |s: &Store| Layer {
            serial: s.serial,
            counts: s.counts(),
        };
        let stores = sealed.chain([self]);
        file.chain(stores.flat_map(|s| s.merged.iter().copied().chain([own(s)])))
            .collect()
    }

    /// An empty store over the frozen store `base`.
    pub fn over(base: Arc<Frozen>) -> Store {
        Store {
            below: Below {
                counts: (base.len(), base.names(), base.lists()),
                file: Some(base),
                sealed: vec![],
            },
            ..Store::default()
        }
    }

    /// An empty store over `base`, sealed: what `base` holds keeps its
    /// ids, and what this store adds is numbered after them.
    pub fn over_sealed(base: Arc<Store>) -> Store {
        let mut below = base.below.clone();
        below.counts = base.counts();
        below.sealed.push(base);
        Store {
            below,
            ..Store::default()
        }
    }

    /// This store as a base for others. Layers that are small beside it are
    /// taken into it, so that a program edited all day long stands on a few
    /// layers and not on one for each edit. Every id keeps its meaning, and
    /// the lineage still names every layer.
    pub fn seal(mut self) -> Arc<Store> {
        loop {
            let size = self.size();
            let Some(below) = (self.below.sealed).pop_if(|top| top.size() < 4 * size) else {
                return Arc::new(self);
            };
            let above = std::mem::take(&mut self);
            self = Arc::try_unwrap(below).unwrap_or_else(|shared| shared.copied());
            let layer = Layer {
                serial: self.serial,
                counts: self.counts(),
            };
            self.merged.push(layer);
            self.merged.extend(&above.merged);
            self.serial = above.serial;
            self.append(above);
        }
    }

    /// How much this layer holds itself.
    fn size(&self) -> usize {
        self.nodes.len() + self.names.len() + self.lists.len()
    }

    /// A copy of a sealed layer, over the same ones.
    fn copied(&self) -> Store {
        Store {
            serial: self.serial,
            below: self.below.clone(),
            merged: self.merged.clone(),
            nodes: self.nodes.clone(),
            infos: self.infos.clone(),
            index: self.index.clone(),
            names: self.names.clone(),
            name_index: self.name_index.clone(),
            lists: self.lists.clone(),
            list_index: self.list_index.clone(),
        }
    }

    /// Add what the store over this one holds.
    fn append(&mut self, mut above: Store) {
        let from = self.nodes.len();
        self.nodes.append(&mut above.nodes);
        self.infos.append(&mut above.infos);
        self.names.append(&mut above.names);
        self.lists.append(&mut above.lists);
        self.index.extend(&self.nodes, self.below.counts.0, from);
        self.name_index.extend(above.name_index);
        self.list_index.extend(above.list_index);
    }

    /// Finish a parallel pass. The reducer interned its outputs immediately
    /// above the sealed input, so its indices already have their final
    /// offsets. Append them to the original store once all workers let go.
    /// A retained snapshot or a different parent leaves the layers intact.
    pub fn rejoin(&mut self, parent: Arc<Store>) -> bool {
        let Some(_) = (self.below.sealed).pop_if(|top| Arc::ptr_eq(top, &parent)) else {
            return false;
        };
        let mut original = match Arc::try_unwrap(parent) {
            Ok(store) => store,
            Err(shared) => {
                self.below.sealed.push(shared);
                return false;
            }
        };
        original.append(std::mem::take(self));
        *self = original;
        true
    }

    /// How many nodes, names and lists it holds, those below it included.
    fn counts(&self) -> (u32, u32, u32) {
        let (nodes, names, lists) = self.below.counts;
        (
            nodes + self.nodes.len() as u32,
            names + self.names.len() as u32,
            lists + self.lists.len() as u32,
        )
    }

    /// How many nodes the store holds, those below it included.
    pub fn len(&self) -> u32 {
        self.counts().0
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The interned name `s`.
    pub fn sym(&mut self, s: &str) -> Sym {
        if let Some(&i) = self.name_index.get(s) {
            return Sym(i);
        }
        if let Some(i) = self.below.find_name(s) {
            return Sym(i);
        }
        let (_, i, _) = self.counts();
        self.names.push(s.into());
        self.name_index.insert(s.into(), i);
        Sym(i)
    }

    pub fn name(&self, s: Sym) -> &str {
        if let Some(own) = s.0.checked_sub(self.below.counts.1) {
            return &self.names[own as usize];
        }
        match self.below.at(s.0, |counts| counts.1) {
            At::Sealed(store, i) => &store.names[i],
            At::File(file) => file.name(s.0),
        }
    }

    /// The interned list `items`.
    pub fn list(&mut self, items: &[u32]) -> List {
        if let Some(&i) = self.list_index.get(items) {
            return List(i);
        }
        if let Some(i) = self.below.find_list(items) {
            return List(i);
        }
        let (_, _, i) = self.counts();
        self.lists.push(items.into());
        self.list_index.insert(items.into(), i);
        List(i)
    }

    pub fn items(&self, l: List) -> Vec<u32> {
        if let Some(own) = l.0.checked_sub(self.below.counts.2) {
            return self.lists[own as usize].to_vec();
        }
        match self.below.at(l.0, |counts| counts.2) {
            At::Sealed(store, i) => store.lists[i].to_vec(),
            At::File(file) => file.list(l.0),
        }
    }

    /// The id of the term whose head is `v`.
    ///
    /// # Panics
    /// When a part of `v` is not in the store: ids are only ever made by
    /// the store they are used with.
    pub fn mk(&mut self, v: View) -> Id {
        match v {
            View::App { r#fn, args } => {
                let args = self.args(args);
                self.call(r#fn, &args)
            }
            v => self.mk_node(v.node().expect("not a call")),
        }
    }

    /// The call of `f` with `args`. A function that is a call itself is
    /// given them after its own, so `f(a)(b)` and `f(a, b)` are one term.
    pub fn call(&mut self, f: Id, args: &[Id]) -> Id {
        args.iter().fold(f, |f, a| {
            self.mk_node(Node {
                tag: tag::APP,
                ops: [f.0, a.0, 0],
            })
        })
    }

    /// The function and the arguments of `id`, if it is a call.
    pub fn called(&self, id: Id) -> Option<(Id, Args)> {
        let (mut f, mut len) = (id, 0);
        while let Node {
            tag: tag::APP,
            ops: [inner, ..],
        } = self.node(f)
        {
            (f, len) = (Id(inner), len + 1);
        }
        (len > 0).then_some((f, Args { call: id, len }))
    }

    /// The arguments `args`, the first one first.
    pub fn args(&self, args: Args) -> Ids {
        let mut out = SmallVec::from_elem(args.call, args.len());
        let mut f = args.call;
        for arg in out.iter_mut().rev() {
            let [inner, a, _] = self.node(f).ops;
            (f, *arg) = (Id(inner), Id(a));
        }
        out
    }

    /// The function that `id` calls and its arguments, or `id` itself and
    /// none.
    pub fn spine(&self, id: Id) -> (Id, Ids) {
        match self.called(id) {
            Some((f, args)) => (f, self.args(args)),
            None => (id, Ids::new()),
        }
    }

    /// Whether the nodes that `n` names are of the sorts that [`ops`] gives.
    fn sorted(&self, n: &Node) -> bool {
        let is = |id: u32, of: Sort| sort(self.node(Id(id)).tag) == Some(of);
        ops(n.tag).is_some_and(|kinds| {
            kinds.iter().zip(n.ops).all(|(k, o)| match k {
                Op::Id(of) => is(o, *of),
                Op::Ids(of) => self.items(List(o)).iter().all(|&id| is(id, *of)),
                _ => true,
            })
        })
    }

    /// The id of node `n`. Its operands' kinds are checked; the sorts of
    /// the nodes it names only in debug builds, since the typed views of
    /// Core and the kernel make only nodes of the right sorts.
    ///
    /// # Panics
    /// When an operand is not of its kind or not in the store.
    pub fn mk_node(&mut self, n: Node) -> Id {
        let counts = self.counts();
        assert!(fits(&n, counts), "a part of a term from another store");
        assert!(
            n.tag != tag::CASES || !self.items(List(n.ops[2])).is_empty(),
            "a match without cases"
        );
        debug_assert!(self.sorted(&n), "a part of a term of the wrong sort");
        if let Some(i) = self.below.find_node(&n) {
            return Id(i);
        }
        if let Some(own) = self.index.get_or_add(&self.nodes, self.below.counts.0, &n) {
            return Id(own);
        }
        let (i, _, _) = counts;
        let info = Info::of(&n, |c| self.info(Id(c)), |o| self.items(List(o)));
        self.nodes.push(n);
        self.infos.push(info);
        Id(i)
    }

    /// The head of kernel term `id`.
    ///
    /// # Panics
    /// When `id` is a Core node: the kernel is only given its own terms.
    pub fn view(&self, id: Id) -> View {
        self.kernel_view(id).expect("a kernel term")
    }

    /// The head of `id` if it is a node of a kernel term's tag.
    pub fn kernel_view(&self, id: Id) -> Option<View> {
        if let Some((r#fn, args)) = self.called(id) {
            return Some(View::App { r#fn, args });
        }
        View::of(self.node(id))
    }

    /// What the term `id` holds.
    pub fn info(&self, id: Id) -> Info {
        if let Some(own) = id.0.checked_sub(self.below.counts.0) {
            return self.infos[own as usize];
        }
        match self.below.at(id.0, |counts| counts.0) {
            At::Sealed(store, i) => store.infos[i],
            At::File(file) => file.infos[id.0 as usize],
        }
    }

    /// The node of `id`.
    pub fn node(&self, id: Id) -> Node {
        if let Some(own) = id.0.checked_sub(self.below.counts.0) {
            return self.nodes[own as usize];
        }
        match self.below.at(id.0, |counts| counts.0) {
            At::Sealed(store, i) => store.nodes[i],
            At::File(file) => file.node(id.0),
        }
    }

    pub fn sort(&mut self, level: u32) -> Id {
        self.mk(View::Sort { level })
    }
    pub fn bound(&mut self, index: u32) -> Id {
        self.mk(View::Bound { index })
    }
    pub fn constant(&mut self, name: &str, levels: &[u32]) -> Id {
        let (name, levels) = (self.sym(name), self.list(levels));
        self.mk(View::Constant { name, levels })
    }
    pub fn app(&mut self, r#fn: Id, arg: Id) -> Id {
        self.call(r#fn, &[arg])
    }
    pub fn lam(&mut self, domain: Id, body: Id) -> Id {
        self.mk(View::Lam { domain, body })
    }
    pub fn pi(&mut self, domain: Id, body: Id) -> Id {
        self.mk(View::Pi { domain, body })
    }
    pub fn let_e(&mut self, r#type: Id, value: Id, body: Id) -> Id {
        self.mk(View::LetE {
            r#type,
            value,
            body,
        })
    }
    /// The numeral `digits`, decimal digits as written.
    pub fn nat(&mut self, digits: &str) -> Id {
        assert!(numeral(digits), "a numeral as stored: {digits:?}");
        let value = self.sym(digits);
        self.mk(View::Nat { value })
    }

    /// The node `id` with each child `c` replaced by `f(self, c, under)`,
    /// left to right, `under` the binders of `id` itself that `c` is under:
    /// one for the body of a `lam`, `pi` or `let`, and for a field of a
    /// record's shape one for each field before it.
    pub fn map_children(&mut self, id: Id, f: &mut dyn FnMut(&mut Store, Id, u32) -> Id) -> Id {
        if let Some((function, args)) = self.called(id) {
            let args = self.args(args);
            let to = f(self, function, 0);
            let new: Ids = args.iter().map(|&a| f(self, a, 0)).collect();
            return match to == function && new == args {
                true => id,
                false => self.call(to, &new),
            };
        }
        let n = self.node(id);
        let kinds = ops(n.tag).expect("a stored node");
        let mut out = n;
        for (i, k) in kinds.iter().enumerate() {
            let o = n.ops[i];
            out.ops[i] = match k {
                Op::Id(_) => f(self, Id(o), binds(n.tag, i, 0)).0,
                Op::Ids(_) => {
                    let items: Vec<u32> = (0..)
                        .zip(self.items(List(o)))
                        .map(|(j, c)| f(self, Id(c), binds(n.tag, i, j)).0)
                        .collect();
                    self.list(&items).0
                }
                _ => o,
            };
        }
        if out == n { id } else { self.mk_node(out) }
    }

    /// The term `id` rewritten bottom up: `leaf` is asked first of each
    /// node, and gives its replacement or `None` to rebuild the node from
    /// its rewritten parts. A node whose [`Info`] `keep` accepts is kept as
    /// it is, without a look inside. Each node is rewritten once: `memo`
    /// holds what each became, and may be kept across calls that rewrite
    /// alike. Binders are not seen: `leaf` replaces by name or number, and
    /// what it gives is put in place as it is.
    pub fn rewrite(
        &mut self,
        id: Id,
        keep: &dyn Fn(Info) -> bool,
        leaf: &mut dyn FnMut(&mut Store, Node) -> Option<Id>,
        memo: &mut HashMap<Id, Id>,
    ) -> Id {
        if keep(self.info(id)) {
            return id;
        }
        if let Some(&r) = memo.get(&id) {
            return r;
        }
        let n = self.node(id);
        let r = match leaf(self, n) {
            Some(r) => r,
            None => self.map_children(id, &mut |st, c, _| st.rewrite(c, keep, leaf, memo)),
        };
        memo.insert(id, r);
        r
    }

    /// The term `id` of `from`, made in this store: what the two stores
    /// share from the bottom of their lineages keeps its id, and the rest
    /// is made here part by part. `copy` remembers what each node, name and
    /// list became, for every term copied with it from `from`.
    pub fn copy(&mut self, from: &Store, id: Id, copy: &mut Copying) -> Id {
        if id.0 < copy.shared.0 {
            return id;
        }
        if let Some(&r) = copy.nodes.get(&id.0) {
            return Id(r);
        }
        let n = from.node(id);
        let kinds = ops(n.tag).expect("a stored node");
        let mut out = n;
        for (k, o) in kinds.iter().zip(out.ops.iter_mut()) {
            match k {
                Op::Id(_) => *o = self.copy(from, Id(*o), copy).0,
                Op::Ids(_) => {
                    if *o >= copy.shared.2 {
                        let items: Vec<u32> = from
                            .items(List(*o))
                            .into_iter()
                            .map(|c| self.copy(from, Id(c), copy).0)
                            .collect();
                        *o = self.list(&items).0;
                    }
                }
                Op::List => *o = self.copy_list(from, List(*o), copy).0,
                Op::Sym => *o = self.copy_sym(from, Sym(*o), copy).0,
                Op::Unused | Op::Num | Op::Bool => {}
            }
        }
        let r = self.mk_node(out);
        copy.nodes.insert(id.0, r.0);
        r
    }

    /// The name `s` of `from`, as [`Store::copy`] gives it.
    pub fn copy_sym(&mut self, from: &Store, s: Sym, copy: &mut Copying) -> Sym {
        if s.0 < copy.shared.1 {
            return s;
        }
        if let Some(&r) = copy.names.get(&s.0) {
            return Sym(r);
        }
        let r = self.sym(from.name(s));
        copy.names.insert(s.0, r.0);
        r
    }

    /// The list of numbers `l` of `from`, as [`Store::copy`] gives it.
    fn copy_list(&mut self, from: &Store, l: List, copy: &mut Copying) -> List {
        if l.0 < copy.shared.2 {
            return l;
        }
        if let Some(&r) = copy.lists.get(&l.0) {
            return List(r);
        }
        let r = self.list(&from.items(l));
        copy.lists.insert(l.0, r.0);
        r
    }

    /// Whether this store holds every node, name and list of `other` at
    /// the same ids: a store read from a file that was written over
    /// `other`, standing in for it.
    pub fn extends(&self, other: &Store) -> bool {
        let (nodes, names, lists) = other.counts();
        let (mine, my_names, my_lists) = self.counts();
        nodes <= mine
            && names <= my_names
            && lists <= my_lists
            && (0..nodes).all(|i| self.node(Id(i)) == other.node(Id(i)))
            && (0..names).all(|i| self.name(Sym(i)) == other.name(Sym(i)))
            && (0..lists).all(|i| self.items(List(i)) == other.items(List(i)))
    }

    /// Calls `f` on each child of `id`, left to right: the ids among its
    /// operands and in its lists of ids.
    pub fn children(&self, id: Id, f: &mut dyn FnMut(Id)) {
        self.children_under(id, &mut |c, _| f(c));
    }

    /// [`Self::children`], each with the binders of `id` itself that it is
    /// under, as in [`Self::map_children`].
    pub fn children_under(&self, id: Id, f: &mut dyn FnMut(Id, u32)) {
        if let Some((function, args)) = self.called(id) {
            f(function, 0);
            return self.args(args).into_iter().for_each(|a| f(a, 0));
        }
        let n = self.node(id);
        let kinds = ops(n.tag).expect("a stored node");
        for (i, k) in kinds.iter().enumerate() {
            match k {
                Op::Id(_) => f(Id(n.ops[i]), binds(n.tag, i, 0)),
                Op::Ids(_) => (0..)
                    .zip(self.items(List(n.ops[i])))
                    .for_each(|(j, c)| f(Id(c), binds(n.tag, i, j))),
                _ => {}
            }
        }
    }

    /// Calls `f` on what each node of `id` names: a constant, a type or one
    /// of its members, but no variable and no numeral. Asks `enter` before
    /// it looks into a node, which can say no to one that it saw before.
    pub fn names_in(&self, id: Id, enter: &mut dyn FnMut(Id) -> bool, f: &mut dyn FnMut(&str)) {
        if !enter(id) {
            return;
        }
        let n = self.node(id);
        let kinds = ops(n.tag).expect("a stored node");
        for (k, o) in kinds.iter().zip(n.ops) {
            match k {
                Op::Id(_) => self.names_in(Id(o), enter, f),
                Op::Ids(_) => {
                    for c in self.items(List(o)) {
                        self.names_in(Id(c), enter, f);
                    }
                }
                Op::Sym if !matches!(n.tag, tag::VAR | tag::NAT) => f(self.name(Sym(o))),
                _ => {}
            }
        }
    }

    /// The stored form of the whole store, its base's terms included, at
    /// their ids. The same store gives the same bytes.
    pub fn write(&self) -> Vec<u8> {
        let (nodes, names, lists) = self.counts();
        let name_of = |i: u32| self.name(Sym(i)).as_bytes().to_vec();
        let all_names: Vec<Vec<u8>> = (0..names).map(name_of).collect();
        let all_lists: Vec<Vec<u32>> = (0..lists).map(|i| self.items(List(i))).collect();
        let all_nodes: Vec<Node> = (0..nodes).map(|i| self.node(Id(i))).collect();
        let name_bytes: usize = all_names.iter().map(Vec::len).sum();
        let list_items: usize = all_lists.iter().map(Vec::len).sum();
        let bits = [
            index_bits(all_nodes.len()),
            index_bits(all_names.len()),
            index_bits(all_lists.len()),
        ];
        let mut out = Vec::new();
        for w in [
            all_names.len(),
            name_bytes,
            all_lists.len(),
            list_items,
            all_nodes.len(),
        ] {
            out.extend_from_slice(&(w as u32).to_le_bytes());
        }
        for b in bits {
            out.extend_from_slice(&b.to_le_bytes());
        }
        let put = |out: &mut Vec<u8>, w: u32| out.extend_from_slice(&w.to_le_bytes());
        let mut end = 0;
        for n in &all_names {
            end += n.len();
            put(&mut out, end as u32);
        }
        pad16(&mut out);
        for n in &all_names {
            out.extend_from_slice(n);
        }
        pad16(&mut out);
        let mut end = 0;
        for l in &all_lists {
            end += l.len();
            put(&mut out, end as u32);
        }
        pad16(&mut out);
        for l in &all_lists {
            for w in l {
                put(&mut out, *w);
            }
        }
        pad16(&mut out);
        for n in &all_nodes {
            out.extend_from_slice(&n.bytes());
        }
        pad16(&mut out);
        let hashes: [Vec<u64>; 3] = [
            all_nodes.iter().map(|n| fnv(n.bytes())).collect(),
            all_names.iter().map(|n| fnv(n.iter().copied())).collect(),
            all_lists.iter().map(|l| list_hash(l)).collect(),
        ];
        for (which, hs) in hashes.iter().enumerate() {
            let size = 1usize << bits[which];
            let mut table = vec![EMPTY; size];
            for (i, h) in hs.iter().enumerate() {
                let mut slot = *h as usize & (size - 1);
                while table[slot] != EMPTY {
                    slot = (slot + 1) & (size - 1);
                }
                table[slot] = i as u32;
            }
            for e in table {
                put(&mut out, e);
            }
            pad16(&mut out);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample(s: &mut Store) -> Id {
        let nat = s.constant("Nat", &[]);
        let succ = s.constant("Nat.succ", &[]);
        let one = s.nat("1");
        let x = s.app(succ, one);
        let eq = s.constant("Eq", &[1]);
        let a = s.app(eq, nat);
        let b = s.app(a, x);
        let c = s.app(b, x);
        let body = s.bound(0);
        let lam = s.lam(nat, body);
        let t = s.sort(0);
        s.let_e(t, lam, c)
    }

    #[test]
    fn equal_terms_have_one_id() {
        let mut s = Store::new();
        let a = sample(&mut s);
        let n = s.len();
        assert_eq!(sample(&mut s), a);
        assert_eq!(s.len(), n);
    }

    /// A call has one form, however it is made, and is read whole.
    #[test]
    fn a_call_has_one_form() {
        let mut s = Store::new();
        let f = s.constant("f", &[]);
        let [a, b, c] = ["1", "2", "3"].map(|n| s.nat(n));
        let whole = s.call(f, &[a, b, c]);
        let part = s.call(f, &[a, b]);
        assert_eq!(s.app(part, c), whole);
        let part = s.app(f, a);
        assert_eq!(s.call(part, &[b, c]), whole);
        assert_eq!(s.call(f, &[]), f);
        assert_eq!(s.spine(whole), (f, Ids::from_slice(&[a, b, c])));
        assert_eq!(s.spine(f), (f, Ids::new()));
        assert_eq!(s.mk(s.view(whole)), whole);
        let mut seen = vec![];
        s.children(whole, &mut |part| seen.push(part));
        assert_eq!(seen, [f, a, b, c]);
        let changed = s.map_children(whole, &mut |_, x, _| if x == b { f } else { x });
        assert_eq!(changed, s.call(f, &[a, f, c]));
    }

    /// The short check of a node's operands says what the table says, on
    /// both sides of each count.
    #[test]
    fn operands_are_checked_as_the_table_says() {
        let counts = (5, 7, 9);
        let tried = [0, 1, 4, 5, 6, 7, 8, 9, u32::MAX];
        for tag in 0..=u32::from(u8::MAX) {
            for a in tried {
                for b in tried {
                    for c in tried {
                        let ops = [a, b, c];
                        let n = Node { tag, ops };
                        assert_eq!(fits(&n, counts), fits_table(&n, counts), "{n:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn a_written_store_reads_back_in_place() {
        let mut s = Store::new();
        let a = sample(&mut s);
        let bytes = s.write();
        let f = Arc::new(Frozen::open(Bytes::from(bytes.clone()), 0..bytes.len()).unwrap());
        let mut over = Store::over(f.clone());
        // what the base holds keeps its id; new terms come after
        assert_eq!(sample(&mut over), a);
        assert_eq!(over.len(), s.len());
        let extra = over.nat("42");
        assert_eq!(extra.0, s.len());
        assert_eq!(over.view(a), s.view(a));
        assert_eq!(over.name(Sym(1)), s.name(Sym(1)));
        // writing the same terms gives the same bytes
        let mut again = Store::over(f);
        sample(&mut again);
        assert_eq!(again.write(), bytes);
    }

    /// Core nodes: a struct value of shape `Point { x: Nat }` whose field
    /// is a variable, then its field.
    fn core_sample(s: &mut Store) -> Id {
        let nat = s.constant("Nat", &[]);
        let scalar = s.mk_node(Node {
            tag: tag::SHAPE_SCALAR,
            ops: [nat.0, 0, 0],
        });
        let x = s.sym("x");
        let part = s.mk_node(Node {
            tag: tag::SHAPE_PART,
            ops: [x.0, scalar.0, 0],
        });
        let (point, parts) = (s.sym("Point"), s.list(&[part.0]));
        let shape = s.mk_node(Node {
            tag: tag::SHAPE_RECORD,
            ops: [point.0, parts.0, 0],
        });
        let v = s.sym("v");
        let var = s.mk_node(Node {
            tag: tag::VAR,
            ops: [v.0, 0, 0],
        });
        let values = s.list(&[var.0]);
        let rec = s.mk_node(Node {
            tag: tag::RECORD,
            ops: [shape.0, values.0, 0],
        });
        s.mk_node(Node {
            tag: tag::FIELD,
            ops: [rec.0, x.0, 0],
        })
    }

    #[test]
    fn infos_say_what_a_term_holds_and_read_back() {
        let mut s = Store::new();
        let a = sample(&mut s);
        let c = core_sample(&mut s);
        let nat = s.constant("Nat", &[]);
        let b0 = s.bound(0);
        let b2 = s.bound(2);
        let open = s.app(b0, b2);
        let under = s.lam(nat, open);
        let hole = s.mk_node(Node {
            tag: tag::HOLE,
            ops: [3, 0, 0],
        });
        let with_hole = s.app(under, hole);
        let x = s.sym("x");
        let var = s.mk_node(Node {
            tag: tag::VAR,
            ops: [x.0, 0, 0],
        });
        let named = s.app(var, var);
        assert!(s.info(named).has_var() && s.info(named).has_core());
        assert!(!s.info(named).has_other_core());
        let mixed = s.app(named, with_hole);
        assert!(s.info(mixed).has_var() && s.info(mixed).has_other_core());
        // closed, with nothing of Core
        assert_eq!(s.info(a), Info::default());
        assert!(s.info(c).has_var() && !s.info(c).has_hole() && s.info(c).closed());
        assert!(s.info(c).has_core() && !s.info(a).has_core() && !s.info(open).has_core());
        assert_eq!(s.info(open).loose(), 3);
        assert_eq!(s.info(under).loose(), 2);
        assert!(s.info(with_hole).has_hole() && !s.info(with_hole).has_var());
        assert!(s.info(with_hole).has_core());
        assert_eq!(s.info(with_hole).loose(), 2);
        // a term may hold each of its parts, and no part of a kind it lacks
        for i in 0..s.len() {
            let whole = s.info(Id(i));
            s.children(Id(i), &mut |part| {
                assert!(whole.may_hold(s.info(part)), "{part:?} in node {i}");
            });
        }
        assert!(!s.info(a).may_hold(s.info(var)) && !s.info(a).may_hold(s.info(hole)));
        assert!(!s.info(named).may_hold(s.info(hole)) && s.info(named).may_hold(s.info(b2)));
        // the frozen store works them out alike
        let bytes = s.write();
        let f = Arc::new(Frozen::open(Bytes::from(bytes.clone()), 0..bytes.len()).unwrap());
        let over = Store::over(f);
        for i in 0..s.len() {
            assert_eq!(over.info(Id(i)), s.info(Id(i)), "node {i}");
        }
    }

    #[test]
    fn core_nodes_read_back_and_wrong_sorts_are_refused() {
        let mut s = Store::new();
        let a = core_sample(&mut s);
        let bytes = s.write();
        let n = bytes.len();
        let f = Arc::new(Frozen::open(Bytes::from(bytes.clone()), 0..n).unwrap());
        let mut over = Store::over(f);
        assert_eq!(core_sample(&mut over), a);
        assert_eq!(over.len(), s.len());
        // a record whose shape operand names a term
        let mut z = Store::new();
        let nat = z.constant("Nat", &[]);
        let l = z.list(&[]);
        z.nodes.push(Node {
            tag: tag::RECORD,
            ops: [nat.0, l.0, 0],
        });
        let b = z.write();
        let n = b.len();
        assert!(Frozen::open(Bytes::from(b), 0..n).is_err());
        // a record whose values list names a node made after it
        let mut z = Store::new();
        let nat = z.constant("Nat", &[]);
        let sc = z.mk_node(Node {
            tag: tag::SHAPE_SCALAR,
            ops: [nat.0, 0, 0],
        });
        let l = z.list(&[3]);
        z.nodes.push(Node {
            tag: tag::RECORD,
            ops: [sc.0, l.0, 0],
        });
        z.nodes.push(Node {
            tag: tag::SORT,
            ops: [0, 0, 0],
        });
        let b = z.write();
        let n = b.len();
        assert!(Frozen::open(Bytes::from(b), 0..n).is_err());
        // a boolean that is not 0 or 1
        let mut z = Store::new();
        let nat = z.constant("Nat", &[]);
        z.nodes.push(Node {
            tag: tag::IS_BOOL,
            ops: [nat.0, 2, 0],
        });
        let b = z.write();
        let n = b.len();
        assert!(Frozen::open(Bytes::from(b), 0..n).is_err());
    }

    #[test]
    fn temporary_layers_preserve_offsets_without_adopting_sibling_ids() {
        let mut lib = Store::new();
        let nat = lib.constant("Nat", &[]);
        let mut program = Store::over_sealed(Arc::new(lib));
        let one = program.nat("1");
        let before = program.lineage();
        let shared = Arc::new(program);
        let mut worker = Store::over_sealed(shared.clone());
        let mut output = Store::over_sealed(shared.clone());
        let other = worker.constant("other", &[2]);
        let fun = output.constant("f", &[1]);
        assert_eq!(other, fun);
        let call = output.app(fun, one);
        let info = output.info(call);
        let sibling = worker.lineage();
        assert!(!output.rejoin(Arc::new(Store::new())));
        assert!(!output.rejoin(shared.clone()));
        assert_eq!(output.nat("1"), one);
        drop(worker);
        assert!(output.rejoin(shared));
        assert_eq!(output.lineage().len(), before.len());
        assert_eq!(
            kept(&sibling, &output.lineage()),
            before.last().unwrap().counts
        );
        assert_eq!(output.constant("Nat", &[]), nat);
        assert_eq!(output.nat("1"), one);
        assert_eq!(output.constant("f", &[1]), fun);
        assert_eq!(output.app(fun, one), call);
        assert_eq!(output.info(call), info);
        assert_ne!(output.constant("other", &[2]), other);
    }

    /// However often a store is sealed, few layers are left, and they hold
    /// and find what a layer for each would.
    #[test]
    fn sealing_keeps_ids_and_few_layers() {
        let mut lib = Store::new();
        lib.constant("Nat", &[]);
        let bytes = lib.write();
        let n = bytes.len();
        let mut merged = Store::over(Arc::new(Frozen::open(Bytes::from(bytes), 0..n).unwrap()));
        let mut flat = Store::new();
        flat.constant("Nat", &[]);
        let mut lineages = vec![merged.lineage()];
        let mut held = vec![];
        for round in 0..200u32 {
            for i in 0..(round * 7 % 23) {
                let made = [&mut merged, &mut flat].map(|st| {
                    let f = st.constant(&format!("f{round}"), &[i]);
                    let x = st.nat(&(i * round % 50).to_string());
                    st.app(f, x)
                });
                assert_eq!(made[0], made[1]);
            }
            let sealed = merged.seal();
            // what a snapshot holds is copied and not taken
            if round % 3 == 0 {
                held.push((sealed.clone(), sealed.write()));
            }
            merged = Store::over_sealed(sealed);
            let now = merged.lineage();
            for old in &lineages {
                assert!(grown(old, &now));
                assert_eq!(kept(old, &now), now[old.len() - 1].counts);
            }
            lineages.push(now);
        }
        assert_eq!(merged.lineage().len(), 202);
        let layers = merged.below.sealed.len();
        assert!(layers <= 6, "{layers} layers");
        assert_eq!(merged.write(), flat.write());
        assert!((0..flat.len()).all(|i| merged.info(Id(i)) == flat.info(Id(i))));
        for (store, written) in held {
            assert_eq!(store.write(), written);
        }
    }

    #[test]
    fn lineages_say_what_ids_keep_their_meaning() {
        let mut lib = Store::new();
        lib.constant("Nat", &[]);
        let lib = Arc::new(lib);
        let mut a = Store::over_sealed(lib.clone());
        a.nat("1");
        let mut b = Store::over_sealed(lib.clone());
        b.nat("2");
        b.nat("3");
        let (la, lb) = (a.lineage(), b.lineage());
        assert_eq!(la.len(), 2);
        // two declarations over one library share the library's ids only
        assert_eq!(kept(&la, &lb), lib.counts());
        assert!(!keeps_all(&la, &lb) && keeps_all(&lib.lineage(), &lb));
        // the same store, grown, keeps all it has
        let before = a.lineage();
        a.nat("4");
        assert_eq!(kept(&before, &a.lineage()), a.counts());
        assert!(keeps_all(&before, &a.lineage()));
        // a library that grew after a declaration over it was let go keeps
        // only what the declaration saw of it
        let seen = vec![
            Layer {
                serial: 7,
                counts: (5, 5, 5),
            },
            Layer {
                serial: 8,
                counts: (9, 9, 9),
            },
        ];
        let grown = vec![Layer {
            serial: 7,
            counts: (6, 6, 6),
        }];
        assert_eq!(kept(&seen, &grown), (5, 5, 5));
        assert!(!keeps_all(&seen, &grown) && keeps_all(&[], &grown));
        assert_eq!(kept(&a.lineage(), &a.lineage()), a.counts());
        // unrelated stores share nothing
        assert_eq!(kept(&Store::new().lineage(), &la), (0, 0, 0));
    }

    #[test]
    fn stores_layer_over_sealed_stores() {
        let mut lib = Store::new();
        let nat = lib.constant("Nat", &[]);
        let bytes = lib.write();
        let n = bytes.len();
        let f = Arc::new(Frozen::open(Bytes::from(bytes), 0..n).unwrap());
        let mut program = Store::over(f);
        let a = sample(&mut program);
        assert_eq!(program.constant("Nat", &[]), nat);
        let program = Arc::new(program);
        let mut decl = Store::over_sealed(program.clone());
        // what either layer below holds keeps its id
        assert_eq!(sample(&mut decl), a);
        assert_eq!(decl.constant("Nat", &[]), nat);
        assert_eq!(decl.len(), program.len());
        let x = decl.nat("99");
        assert_eq!(x.0, program.len());
        assert_eq!(decl.view(a), program.view(a));
        // the whole chain writes as one store
        let mut flat = Store::new();
        flat.constant("Nat", &[]);
        sample(&mut flat);
        flat.nat("99");
        assert_eq!(decl.write(), flat.write());
    }

    #[test]
    fn damage_is_refused() {
        let mut s = Store::new();
        sample(&mut s);
        let good = s.write();
        let l = Layout::new(
            [0, 1, 2, 3, 4].map(|i| u32_at(&good, 4 * i).unwrap() as usize),
            [5, 6, 7].map(|i| u32_at(&good, 4 * i).unwrap()),
        )
        .unwrap();
        let open = |b: Vec<u8>| {
            let n = b.len();
            Frozen::open(Bytes::from(b), 0..n)
        };
        assert!(open(good.clone()).is_ok());
        // a child that is not made before its parent
        let mut bad = good.clone();
        let last = l.node_data + 16 * (l.nodes - 1);
        bad[last + 4..last + 8].copy_from_slice(&(l.nodes as u32 - 1).to_le_bytes());
        assert!(open(bad).is_err());
        // an unknown tag
        let mut bad = good.clone();
        bad[l.node_data..l.node_data + 4].copy_from_slice(&99u32.to_le_bytes());
        assert!(open(bad).is_err());
        // cut short
        assert!(open(good[..good.len() - 4].to_vec()).is_err());
        // a node held twice: the second node made a copy of the first
        let mut bad = good.clone();
        let (a, b) = (l.node_data, l.node_data + 16);
        let first: Vec<u8> = bad[a..a + 16].to_vec();
        bad[b..b + 16].copy_from_slice(&first);
        assert!(open(bad).is_err());
        // a byte of padding set
        let mut bad = good.clone();
        let pad = l.name_data + l.name_bytes;
        assert!(!pad.is_multiple_of(16), "the sample's names leave padding");
        bad[pad] = 1;
        assert!(open(bad).is_err());
        // index entries swapped from where inserting in order puts them
        let mut bad = good.clone();
        let ix = l.indexes[0];
        let full: Vec<usize> = (0..1usize << l.bits[0])
            .filter(|s| u32_at(&good, ix + 4 * s) != Some(EMPTY))
            .collect();
        let (x, y) = (ix + 4 * full[0], ix + 4 * full[1]);
        let (vx, vy) = (good[x..x + 4].to_vec(), good[y..y + 4].to_vec());
        bad[x..x + 4].copy_from_slice(&vy);
        bad[y..y + 4].copy_from_slice(&vx);
        // swapping two entries is accepted only when both sit at their home
        // slot's place for the other, which the probe check refuses unless
        // the bytes are what writing gives
        if open(bad.clone()).is_ok() {
            assert_eq!(bad, good);
        }
        // a numeral that is not digits
        let mut z = Store::new();
        let sy = z.sym("7a");
        z.mk(View::Nat { value: sy });
        let b = z.write();
        assert!(open(b).is_err());
    }

    #[test]
    fn copies_a_declarations_terms_into_the_program() {
        let mut lib = Store::new();
        let shared = sample(&mut lib);
        let lib = Arc::new(lib);
        let mut program = Store::over_sealed(lib.clone());
        // the program already holds something of its own
        let other = program.constant("Other", &[2]);
        let mut decl = Store::over_sealed(lib.clone());
        let nat = decl.constant("Nat", &[]);
        let own = decl.constant("Own", &[3, 4]);
        let pair = decl.app(own, shared);
        let twice = decl.app(pair, pair);
        let mut c = Copying::new(&decl, &program);
        let before = program.len();
        assert_eq!(program.copy(&decl, nat, &mut c), nat);
        assert_eq!(program.copy(&decl, shared, &mut c), shared);
        let t = program.copy(&decl, twice, &mut c);
        // shared parts made once, the base's kept
        assert_eq!(program.len(), before + 3);
        let (f, args) = program.spine(t);
        assert_eq!(args[..], [shared, program.call(f, &[shared])]);
        let View::Constant { name, levels } = program.view(f) else {
            panic!()
        };
        assert_eq!(program.name(name), "Own");
        assert_eq!(program.items(levels), vec![3, 4]);
        assert_ne!(f, other);
        // copying again gives the same ids
        assert_eq!(program.copy(&decl, twice, &mut c), t);
        let mut c2 = Copying::new(&decl, &program);
        assert_eq!(program.copy(&decl, twice, &mut c2), t);
    }
}
