//! A hash-consed store of terms (`Kernel.Store` in the Lean model).
//!
//! A term is an [`Id`]. The id of a small term, such as a bound variable or
//! a constant, is the term itself. Any other term is a node, and its id says
//! what kind it is and where the node lies ([`node`]). Making a term that
//! is already in the store gives the id it has, so equal terms have equal
//! ids, every repeated subterm is held once, and comparing two terms for
//! being the same is comparing two numbers. Names are interned strings
//! ([`Sym`]); universe level lists, and the children of Core nodes with
//! many, are interned lists of numbers ([`List`]). Core terms and the
//! snapshot shapes they name share the store with kernel terms ([`tag`]).
//!
//! A term has one form, which the store picks: a call holds its function,
//! which is not a call itself, and all the arguments it is given; a
//! constant is in its id wherever it fits; a numeral that is small and
//! written without leading zeros is its number.
//!
//! A store may sit over sealed ones ([`Store::over_sealed`]), shared by
//! every thread. Their ids, names and lists keep their numbers; a store over
//! them numbers what it adds after them, and finds what they already hold.
//!
//! A store is written to a file and read back from one ([`stored`]).

use crate::fx::{FxHasher, FxMap as HashMap};
use hashbrown::HashTable;
use hashbrown::hash_table::Entry;
use node::{Node, Op};
use smallvec::SmallVec;
use std::borrow::Cow;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock};

pub mod levels;
mod node;
mod stored;
#[cfg(test)]
mod tests;

pub use node::{Info, PAYLOADS, Sort, tag};

/// A term. Its low four bits say what kind it is, and the others are the
/// term itself or the place of its node ([`node`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Id(pub u32);

impl Id {
    fn new(kind: u32, payload: u32) -> Id {
        debug_assert!(kind <= tag::KIND && payload < PAYLOADS);
        Id(kind | payload << node::KIND_BITS)
    }
    /// The low four bits of the term's [`tag`].
    #[inline]
    pub fn kind(self) -> u32 {
        self.0 & tag::KIND
    }
    #[inline]
    fn payload(self) -> u32 {
        self.0 >> node::KIND_BITS
    }
    /// Whether the id is the whole term, with no node.
    #[inline]
    pub fn is_leaf(self) -> bool {
        self.kind() < tag::NODES
    }
    /// The place of the term's node; `None` for a leaf, which has none. The
    /// parts of a node are at places before its own.
    #[inline]
    pub fn place(self) -> Option<u32> {
        (!self.is_leaf()).then(|| self.payload())
    }
    /// The name of the Core variable this is.
    #[inline]
    pub fn var(self) -> Option<Sym> {
        (self.kind() == tag::VAR).then(|| Sym(self.payload()))
    }
    /// The number of the hole this is.
    #[inline]
    pub fn hole(self) -> Option<u32> {
        (self.kind() == tag::HOLE).then(|| self.payload())
    }
    /// The index of the bound variable this is.
    #[inline]
    pub fn bound(self) -> Option<u32> {
        (self.kind() == tag::BOUND).then(|| self.payload())
    }

    /// Whether this is a leaf without levels, or with none but a number.
    #[inline]
    pub fn no_levels(self) -> bool {
        match self.kind() {
            tag::CONSTANT => false,
            tag::SORT => self.payload() < levels::OPEN,
            _ => true,
        }
    }

    /// How much of a store the id speaks of: it is the same term in every
    /// store that shares that much.
    #[inline]
    pub fn reach(self) -> Counts {
        let (mut reach, rest) = (Counts::default(), self.payload());
        match self.kind() {
            tag::SORT if rest >= levels::OPEN => reach.lists = rest - levels::OPEN + 1,
            tag::NODES.. => reach.places = rest + 1,
            tag::CONSTANT => {
                reach.names = rest / node::NEAR_LISTS + 1;
                reach.lists = rest % node::NEAR_LISTS + 1;
            }
            tag::NAT => {
                if let Digits::Sym(s) = Numeral(rest).digits() {
                    reach.names = s.0 + 1;
                }
            }
            tag::VAR => reach.names = rest + 1,
            _ => {}
        }
        reach
    }
}

/// An interned name, or the digits of a numeral that is not small.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Sym(pub u32);

/// An interned list of numbers (universe levels).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct List(pub u32);

/// A numeral, as it is written: twice the number where it is small and has
/// no leading zeros, else twice the symbol of its digits and one more.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Numeral(u32);

enum Digits {
    Number(u32),
    Sym(Sym),
}

impl Numeral {
    pub const ZERO: Numeral = Numeral(0);
    /// The numbers that are small.
    const SMALL: u32 = PAYLOADS / 2;

    /// The number that `digits` write, where it is small and they have no
    /// leading zeros.
    fn small(digits: &str) -> Option<Numeral> {
        let plain = digits == "0" || !digits.starts_with('0');
        let number = digits.parse().ok().filter(|_| plain)?;
        Numeral::of(number)
    }
    /// The numeral of `number`, where it is small.
    pub fn of(number: u32) -> Option<Numeral> {
        (number < Self::SMALL).then(|| Numeral(2 * number))
    }
    fn digits(self) -> Digits {
        match self.0 % 2 {
            0 => Digits::Number(self.0 / 2),
            _ => Digits::Sym(Sym(self.0 / 2)),
        }
    }
    /// The number, where it is small.
    pub fn number(self) -> Option<u32> {
        match self.digits() {
            Digits::Number(n) => Some(n),
            Digits::Sym(_) => None,
        }
    }
    /// The symbol of its digits, where it is not small.
    pub fn sym(self) -> Option<Sym> {
        match self.digits() {
            Digits::Number(_) => None,
            Digits::Sym(s) => Some(s),
        }
    }
}

/// The constant `name` at the levels `levels`, where they fit in an id.
fn near(name: Sym, levels: List) -> Option<Id> {
    let fits = name.0 < node::NEAR_SYMS && levels.0 < node::NEAR_LISTS;
    fits.then(|| Id::new(tag::CONSTANT, name.0 * node::NEAR_LISTS + levels.0))
}

/// Whether `s` is a numeral: decimal digits, as written.
pub fn is_numeral(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit())
}

/// How much a store holds, from the bottom of its lineage: the places of
/// its nodes, its names and its lists.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub places: u32,
    pub names: u32,
    pub lists: u32,
}

impl Counts {
    #[inline]
    pub fn max(self, o: Counts) -> Counts {
        Counts {
            places: self.places.max(o.places),
            names: self.names.max(o.names),
            lists: self.lists.max(o.lists),
        }
    }
    #[inline]
    pub fn min(self, o: Counts) -> Counts {
        Counts {
            places: self.places.min(o.places),
            names: self.names.min(o.names),
            lists: self.lists.min(o.lists),
        }
    }
    /// Whether all of this is among `o`.
    #[inline]
    pub fn within(self, o: Counts) -> bool {
        self.places <= o.places && self.names <= o.names && self.lists <= o.lists
    }
}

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
pub type Few<T> = SmallVec<[T; FEW]>;
const FEW: usize = 8;

/// A few ids, such as a call's arguments read from the store.
pub type Ids = Few<Id>;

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
        value: Numeral,
    },
    /// A variable in scope: its level, its type, and its value when a `let`
    /// binds it (`tag::LOCAL`).
    Local {
        level: u32,
        r#type: Id,
        value: Option<Id>,
    },
}

/// One layer of a store's lineage: which store it is, and how much the store
/// and those under it hold. A store only grows, so what was made under a
/// layer keeps its id while the layer is in a store's lineage: a cache kept
/// by id is good for the layers it shares with the store it is used with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layer {
    pub serial: u64,
    pub counts: Counts,
}

/// Whether everything made under the lineage `old` keeps its meaning under
/// `new`: `old`'s top layer is one of `new`'s, and a store only grows.
pub fn grown(old: &[Layer], new: &[Layer]) -> bool {
    old.last().is_some_and(|top| {
        new.get(old.len() - 1)
            .is_some_and(|l| l.serial == top.serial)
    })
}

/// How much of what was made under the lineage `old` keeps its meaning under
/// `new`: that of the layers the two share from the bottom. An id in a cache
/// that reaches past it ([`Id::reach`]) names something else.
///
/// A store only grows. So when `old`'s top layer is in `new`, everything
/// made under `old` is still there, whatever was added since, and all of
/// that layer as `new` sees it is kept. A shared layer below `old`'s top
/// may have grown after the layers above it were let go, so only what
/// `old` saw of it is kept.
pub fn kept(old: &[Layer], new: &[Layer]) -> Counts {
    let mut cut = Counts::default();
    for (i, (a, b)) in old.iter().zip(new).enumerate() {
        if a.serial != b.serial {
            break;
        }
        if i + 1 == old.len() {
            return b.counts;
        }
        if a.counts != b.counts {
            return a.counts.min(b.counts);
        }
        cut = b.counts;
    }
    cut
}

/// Whether everything made under the lineage `old` keeps its meaning under
/// `new`.
pub fn keeps_all(old: &[Layer], new: &[Layer]) -> bool {
    let kept = kept(old, new);
    old.last().is_none_or(|top| top.counts.within(kept))
}

static NEXT_SERIAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

fn next_serial() -> u64 {
    NEXT_SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

/// What a store holds once each, numbered in the order it came: its names,
/// or its lists. The first has the number that the caller gives as `base`.
struct Interned<T: ?Sized> {
    all: Vec<Box<T>>,
    /// The number of each, by its hash.
    index: HashTable<u32>,
}

impl<T: ?Sized> Default for Interned<T> {
    fn default() -> Self {
        Interned {
            all: Vec::new(),
            index: HashTable::new(),
        }
    }
}

impl<T: ?Sized> Clone for Interned<T>
where
    Box<T>: Clone,
{
    fn clone(&self) -> Self {
        Interned {
            all: self.all.clone(),
            index: self.index.clone(),
        }
    }
}

impl<T: ?Sized + Hash + Eq> Interned<T> {
    fn hash(x: &T) -> u64 {
        let mut hasher = FxHasher::default();
        x.hash(&mut hasher);
        hasher.finish()
    }
    /// Makes room for `n` more.
    fn reserve(&mut self, n: usize) {
        self.all.reserve(n);
        // it is empty, so nothing is hashed again
        self.index = HashTable::with_capacity(n);
    }
    /// The number of `x`, whose hash is `hash`.
    fn find(&self, base: u32, hash: u64, x: &T) -> Option<u32> {
        let is = |&i: &u32| *self.all[(i - base) as usize] == *x;
        self.index.find(hash, is).copied()
    }
    /// Adds `x`, which is not among them, and gives its number.
    fn add(&mut self, base: u32, hash: u64, x: Box<T>) -> u32 {
        let i = base + u32::try_from(self.all.len()).expect("fewer than numbers");
        self.all.push(x);
        let all = &self.all;
        (self.index).insert_unique(hash, i, |&i| Self::hash(&all[(i - base) as usize]));
        i
    }
}

/// The nodes that a store adds: their words, and their ids by what they are.
/// The first is at the place that the caller gives as `base`.
#[derive(Clone)]
struct Nodes {
    words: Vec<u32>,
    /// Empty of a value only in a store just read from a file, until it is
    /// first asked for ([`Store::index`]).
    index: OnceLock<HashTable<u32>>,
    /// How many nodes the file that the store was read from held.
    read: usize,
}

impl Default for Nodes {
    fn default() -> Self {
        Nodes {
            words: Vec::new(),
            index: OnceLock::from(HashTable::new()),
            read: 0,
        }
    }
}

impl Nodes {
    /// The words from the node at `place` on.
    #[inline]
    fn from(&self, base: u32, place: u32) -> &[u32] {
        &self.words[2 * (place - base) as usize..]
    }
    /// Adds the node of `id`, whose hash is `hash` and which is not among
    /// them.
    fn note(&mut self, base: u32, id: Id, hash: u64) {
        self.index(base);
        let index = self.index.get_mut().expect("just made");
        Self::insert(&self.words, index, base, id, hash);
    }
    fn insert(words: &[u32], index: &mut HashTable<u32>, base: u32, id: Id, hash: u64) {
        let hash_at = |&id: &u32| {
            let at = 2 * (Id(id).payload() - base) as usize;
            Node::first(&words[at..])
                .expect("a node of the store")
                .hash()
        };
        index.insert_unique(hash, id.0, hash_at);
    }
    /// The id of the term that `node` is, whose hash is `hash`.
    fn find(&self, base: u32, hash: u64, node: Node<'_>) -> Option<u32> {
        self.find_in(self.index(base), base, hash, node)
    }
    fn find_in(&self, index: &HashTable<u32>, base: u32, hash: u64, node: Node<'_>) -> Option<u32> {
        let is = |&id: &u32| node.is(self.from(base, Id(id).payload()));
        index.find(hash, is).copied()
    }
    /// The ids by what they are. For the nodes of a file they are entered
    /// here, once, by whoever asks first. Of two that are the same term the
    /// second is left out, which [`Store::index`] reports.
    fn index(&self, base: u32) -> &HashTable<u32> {
        self.index.get_or_init(|| {
            let mut index = HashTable::with_capacity(self.read);
            let mut at = 0;
            while at < self.words.len() {
                let node = Node::first(&self.words[at..]).expect("a node of the store");
                let hash = node.hash();
                if self.find_in(&index, base, hash, node).is_none() {
                    let id = Id::new(node.tag() & tag::KIND, base + at as u32 / 2);
                    Self::insert(&self.words, &mut index, base, id, hash);
                }
                at += node.len();
            }
            index
        })
    }
}

/// What a store sits over: stores sealed in memory, such as a library's, a
/// program's and one declaration's, each over all before it.
#[derive(Clone, Default)]
struct Below {
    sealed: Vec<Arc<Store>>,
    /// How much these hold.
    counts: Counts,
}

impl Below {
    /// The store that has the `i`th of the things that `of` counts, which
    /// is one of these.
    #[inline]
    fn with(&self, i: u32, of: impl Fn(&Counts) -> u32) -> &Store {
        let mut stores = self.sealed.iter().rev();
        (stores.find(|s| i >= of(&s.below.counts))).expect("an id of this store")
    }
    #[inline]
    fn words(&self, place: u32) -> &[u32] {
        let store = self.with(place, |counts| counts.places);
        store.nodes.from(store.below.counts.places, place)
    }
    fn node(&self, id: Id) -> Node<'_> {
        Node::first(self.words(id.payload())).expect("an id of this store")
    }

    /// The node `node`, which reaches as far as `reach` says. It is not
    /// under its parts, so it is looked for only where they all are.
    fn find_node(&self, hash: u64, node: Node<'_>, reach: Counts) -> Option<u32> {
        let mut counts = self.counts;
        for s in self.sealed.iter().rev() {
            if !reach.within(counts) {
                return None;
            }
            counts = s.below.counts;
            if let Some(id) = s.nodes.find(counts.places, hash, node) {
                return Some(id);
            }
        }
        None
    }
}

/// What [`Store::copy`] has copied from one store into another: how much
/// the two share, and what each copied node, name and list became.
pub struct Copying {
    shared: Counts,
    nodes: HashMap<Id, Id>,
    names: HashMap<Sym, Sym>,
    lists: HashMap<List, List>,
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

/// A store: what the stores under it hold, and what it adds.
pub struct Store {
    /// Which store this is ([`Layer`]).
    serial: u64,
    below: Below,
    /// The layers that this one took in when it was sealed ([`Store::seal`]).
    merged: Vec<Layer>,
    nodes: Nodes,
    names: Interned<str>,
    lists: Interned<[u32]>,
    /// The empty list, the one most often asked for, where the store or one
    /// under it has it.
    empty: Option<List>,
    /// The single ordinary universe argument, used by equality and lists.
    ordinary: Option<List>,
}

impl Default for Store {
    fn default() -> Store {
        Store {
            serial: next_serial(),
            below: Below::default(),
            merged: vec![],
            nodes: Nodes::default(),
            names: Interned::default(),
            lists: Interned::default(),
            empty: None,
            ordinary: None,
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
        self.layers().collect()
    }

    /// [`Self::lineage`], read one by one.
    pub fn layers(&self) -> impl Iterator<Item = Layer> + '_ {
        let sealed = self.below.sealed.iter().map(|s| &**s);
        let own = |s: &Store| Layer {
            serial: s.serial,
            counts: s.counts(),
        };
        (sealed.chain([self])).flat_map(move |s| s.merged.iter().copied().chain([own(s)]))
    }

    /// Brings `lineage` up to this store as it is, where it is this store's
    /// own from before it grew: everything made under it keeps its meaning.
    /// Leaves another store's as it is, and says so with `false`.
    pub fn catch_up(&self, lineage: &mut [Layer]) -> bool {
        match lineage.last_mut() {
            // the layers under a store stay as they are
            Some(own) if own.serial == self.serial => {
                own.counts = self.counts();
                true
            }
            _ => false,
        }
    }

    /// An empty store over `base`, sealed: what `base` holds keeps its
    /// ids, and what this store adds is numbered after them.
    pub fn over_sealed(base: Arc<Store>) -> Store {
        let mut below = base.below.clone();
        below.counts = base.counts();
        let empty = base.empty;
        let ordinary = base.ordinary;
        below.sealed.push(base);
        Store {
            below,
            empty,
            ordinary,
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
        self.nodes.words.len() / 2 + self.names.all.len() + self.lists.all.len()
    }

    /// A copy of a sealed layer, over the same ones.
    fn copied(&self) -> Store {
        Store {
            serial: self.serial,
            below: self.below.clone(),
            merged: self.merged.clone(),
            nodes: self.nodes.clone(),
            names: self.names.clone(),
            lists: self.lists.clone(),
            empty: self.empty,
            ordinary: self.ordinary,
        }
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

    /// Adds what `over`, a store that was over this one, adds to it.
    fn append(&mut self, over: Store) {
        let base = self.below.counts;
        self.nodes.words.extend_from_slice(&over.nodes.words);
        over.nodes.index(over.below.counts.places);
        let ids = over.nodes.index.into_inner().expect("just made");
        for id in ids.into_iter().map(Id) {
            let node = Node::first(self.nodes.from(base.places, id.payload()));
            let hash = node.expect("a node of `over`").hash();
            self.nodes.note(base.places, id, hash);
        }
        for name in over.names.all {
            let hash = Interned::hash(&*name);
            self.names.add(base.names, hash, name);
        }
        for list in over.lists.all {
            let hash = Interned::hash(&*list);
            self.lists.add(base.lists, hash, list);
        }
        self.empty = self.empty.or(over.empty);
        self.ordinary = self.ordinary.or(over.ordinary);
    }

    /// How much it holds, with what is below it.
    #[inline]
    pub fn counts(&self) -> Counts {
        let Counts {
            places,
            names,
            lists,
        } = self.below.counts;
        Counts {
            places: places + (self.nodes.words.len() / 2) as u32,
            names: names + self.names.all.len() as u32,
            lists: lists + self.lists.all.len() as u32,
        }
    }

    /// How many nodes the store holds, those below it included.
    pub fn len(&self) -> usize {
        let sealed = self.below.sealed.iter().map(|s| &**s);
        (sealed.chain([self]))
            .map(|s| s.nodes.index(s.below.counts.places).len())
            .sum()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The interned name `s`.
    pub fn sym(&mut self, s: &str) -> Sym {
        let hash = Interned::hash(s);
        let base = self.below.counts.names;
        if let Some(i) = self.names.find(base, hash, s) {
            return Sym(i);
        }
        for store in self.below.sealed.iter().rev() {
            if let Some(i) = store.names.find(store.below.counts.names, hash, s) {
                return Sym(i);
            }
        }
        let i = self.names.add(base, hash, s.into());
        // so that it fits in a numeral's id and in a variable's
        assert!(i < Numeral::SMALL, "fewer names than fit in an id");
        Sym(i)
    }

    pub fn name(&self, s: Sym) -> &str {
        let store = match s.0 >= self.below.counts.names {
            true => self,
            false => self.below.with(s.0, |counts| counts.names),
        };
        &store.names.all[(s.0 - store.below.counts.names) as usize]
    }

    /// The interned list `items`.
    #[inline]
    pub fn list(&mut self, items: &[u32]) -> List {
        match items {
            [] => self.empty,
            [1] => self.ordinary,
            _ => None,
        }
        .unwrap_or_else(|| self.any_list(items))
    }
    fn any_list(&mut self, items: &[u32]) -> List {
        let hash = Interned::hash(items);
        let base = self.below.counts.lists;
        if let Some(i) = self.lists.find(base, hash, items) {
            return List(i);
        }
        for store in self.below.sealed.iter().rev() {
            if let Some(i) = store.lists.find(store.below.counts.lists, hash, items) {
                return List(i);
            }
        }
        let list = List(self.lists.add(base, hash, items.into()));
        match items {
            [] => self.empty = Some(list),
            [1] => self.ordinary = Some(list),
            _ => {}
        }
        list
    }

    pub fn items(&self, l: List) -> &[u32] {
        let store = match l.0 >= self.below.counts.lists {
            true => self,
            false => self.below.with(l.0, |counts| counts.lists),
        };
        &store.lists.all[(l.0 - store.below.counts.lists) as usize]
    }

    /// The words from the node of `id` on.
    #[inline]
    fn words(&self, id: Id) -> &[u32] {
        debug_assert!(!id.is_leaf(), "a leaf has no node");
        let (base, place) = (self.below.counts.places, id.payload());
        if place >= base {
            self.nodes.from(base, place)
        } else {
            self.below.words(place)
        }
    }
    /// The node of `id`, which is not a leaf.
    #[inline]
    fn node(&self, id: Id) -> Node<'_> {
        Node::first(self.words(id)).expect("an id of this store")
    }

    /// The id of the term whose head is `v`.
    ///
    /// # Panics
    /// When a part of `v` is not in the store: ids are only ever made by
    /// the store they are used with. When the number of a universe or a
    /// bound variable is not below [`PAYLOADS`].
    pub fn mk(&mut self, v: View) -> Id {
        match v {
            View::Sort { level } => self.sort(level),
            View::Bound { index } => self.bound(index),
            View::Constant { name, levels } => self.constant_at(name, levels),
            View::App { r#fn, args } => {
                let args = self.args(args);
                self.call(r#fn, &args)
            }
            View::Lam { domain, body } => self.lam(domain, body),
            View::Pi { domain, body } => self.pi(domain, body),
            View::LetE {
                r#type,
                value,
                body,
            } => self.let_e(r#type, value, body),
            View::Nat { value } => self.leaf(Id::new(tag::NAT, value.0)),
            View::Local {
                level,
                r#type,
                value: None,
            } => self.mk_node(tag::LOCAL, &[level, r#type.0]),
            View::Local {
                level,
                r#type,
                value: Some(value),
            } => self.mk_node(tag::LOCAL_LET, &[level, r#type.0, value.0]),
        }
    }

    /// The leaf `id`, whose names and lists are looked for in the store.
    fn leaf(&self, id: Id) -> Id {
        assert!(
            id.reach().within(self.counts()),
            "a name or a list from another store"
        );
        id
    }
    /// A leaf that is a number.
    fn number(kind: u32, n: u32) -> Id {
        assert!(n < PAYLOADS, "a number that fits in an id: {n}");
        Id::new(kind, n)
    }

    /// The call of `f` with `args`. A function that is a call itself is
    /// given them after its own, so `f(a)(b)` and `f(a, b)` are one term.
    pub fn call(&mut self, f: Id, args: &[Id]) -> Id {
        if args.is_empty() {
            return f;
        }
        let start = self.nodes.words.len();
        let (own, base) = (&mut self.nodes.words, self.below.counts.places);
        // the function's own node, read again below where it is a call
        let first = match (f.kind() == tag::APP, f.payload().checked_sub(base)) {
            (false, _) => 0,
            (true, Some(at)) => Node::first(&own[2 * at as usize..])
                .expect("an id of this store")
                .operands()
                .len(),
            (true, None) => self.below.node(f).operands().len(),
        };
        let count = first.max(1) - 1 + args.len();
        own.push(node::call(count));
        if count >= node::MANY as usize {
            own.push(u32::try_from(count).expect("fewer arguments than numbers"));
        }
        match f.payload().checked_sub(base) {
            _ if first == 0 => own.push(f.0),
            Some(at) => {
                let from = 2 * at as usize + 1 + usize::from(first > node::MANY as usize);
                own.extend_from_within(from..from + first);
            }
            None => own.extend_from_slice(self.below.node(f).operands()),
        }
        own.extend(args.iter().map(|a| a.0));
        self.finish(start)
    }

    /// The function and the arguments of `id`, if it is a call.
    #[inline]
    pub fn called(&self, id: Id) -> Option<(Id, Args)> {
        if id.kind() != tag::APP {
            return None;
        }
        let words = self.words(id);
        let (f, len) = match node::few(words[0]) {
            Some(len) => (words[1], len),
            None => (words[2], words[1]),
        };
        Some((Id(f), Args { call: id, len }))
    }

    /// The arguments `args`, the first one first.
    #[inline]
    pub fn args(&self, args: Args) -> Ids {
        self.args_as(args, |id| id)
    }
    /// [`Self::args`], each made into a `T`.
    #[inline]
    pub fn args_as<T: Copy>(&self, args: Args, make: impl Fn(Id) -> T) -> Few<T> {
        let mut args = self.args_in_place(args);
        let len = args.len();
        let mut few = [make(Id(0)); FEW];
        if len > FEW {
            return args.map(make).collect();
        }
        for (place, id) in few.iter_mut().zip(&mut args) {
            *place = make(id);
        }
        Few::from_buf_and_len(few, len)
    }
    /// [`Self::args`], read one by one.
    #[inline]
    pub fn args_in_place(&self, args: Args) -> impl ExactSizeIterator<Item = Id> + '_ {
        let words = self.words(args.call);
        // the first word, then the number where it is its own, the function
        let from = 2 + usize::from(args.len >= node::MANY);
        words[from..from + args.len()].iter().map(|&a| Id(a))
    }

    /// The function that `id` calls and its arguments, or `id` itself and
    /// none.
    pub fn spine(&self, id: Id) -> (Id, Ids) {
        match self.called(id) {
            Some((f, args)) => (f, self.args(args)),
            None => (id, Ids::new()),
        }
    }

    /// The id of the node of `tag` with these operands ([`tag`] says what
    /// they are). Their kinds and the sorts of what they name are checked
    /// only in debug builds, since the typed views of Core and the kernel
    /// make only nodes of the right ones. A constant and a call have
    /// functions of their own, which pick their form.
    ///
    /// # Panics
    /// When an operand is not in the store.
    pub fn mk_node(&mut self, tag: u32, operands: &[u32]) -> Id {
        debug_assert!(self.sorted(tag, operands), "an operand of the wrong sort");
        assert!(
            tag != tag::CASES || !self.items(List(operands[2])).is_empty(),
            "a match without cases"
        );
        let start = self.nodes.words.len();
        self.nodes.words.push(tag);
        self.nodes.words.extend_from_slice(operands);
        self.finish(start)
    }

    /// Whether `operands` are what a node of `tag` has.
    fn sorted(&self, tag: u32, operands: &[u32]) -> bool {
        let is = |&id: &u32, of: Sort| self.sort_of(Id(id)) == of;
        node::operands(tag).is_some_and(|kinds| {
            kinds.len() == operands.len()
                && kinds.iter().zip(operands).all(|(k, o)| match k {
                    Op::Id(of) => is(o, *of),
                    Op::Ids(of) => self.items(List(*o)).iter().all(|id| is(id, *of)),
                    Op::Bool => *o <= 1,
                    Op::Num | Op::Sym | Op::List => true,
                })
        })
    }

    /// The id of the node written from `start` on, which nothing is noted of
    /// yet. It is taken back if the store has it already.
    fn finish(&mut self, start: usize) -> Id {
        let base = self.below.counts.places;
        self.nodes.index(base);
        let Nodes { words, index, .. } = &mut self.nodes;
        let index = index.get_mut().expect("just made");
        if words.len() % 2 == 1 {
            words.push(0);
        }
        let place = base + (start / 2) as u32;
        assert!(place < PAYLOADS, "fewer nodes than fit in an id");
        let node = Node::first(&words[start..]).expect("a node just written");
        let (hash, reach) = (node.hash(), node.reach());
        let known = reach.within(Counts {
            places: place,
            names: self.below.counts.names + self.names.all.len() as u32,
            lists: self.below.counts.lists + self.lists.all.len() as u32,
        });
        if !known {
            words.truncate(start);
            panic!("a part of a term from another store");
        }
        let id = Id::new(node.tag() & tag::KIND, place);
        let at = |&id: &u32| &words[2 * (Id(id).payload() - base) as usize..];
        let found = self.below.find_node(hash, node, reach).or_else(|| {
            let hash_at = |id: &u32| Node::first(at(id)).expect("a node of the store").hash();
            match index.entry(hash, |id| node.is(at(id)), hash_at) {
                Entry::Occupied(known) => Some(*known.get()),
                Entry::Vacant(slot) => {
                    slot.insert(id.0);
                    None
                }
            }
        });
        if let Some(found) = found {
            words.truncate(start);
            return Id(found);
        }
        let node = Node::first(&self.nodes.words[start..]).expect("the node");
        let holds = node.holds(|id| self.info(id), |l| self.items(List(l)));
        self.nodes.words[start] = node::head(self.nodes.words[start], holds);
        id
    }

    /// The head of kernel term `id`.
    ///
    /// # Panics
    /// When `id` is a Core node: the kernel is only given its own terms.
    #[inline]
    pub fn view(&self, id: Id) -> View {
        self.kernel_view(id).expect("a kernel term")
    }

    /// The head of `id` if it is of a kind that the kernel has.
    #[inline]
    pub fn kernel_view(&self, id: Id) -> Option<View> {
        let rest = id.payload();
        Some(match id.kind() {
            tag::SORT => View::Sort { level: rest },
            tag::BOUND => View::Bound { index: rest },
            tag::CONSTANT => View::Constant {
                name: Sym(rest / node::NEAR_LISTS),
                levels: List(rest % node::NEAR_LISTS),
            },
            tag::NAT => View::Nat {
                value: Numeral(rest),
            },
            tag::APP => {
                let (r#fn, args) = self.called(id)?;
                View::App { r#fn, args }
            }
            tag::LAM => {
                let words = self.words(id);
                View::Lam {
                    domain: Id(words[1]),
                    body: Id(words[2]),
                }
            }
            tag::PI => {
                let words = self.words(id);
                View::Pi {
                    domain: Id(words[1]),
                    body: Id(words[2]),
                }
            }
            tag::LET_E => {
                let words = self.words(id);
                View::LetE {
                    r#type: Id(words[1]),
                    value: Id(words[2]),
                    body: Id(words[3]),
                }
            }
            tag::LOCAL => {
                let node = self.node(id);
                let operands = node.operands();
                View::Local {
                    level: operands[0],
                    r#type: Id(operands[1]),
                    value: (node.tag() == tag::LOCAL_LET).then(|| Id(operands[2])),
                }
            }
            tag::FAR_CONSTANT => {
                let words = self.words(id);
                View::Constant {
                    name: Sym(words[1]),
                    levels: List(words[2]),
                }
            }
            _ => return None,
        })
    }

    /// The tag and the operands of `id`. `None` for a leaf, which has none.
    #[inline]
    pub fn form(&self, id: Id) -> Option<(u32, &[u32])> {
        if id.is_leaf() {
            return None;
        }
        let node = self.node(id);
        Some((node.tag(), node.operands()))
    }

    /// Whether `id` is a term, a shape or a shape's part.
    pub fn sort_of(&self, id: Id) -> Sort {
        match id.kind() {
            tag::SHAPE => node::sort(self.node(id).tag()),
            _ => Sort::Term,
        }
    }

    /// The term, shape or part, as `sort` says, that `id` names in this
    /// store, for a number that may not be an id, such as one from a file.
    pub fn find(&self, id: u32, sort: Sort) -> Option<Id> {
        let id = Id(id);
        let Some(place) = id.place() else {
            return (sort == Sort::Term && self.has_leaf(id)).then_some(id);
        };
        if !id.reach().within(self.counts()) {
            return None;
        }
        let store = match place >= self.below.counts.places {
            true => self,
            false => self.below.with(place, |counts| counts.places),
        };
        // a place inside a node may look like the start of one, and no such
        // is in the index
        let base = store.below.counts.places;
        let node = Node::first(store.nodes.from(base, place))?;
        let found = store.nodes.find(base, node.hash(), node) == Some(id.0);
        (found && node::sort(node.tag()) == sort).then_some(id)
    }

    /// Whether the leaf `id` is a term of this store, in its one form.
    fn has_leaf(&self, id: Id) -> bool {
        id.kind() <= tag::HOLE
            && id.reach().within(self.counts())
            && match self.kernel_view(id) {
                Some(View::Sort { level }) if level >= levels::OPEN => {
                    self.level_parts(level).is_some()
                }
                Some(View::Constant { levels, .. }) => self.valid_levels(levels),
                _ => true,
            }
            && match Numeral(id.payload()).digits() {
                Digits::Sym(s) if id.kind() == tag::NAT => {
                    let digits = self.name(s);
                    is_numeral(digits) && Numeral::small(digits).is_none()
                }
                _ => true,
            }
    }

    /// What the term `id` holds.
    #[inline]
    pub fn info(&self, id: Id) -> Info {
        match id.is_leaf() {
            true => Info::of_leaf(id),
            false => node::info(self.words(id)[0]),
        }
    }

    pub fn sort(&self, level: u32) -> Id {
        Self::number(tag::SORT, level)
    }
    pub fn bound(&self, index: u32) -> Id {
        Self::number(tag::BOUND, index)
    }
    /// The Core variable named `x`.
    pub fn var(&self, x: Sym) -> Id {
        self.leaf(Self::number(tag::VAR, x.0))
    }
    /// The hole numbered `n`.
    pub fn hole(&self, n: u32) -> Id {
        Self::number(tag::HOLE, n)
    }
    pub fn constant(&mut self, name: &str, levels: &[u32]) -> Id {
        let (name, levels) = (self.sym(name), self.list(levels));
        self.constant_at(name, levels)
    }
    /// The constant `name` at the levels `levels`: in its id where both fit.
    pub fn constant_at(&mut self, name: Sym, levels: List) -> Id {
        match near(name, levels) {
            Some(id) => self.leaf(id),
            None => self.mk_node(tag::FAR_CONSTANT, &[name.0, levels.0]),
        }
    }
    pub fn app(&mut self, r#fn: Id, arg: Id) -> Id {
        self.call(r#fn, &[arg])
    }
    pub fn lam(&mut self, domain: Id, body: Id) -> Id {
        self.mk_node(tag::LAM, &[domain.0, body.0])
    }
    pub fn pi(&mut self, domain: Id, body: Id) -> Id {
        self.mk_node(tag::PI, &[domain.0, body.0])
    }
    pub fn let_e(&mut self, r#type: Id, value: Id, body: Id) -> Id {
        self.mk_node(tag::LET_E, &[r#type.0, value.0, body.0])
    }
    /// The numeral `digits`, decimal digits as written.
    pub fn nat(&mut self, digits: &str) -> Id {
        let value = self.numeral(digits);
        self.mk(View::Nat { value })
    }
    /// [`Self::nat`], alone.
    pub fn numeral(&mut self, digits: &str) -> Numeral {
        assert!(is_numeral(digits), "a numeral as stored: {digits:?}");
        Numeral::small(digits).unwrap_or_else(|| Numeral(2 * self.sym(digits).0 + 1))
    }
    /// The digits of `n`, as written.
    pub fn digits(&self, n: Numeral) -> Cow<'_, str> {
        match n.digits() {
            Digits::Number(n) => n.to_string().into(),
            Digits::Sym(s) => self.name(s).into(),
        }
    }

    /// The term `id` with each child `c` replaced by `f(self, c, under)`,
    /// left to right, `under` the binders of `id` itself that `c` is under:
    /// one for the body of a `lam`, `pi` or `let`, and for a field of a
    /// record's shape one for each field before it.
    pub fn map_children(&mut self, id: Id, f: &mut dyn FnMut(&mut Store, Id, u32) -> Id) -> Id {
        if let Some((function, args)) = self.called(id) {
            let args = self.args(args);
            let to = f(self, function, 0);
            let new: Ids = args.iter().map(|&a| f(self, a, 0)).collect();
            if to == function && new == args {
                return id;
            }
            return self.call(to, &new);
        }
        let Some((tag, operands)) = self.form(id) else {
            return id;
        };
        let mut operands = Few::from_slice(operands);
        let mut same = true;
        for (i, op) in (0..).zip(node::operands(tag).expect("a stored node")) {
            let new = match op {
                Op::Id(_) => f(self, Id(operands[i]), node::binds(tag, i, 0)).0,
                Op::Ids(_) => {
                    let mut items = Few::from_slice(self.items(List(operands[i])));
                    for (j, c) in (0..).zip(&mut items) {
                        *c = f(self, Id(*c), node::binds(tag, i, j)).0;
                    }
                    self.list(&items).0
                }
                _ => continue,
            };
            same &= new == operands[i];
            operands[i] = new;
        }
        match same {
            true => id,
            false => self.mk_node(tag, &operands),
        }
    }

    /// The term `id` rewritten bottom up: `leaf` is asked first of each
    /// term, and gives its replacement or `None` to rebuild the term from
    /// its rewritten parts. A term whose [`Info`] `keep` accepts is kept as
    /// it is, without a look inside. Each is rewritten once: `memo`
    /// holds what each became, and may be kept across calls that rewrite
    /// alike. Binders are not seen: `leaf` replaces by name or number, and
    /// what it gives is put in place as it is.
    pub fn rewrite(
        &mut self,
        id: Id,
        keep: &dyn Fn(Info) -> bool,
        leaf: &mut dyn FnMut(&mut Store, Id) -> Option<Id>,
        memo: &mut HashMap<Id, Id>,
    ) -> Id {
        if keep(self.info(id)) {
            return id;
        }
        if let Some(&r) = memo.get(&id) {
            return r;
        }
        let r = match leaf(self, id) {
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
        if id.reach().within(copy.shared) {
            return id;
        }
        if id.is_leaf() {
            return match (from.kernel_view(id), id.var()) {
                (Some(View::Sort { level }), _) => {
                    let u = self.copy_level(from, level);
                    self.sort(u)
                }
                (Some(View::Constant { name, levels }), _) => {
                    let name = self.copy_sym(from, name, copy);
                    let levels = self.copy_list(from, levels, copy);
                    self.constant_at(name, levels)
                }
                (Some(View::Nat { value }), _) => self.nat(&from.digits(value)),
                (_, Some(x)) => {
                    let x = self.copy_sym(from, x, copy);
                    self.var(x)
                }
                _ => unreachable!("a leaf that names nothing is the same everywhere"),
            };
        }
        if let Some(&r) = copy.nodes.get(&id) {
            return r;
        }
        let r = if let Some((function, args)) = from.called(id) {
            let function = self.copy(from, function, copy);
            let args: Ids = from
                .args_in_place(args)
                .map(|a| self.copy(from, a, copy))
                .collect();
            self.call(function, &args)
        } else {
            let (tag, operands) = from.form(id).expect("a node");
            let mut operands = Few::from_slice(operands);
            for (op, o) in node::operands(tag)
                .expect("a stored node")
                .iter()
                .zip(&mut operands)
            {
                *o = match op {
                    Op::Id(_) => self.copy(from, Id(*o), copy).0,
                    Op::Ids(_) => {
                        let items = from.items(List(*o)).iter();
                        let items: Few<u32> =
                            items.map(|&c| self.copy(from, Id(c), copy).0).collect();
                        self.list(&items).0
                    }
                    Op::List => self.copy_list(from, List(*o), copy).0,
                    Op::Sym => self.copy_sym(from, Sym(*o), copy).0,
                    Op::Num | Op::Bool => *o,
                };
            }
            match (tag, &operands[..]) {
                // it may fit in its id here
                (tag::FAR_CONSTANT, &[name, levels]) => self.constant_at(Sym(name), List(levels)),
                _ => self.mk_node(tag, &operands),
            }
        };
        copy.nodes.insert(id, r);
        r
    }

    /// The name `s` of `from`, as [`Store::copy`] gives it.
    pub fn copy_sym(&mut self, from: &Store, s: Sym, copy: &mut Copying) -> Sym {
        if s.0 < copy.shared.names {
            return s;
        }
        if let Some(&r) = copy.names.get(&s) {
            return r;
        }
        let r = self.sym(from.name(s));
        copy.names.insert(s, r);
        r
    }

    /// The list of numbers `l` of `from`, as [`Store::copy`] gives it.
    fn copy_level(&mut self, from: &Store, u: u32) -> u32 {
        if u < levels::OPEN {
            return u;
        }
        let l = self.list(from.level_parts(u).expect("a symbolic level"));
        assert!(l.0 < levels::OPEN);
        levels::OPEN + l.0
    }

    fn copy_list(&mut self, from: &Store, l: List, copy: &mut Copying) -> List {
        if l.0 < copy.shared.lists {
            return l;
        }
        if let Some(&r) = copy.lists.get(&l) {
            return r;
        }
        let words: Few<u32> = from
            .items(l)
            .iter()
            .map(|&u| self.copy_level(from, u))
            .collect();
        let r = self.list(&words);
        copy.lists.insert(l, r);
        r
    }

    /// Every node, each after its parts.
    pub fn nodes(&self) -> impl Iterator<Item = Id> + '_ {
        let sealed = self.below.sealed.iter().map(|s| &**s);
        sealed.chain([self]).flat_map(|s| {
            let mut at = 0;
            std::iter::from_fn(move || {
                let node = Node::first(&s.nodes.words[at..])?;
                let place = s.below.counts.places + (at / 2) as u32;
                at += node.len();
                Some(Id::new(node.tag() & tag::KIND, place))
            })
        })
    }

    /// Whether this store holds every node, name and list of `other` at
    /// the same ids: a store read from a file that was written over
    /// `other`, standing in for it.
    pub fn extends(&self, other: &Store) -> bool {
        let all = other.counts();
        all.within(self.counts())
            && (0..all.names).all(|i| self.name(Sym(i)) == other.name(Sym(i)))
            && (0..all.lists).all(|i| self.items(List(i)) == other.items(List(i)))
            && (other.nodes()).all(|id| other.node(id).is(self.words(id)))
    }

    /// Calls `f` on each child of `id`, left to right: the ids among its
    /// operands and in its lists of ids.
    pub fn children(&self, id: Id, f: &mut dyn FnMut(Id)) {
        self.children_under(id, &mut |c, _| f(c));
    }

    /// [`Self::children`], each with the binders of `id` itself that it is
    /// under, as in [`Self::map_children`].
    pub fn children_under(&self, id: Id, f: &mut dyn FnMut(Id, u32)) {
        if id.is_leaf() {
            return;
        }
        let node = self.node(id);
        let mut i = 0;
        node.each(|op, o| {
            match op {
                Op::Id(_) => f(Id(o), node::binds(node.tag(), i, 0)),
                Op::Ids(_) => (0..)
                    .zip(self.items(List(o)))
                    .for_each(|(j, &c)| f(Id(c), node::binds(node.tag(), i, j))),
                _ => {}
            }
            i += 1;
        });
    }

    /// Calls `f` on what each node of `id` names: a constant, a type or one
    /// of its members, but no variable and no numeral. Asks `enter` before
    /// it looks into a term, which can say no to one that it saw before.
    pub fn names_in(&self, id: Id, enter: &mut dyn FnMut(Id) -> bool, f: &mut dyn FnMut(&str)) {
        if !enter(id) {
            return;
        }
        if id.is_leaf() {
            if let Some(View::Constant { name, .. }) = self.kernel_view(id) {
                f(self.name(name));
            }
            return;
        }
        self.node(id).each(|op, o| match op {
            Op::Id(_) => self.names_in(Id(o), enter, f),
            Op::Ids(_) => {
                for &c in self.items(List(o)) {
                    self.names_in(Id(c), enter, f);
                }
            }
            Op::Sym => f(self.name(Sym(o))),
            _ => {}
        });
    }
}
