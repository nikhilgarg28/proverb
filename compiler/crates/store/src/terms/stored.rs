//! A store in a file, and back.
//!
//! ```text
//! how many names, name bytes, lists, list items and node words
//! where each name ends among the name bytes
//! the name bytes
//! where each list ends among the list items
//! the list items
//! the words of the nodes ([`super::node`]), without what each holds
//! ```
//!
//! Each number is a word of 32 bits, little-endian. Each line starts at a
//! multiple of 16 bytes, after zeros.
//!
//! The reader checks all of it, and looks up each thing to find that it is
//! not there twice ([`Store::index`] does that for the nodes). So whatever it accepts is what writing the store it gives
//! writes again. It works out what each node holds, which nothing in the file
//! has a say in.

use super::node::{self, Node, Op};
use super::{Counts, Id, Info, Interned, List, Numeral, Sort, Store, Sym, near, tag};
use std::sync::OnceLock;

/// Where each line starts.
const ALIGN: usize = 16;
/// How many numbers are in the first.
const SIZES: usize = 6;
const VERSION: usize = 2;

/// The lines of a file, read one after the other.
struct Lines<'a> {
    file: &'a [u8],
    at: usize,
}

impl<'a> Lines<'a> {
    /// The next `len` bytes, and the zeros after them.
    fn bytes(&mut self, len: usize) -> Result<&'a [u8], String> {
        let end = self.at.checked_add(len);
        let next = end.and_then(|end| end.checked_next_multiple_of(ALIGN));
        let (Some(end), Some(next)) = (end, next) else {
            return Err("the store's sizes are out of range".into());
        };
        let line = (self.file.get(self.at..end)).ok_or("the store is cut short")?;
        let zeros = (self.file.get(end..next)).ok_or("the store is cut short")?;
        if zeros.iter().any(|&b| b != 0) {
            return Err("the store's padding is not zero".into());
        }
        self.at = next;
        Ok(line)
    }
    /// The next `len` words.
    fn words(&mut self, len: usize) -> Result<Vec<u32>, String> {
        let len = (len.checked_mul(4)).ok_or("the store's sizes are out of range")?;
        let (words, _) = self.bytes(len)?.as_chunks();
        Ok(words.iter().map(|w| u32::from_le_bytes(*w)).collect())
    }
}

/// The parts of `all` that end at each of `ends`, one after the other.
fn parts<'a, T>(all: &'a [T], ends: &[u32]) -> Option<Vec<&'a [T]>> {
    let mut from = 0;
    let parts = ends.iter().map(|&end| {
        let part = all.get(from..end as usize)?;
        from = end as usize;
        Some(part)
    });
    let parts: Option<Vec<&[T]>> = parts.collect();
    parts.filter(|_| from == all.len())
}

/// `all`, each once.
fn interned<T: ?Sized + std::hash::Hash + Eq>(
    all: impl ExactSizeIterator<Item = Box<T>>,
) -> Result<Interned<T>, String> {
    let mut out = Interned::<T>::default();
    out.reserve(all.len());
    for x in all {
        let hash = Interned::hash(&*x);
        if out.find(0, hash, &*x).is_some() {
            return Err("the store holds a name or a list twice".into());
        }
        out.add(0, hash, x);
    }
    Ok(out)
}

impl Store {
    /// The store in the file `file`, which [`Self::write`] writes, or why it
    /// is refused.
    pub fn read(file: &[u8]) -> Result<Store, String> {
        let store = Store::read_unindexed(file)?;
        store.index()?;
        Ok(store)
    }

    /// [`Self::read`] without the table that finds a node by what it is, so
    /// that another thread can make it while this one reads terms by their
    /// ids. Whoever first looks a node up makes it, or waits for it. The file
    /// is not accepted until [`Self::index`] has said so too.
    pub fn read_unindexed(file: &[u8]) -> Result<Store, String> {
        let mut lines = Lines { file, at: 0 };
        let sizes = lines.words(SIZES)?;
        let [names, name_bytes, lists, items, words, version] = sizes[..] else {
            unreachable!("as many as were read");
        };
        if version as usize != VERSION {
            return Err("unsupported term store version".into());
        }
        if names > Numeral::SMALL || words % 2 != 0 || words / 2 > node::PAYLOADS {
            return Err("the store's sizes are out of range".into());
        }
        let ends = lines.words(names as usize)?;
        let name_bytes = parts(lines.bytes(name_bytes as usize)?, &ends)
            .ok_or("the names are not the name bytes")?;
        let ends = lines.words(lists as usize)?;
        let items = lines.words(items as usize)?;
        let items = parts(&items, &ends).ok_or("the lists are not the list items")?;
        let words = lines.words(words as usize)?;
        if lines.at != file.len() {
            return Err("the store is longer than it says".into());
        }
        let names: Result<Vec<Box<str>>, _> = name_bytes
            .into_iter()
            .map(|name| std::str::from_utf8(name).map(Into::into))
            .collect();
        let names = names.map_err(|_| "a name is not UTF-8")?;
        let mut store = Store {
            names: interned(names.into_iter())?,
            lists: interned(items.into_iter().map(Into::into))?,
            ..Store::default()
        };
        let find = |us: &[u32]| store.lists.find(0, Interned::hash(us), us).map(List);
        store.empty = find(&[]);
        store.ordinary = find(&[1]);
        store.read_nodes(words)?;
        Ok(store)
    }

    /// Makes the table of the nodes of a store just read, if nothing has
    /// yet, and refuses a file that holds a term twice.
    pub fn index(&self) -> Result<(), String> {
        let index = self.nodes.index(self.below.counts.places);
        match index.len() < self.nodes.read {
            true => Err("the store holds a term twice".into()),
            false => Ok(()),
        }
    }

    /// Takes the nodes `words`, for a store that has only names and lists.
    fn read_nodes(&mut self, words: Vec<u32>) -> Result<(), String> {
        // whether a node starts at each place
        let mut starts = vec![false; words.len() / 2];
        self.nodes.words = words;
        self.nodes.index = OnceLock::new();
        let mut at = 0;
        while at < self.nodes.words.len() {
            let place = at / 2;
            let node = Node::first(&self.nodes.words[at..]);
            let node = node.ok_or("a node has an unknown tag or is cut short")?;
            self.check(node, place as u32, &starts)?;
            let len = node.len();
            let holds = node.holds(|id| self.info(id), |l| self.items(List(l)));
            self.nodes.words[at] = node::head(self.nodes.words[at], holds);
            starts[place] = true;
            self.nodes.read += 1;
            at += len;
        }
        Ok(())
    }

    /// Whether `node`, at `place`, is one that this store would make from the
    /// nodes before it, which start where `starts` says.
    fn check(&self, node: Node<'_>, place: u32, starts: &[bool]) -> Result<(), String> {
        let tag = node.tag();
        if node.info() != Info::default() || !node.padded() {
            return Err("a node's padding is not zero".into());
        }
        if tag & tag::KIND == tag::LOCAL {
            return Err("a variable in scope is in the file".into());
        }
        let is = |id: u32, sort: Sort| {
            let id = Id(id);
            match id.place() {
                None => sort == Sort::Term && self.has_leaf(id),
                Some(at) => {
                    at < place && starts[at as usize] && {
                        let tag = node::tag(self.nodes.words[2 * at as usize]);
                        tag & tag::KIND == id.kind() && node::sort(tag) == sort
                    }
                }
            }
        };
        let mut known = true;
        let Counts { names, lists, .. } = self.counts();
        node.each(|op, o| {
            known &= match op {
                Op::Num => true,
                Op::Bool => o <= 1,
                Op::Id(sort) => is(o, sort),
                Op::Sym => o < names,
                Op::List => o < lists && self.valid_levels(List(o)),
                Op::Ids(sort) => o < lists && self.items(List(o)).iter().all(|&id| is(id, sort)),
            };
        });
        if !known {
            return Err("a node's operand is out of range".into());
        }
        let operands = node.operands();
        let one_form = match tag {
            tag::FAR_CONSTANT => near(Sym(operands[0]), List(operands[1])).is_none(),
            // the last list has the type, then the cases
            tag::CASES => !self.items(List(operands[2])).is_empty(),
            _ if tag & tag::KIND == tag::APP => {
                let args = operands.len() - 1;
                args > 0 && tag == node::call(args) && Id(operands[0]).kind() != tag::APP
            }
            _ => true,
        };
        match one_form {
            true => Ok(()),
            false => Err("a node is not in the form that the store writes".into()),
        }
    }

    /// The store in a file, what is below it included. The same store gives
    /// the same bytes.
    pub fn write(&self) -> Vec<u8> {
        let stores: Vec<&Store> = self
            .below
            .sealed
            .iter()
            .map(|s| &**s)
            .chain([self])
            .collect();
        let names: Vec<&str> = (stores.iter())
            .flat_map(|s| s.names.all.iter().map(|name| &**name))
            .collect();
        let lists: Vec<&[u32]> = (stores.iter())
            .flat_map(|s| s.lists.all.iter().map(|list| &**list))
            .collect();
        let mut words = vec![];
        for id in self.nodes() {
            words.extend(self.node(id).words());
        }
        let items = lists.concat();
        let name_bytes = names.concat();
        let size = |n: usize| u32::try_from(n).expect("a store of less than 4 GiB");
        let ends = |lens: Vec<usize>| -> Vec<u32> {
            let ends = lens.into_iter().scan(0, |end, len| {
                *end += len;
                Some(size(*end))
            });
            ends.collect()
        };
        let mut out = vec![];
        let mut line = |bytes: &[u8]| {
            out.extend_from_slice(bytes);
            out.resize(out.len().next_multiple_of(ALIGN), 0);
        };
        let bytes =
            |words: &[u32]| -> Vec<u8> { words.iter().flat_map(|w| w.to_le_bytes()).collect() };
        let sizes: [usize; SIZES] = [
            names.len(),
            name_bytes.len(),
            lists.len(),
            items.len(),
            words.len(),
            VERSION,
        ];
        line(&bytes(&sizes.map(size)));
        line(&bytes(&ends(names.iter().map(|n| n.len()).collect())));
        line(name_bytes.as_bytes());
        line(&bytes(&ends(lists.iter().map(|l| l.len()).collect())));
        line(&bytes(&items));
        line(&bytes(&words));
        out
    }
}
