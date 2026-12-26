//! How a term is laid out: what its id says, and the words of a node.
//!
//! An id is a number of 32 bits. Its low four say what the term is (its
//! *kind*, the low four bits of a [`tag`]). A term of a kind below 8 is a
//! *leaf*: the other 28 bits are the whole term. Any other term is a *node*,
//! and they are its place: the nodes lie one after another in an array of
//! words of 32 bits, each at an even word, and a place counts pairs of words.
//!
//! ```text
//! word 0    tag (12 bits), then what the term holds (`Info`, 20 bits)
//! word 1    the first operand
//! ..        the others, then a zero if the number of words is odd
//! ```
//!
//! The operands of a call are its function and its arguments, and its tag
//! has their number: how many arguments it has, or 255 and then the number
//! is in word 1, before the operands. Any other tag says by itself what its
//! operands are ([`operands`]).

use super::{Counts, Id};

/// What a term, a shape or a shape's part is: the low 12 bits of a node's
/// first word. The low four are its kind, which its id has too.
///
/// Kernel terms are the kinds of [`kernel`]; Core terms add variables, holes
/// and the forms of `CORE`, and the snapshot shapes that Core terms name are
/// the forms of `SHAPE`.
pub mod tag {
    /// The bits of a tag that are its kind.
    pub const KIND: u32 = 0xf;
    /// What the next form of a kind adds to its tag.
    const FORM: u32 = KIND + 1;

    // Leaves: the rest of the id is the term.
    /// A universe: its level.
    pub const SORT: u32 = 0;
    /// A bound variable: how many binders out its own is.
    pub const BOUND: u32 = 1;
    /// A constant: its symbol (20 bits), and its list of levels (8 bits).
    pub const CONSTANT: u32 = 2;
    /// A numeral ([`super::super::Numeral`]).
    pub const NAT: u32 = 3;
    /// A Core variable: its symbol.
    pub const VAR: u32 = 4;
    /// A hole of the elaborator: its number.
    pub const HOLE: u32 = 5;

    // Nodes: the rest of the id is a place.
    /// The first kind that is a node.
    pub const NODES: u32 = 8;
    /// A constant whose symbol or list does not fit in an id.
    pub const FAR_CONSTANT: u32 = 8;
    /// A call: its form is how many arguments it has.
    pub const APP: u32 = 9;
    pub const LAM: u32 = 10;
    pub const PI: u32 = 11;
    pub const LET_E: u32 = 12;
    /// A variable in the scope of a judgement, without and with a value.
    /// It is never written to a file.
    pub const LOCAL: u32 = 13;
    pub const LOCAL_LET: u32 = LOCAL + FORM;
    const CORE: u32 = 14;
    pub const FIELD: u32 = CORE;
    pub const SET_FIELD: u32 = CORE + FORM;
    pub const RECORD: u32 = CORE + 2 * FORM;
    pub const VARIANT: u32 = CORE + 3 * FORM;
    pub const IS_BOOL: u32 = CORE + 4 * FORM;
    pub const SHAPE_TY: u32 = CORE + 5 * FORM;
    pub const CASES: u32 = CORE + 6 * FORM;
    pub const MODEL: u32 = CORE + 7 * FORM;
    pub const UNREPRESENTED: u32 = CORE + 8 * FORM;
    pub const NOW: u32 = CORE + 9 * FORM;
    /// Shapes, and a shape's named part.
    pub const SHAPE: u32 = 15;
    pub const SHAPE_SCALAR: u32 = SHAPE;
    pub const SHAPE_RECORD: u32 = SHAPE + FORM;
    pub const SHAPE_NAMED: u32 = SHAPE + 2 * FORM;
    pub const SHAPE_PART: u32 = SHAPE + 3 * FORM;
    pub const SHAPE_PROOF: u32 = SHAPE + 4 * FORM;

    /// Whether terms of this kind are of the kernel's own.
    pub fn kernel(kind: u32) -> bool {
        !matches!(kind, VAR | HOLE | CORE | SHAPE)
    }
}

/// The bits of a node's first word that are its tag.
const TAG: u32 = 0xfff;
/// How many bits of a tag say what kind it is.
pub(super) const KIND_BITS: u32 = 4;
/// How many bits a tag has.
const TAG_BITS: u32 = 12;
/// The form of a call whose number of arguments is in a word of its own.
pub(super) const MANY: u32 = 255;

/// What an id has beside its kind: numbers below this.
pub const PAYLOADS: u32 = 1 << (32 - KIND_BITS);
/// The symbols and the lists that fit in the id of a constant.
pub(super) const NEAR_SYMS: u32 = 1 << 20;
pub(super) const NEAR_LISTS: u32 = 1 << 8;

/// What a node is: a term, a shape, or a shape's named part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Term,
    Shape,
    Part,
}

/// The sort of a node of `tag`.
pub(super) fn sort(tag: u32) -> Sort {
    match tag {
        tag::SHAPE_PART => Sort::Part,
        _ if tag & tag::KIND == tag::SHAPE => Sort::Shape,
        _ => Sort::Term,
    }
}

/// What an operand of a node is.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Op {
    Num,
    /// 0 or 1.
    Bool,
    /// A term, shape or part made before this node.
    Id(Sort),
    Sym,
    /// A list of numbers.
    List,
    /// A list of terms, shapes or parts made before this node.
    Ids(Sort),
}

/// The binders of a node of `tag` that its operand `i` is under, the `j`th
/// of its list where the operand is one: the variable of a `lam`, `pi` or
/// `let` in its body, and the fields before it in a field of a record's
/// shape.
pub(super) fn binds(tag: u32, i: usize, j: u32) -> u32 {
    match (tag, i) {
        (tag::LAM | tag::PI, 1) | (tag::LET_E, 2) => 1,
        (tag::SHAPE_RECORD, 1) => j,
        _ => 0,
    }
}

/// What the operands of a node of `tag` are. `None` for a call, whose
/// operands are terms, and for a tag that no node has.
pub(super) fn operands(tag: u32) -> Option<&'static [Op]> {
    use Op::*;
    const T: Op = Id(Sort::Term);
    const S: Op = Id(Sort::Shape);
    Some(match tag {
        tag::FAR_CONSTANT => &[Sym, List],
        tag::LAM | tag::PI => &[T, T],
        tag::LET_E => &[T, T, T],
        tag::LOCAL => &[Num, T],
        tag::LOCAL_LET => &[Num, T, T],
        tag::FIELD => &[T, Sym],
        tag::SET_FIELD => &[T, Sym, T],
        tag::RECORD => &[S, Ids(Sort::Term)],
        tag::VARIANT => &[S, Sym, Ids(Sort::Term)],
        tag::IS_BOOL => &[T, Bool],
        tag::SHAPE_TY => &[S],
        // the list has the sort and the family, then the arms
        tag::CASES => &[S, T, Ids(Sort::Term)],
        tag::MODEL => &[T, T],
        tag::UNREPRESENTED => &[Sym],
        tag::NOW => &[Num, Sym],
        tag::SHAPE_SCALAR | tag::SHAPE_PROOF => &[T],
        tag::SHAPE_RECORD => &[Sym, Ids(Sort::Part)],
        tag::SHAPE_NAMED => &[Sym, Ids(Sort::Term)],
        tag::SHAPE_PART => &[Sym, S],
        _ => return None,
    })
}

/// A node as it lies in the words of a store.
#[derive(Clone, Copy)]
pub(super) struct Node<'a> {
    /// All of its words.
    words: &'a [u32],
    /// Where its operands start, and where they end.
    from: usize,
    to: usize,
}

impl<'a> Node<'a> {
    /// The node that `words` start with. `None` where they start with none:
    /// its tag is unknown, or they end before it does.
    #[inline]
    pub fn first(words: &'a [u32]) -> Option<Node<'a>> {
        let tag = words.first()? & TAG;
        let (from, len) = if tag & tag::KIND != tag::APP {
            (1, operands(tag)?.len())
        } else if tag >> KIND_BITS != MANY {
            (1, 1 + (tag >> KIND_BITS) as usize)
        } else {
            (2, 1 + *words.get(1)? as usize)
        };
        let to = from + len;
        Some(Node {
            words: words.get(..to.next_multiple_of(2))?,
            from,
            to,
        })
    }

    pub fn tag(self) -> u32 {
        self.words[0] & TAG
    }
    pub fn info(self) -> Info {
        info(self.words[0])
    }
    /// Its words, all but what it holds: they say which term it is.
    pub fn words(self) -> impl Iterator<Item = u32> + 'a {
        let (first, rest) = self.words.split_first().expect("a node has words");
        [first & TAG].into_iter().chain(rest.iter().copied())
    }
    /// How many words it takes.
    pub fn len(self) -> usize {
        self.words.len()
    }
    /// Whether the words after its operands are zero.
    pub fn padded(self) -> bool {
        self.words[self.to..].iter().all(|&w| w == 0)
    }
    pub fn operands(self) -> &'a [u32] {
        &self.words[self.from..self.to]
    }

    /// Calls `f` with each operand and what it is.
    #[inline]
    pub fn each(self, mut f: impl FnMut(Op, u32)) {
        match operands(self.tag()) {
            None => (self.operands().iter()).for_each(|&o| f(Op::Id(Sort::Term), o)),
            Some(kinds) => kinds
                .iter()
                .zip(self.operands())
                .for_each(|(k, &o)| f(*k, o)),
        }
    }

    /// How much of a store holds all that the node names.
    #[inline]
    pub fn reach(self) -> Counts {
        let mut reach = Counts::default();
        if self.tag() & tag::KIND == tag::APP {
            for &o in self.operands() {
                reach = reach.max(Id(o).reach());
            }
            return reach;
        }
        self.each(|op, o| {
            reach = reach.max(match op {
                Op::Id(_) => Id(o).reach(),
                Op::Sym => Counts {
                    names: o + 1,
                    ..Counts::default()
                },
                Op::List | Op::Ids(_) => Counts {
                    lists: o + 1,
                    ..Counts::default()
                },
                Op::Num | Op::Bool => Counts::default(),
            });
        });
        reach
    }

    /// Whether `other` is the same term: the same words, whatever is noted
    /// of what it holds.
    #[inline]
    pub fn is(self, other: &[u32]) -> bool {
        (other.first()).is_some_and(|first| (first ^ self.words[0]) & TAG == 0)
            && other.get(1..self.words.len()) == Some(&self.words[1..])
    }

    /// A hash of the node's term. Nodes that differ in one word only, such
    /// as one function at many arguments, differ in every bit of it.
    #[inline]
    pub fn hash(self) -> u64 {
        let mut hash = 0;
        let mut first = TAG;
        for &[even, odd] in self.words.as_chunks().0 {
            let pair = u64::from(even & first) | u64::from(odd) << 32;
            let product = u128::from(hash ^ pair ^ 0x9e37_79b9_7f4a_7c15)
                * u128::from(0xe703_7ed1_a0b4_28db_u64);
            hash = product as u64 ^ (product >> 64) as u64;
            first = u32::MAX;
        }
        hash
    }

    /// What the node's term holds, from what its parts hold.
    pub fn holds<'b>(self, info: impl Fn(Id) -> Info, items: impl Fn(u32) -> &'b [u32]) -> Info {
        let tag = self.tag();
        let mut out = match tag {
            // its type and value are of no term it is in
            tag::LOCAL | tag::LOCAL_LET => return Info(Info::LOCAL),
            tag::NOW => Info(Info::NOW | Info::OTHER_CORE),
            _ if tag::kernel(tag & tag::KIND) => Info::default(),
            _ => Info(Info::OTHER_CORE),
        };
        let mut i = 0;
        self.each(|op, o| {
            match op {
                Op::Id(_) => out = out.join(info(Id(o)).under(binds(tag, i, 0))),
                Op::Ids(_) => {
                    for (j, &x) in (0..).zip(items(o)) {
                        out = out.join(info(Id(x)).under(binds(tag, i, j)));
                    }
                }
                _ => {}
            }
            i += 1;
        });
        out
    }
}

/// The first word of a node of `tag` that holds `info`.
pub(super) fn head(tag: u32, info: Info) -> u32 {
    tag | info.0 << TAG_BITS
}

/// The tag in a node's first word.
pub(super) fn tag(first: u32) -> u32 {
    first & TAG
}

/// What the term holds that a node with this first word is.
#[inline]
pub(super) fn info(first: u32) -> Info {
    Info(first >> TAG_BITS)
}

/// How many arguments a call has, by its first word. `None` where the number
/// is in the next.
#[inline]
pub(super) fn few(first: u32) -> Option<u32> {
    Some(first >> KIND_BITS & MANY).filter(|n| *n != MANY)
}

/// The tag of a call with `args` arguments.
pub(super) fn call(args: usize) -> u32 {
    let form = u32::try_from(args).map_or(MANY, |n| n.min(MANY));
    tag::APP | form << KIND_BITS
}

/// What a term holds, worked out once when it is made: whether a Core
/// variable, a hole, a capture or a variable in a scope of the kernel occurs
/// in it, and its loose bound range, one more than the greatest index of a
/// bound variable that no binder inside the term binds (0 for a closed
/// term). Walks that change only variables, holes, captures or loose bound
/// variables skip a subterm that has none.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Info(u32);

impl Info {
    const VAR: u32 = 1;
    const HOLE: u32 = 1 << 1;
    const NOW: u32 = 1 << 2;
    const OTHER_CORE: u32 = 1 << 3;
    const LOCAL: u32 = 1 << 4;
    const FLAGS: u32 = (1 << Self::RANGE_AT) - 1;
    /// Where the loose bound range is.
    const RANGE_AT: u32 = 5;
    /// The greatest range that is told: a term with one past it says this
    /// one, and so does every term made of it that may have a loose bound
    /// variable.
    const MOST: u32 = (1 << (32 - TAG_BITS - Self::RANGE_AT)) - 1;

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
    /// Whether a part of Core occurs, a kind of term the kernel does not
    /// have: a term with none is a kernel term as it stands.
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
    /// information `part`, by the kinds of term in each.
    pub fn may_hold(self, part: Info) -> bool {
        part.0 & Info::FLAGS & !self.0 == 0
    }
    /// The loose bound range; the greatest number where it is past what is
    /// told.
    pub fn loose(self) -> u32 {
        match self.0 >> Self::RANGE_AT {
            Self::MOST => u32::MAX,
            range => range,
        }
    }
    /// Whether the term is closed: no loose bound variable.
    pub fn closed(self) -> bool {
        self.0 >> Self::RANGE_AT == 0
    }

    /// Of the leaf `id`.
    pub(super) fn of_leaf(id: Id) -> Info {
        match id.kind() {
            tag::BOUND => {
                let range = (id.payload() + 1).min(Info::MOST);
                Info(range << Self::RANGE_AT)
            }
            tag::VAR => Info(Info::VAR),
            tag::HOLE => Info(Info::HOLE | Info::OTHER_CORE),
            _ => Info::default(),
        }
    }
    fn join(self, o: Info) -> Info {
        let flags = (self.0 | o.0) & Info::FLAGS;
        Info(flags | (self.0 & !Info::FLAGS).max(o.0 & !Info::FLAGS))
    }
    /// Of the term under `n` binders.
    fn under(self, n: u32) -> Info {
        match self.0 >> Self::RANGE_AT {
            Self::MOST => self,
            range => Info(self.0 & Info::FLAGS | range.saturating_sub(n) << Self::RANGE_AT),
        }
    }
}
