//! Which of a program's own declarations name which others.
//!
//! What the checker reads of a declaration it finds by name: one that the
//! checked row writes, or one that some declaration it found so writes in
//! turn. The search finds an implementation also by the types and the trait
//! that it is for. So when some rows differ, the results of a row stand
//! unless it leads to one of them by names, and [`Naming::reached`] finds
//! those that do.

use super::terms::{STORED_ID, with_ids};
use super::{Impl, Tm, Ty};
use crate::intern::{FxMap, FxSet};
use proverb_store::terms::{Id, Store};
use serde::ser::{self, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Table {
    Inductive,
    Definition,
    Struct,
    Enum,
    Snap,
    Trait,
    Impl,
    Fn,
    Static,
    Erased,
    Body,
}

/// A row of a program, by its position in its table.
pub(super) type Row = (Table, usize);

/// Every name in the text and the terms of the rows of a program. A name
/// that a local variable has too only makes more rows look related.
///
/// Each row is in one part. The parts share nothing, so that they can be
/// filled side by side.
pub(super) struct Naming(pub Vec<Part>);

/// The names in some of the rows, by numbers of its own.
#[derive(Default)]
pub(super) struct Part {
    pub numbers: Numbers,
    /// the rows that hold each name
    rows: Vec<FxSet<Row>>,
    /// the names in each row
    names: FxMap<Row, Box<[u32]>>,
}

/// Numbers for names. A constant of a block, like a constructor or a
/// recursor, also counts as its type, and a model's as the modeled type:
/// each is named `T.x`.
#[derive(Default)]
pub(super) struct Numbers(FxMap<Box<str>, u32>);

impl Numbers {
    fn number(&mut self, name: &str) -> u32 {
        let next = self.0.len() as u32;
        match self.0.get(name) {
            Some(&number) => number,
            None => *self.0.entry(name.into()).or_insert(next),
        }
    }

    fn add(&mut self, name: &str, found: &mut FxSet<u32>) {
        let mut end = name.len();
        loop {
            let part = &name[..end];
            // the shorter ones went in with it
            if !found.insert(self.number(part)) {
                return;
            }
            match part.rfind('.') {
                Some(dot) => end = dot,
                None => return,
            }
        }
    }

    /// The names in a row, with the `proofs` found for it. The nodes at the
    /// first `library` places of the store hold no name of the program's own.
    pub fn read<'t>(
        &mut self,
        st: &Store,
        library: u32,
        row: &impl Serialize,
        proofs: impl Iterator<Item = &'t Tm>,
    ) -> Box<[u32]> {
        let mut found = FxSet::default();
        let mut written = Written {
            text: &mut |text| self.add(text, &mut found),
            ids: proofs.map(|t| t.0).collect(),
            id: false,
        };
        // An id is written as its number, which needs no store.
        let write = || row.serialize(&mut written);
        with_ids(&mut Store::default(), write).expect("rows can be written");
        let ids = written.ids;
        let mut seen = FxSet::default();
        for id in ids {
            let own = |id: Id| id.place().is_none_or(|place| place >= library);
            let mut enter = |id: Id| own(id) && seen.insert(id);
            st.names_in(id, &mut enter, &mut |name| self.add(name, &mut found));
        }
        found.into_iter().collect()
    }
}

impl Part {
    /// Note the names that the row `at` holds now.
    pub fn set(&mut self, at: Row, found: Box<[u32]>) {
        self.remove(at);
        self.rows.resize_with(self.numbers.0.len(), FxSet::default);
        for &name in &found {
            self.rows[name as usize].insert(at);
        }
        self.names.insert(at, found);
    }

    pub fn remove(&mut self, at: Row) {
        for name in self.names.remove(&at).unwrap_or_default() {
            self.rows[name as usize].remove(&at);
        }
    }

    /// The rows that hold a name.
    fn holding(&self, name: &str) -> impl Iterator<Item = Row> {
        let number = self.numbers.0.get(name);
        let rows = number.map(|&number| &self.rows[number as usize]);
        rows.into_iter().flatten().copied()
    }
}

impl Naming {
    /// The part that a row is in, or the one that a new row goes to.
    pub fn part(&mut self, at: Row) -> &mut Part {
        let parts = &self.0;
        let last = parts.len() - 1;
        let its = parts.iter().position(|part| part.names.contains_key(&at));
        &mut self.0[its.unwrap_or(last)]
    }

    /// The rows that hold a name.
    pub fn holding(&self, name: &str) -> impl Iterator<Item = Row> {
        self.0.iter().flat_map(move |part| part.holding(name))
    }

    /// The rows that lead to one of `names`, and those names with the ones
    /// on the way. `found` says under which names other rows find a row, if
    /// they read it at all, given which names are reached.
    pub fn reached<'p>(
        &self,
        mut names: FxSet<&'p str>,
        found: impl Fn(Row, &dyn Fn(&str) -> bool) -> [Option<&'p str>; 2],
    ) -> (FxSet<Row>, FxSet<&'p str>) {
        let mut open: Vec<&str> = names.iter().copied().collect();
        let mut reached = FxSet::default();
        while let Some(next) = open.pop() {
            for row in self.holding(next) {
                if reached.insert(row) {
                    let found = found(row, &|name| names.contains(name));
                    open.extend(
                        found
                            .into_iter()
                            .flatten()
                            .filter(|name| names.insert(name)),
                    );
                }
            }
        }
        (reached, names)
    }

    #[cfg(debug_assertions)]
    pub fn assert_same(&self, other: &Self) {
        let texts = |m: &Self| {
            let mut all = std::collections::BTreeMap::new();
            for part in &m.0 {
                let mut texts = vec![""; part.numbers.0.len()];
                for (text, &number) in &part.numbers.0 {
                    texts[number as usize] = text;
                }
                for (&row, names) in &part.names {
                    let text = |&n: &u32| Box::<str>::from(texts[n as usize]);
                    let mut names: Vec<_> = names.iter().map(text).collect();
                    names.sort_unstable();
                    assert!(all.insert(row, names).is_none(), "{row:?} in two parts");
                }
            }
            all
        };
        let (a, b) = (texts(self), texts(other));
        for (row, names) in &a {
            assert_eq!(Some(names), b.get(row), "the names in {row:?}");
        }
        assert_eq!(a.len(), b.len(), "the rows with names");
        for part in &self.0 {
            for (number, rows) in part.rows.iter().enumerate() {
                for row in rows {
                    assert!(part.names[row].contains(&(number as u32)));
                }
            }
        }
    }
}

/// The name by which the search finds an implementation, where evidence names
/// it by its own: one of the program's own types that it is for, or else its
/// trait, if that is its own. It applies to no type that does not hold every
/// type its head does, so any of them will do, and one that is `reached`
/// already leads nowhere new. None when neither is the program's own.
pub(super) fn found_by<'p>(
    d: &'p Impl,
    own: &dyn Fn(&str) -> bool,
    reached: &dyn Fn(&str) -> bool,
) -> Option<&'p str> {
    fn named<'p>(t: &'p Ty, out: &mut Vec<&'p str>) {
        match t {
            Ty::Named { name, args, .. } => {
                out.push(name);
                args.iter().for_each(|t| named(t, out));
            }
            Ty::Ptr { target: t } | Ty::Array { elem: t, .. } | Ty::Slice { elem: t } => {
                named(t, out)
            }
            Ty::Tuple { elems, .. } => elems.iter().for_each(|t| named(t, out)),
            // What stands in another type can be equal to more than itself.
            _ => {}
        }
    }
    let mut names = vec![];
    named(&d.ty, &mut names);
    d.args.iter().for_each(|t| named(t, &mut names));
    names.push(&d.r#trait);
    names.retain(|name| own(name));
    let known = names.iter().copied().find(|name| reached(name));
    known.or(names.first().copied())
}

/// Hands on every text and id of a value.
struct Written<'t> {
    text: &'t mut dyn FnMut(&str),
    ids: Vec<Id>,
    /// Whether the next number is an id.
    id: bool,
}

#[derive(Debug)]
struct Unwritten(String);

impl std::fmt::Display for Unwritten {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for Unwritten {}
impl ser::Error for Unwritten {
    fn custom<T: std::fmt::Display>(what: T) -> Self {
        Self(what.to_string())
    }
}

type Done = Result<(), Unwritten>;

macro_rules! no_names {
    ($($name:ident: $ty:ty),*) => {$(
        fn $name(self, _: $ty) -> Done {
            Ok(())
        }
    )*};
}

impl ser::Serializer for &mut Written<'_> {
    type Ok = ();
    type Error = Unwritten;
    type SerializeSeq = Self;
    type SerializeTuple = Self;
    type SerializeTupleStruct = Self;
    type SerializeTupleVariant = Self;
    type SerializeMap = Self;
    type SerializeStruct = Self;
    type SerializeStructVariant = Self;

    no_names!(
        serialize_bool: bool, serialize_i8: i8, serialize_i16: i16, serialize_i32: i32,
        serialize_i64: i64, serialize_u8: u8, serialize_u16: u16, serialize_u64: u64,
        serialize_f32: f32, serialize_f64: f64, serialize_char: char, serialize_bytes: &[u8],
        serialize_unit_struct: &'static str
    );
    fn serialize_u32(self, n: u32) -> Done {
        if std::mem::take(&mut self.id) {
            self.ids.push(Id(n));
        }
        Ok(())
    }
    fn serialize_str(self, text: &str) -> Done {
        (self.text)(text);
        Ok(())
    }
    /// A number that is too large to be one here.
    fn collect_str<T: std::fmt::Display + ?Sized>(self, _: &T) -> Done {
        Ok(())
    }
    fn serialize_none(self) -> Done {
        Ok(())
    }
    fn serialize_some<T: Serialize + ?Sized>(self, value: &T) -> Done {
        value.serialize(self)
    }
    fn serialize_unit(self) -> Done {
        Ok(())
    }
    fn serialize_unit_variant(self, _: &'static str, _: u32, _: &'static str) -> Done {
        Ok(())
    }
    fn serialize_newtype_struct<T: Serialize + ?Sized>(
        self,
        name: &'static str,
        value: &T,
    ) -> Done {
        self.id = name == STORED_ID;
        value.serialize(self)
    }
    fn serialize_newtype_variant<T: Serialize + ?Sized>(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        value: &T,
    ) -> Done {
        value.serialize(self)
    }
    fn serialize_seq(self, _: Option<usize>) -> Result<Self, Unwritten> {
        Ok(self)
    }
    fn serialize_tuple(self, _: usize) -> Result<Self, Unwritten> {
        Ok(self)
    }
    fn serialize_tuple_struct(self, _: &'static str, _: usize) -> Result<Self, Unwritten> {
        Ok(self)
    }
    fn serialize_tuple_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        _: usize,
    ) -> Result<Self, Unwritten> {
        Ok(self)
    }
    fn serialize_map(self, _: Option<usize>) -> Result<Self, Unwritten> {
        Ok(self)
    }
    fn serialize_struct(self, _: &'static str, _: usize) -> Result<Self, Unwritten> {
        Ok(self)
    }
    fn serialize_struct_variant(
        self,
        _: &'static str,
        _: u32,
        _: &'static str,
        _: usize,
    ) -> Result<Self, Unwritten> {
        Ok(self)
    }
}

macro_rules! parts {
    ($($kind:ident $part:ident($($field:ident: $ty:ty),*)),*) => {$(
        impl ser::$kind for &mut Written<'_> {
            type Ok = ();
            type Error = Unwritten;
            fn $part<T: Serialize + ?Sized>(&mut self, $($field: $ty,)* value: &T) -> Done {
                $(let _ = $field;)*
                value.serialize(&mut **self)
            }
            fn end(self) -> Done {
                Ok(())
            }
        }
    )*};
}
parts!(
    SerializeSeq serialize_element(),
    SerializeTuple serialize_element(),
    SerializeTupleStruct serialize_field(),
    SerializeTupleVariant serialize_field(),
    SerializeStruct serialize_field(name: &'static str),
    SerializeStructVariant serialize_field(name: &'static str)
);

impl ser::SerializeMap for &mut Written<'_> {
    type Ok = ();
    type Error = Unwritten;
    fn serialize_key<T: Serialize + ?Sized>(&mut self, key: &T) -> Done {
        key.serialize(&mut **self)
    }
    fn serialize_value<T: Serialize + ?Sized>(&mut self, value: &T) -> Done {
        value.serialize(&mut **self)
    }
    fn end(self) -> Done {
        Ok(())
    }
}
