//! Current positions for immutable declaration rows. An anchor is the
//! original byte start of the declaration, indexed by its row number.
//! Only a validated revision with stable node identities may advance it.
use crate::{FileId, Item, ItemId};
use proverb_syntax::{Span, Tree, hash::FastMap};
use std::sync::{
    Arc, OnceLock,
    atomic::{AtomicUsize, Ordering},
};

pub trait Anchored: Clone {
    fn location(&self) -> (FileId, u32);
    fn translate(&mut self, shift: impl Fn(Span) -> Span);
}

pub struct Positions<T> {
    anchors: Arc<Vec<u32>>,
    files: FastMap<FileId, Tree>,
    cache: Cache<T>,
    translated: AtomicUsize,
}

// Only allocate paths to the borrowed rows requested in this revision.
// OnceLock keeps references stable across concurrent body checks.
struct Cache<T> {
    children: OnceLock<Box<[Cache<T>; 2]>>,
    row: OnceLock<Box<T>>,
}
impl<T> Default for Cache<T> {
    fn default() -> Self {
        Self {
            children: OnceLock::new(),
            row: OnceLock::new(),
        }
    }
}
impl<T> Cache<T> {
    fn at(&self, mut i: usize) -> &OnceLock<Box<T>> {
        let mut page = self;
        while i != 0 {
            let children = page.children.get_or_init(Default::default);
            i -= 1;
            page = &children[i % 2];
            i /= 2;
        }
        &page.row
    }
}

impl<T: Anchored> Positions<T> {
    pub fn advance(
        prior: Option<&Self>,
        anchors: Arc<Vec<u32>>,
        moved: impl IntoIterator<Item = (FileId, Tree)>,
    ) -> Self {
        let mut files = prior.map(|v| v.files.clone()).unwrap_or_default();
        files.extend(moved);
        Self {
            anchors,
            files,
            cache: Cache::default(),
            translated: AtomicUsize::new(0),
        }
    }

    /// The positions of the other files, where the rows of these say where
    /// they stand.
    fn without(&self, files: &[FileId], anchors: Arc<Vec<u32>>) -> Self {
        let mut moved = self.files.clone();
        moved.retain(|file, _| !files.contains(file));
        Self {
            anchors,
            files: moved,
            cache: Cache::default(),
            translated: AtomicUsize::new(0),
        }
    }

    pub fn translated(&self) -> usize {
        self.translated.load(Ordering::Relaxed)
    }

    pub fn get<'a>(&'a self, i: usize, row: &'a T) -> &'a T {
        let (file, node) = row.location();
        let Some(tree) = self.files.get(&file) else {
            return row;
        };
        let start = tree.node(node).span().start;
        let anchor = self.anchors[i];
        if start == anchor {
            return row;
        }
        self.cache.at(i).get_or_init(|| {
            self.translated.fetch_add(1, Ordering::Relaxed);
            let mut copy = Box::new(row.clone());
            let shift = |p: u32| start + (p - anchor);
            copy.translate(|s| Span::new(shift(s.start), shift(s.end)));
            copy
        })
    }
}

impl Anchored for Item {
    fn location(&self) -> (FileId, u32) {
        (self.file, self.node)
    }
    fn translate(&mut self, shift: impl Fn(Span) -> Span) {
        self.name_span = shift(self.name_span);
        for (_, span) in &mut self.variants {
            *span = shift(*span);
        }
    }
}

/// The items of a world, by number. A session gives an item the number that
/// it had in the last revision, and never gives a number to another one, so
/// the numbers of those that are gone stay empty.
#[derive(serde::Serialize, serde::Deserialize, Default, Clone)]
pub struct Items {
    rows: Vec<Option<Item>>,
    #[serde(skip)]
    positions: Option<Arc<Positions<Item>>>,
}

/// What an edit replaced in the table of items.
pub(crate) struct OldItems {
    rows: Vec<(ItemId, Option<Item>)>,
    len: usize,
    positions: Option<Arc<Positions<Item>>>,
}

impl Items {
    /// Write these rows of these files, new ones at the end. `anchors` says
    /// for every row where its declaration stood when the row was written.
    pub(crate) fn revise(
        &mut self,
        files: &[FileId],
        rows: impl IntoIterator<Item = (ItemId, Option<Item>)>,
        anchors: &Arc<Vec<u32>>,
    ) -> OldItems {
        let positions = self.positions.take();
        self.positions = (positions.as_ref()).map(|p| Arc::new(p.without(files, anchors.clone())));
        let len = self.rows.len();
        self.rows.resize_with(anchors.len(), || None);
        let replace = |(id, row): (ItemId, _)| {
            let old = std::mem::replace(&mut self.rows[id.0 as usize], row);
            (id, old)
        };
        OldItems {
            rows: rows.into_iter().map(replace).collect(),
            len,
            positions,
        }
    }

    pub(crate) fn restore(&mut self, old: OldItems) {
        for (id, row) in old.rows {
            self.rows[id.0 as usize] = row;
        }
        self.rows.truncate(old.len);
        self.positions = old.positions;
    }

    pub(crate) fn advance(
        &mut self,
        anchors: Arc<Vec<u32>>,
        moved: impl IntoIterator<Item = (FileId, Tree)>,
    ) {
        let prior = self.positions.as_deref();
        self.positions = Some(Arc::new(Positions::advance(prior, anchors, moved)));
    }
    pub fn translated(&self) -> usize {
        self.positions.as_ref().map_or(0, |p| p.translated())
    }
    pub(crate) fn push(&mut self, row: Item) {
        assert!(self.positions.is_none());
        self.rows.push(Some(row));
    }
    /// Number the items from `first` on: each of `ids` is the next one's.
    pub(crate) fn number(&mut self, first: usize, ids: &[ItemId], len: usize) {
        assert!(self.positions.is_none());
        let rows = self.rows.split_off(first);
        self.rows.resize_with(len, || None);
        for (row, id) in rows.into_iter().zip(ids) {
            self.rows[id.0 as usize] = row;
        }
    }
    /// One more than the last number, for a table by number.
    pub fn len(&self) -> usize {
        self.rows.len()
    }
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }
    #[inline]
    pub fn get(&self, i: usize) -> Option<&Item> {
        let row = self.rows.get(i)?.as_ref()?;
        Some(match &self.positions {
            None => row,
            Some(positions) => positions.get(i, row),
        })
    }
    /// The row of an item, whose positions can be those of an earlier
    /// revision.
    pub(crate) fn row(&self, id: ItemId) -> &Item {
        self.rows[id.0 as usize].as_ref().expect("item index")
    }
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = (ItemId, &Item)> {
        self.iter_from(0)
    }
    /// The items with these numbers and later ones.
    pub fn iter_from(&self, first: usize) -> impl DoubleEndedIterator<Item = (ItemId, &Item)> {
        (first..self.rows.len()).filter_map(|i| Some((ItemId(i as u32), self.get(i)?)))
    }
}
impl std::ops::Index<usize> for Items {
    type Output = Item;
    #[inline]
    fn index(&self, i: usize) -> &Item {
        self.get(i).expect("item index")
    }
}
impl std::ops::IndexMut<usize> for Items {
    fn index_mut(&mut self, i: usize) -> &mut Item {
        assert!(self.positions.is_none());
        self.rows[i].as_mut().expect("item index")
    }
}
