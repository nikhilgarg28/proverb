use crate::index::{Index, Keyed};
use std::sync::{Arc, OnceLock};

/// One layer of a list, with where its rows are by key ([`Keyed`]): worked
/// out when first asked for and shared by clones. It stays while only a few
/// rows are other ones, which are looked up on their own.
#[derive(Clone)]
pub(crate) struct Layer<R> {
    pub rows: R,
    index: Arc<OnceLock<Index>>,
    /// The places whose rows are not those of the index, in order.
    edited: Vec<u32>,
    /// Where the rows at these places are by key.
    replaced: Arc<OnceLock<Index>>,
}

impl<R> Layer<R> {
    pub fn new(rows: R) -> Self {
        Layer {
            rows,
            index: Arc::default(),
            edited: vec![],
            replaced: Arc::default(),
        }
    }

    /// Change any of the rows.
    pub fn edit(&mut self) -> &mut R {
        self.forget();
        &mut self.rows
    }

    /// Whether the rows have been looked up by key.
    pub fn is_indexed(&self) -> bool {
        self.index.get().is_some()
    }

    /// Change only the rows at these places, of about `len`.
    pub fn edit_at<const N: usize>(&mut self, places: [usize; N], len: usize) -> &mut R {
        if self.index.get().is_none() || self.edited.len() * 8 > len + 256 {
            self.forget();
            return &mut self.rows;
        }
        for i in places.map(|i| i as u32) {
            if let Err(at) = self.edited.binary_search(&i) {
                self.edited.insert(at, i);
            }
        }
        renew(&mut self.replaced);
        &mut self.rows
    }

    /// The same rows in the same order, held in another way.
    pub fn map<S>(self, rows: impl FnOnce(R) -> S) -> Layer<S> {
        Layer {
            rows: rows(self.rows),
            index: self.index,
            edited: self.edited,
            replaced: self.replaced,
        }
    }

    fn forget(&mut self) {
        renew(&mut self.index);
        renew(&mut self.replaced);
        self.edited.clear();
    }

    /// The places of the rows with this key, in order. `all` are the rows
    /// and `get` one of them.
    pub fn places<'a, T: Keyed + 'a, I: Iterator<Item = &'a T>>(
        &'a self,
        key: u64,
        all: impl FnOnce(&'a R) -> I,
        get: impl Fn(&'a R, usize) -> Option<&'a T>,
    ) -> impl Iterator<Item = usize> {
        let index = (self.index).get_or_init(|| Index::of((0..).zip(all(&self.rows))));
        let replaced: &[u32] = if self.edited.is_empty() {
            &[]
        } else {
            let row = |&i: &u32| Some((i, get(&self.rows, i as usize)?));
            let index = || Index::of(self.edited.iter().filter_map(row));
            self.replaced.get_or_init(index).rows(key)
        };
        let stands = |i: &&u32| self.edited.binary_search(i).is_err();
        let mut kept = index.rows(key).iter().filter(stands).peekable();
        let mut replaced = replaced.iter().peekable();
        std::iter::from_fn(move || {
            let first = match (kept.peek(), replaced.peek()) {
                (Some(a), Some(b)) if a > b => replaced.next(),
                (None, _) => replaced.next(),
                _ => kept.next(),
            };
            first.map(|&i| i as usize)
        })
    }
}

/// Another clone can have worked this out, or be about to, for its rows.
fn renew(index: &mut Arc<OnceLock<Index>>) {
    if index.get().is_some() || Arc::strong_count(index) > 1 {
        *index = Arc::default();
    }
}

impl<R> std::ops::Deref for Layer<R> {
    type Target = R;
    fn deref(&self) -> &R {
        &self.rows
    }
}
