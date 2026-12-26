//! The definitions of a program, in order. Each row is shared: a program,
//! its checker and its library hold one copy.
use super::Definition;
use crate::chapter13::lookup::name_key;
use crate::layered::LayeredVec;
use serde::{Deserialize, Serialize};
use std::sync::Arc;

#[derive(Clone, Default, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Definitions(pub(crate) LayeredVec<Arc<Definition>>);

impl Definitions {
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// Iterate the admitted names without forcing any definition trees.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.0.iter().map(|d| d.name.as_str())
    }
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &Definition> {
        self.0.iter().map(AsRef::as_ref)
    }
    pub(crate) fn iter_after(&self, count: usize) -> impl Iterator<Item = &Definition> {
        self.0.iter().skip(count).map(AsRef::as_ref)
    }
    pub fn push(&mut self, d: Definition) {
        self.0.push(Arc::new(d))
    }
    pub fn get(&self, i: usize) -> Option<&Definition> {
        self.0.get(i).map(AsRef::as_ref)
    }
    pub fn name(&self, i: usize) -> &str {
        &self.0[i].name
    }
    /// Where the definition of this name stands.
    pub(crate) fn position(&self, name: &str) -> Option<usize> {
        let mut places = self.0.positions_with_key(name_key(name));
        places.find(|&i| self.name(i) == name)
    }
    /// Put a definition at a place of its own or after all others.
    pub fn set(&mut self, i: usize, d: Definition) {
        self.put(i, Arc::new(d))
    }
    /// The same with one of another list, whose terms both share.
    pub fn set_from(&mut self, i: usize, from: &Self, j: usize) {
        self.put(i, from.0[j].clone())
    }
    fn put(&mut self, i: usize, d: Arc<Definition>) {
        match i < self.len() {
            true => self.0.set(i, d),
            false => self.0.push(d),
        }
    }
    pub fn retain(&mut self, mut keep: impl FnMut(&Definition) -> bool) {
        self.0.retain(|d| keep(d))
    }
    pub fn truncate(&mut self, len: usize) {
        self.0.truncate(len)
    }
    pub fn swap_remove(&mut self, i: usize) -> Definition {
        Arc::unwrap_or_clone(self.0.swap_remove(i))
    }
    pub fn into_vec(self) -> Vec<Definition> {
        self.0.into_iter().map(Arc::unwrap_or_clone).collect()
    }
    /// Detach the frozen sequence. Terms stay shared until the
    /// corresponding definition is mutated.
    pub fn make_mut(&mut self) -> &mut Self {
        self.0.make_mut();
        self
    }
    pub fn pop(&mut self) -> Option<Definition> {
        self.0.make_mut().pop().map(Arc::unwrap_or_clone)
    }
    pub fn freeze(&mut self) {
        self.0.freeze()
    }
    pub fn share_clients(&mut self) {
        self.0.share_clients()
    }
    pub(crate) fn frozen_prefix(&self) -> Self {
        Self(self.0.frozen_prefix())
    }
    pub(crate) fn shared_prefix_len(&self, other: &Self) -> usize {
        self.0.shared_prefix_len(&other.0)
    }
    pub(crate) fn starts_with(&self, other: &Self) -> bool {
        self.0.starts_with(&other.0)
    }
    pub(crate) fn after(self, first: &Self) -> Self {
        Self(self.0.after(&first.0))
    }
    pub(crate) fn suffix(self, n: usize) -> Self {
        Self(self.0.into_suffix(n).collect())
    }
}
impl From<Vec<Definition>> for Definitions {
    fn from(ds: Vec<Definition>) -> Self {
        Self(ds.into_iter().map(Arc::new).collect())
    }
}
impl Extend<Definition> for Definitions {
    fn extend<I: IntoIterator<Item = Definition>>(&mut self, ds: I) {
        self.0.extend(ds.into_iter().map(Arc::new))
    }
}
impl std::ops::Index<usize> for Definitions {
    type Output = Definition;
    fn index(&self, i: usize) -> &Definition {
        &self.0[i]
    }
}

impl std::ops::IndexMut<usize> for Definitions {
    fn index_mut(&mut self, i: usize) -> &mut Definition {
        Arc::make_mut(&mut self.0[i])
    }
}
