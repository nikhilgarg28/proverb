//! Which rows of a session's tables have a declaration's name in them. An
//! edit of the declaration finds these without a look at any other row.

use proverb_core::intern::{FxMap, FxSet};
use std::hash::Hash;

/// Passes on each name in a row, one that is there twice perhaps twice.
pub(super) type Visit<'a> = &'a mut dyn FnMut(&str);

pub(super) struct Mentions<K>(FxMap<Box<str>, FxSet<K>>);

impl<K> Default for Mentions<K> {
    fn default() -> Self {
        Self(FxMap::default())
    }
}

impl<K: Clone + Eq + Hash> Mentions<K> {
    /// Note a row whose names `visit` passes on.
    pub fn add(&mut self, row: &K, visit: impl FnOnce(Visit<'_>)) {
        visit(&mut |name| {
            if let Some(rows) = self.0.get_mut(name) {
                rows.insert(row.clone());
            } else {
                self.0.insert(name.into(), FxSet::from_iter([row.clone()]));
            }
        });
    }

    /// Forget a row that was added with the same names.
    pub fn remove(&mut self, row: &K, visit: impl FnOnce(Visit<'_>)) {
        visit(&mut |name| {
            if let Some(rows) = self.0.get_mut(name) {
                rows.remove(row);
                if rows.is_empty() {
                    self.0.remove(name);
                }
            }
        });
    }

    /// The rows with any of these names in them, each once.
    pub fn of<'a>(&self, names: impl IntoIterator<Item = &'a String>) -> FxSet<K> {
        let rows = names.into_iter().filter_map(|name| self.0.get(&**name));
        rows.flatten().cloned().collect()
    }
}

/// Whether one of the names that `visit` passes on is among these.
#[cfg(debug_assertions)]
pub(super) fn any(names: &FxSet<String>, visit: impl FnOnce(Visit<'_>)) -> bool {
    let mut found = false;
    visit(&mut |name| found |= names.contains(name));
    found
}

#[test]
fn a_row_is_found_by_each_of_its_names_until_it_is_removed() {
    fn visit(names: &[&str]) -> impl FnOnce(Visit<'_>) {
        move |each| names.iter().for_each(|name| each(name))
    }
    let names = |names: &[&str]| names.iter().map(|n| n.to_string()).collect::<Vec<_>>();
    let mut index = Mentions::default();
    index.add(&1, visit(&["a", "b", "a"]));
    index.add(&2, visit(&["b"]));
    assert_eq!(index.of(&names(&["a", "b", "c"])), FxSet::from_iter([1, 2]));
    index.remove(&1, visit(&["a", "b", "a"]));
    assert_eq!(index.of(&names(&["a"])), FxSet::default());
    assert_eq!(index.of(&names(&["b"])), FxSet::from_iter([2]));
    index.remove(&2, visit(&["b"]));
    assert!(index.0.is_empty());
}
