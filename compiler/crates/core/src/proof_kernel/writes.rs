//! The writes that made a list, by the index that each is at.

use super::{Id, memo::Reach};
use proverb_store::terms::Counts;
use std::sync::Arc;

/// A list `modify (.. (modify base i f) ..) j g`: for each index that it is
/// written at, the last write there. The list with one more write shares all
/// but a few nodes with this one.
#[derive(Clone)]
pub(super) struct Writes {
    /// The list under the writes.
    pub base: Id,
    last: Option<Arc<Node>>,
    reach: Counts,
}

/// The indices that begin with the hexadecimal digits on the way here, the
/// lowest digit first. The highest digit of an index is not 0, so each index
/// has one place.
#[derive(Clone, Default)]
struct Node {
    here: Option<Id>,
    next: [Option<Arc<Node>>; 16],
}

impl Reach for Writes {
    fn reach(&self) -> Counts {
        self.reach
    }
}

impl Writes {
    pub fn none(base: Id) -> Writes {
        Writes {
            base,
            last: None,
            reach: base.reach(),
        }
    }
    /// These and then `write`, at `index`.
    pub fn then(&self, index: u64, write: Id) -> Writes {
        fn put(node: Option<&Arc<Node>>, index: u64, write: Id) -> Arc<Node> {
            let mut node = node.map_or_else(Node::default, |n| (**n).clone());
            if index == 0 {
                node.here = Some(write);
            } else {
                let next = &mut node.next[(index % 16) as usize];
                *next = Some(put(next.as_ref(), index / 16, write));
            }
            Arc::new(node)
        }
        Writes {
            base: self.base,
            last: Some(put(self.last.as_ref(), index, write)),
            reach: self.reach.max(write.reach()),
        }
    }
    /// The last write at `index`.
    pub fn at(&self, mut index: u64) -> Option<Id> {
        let mut node = self.last.as_ref()?;
        while index > 0 {
            node = node.next[(index % 16) as usize].as_ref()?;
            index /= 16;
        }
        node.here
    }
}
