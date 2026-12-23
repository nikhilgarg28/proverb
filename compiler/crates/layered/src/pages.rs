//! Fixed-length revision tables. A fork copies one root pointer. A write
//! copies only the path to one page, even when older readers are still live.
use std::ops::{Index, IndexMut};
use std::sync::Arc;
const WIDTH: usize = 32;

// Two shared nodes of `Eq` rows compare by identity, since `Arc` does.
#[derive(Clone, PartialEq, Eq)]
enum Node<T> {
    Page(Box<[T]>),
    Branch {
        stride: usize,
        children: Box<[Arc<Node<T>>]>,
    },
}

#[derive(Clone, PartialEq, Eq)]
pub struct Pages<T> {
    root: Arc<Node<T>>,
    len: usize,
}
impl<T> From<Vec<T>> for Pages<T> {
    fn from(items: Vec<T>) -> Self {
        let len = items.len();
        let mut iter = items.into_iter();
        let mut nodes = Vec::new();
        loop {
            nodes.push(Arc::new(Node::Page(iter.by_ref().take(WIDTH).collect())));
            if iter.len() == 0 {
                break;
            }
        }
        let mut stride = WIDTH;
        while nodes.len() > 1 {
            let mut iter = nodes.into_iter();
            nodes = Vec::new();
            while iter.len() > 0 {
                nodes.push(Arc::new(Node::Branch {
                    stride,
                    children: iter.by_ref().take(WIDTH).collect(),
                }));
            }
            stride = stride.saturating_mul(WIDTH);
        }
        Self {
            root: nodes.pop().unwrap(),
            len,
        }
    }
}
impl<T> Default for Pages<T> {
    fn default() -> Self {
        Vec::new().into()
    }
}
impl<T> Pages<T> {
    pub fn len(&self) -> usize {
        self.len
    }
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
    pub fn get(&self, mut i: usize) -> Option<&T> {
        if i >= self.len {
            return None;
        }
        let mut node = self.root.as_ref();
        loop {
            match node {
                Node::Page(values) => return values.get(i),
                Node::Branch { stride, children } => {
                    node = &children[i / stride];
                    i %= stride;
                }
            }
        }
    }
    pub fn iter(&self) -> impl ExactSizeIterator<Item = &T> {
        (0..self.len).map(|i| &self[i])
    }
}
impl<T> Index<usize> for Pages<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        self.get(i).unwrap()
    }
}
impl<T: Clone> IndexMut<usize> for Pages<T> {
    fn index_mut(&mut self, mut i: usize) -> &mut T {
        assert!(i < self.len);
        let mut node = &mut self.root;
        loop {
            match Arc::make_mut(node) {
                Node::Page(values) => return &mut values[i],
                Node::Branch { stride, children } => {
                    node = &mut children[i / *stride];
                    i %= *stride;
                }
            }
        }
    }
}
#[test]
fn fork_copies_only_touched_pages() {
    for len in [0, 1, 32, 33, 1024, 1025, 100_000] {
        let sentinel = Arc::new(());
        let base = Pages::from(vec![sentinel.clone(); len]);
        let mut next = base.clone();
        assert_eq!(Arc::strong_count(&sentinel), len + 1);
        assert!(next.get(len).is_none());
        if len == 0 {
            continue;
        }
        for i in [len - 1, len / 2, 0] {
            next[i] = Arc::new(());
            assert!(Arc::ptr_eq(&base[i], &sentinel));
            assert!(!Arc::ptr_eq(&next[i], &sentinel));
        }
        assert!(Arc::strong_count(&sentinel) <= len + 1 + 3 * WIDTH);
        drop(next);
        assert_eq!(Arc::strong_count(&sentinel), len + 1);
    }
}

impl<T: Eq> Pages<T> {
    /// Compare values only on paths that diverged. Allocation identity
    /// is sufficient only for Eq rows in an immutable snapshot.
    pub(crate) fn differences(&self, other: &Self, offset: usize, out: &mut Vec<usize>) {
        fn visit<T: Eq>(a: &Arc<Node<T>>, b: &Arc<Node<T>>, offset: usize, out: &mut Vec<usize>) {
            if Arc::ptr_eq(a, b) {
                return;
            }
            match (a.as_ref(), b.as_ref()) {
                (Node::Page(x), Node::Page(y)) => {
                    for (i, (u, v)) in x.iter().zip(y).enumerate() {
                        if u != v {
                            out.push(offset + i)
                        }
                    }
                }
                (
                    Node::Branch {
                        stride,
                        children: x,
                    },
                    Node::Branch { children: y, .. },
                ) => {
                    for (i, (u, v)) in x.iter().zip(y).enumerate() {
                        visit(u, v, offset + i * stride, out)
                    }
                }
                _ => unreachable!("fixed length determines page layout"),
            }
        }
        assert_eq!(self.len, other.len);
        visit(&self.root, &other.root, offset, out)
    }
}
