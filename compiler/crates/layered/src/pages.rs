//! Revision tables. A fork copies one root pointer. A write copies only the
//! path to one page, even when older readers are still live. Rows come and
//! go only at the end, so the length alone determines the pages.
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
impl<T> Node<T> {
    /// How many rows each child holds, 0 for a page.
    fn stride(&self) -> usize {
        match self {
            Node::Page(_) => 0,
            Node::Branch { stride, .. } => *stride,
        }
    }

    /// A node of the given stride (0 for a page) that holds one row.
    fn of(stride: usize, row: T) -> Self {
        if stride == 0 {
            return Node::Page(Box::new([row]));
        }
        let below = if stride == WIDTH { 0 } else { stride / WIDTH };
        Node::Branch {
            stride,
            children: Box::new([Arc::new(Node::of(below, row))]),
        }
    }
}
impl<T: Clone> Node<T> {
    fn push(&mut self, i: usize, row: T) {
        match self {
            Node::Page(rows) => {
                let mut all = std::mem::take(rows).into_vec();
                all.push(row);
                *rows = all.into();
            }
            Node::Branch { stride, children } => {
                if let Some(child) = children.get_mut(i / *stride) {
                    return Arc::make_mut(child).push(i % *stride, row);
                }
                let below = if *stride == WIDTH { 0 } else { *stride / WIDTH };
                let mut all = std::mem::take(children).into_vec();
                all.push(Arc::new(Node::of(below, row)));
                *children = all.into();
            }
        }
    }

    /// The last row, and whether there is none left.
    fn pop(&mut self) -> (Option<T>, bool) {
        match self {
            Node::Page(rows) => {
                let mut all = std::mem::take(rows).into_vec();
                let last = all.pop();
                *rows = all.into();
                (last, rows.is_empty())
            }
            Node::Branch { children, .. } => {
                let last = children.last_mut().expect("a branch has children");
                let (row, empty) = Arc::make_mut(last).pop();
                if empty {
                    let mut all = std::mem::take(children).into_vec();
                    all.pop();
                    *children = all.into();
                }
                (row, children.is_empty())
            }
        }
    }
}
impl<T: Clone> Pages<T> {
    pub fn push(&mut self, row: T) {
        let room = match &*self.root {
            Node::Page(_) => WIDTH,
            Node::Branch { stride, .. } => stride.saturating_mul(WIDTH),
        };
        if self.len == room {
            self.root = Arc::new(Node::Branch {
                stride: room,
                children: Box::new([self.root.clone()]),
            });
        }
        Arc::make_mut(&mut self.root).push(self.len, row);
        self.len += 1;
    }

    pub fn pop(&mut self) -> Option<T> {
        let (row, _) = Arc::make_mut(&mut self.root).pop();
        self.len -= usize::from(row.is_some());
        while let Node::Branch { children, .. } = &*self.root
            && let [child] = &children[..]
        {
            self.root = child.clone();
        }
        row
    }

    /// Take a row away. The last one stands in its place then.
    pub fn swap_remove(&mut self, i: usize) -> T {
        assert!(i < self.len);
        let last = self.pop().expect("a table with rows");
        if i == self.len {
            return last;
        }
        std::mem::replace(&mut self[i], last)
    }
}

#[test]
fn rows_come_and_go_at_the_end_in_the_same_pages() {
    let mut rows: Vec<usize> = Vec::new();
    let mut pages = Pages::from(rows.clone());
    assert_eq!(pages.pop(), None);
    let same = |pages: &Pages<usize>, rows: &Vec<usize>| {
        assert!(pages.iter().eq(rows));
        // the comparison walks both trees page by page
        let mut found = Vec::new();
        pages.differences(&rows.clone().into(), 0, &mut found);
        assert!(found.is_empty());
    };
    for i in 0..1100 {
        let before = pages.clone();
        pages.push(i);
        assert_eq!(before.len(), rows.len());
        assert!(before.get(i).is_none());
        for (a, b) in [(&before, &pages), (&pages, &before)] {
            let mut found = Vec::new();
            a.differences(b, 7, &mut found);
            assert_eq!(found, [7 + i]);
        }
        rows.push(i);
        if i % 31 < 2 || i > 1020 {
            same(&pages, &rows);
        }
    }
    for i in (0..1100).rev() {
        let at = i * 7 % (i + 1);
        let before = pages.clone();
        assert_eq!(pages.swap_remove(at), rows.swap_remove(at));
        let mut found = Vec::new();
        pages.differences(&before, 0, &mut found);
        let expected = [at, i];
        assert_eq!(found, expected[usize::from(at == i)..]);
        if i % 31 < 2 || i > 1020 {
            same(&pages, &rows);
        }
    }
    assert!(pages.is_empty());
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
    /// Every position at which the tables differ, in order, with those that
    /// only the longer one has.
    pub fn changed_positions(&self, other: &Self) -> Vec<usize> {
        let mut found = Vec::new();
        self.differences(other, 0, &mut found);
        found
    }

    /// Compare values only on paths that diverged, and count each row that
    /// only one of them has. Allocation identity is sufficient only for Eq
    /// rows in an immutable snapshot.
    pub(crate) fn differences(&self, other: &Self, offset: usize, out: &mut Vec<usize>) {
        fn visit<T: Eq>(a: &Arc<Node<T>>, b: &Arc<Node<T>>, offset: usize, out: &mut Vec<usize>) {
            if Arc::ptr_eq(a, b) {
                return;
            }
            match (a.as_ref(), b.as_ref()) {
                // The longer table can have more levels.
                (Node::Branch { stride, children }, _) if *stride > b.stride() => {
                    visit(&children[0], b, offset, out)
                }
                (_, Node::Branch { stride, children }) if *stride > a.stride() => {
                    visit(a, &children[0], offset, out)
                }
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
                _ => unreachable!("nodes of one stride are of one kind"),
            }
        }
        visit(&self.root, &other.root, offset, out);
        let (a, b) = (self.len, other.len);
        out.extend((a.min(b)..a.max(b)).map(|i| offset + i));
    }
}
