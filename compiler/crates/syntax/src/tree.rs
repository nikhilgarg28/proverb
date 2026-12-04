//! The syntax tree.
//!
//! A tree is one array of elements in the order of the source: a node is
//! followed by everything inside it, and a token is an element with nothing
//! inside. Each element records where the next element after it and all its
//! contents is, so the children of a node are found by hopping. Every token
//! of the source is in the tree, in order, including those the parser could
//! not place (inside `Error` nodes); only white space and comments are not.

use crate::diag::Span;
use crate::kind::Kind;

#[derive(Clone, Copy, Debug)]
pub struct Elem {
    pub kind: Kind,
    pub start: u32,
    pub end: u32,
    /// the index of the first element that is not this one or inside it
    pub(crate) next: u32,
}

#[derive(Clone)]
pub struct Tree {
    pub(crate) elems: Vec<Elem>,
}

/// A node or token of a tree.
#[derive(Clone, Copy)]
pub struct Node<'t> {
    tree: &'t Tree,
    index: u32,
}

impl Tree {
    /// The node for the whole file.
    pub fn root(&self) -> Node<'_> {
        Node {
            tree: self,
            index: 0,
        }
    }

    /// The element at an index that `Node::index` gave.
    pub fn node(&self, index: u32) -> Node<'_> {
        assert!((index as usize) < self.elems.len());
        Node { tree: self, index }
    }

    /// How many nodes and tokens the tree has.
    pub fn len(&self) -> usize {
        self.elems.len()
    }

    pub fn is_empty(&self) -> bool {
        self.elems.is_empty()
    }

    /// Every token, in order.
    pub fn tokens(&self) -> impl Iterator<Item = &Elem> {
        self.elems.iter().filter(|e| e.kind.is_token())
    }

    /// Every node and token, in order.
    pub fn all(&self) -> impl Iterator<Item = Node<'_>> {
        (0..self.elems.len() as u32).map(move |index| Node { tree: self, index })
    }

    /// Project the direct declarations of a source or inline module.
    /// Module declarations are handled by the loader before name resolution.
    pub fn module_items(&self, node: Node<'_>) -> Tree {
        let mut elems = vec![Elem {
            kind: Kind::File,
            ..*node.elem()
        }];
        for item in node
            .children()
            .filter(|n| !n.is_token() && n.kind() != Kind::ModItem)
        {
            let input = item.index() as usize;
            let output = elems.len() as u32;
            elems.extend(
                self.elems[input..item.end_index() as usize]
                    .iter()
                    .map(|e| Elem {
                        next: e.next - item.index() + output,
                        ..*e
                    }),
            );
        }
        elems[0].next = elems.len() as u32;
        Tree { elems }
    }

    /// Append separately parsed declarations to a module. Original indices
    /// and source spans stay stable. The suffix is placed at `offset` in text.
    pub fn append_items(&mut self, suffix: &Tree, offset: u32) {
        let base = self.elems.len() as u32 - 1;
        self.elems.extend(suffix.elems[1..].iter().map(|elem| Elem {
            start: elem.start + offset,
            end: elem.end + offset,
            next: elem.next + base,
            ..*elem
        }));
        self.elems[0].end = suffix.elems[0].end + offset;
        self.elems[0].next = self.elems.len() as u32;
    }

    /// The tree printed one element to a line, indented by depth, with the
    /// text of each token.
    pub fn dump(&self, text: &str) -> String {
        let mut out = String::new();
        // the ends of the nodes we are inside
        let mut open: Vec<u32> = Vec::new();
        for (i, e) in self.elems.iter().enumerate() {
            while open.last().is_some_and(|end| *end <= i as u32) {
                open.pop();
            }
            for _ in 0..open.len() {
                out.push_str("  ");
            }
            out.push_str(e.kind.name());
            if e.kind.is_token() {
                out.push_str(&format!(" {:?}", &text[e.start as usize..e.end as usize]));
            } else {
                open.push(e.next);
            }
            out.push('\n');
        }
        out
    }
}

impl<'t> Node<'t> {
    /// Where this element is in its tree's array. With `Tree::node` it is
    /// a way to keep hold of an element without borrowing the tree.
    pub fn index(self) -> u32 {
        self.index
    }

    /// The index of the element after this one and everything inside it.
    pub fn end_index(self) -> u32 {
        self.elem().next
    }

    fn elem(self) -> &'t Elem {
        &self.tree.elems[self.index as usize]
    }

    pub fn kind(self) -> Kind {
        self.elem().kind
    }

    pub fn span(self) -> Span {
        Span::new(self.elem().start, self.elem().end)
    }

    pub fn is_token(self) -> bool {
        self.kind().is_token()
    }

    pub fn text(self, source: &'t str) -> &'t str {
        &source[self.elem().start as usize..self.elem().end as usize]
    }

    /// The nodes and tokens directly inside this node.
    pub fn children(self) -> impl Iterator<Item = Node<'t>> {
        let end = self.elem().next;
        let mut at = self.index + 1;
        std::iter::from_fn(move || {
            if at >= end {
                return None;
            }
            let child = Node {
                tree: self.tree,
                index: at,
            };
            at = child.elem().next;
            Some(child)
        })
    }

    /// The first child of a kind.
    pub fn child(self, kind: Kind) -> Option<Node<'t>> {
        self.children().find(|c| c.kind() == kind)
    }

    /// The condition, body, and optional else arm of an if or while.
    /// The condition itself may be a block or another conditional.
    pub fn conditional_parts(self) -> Option<(Self, Self, Option<Self>)> {
        if !matches!(self.kind(), Kind::IfExpr | Kind::WhileExpr) {
            return None;
        }
        let mut nodes = self.children().filter(|child| !child.is_token());
        Some((nodes.next()?, nodes.next()?, nodes.next()))
    }

    /// Whether an `Error` node is this node or inside it.
    pub fn has_error(self) -> bool {
        let range = self.index as usize..self.elem().next as usize;
        self.tree.elems[range].iter().any(|e| e.kind == Kind::Error)
    }
}

/// A part of a tree to replace, for `Tree::splice`: the elements from
/// `from` up to `to`, which cover the bytes `span` of the old text, by
/// `elems`, which `Tree::part` took from another tree. In the new text the
/// replacement is `len` bytes from `at`.
pub struct Splice {
    pub from: u32,
    pub to: u32,
    pub span: Span,
    pub at: u32,
    pub len: u32,
    pub elems: Vec<Elem>,
}

impl Tree {
    /// The elements of a node and everything inside it, with positions from
    /// `base` and indices from the node: to be spliced into another tree.
    pub fn part(&self, index: u32, base: u32) -> Vec<Elem> {
        let node = &self.elems[index as usize];
        self.elems[index as usize..node.next as usize]
            .iter()
            .map(|e| Elem {
                kind: e.kind,
                start: e.start - base,
                end: e.end - base,
                next: e.next - index,
            })
            .collect()
    }

    /// The elements of every item of a file, as `part` gives them.
    pub fn items(&self, base: u32) -> Vec<Elem> {
        let root = &self.elems[0];
        self.elems[1..root.next as usize]
            .iter()
            .map(|e| Elem {
                kind: e.kind,
                start: e.start - base,
                end: e.end - base,
                next: e.next - 1,
            })
            .collect()
    }

    /// The tree with each splice made, for a text in which each replaced
    /// span was replaced in the same way. Splices are in order and do not
    /// overlap. Positions and indices after a splice move with it; a node
    /// around a splice grows or shrinks with it.
    pub fn splice(&self, splices: &[Splice]) -> Tree {
        // One walk: an element's start moves by what the splices before it
        // added; a node's end and next are known once the walk has passed
        // all of it, so open nodes wait on a stack.
        let n = self.elems.len() as u32;
        let mut elems: Vec<Elem> = Vec::with_capacity(self.elems.len());
        let mut open: Vec<(usize, u32, u32)> = Vec::new(); // new index, old next, old end
        let mut shift: i64 = 0; // bytes added by the splices passed
        let mut next_splice = 0;
        let mut i = 0u32;
        let close = |elems: &mut Vec<Elem>,
                     open: &mut Vec<(usize, u32, u32)>,
                     i: u32,
                     shift: i64,
                     root: bool| {
            while let Some(&(at, old_next, old_end)) = open.last() {
                if old_next > i || (at == 0 && !root) {
                    break;
                }
                open.pop();
                let len = elems.len() as u32;
                elems[at].next = len;
                elems[at].end = (old_end as i64 + shift) as u32;
            }
        };
        loop {
            close(&mut elems, &mut open, i, shift, false);
            if next_splice < splices.len() && splices[next_splice].from == i {
                let s = &splices[next_splice];
                let base = elems.len() as u32;
                for e in &s.elems {
                    elems.push(Elem {
                        kind: e.kind,
                        start: s.at + e.start,
                        end: s.at + e.end,
                        next: base + e.next,
                    });
                }
                shift += s.len as i64 - (s.span.end - s.span.start) as i64;
                i = s.to;
                next_splice += 1;
                continue;
            }
            if i >= n {
                break;
            }
            let e = &self.elems[i as usize];
            let start = (e.start as i64 + shift) as u32;
            if e.kind.is_token() {
                let next = elems.len() as u32 + 1;
                elems.push(Elem {
                    kind: e.kind,
                    start,
                    end: (e.end as i64 + shift) as u32,
                    next,
                });
            } else {
                open.push((elems.len(), e.next, e.end));
                elems.push(Elem {
                    kind: e.kind,
                    start,
                    end: start,
                    next: 0,
                });
            }
            i += 1;
        }
        close(&mut elems, &mut open, u32::MAX, shift, true);
        Tree { elems }
    }
}

impl Tree {
    /// The elements of `(name((a), (b), ..))`, where each argument is a node
    /// of this tree, as `part` gives them: the parse of that text, made
    /// without parsing it. The arguments' text is the text of their nodes.
    pub fn call_part(&self, name: &str, args: &[u32]) -> Vec<Elem> {
        struct B {
            out: Vec<Elem>,
            open: Vec<usize>,
            at: u32,
        }
        impl B {
            fn open(&mut self, kind: Kind) {
                self.open.push(self.out.len());
                self.out.push(Elem {
                    kind,
                    start: self.at,
                    end: self.at,
                    next: 0,
                });
            }
            fn close(&mut self) {
                let i = self.open.pop().expect("open");
                let len = self.out.len() as u32;
                self.out[i].end = self.at;
                self.out[i].next = len;
            }
            fn token(&mut self, kind: Kind, len: u32) {
                let next = self.out.len() as u32 + 1;
                self.out.push(Elem {
                    kind,
                    start: self.at,
                    end: self.at + len,
                    next,
                });
                self.at += len;
            }
        }
        let mut b = B {
            out: Vec::new(),
            open: Vec::new(),
            at: 0,
        };
        b.open(Kind::ParenExpr);
        b.token(Kind::LParen, 1);
        b.open(Kind::CallExpr);
        b.open(Kind::PathExpr);
        b.open(Kind::PathSeg);
        b.token(Kind::Ident, name.len() as u32);
        b.close();
        b.close();
        b.open(Kind::Args);
        b.token(Kind::LParen, 1);
        for (j, &a) in args.iter().enumerate() {
            if j > 0 {
                b.token(Kind::Comma, 1);
                b.at += 1;
            }
            b.open(Kind::ParenExpr);
            b.token(Kind::LParen, 1);
            let node = &self.elems[a as usize];
            let base = b.out.len() as u32;
            for e in self.part(a, node.start) {
                b.out.push(Elem {
                    kind: e.kind,
                    start: b.at + e.start,
                    end: b.at + e.end,
                    next: base + e.next,
                });
            }
            b.at += node.end - node.start;
            b.token(Kind::RParen, 1);
            b.close();
        }
        b.token(Kind::RParen, 1);
        b.close();
        b.close();
        b.token(Kind::RParen, 1);
        b.close();
        b.out
    }
}
