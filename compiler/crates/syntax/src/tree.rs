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
use std::sync::{Arc, OnceLock, Weak};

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
    pub(crate) elems: Arc<Vec<Elem>>,
    pub(crate) offsets: Option<Arc<Offsets>>,
}

/// The byte boundary after one edited integer token in consecutive layouts.
#[derive(Clone, Copy, Debug)]
pub struct TokenEdit {
    pub(crate) old: Span,
    pub(crate) end: u32,
}

impl TokenEdit {
    pub fn old(self) -> Span {
        self.old
    }
    pub fn end(self) -> u32 {
        self.end
    }
    fn map(self, p: u32) -> u32 {
        if p < self.old.end {
            p
        } else {
            p - self.old.end + self.end
        }
    }
    pub fn span(self, span: Span) -> Span {
        Span::new(self.map(span.start), self.map(span.end))
    }
}

/// A small bounded map from the immutable array to the current text.
/// Keep only a weak reference to the immediate predecessor. Repeated
/// edits of the same literal collapse into one translation.
pub(crate) struct Offsets {
    parent: Option<Weak<Offsets>>,
    last: TokenEdit,
    changes: Vec<TokenEdit>,
    flat: OnceLock<Vec<Elem>>,
}

impl Offsets {
    fn map(&self, p: u32) -> u32 {
        self.changes.iter().fold(p, |p, edit| edit.map(p))
    }
}

/// A node or token of a tree.
#[derive(Clone, Copy)]
pub struct Node<'t> {
    tree: &'t Tree,
    index: u32,
}

impl Tree {
    /// Equal token kinds, nesting and source offsets by construction.
    /// Token text lives in the source file, outside this shared array.
    pub fn shares_layout(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.elems, &other.elems)
            && match (&self.offsets, &other.offsets) {
                (None, None) => true,
                (Some(a), Some(b)) => Arc::ptr_eq(a, b),
                _ => false,
            }
    }

    pub fn edit_since(&self, old: &Self) -> Option<TokenEdit> {
        let offsets = self.offsets.as_ref()?;
        if !Arc::ptr_eq(&self.elems, &old.elems) {
            return None;
        }
        match (&offsets.parent, &old.offsets) {
            (None, None) => Some(offsets.last),
            (Some(p), Some(o)) if p.as_ptr() == Arc::as_ptr(o) => Some(offsets.last),
            _ => None,
        }
    }

    /// Apply the same physical change to a projection of the same source.
    /// The caller checks configuration and generated suffix identity.
    pub fn project_edit(&self, edit: TokenEdit) -> Option<Self> {
        let mut changes = self
            .offsets
            .as_ref()
            .map(|m| m.changes.clone())
            .unwrap_or_default();
        if let Some(last) = changes.last_mut()
            && last.old.start == edit.old.start
            && last.end == edit.old.end
        {
            last.end = edit.end;
        } else {
            if changes.len() >= 16 {
                return None;
            }
            changes.push(edit);
        }
        let end = self.root().span().end;
        if end >= edit.old.end {
            (end - edit.old.end).checked_add(edit.end)?;
        }
        Some(Self {
            elems: self.elems.clone(),
            offsets: Some(Arc::new(Offsets {
                parent: self.offsets.as_ref().map(Arc::downgrade),
                last: edit,
                changes,
                flat: OnceLock::new(),
            })),
        })
    }

    /// Bulk consumers (serialization, formatting and structural rewrites)
    /// require contiguous elements. Ordinary node reads translate on demand.
    pub(crate) fn flat(&self) -> &[Elem] {
        let Some(map) = &self.offsets else {
            return &self.elems;
        };
        map.flat.get_or_init(|| {
            self.elems
                .iter()
                .map(|e| Elem {
                    start: map.map(e.start),
                    end: map.map(e.end),
                    ..*e
                })
                .collect()
        })
    }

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
        self.flat().iter().filter(|e| e.kind.is_token())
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
            .filter(|n| !n.is_token() && !n.kind().is_module_declaration())
        {
            item.append_to(&mut elems);
        }
        elems[0].next = elems.len() as u32;
        Tree {
            offsets: None,
            elems: elems.into(),
        }
    }

    /// Append separately parsed declarations to a module. Original indices
    /// and source spans stay stable. The suffix is placed at `offset` in text.
    pub fn append_items(&mut self, suffix: &Tree, offset: u32) {
        let base = self.elems.len() as u32 - 1;
        if self.offsets.is_some() {
            self.elems = Arc::new(self.flat().to_vec());
            self.offsets = None;
        }
        let elems = std::sync::Arc::make_mut(&mut self.elems);
        elems.extend(suffix.flat()[1..].iter().map(|elem| Elem {
            start: elem.start + offset,
            end: elem.end + offset,
            next: elem.next + base,
            ..*elem
        }));
        elems[0].end = suffix.flat()[0].end + offset;
        elems[0].next = elems.len() as u32;
    }

    /// The tree printed one element to a line, indented by depth, with the
    /// text of each token.
    pub fn dump(&self, text: &str) -> String {
        let mut out = String::new();
        // the ends of the nodes we are inside
        let mut open: Vec<u32> = Vec::new();
        for (i, e) in self.flat().iter().enumerate() {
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

    pub(crate) fn elements(self) -> &'t [Elem] {
        &self.tree.flat()[self.index as usize..self.end_index() as usize]
    }

    /// Copy this entire subtree while preserving source positions. The
    /// output may have grown or shrunk since the previous source item.
    pub(crate) fn append_to(self, output: &mut Vec<Elem>) {
        let base = output.len() as u32;
        let elems = self.elements();
        if base == self.index {
            output.extend_from_slice(elems);
        } else {
            output.extend(elems.iter().map(|e| Elem {
                next: e.next - self.index + base,
                ..*e
            }));
        }
    }

    pub fn kind(self) -> Kind {
        self.elem().kind
    }

    pub fn span(self) -> Span {
        let e = self.elem();
        match &self.tree.offsets {
            None => Span::new(e.start, e.end),
            Some(m) => Span::new(m.map(e.start), m.map(e.end)),
        }
    }

    pub fn is_token(self) -> bool {
        self.kind().is_token()
    }

    /// Skip grouping before inspecting a written type. A comma or a
    /// named component gives the tuple its own meaning.
    pub fn unparenthesized_type(mut self) -> Self {
        while let Some(inner) = self.paren_type() {
            self = inner;
        }
        self
    }

    /// The proof annotation on a declaration, binding or contract entry.
    /// A tuple containing a proof does not itself count as a proof here.
    pub fn proof_annotation(self) -> Option<Self> {
        self.children()
            .find(|c| c.kind().is_type_node())
            .map(Self::unparenthesized_type)
            .filter(|c| c.kind() == Kind::ProofType)
    }

    /// The type a parenthesized type `(T)` stands for: a tuple type with
    /// one unnamed component and no comma. `(T,)` is a tuple of one
    /// (`syntax.type.tuple.dependent`).
    pub fn paren_type(self) -> Option<Node<'t>> {
        if self.kind() != Kind::TupleType || self.children().any(|c| c.kind() == Kind::Comma) {
            return None;
        }
        let mut parts = self.children().filter(|c| !c.is_token());
        let only = parts.next()?;
        (parts.next().is_none() && only.kind() != Kind::Param).then_some(only)
    }

    pub fn text(self, source: &'t str) -> &'t str {
        let span = self.span();
        &source[span.start as usize..span.end as usize]
    }

    /// Declarations whose nearest enclosing declaration is this node
    /// (or the file). Skip each declaration's contents so nested items
    /// belong to their own parent. Blocks introduce no identity layer.
    pub fn declarations(self) -> impl Iterator<Item = Node<'t>> {
        let mut at = self.index + 1;
        let end = self.end_index();
        std::iter::from_fn(move || {
            while at < end {
                let child = self.tree.node(at);
                if crate::identity::is_declaration(child.kind()) {
                    at = child.end_index();
                    return Some(child);
                }
                at += 1;
            }
            None
        })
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
        // a loop's `gives` stands between the condition and the body
        // (`ops.loop.gives`)
        let mut nodes = self
            .children()
            .filter(|child| !child.is_token() && child.kind() != Kind::Gives);
        Some((nodes.next()?, nodes.next()?, nodes.next()))
    }

    /// Whether an `Error` node is this node or inside it.
    pub fn has_error(self) -> bool {
        let range = self.index as usize..self.elem().next as usize;
        self.tree.elems[range].iter().any(|e| e.kind == Kind::Error)
    }
}
