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
    pub(crate) body_parent: Option<Arc<BodyParent>>,
    pub(crate) slots: Option<Arc<Vec<u32>>>,
    pub(crate) offsets: Option<Arc<Offsets>>,
}

/// Provenance for a single body splice. Weak references keep history bounded.
pub(crate) struct BodyParent {
    elems: Weak<Vec<Elem>>,
    offsets: Option<Weak<Offsets>>,
    edit: BodyEdit,
}

#[derive(Clone, Copy)]
pub struct BodyEdit {
    bytes: TokenEdit,
    start: u32,
    stop: u32,
    next: u32,
}

impl BodyEdit {
    pub fn bytes(self) -> TokenEdit {
        self.bytes
    }
    /// Project a packed index outside the replaced block.
    pub fn index(self, index: u32) -> u32 {
        if index < self.start {
            index
        } else {
            self.next + (index - self.stop)
        }
    }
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
    // External address minus the packed preorder index.
    bias: u32,
}

// Reserve *addresses*, never elements. Larger declarations and files
// retain packed numbering and ordinary replay.
const STRIDE: u32 = 4096;

impl Tree {
    /// Equal token kinds, nesting and source offsets by construction.
    /// Token text lives in the source file, outside this shared array.
    pub fn shares_layout(&self, other: &Self) -> bool {
        self.slots.is_some() == other.slots.is_some()
            && Arc::ptr_eq(&self.elems, &other.elems)
            && match (&self.offsets, &other.offsets) {
                (None, None) => true,
                (Some(a), Some(b)) => Arc::ptr_eq(a, b),
                _ => false,
            }
    }

    pub(crate) fn record_body(&mut self, old: &Tree, block: Node<'_>, next: u32, end: u32) {
        self.body_parent = Some(Arc::new(BodyParent {
            elems: Arc::downgrade(&old.elems),
            offsets: old.offsets.as_ref().map(Arc::downgrade),
            edit: BodyEdit {
                bytes: TokenEdit {
                    old: block.span(),
                    end,
                },
                start: block.index,
                stop: block.elem().next,
                next,
            },
        }));
    }

    pub fn body_since(&self, old: &Self) -> Option<BodyEdit> {
        let parent = self.body_parent.as_ref()?;
        if parent.elems.as_ptr() != Arc::as_ptr(&old.elems) {
            return None;
        }
        match (&parent.offsets, &old.offsets) {
            (None, None) => Some(parent.edit),
            (Some(a), Some(b)) if a.as_ptr() == Arc::as_ptr(b) => Some(parent.edit),
            _ => None,
        }
    }

    /// Splice into a selection or generated suffix of the same previous
    /// source. Only the top-level function and root enclose this block.
    pub fn project_body(&self, old: &Tree, target: &Tree) -> Option<Tree> {
        let change = self.body_since(old)?;
        if self.addressed() || old.addressed() || target.addressed() {
            return None;
        }
        if old.shares_layout(target) {
            return Some(self.clone());
        }
        let (item, parents) = target.function_at(change.bytes.old.start)?;
        let block = item.child(Kind::Block)?;
        if item.kind() != Kind::FnItem
            || block.span() != change.bytes.old
            || item.end_index() != block.end_index()
        {
            return None;
        }
        let start = block.index();
        let stop = block.end_index();
        let next = start.checked_add(change.next - change.start)?;
        let len = next.checked_add(target.root().end_index() - stop)?;
        let shift = |n: u32| {
            n.checked_sub(change.bytes.old.end)?
                .checked_add(change.bytes.end)
        };
        let mut elems = Vec::with_capacity(len as usize);
        let prior = target.flat();
        elems.extend_from_slice(&prior[..start as usize]);
        for i in [0, item.index()]
            .into_iter()
            .chain(parents.into_iter().flatten())
        {
            let i = i as usize;
            elems[i].end = shift(elems[i].end)?;
            elems[i].next = next + (elems[i].next - stop);
        }
        for e in &self.flat()[change.start as usize..change.next as usize] {
            elems.push(Elem {
                next: start + (e.next - change.start),
                ..*e
            });
        }
        for e in &prior[stop as usize..] {
            elems.push(Elem {
                start: shift(e.start)?,
                end: shift(e.end)?,
                next: next + (e.next - stop),
                kind: e.kind,
            });
        }
        let mut tree = Tree {
            elems: elems.into(),
            offsets: None,
            slots: None,
            body_parent: None,
        };
        tree.record_body(target, block, next, change.bytes.end);
        Some(tree)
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
            slots: self.slots.clone(),
            body_parent: None,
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

    /// Function containing a byte, and enclosing impl/list addresses for a method.
    pub fn function_at(&self, byte: u32) -> Option<(Node<'_>, Option<[u32; 2]>)> {
        let covers = |n: &Node<'_>| n.span().start <= byte && byte < n.span().end;
        let top = self.root().children().find(covers)?;
        let (item, parents) = if top.kind() == Kind::ImplItem {
            let list = top.child(Kind::ItemList)?;
            (
                list.children().find(covers)?,
                Some([top.index(), list.index()]),
            )
        } else {
            (top, None)
        };
        (item.kind() == Kind::FnItem).then_some((item, parents))
    }

    /// Finalize a selected module after all structural rewrites. Local
    /// preorder numbers stay contiguous within each declaration, but edits
    /// no longer renumber its siblings. Node handles remain revision-local.
    pub fn address_functions(&mut self) {
        if self.slots.is_some() {
            return;
        }
        let mut starts = Vec::new();
        for item in self.root().children() {
            starts.push(item.index);
            match item.kind() {
                Kind::FnItem => {}
                Kind::ImplItem => {
                    let Some(list) = item.child(Kind::ItemList) else {
                        return;
                    };
                    // Give the closing brace its own region too.
                    starts.extend(list.children().map(|n| n.index));
                }
                Kind::StructItem | Kind::EnumItem => {}
                _ => return,
            }
        }
        if starts.len() > ((u32::MAX - 1) / STRIDE) as usize
            || starts.iter().enumerate().any(|(i, &start)| {
                starts
                    .get(i + 1)
                    .copied()
                    .unwrap_or(self.elems.len() as u32)
                    - start
                    > STRIDE
            })
        {
            return;
        }
        self.slots = Some(Arc::new(starts));
    }

    pub fn addressed(&self) -> bool {
        self.slots.is_some()
    }

    /// Convert a packed index saved before finalization.
    pub fn address(&self, dense: u32) -> u32 {
        let Some(starts) = &self.slots else {
            return dense;
        };
        if dense == 0 {
            return 0;
        }
        let slot = starts.partition_point(|&i| i <= dense) - 1;
        1 + slot as u32 * STRIDE + (dense - starts[slot])
    }

    pub fn root(&self) -> Node<'_> {
        Node {
            tree: self,
            index: 0,
            bias: 0,
        }
    }

    /// The node at an address that Node::index gave.
    pub fn node(&self, address: u32) -> Node<'_> {
        let index = match &self.slots {
            Some(starts) if address != 0 => {
                let slot = ((address - 1) / STRIDE) as usize;
                let start = starts[slot];
                let i = start + (address - 1) % STRIDE;
                assert!(
                    i < starts
                        .get(slot + 1)
                        .copied()
                        .unwrap_or(self.elems.len() as u32)
                );
                i
            }
            _ => address,
        };
        assert!((index as usize) < self.elems.len());
        Node {
            tree: self,
            index,
            bias: address - index,
        }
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
        self.root().subtree()
    }

    /// Project the direct declarations of a source or inline module.
    /// Module declarations are handled by the loader before name resolution.
    pub fn module_items(&self, node: Node<'_>) -> Tree {
        // A physical leaf module is already the projection. Keeping the
        // parsed allocation also preserves the parent of a body splice
        // when the loader has to rediscover a multi-file package.
        if node.index() == 0
            && node.kind() == Kind::File
            && node
                .children()
                .all(|n| !n.is_token() && !n.kind().is_module_declaration())
        {
            return node.tree.clone();
        }
        let mut elems = vec![Elem {
            kind: Kind::File,
            start: node.span().start,
            end: node.span().end,
            next: 0,
        }];
        for item in node
            .children()
            .filter(|n| !n.is_token() && !n.kind().is_module_declaration())
        {
            item.append_to(&mut elems);
        }
        elems[0].next = elems.len() as u32;
        Tree {
            slots: None,
            body_parent: None,
            offsets: None,
            elems: elems.into(),
        }
    }

    /// Append separately parsed declarations to a module. Original indices
    /// and source spans stay stable. The suffix is placed at `offset` in text.
    pub fn append_items(&mut self, suffix: &Tree, offset: u32) {
        // Comparison derives run after name collection. Preserve all
        // published addresses and give the generated suffix a contiguous
        // tail, even for a generated implementation larger than a slot.
        // Expanded files do not participate in live body replay.
        if let Some(starts) = &mut self.slots {
            let begin = self.elems.len() as u32;
            let end = begin
                .checked_add(suffix.elems.len() as u32 - 1)
                .expect("module too large");
            let starts = Arc::make_mut(starts);
            starts.extend((begin..end).step_by(STRIDE as usize));
            assert!(
                starts.len() <= ((u32::MAX - 1) / STRIDE) as usize,
                "module too large"
            );
        }
        self.body_parent = None;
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
    pub fn index(self) -> u32 {
        self.index + self.bias
    }

    /// Exclusive address bound. Functions have dense ranges even inside an impl.
    pub fn end_index(self) -> u32 {
        if self.index == 0
            && let Some(slots) = &self.tree.slots
        {
            return 1 + slots.len() as u32 * STRIDE;
        }
        if self.tree.addressed() && matches!(self.kind(), Kind::ImplItem | Kind::ItemList) {
            return self.tree.address(self.elem().next - 1) + 1;
        }
        self.elem().next + self.bias
    }

    /// Stable exclusive bound for classifying dependencies on a top-level body.
    pub fn declaration_limit(self) -> u32 {
        if self.tree.addressed() && self.index != 0 {
            if self.elem().next == self.tree.elems.len() as u32 {
                self.tree.root().end_index()
            } else {
                self.tree.address(self.elem().next)
            }
        } else {
            self.end_index()
        }
    }

    /// A monotone walk may skip entire methods. Consume each crossed
    /// region once, without searching the address table for every child.
    fn cursor(self) -> impl FnMut(u32) -> Node<'t> {
        let mut bias = self.bias;
        let mut slot = if self.index == 0 {
            0
        } else {
            ((self.index() - 1) / STRIDE + 1) as usize
        };
        let regions =
            self.tree.slots.as_deref().filter(|_| {
                self.index == 0 || matches!(self.kind(), Kind::ImplItem | Kind::ItemList)
            });
        move |index| {
            if let Some(starts) = regions {
                while let Some(&start) = starts.get(slot)
                    && start <= index
                {
                    bias = 1 + slot as u32 * STRIDE - start;
                    slot += 1;
                }
            }
            Node {
                tree: self.tree,
                index,
                bias,
            }
        }
    }

    /// Iterate allocated nodes, including the root, skipping address gaps.
    pub fn subtree(self) -> impl Iterator<Item = Node<'t>> {
        (self.index..self.elem().next).map(self.cursor())
    }

    fn elem(self) -> &'t Elem {
        &self.tree.elems[self.index as usize]
    }

    pub(crate) fn elements(self) -> &'t [Elem] {
        &self.tree.flat()[self.index as usize..self.elem().next as usize]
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
        let end = self.elem().next;
        let mut cursor = self.cursor();
        std::iter::from_fn(move || {
            while at < end {
                let child = cursor(at);
                if crate::identity::is_declaration(child.kind()) {
                    at = child.elem().next;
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
        let mut cursor = self.cursor();
        std::iter::from_fn(move || {
            if at >= end {
                return None;
            }
            let child = cursor(at);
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

#[cfg(test)]
mod tests {
    use crate::parse_module;

    #[test]
    fn live_addresses_are_dense_inside_a_function_and_stable_after_it() {
        let mut last = None;
        for body in ["1u32", "let n = 2u32; n", "g()"] {
            let source = format!("fn f() -> u32 {{ {body} }} fn g() -> u32 {{ 3u32 }}");
            let mut tree = parse_module(&source).tree;
            let dense = tree.clone();
            tree.address_functions();
            assert!(tree.addressed());
            assert_eq!(tree.dump(&source), dense.dump(&source));
            assert_eq!(tree.all().count(), dense.len());
            for (i, n) in tree.all().enumerate() {
                assert_eq!(tree.address(i as u32), n.index());
                let found = tree.node(n.index());
                assert_eq!((found.span(), found.kind()), (n.span(), n.kind()));
            }
            let mut declarations = tree.root().declarations();
            let f = declarations.next().unwrap();
            let g = declarations.next().unwrap();
            assert_eq!(f.declaration_limit(), g.index());
            assert!(f.subtree().map(|n| n.index()).eq(f.index()..f.end_index()));
            assert_eq!(*last.get_or_insert(g.index()), g.index());
        }
        let body = "let x = 2u32; ".repeat(1100);
        let mut tree = parse_module(&format!("fn huge() -> u32 {{ {body} x }}")).tree;
        tree.address_functions();
        assert!(!tree.addressed());
    }
}
