//! Resolution inputs to checking a computed expression (RFC 0016).
//!
//! A reference inside a splice is a read of the code that builds the
//! template. A reference around it belongs to the template. Keep the
//! original file and node numbers so the checker can use the existing
//! resolution, including imports and local shadowing, in both programs.

pub use crate::module_macros::Record;
use crate::{Def, FileId, ItemId, ItemKind, Resolved, Use};
use proverb_syntax::{Kind as K, Node};

/// A nested trait list occupies a separate parameter from named options.
/// Use the opening delimiter so even an empty list counts, while an
/// ordinary option named "derive" remains an expression.
pub fn nested_derives<'a>(bound: Node<'a>, source: &str) -> Option<Node<'a>> {
    bound.child(K::DeriveArgs)?.children().find(|arg| {
        arg.kind() == K::DeriveArg
            && arg.child(K::LParen).is_some()
            && arg
                .child(K::Ident)
                .is_some_and(|key| key.text(source) == "derive")
    })
}

#[derive(Debug)]
pub struct ExpressionBody {
    pub file: FileId,
    /// The declaration is a macro callable with `!`. Otherwise it is a
    /// function with a directly written code type in its signature.
    pub entry: bool,
    /// Resolved names in the macro's own code, including the expressions
    /// inside splices. These are only the direct source reads. Method,
    /// proof and instance dependencies still come from checking.
    pub evaluation: Vec<Use>,
    /// One template per quote, in source order.
    pub templates: Vec<Template>,
    /// Alternating boundaries of generated code and evaluation. Caller
    /// arguments and computed locals stay outside generated code.
    transitions: Vec<u32>,
}

#[derive(Debug)]
pub struct Template {
    pub node: u32,
    pub splices: Vec<u32>,
    pub generated: Vec<Use>,
    /// A fill is placed in this enclosing quote. The branch may use
    /// locals bound there, including locals forwarded by another fill.
    pub outer: Option<u32>,
    pub bindings: Vec<u32>,
}

/// The driver reserves this family of *invented* record identities for
/// closures created in a computation. A written identifier has no map entry.
pub const GUEST_CALLBACK: &str = "ProverbCallbackGuest";

pub fn guest_declaration(text: &proverb_syntax::SourceText, at: Node<'_>) -> bool {
    let Some(map) = text.map() else { return false };
    let Some(owner) = std::iter::successors(Some(at), |n| n.parent())
        .find(|n| matches!(n.kind(), K::StructItem | K::ImplItem))
    else {
        return false;
    };
    let head = match owner.kind() {
        K::StructItem => owner.child(K::Ident),
        _ => owner
            .children()
            .skip_while(|n| n.kind() != K::For)
            .find(|n| n.kind() == K::PathType),
    };
    head.is_some_and(|n| {
        n.text(text).starts_with(GUEST_CALLBACK)
            && map
                .names_in(n.span())
                .iter()
                .any(|name| name.at.start == n.span().start)
    })
}

impl Resolved {
    /// Nominal code types shared by source splitting and signature
    /// classification. A helper can mention only one of these markers.
    pub fn code_stages(&self) -> [Option<ItemId>; 22] {
        [
            self.world.lang_item("macros.expr"),
            self.world.lang_item("macros.const_array"),
            self.world.lang_item("macros.name"),
            self.world.lang_item("macros.error"),
            self.world.lang_item("macros.fragments"),
            self.world.lang_item("macros.var"),
            self.world.lang_item("macros.struct"),
            self.world.lang_item("macros.field"),
            self.world.lang_item("macros.param"),
            self.world.lang_item("macros.attrs"),
            self.world.lang_item("macros.type"),
            self.world.lang_item("macros.some"),
            self.world.lang_item("macros.impl"),
            self.world.lang_item("macros.record"),
            self.world.lang_item("macros.generated_enum"),
            self.world.lang_item("macros.enum"),
            self.world.lang_item("macros.variant"),
            self.world.lang_item("macros.trait"),
            self.world.lang_item("macros.binding"),
            self.world.lang_item("macros.pattern"),
            self.world.lang_item("macros.payload"),
            self.world.lang_item("macros.generic"),
        ]
    }

    /// Inspect a requested top-level declaration only. This operation
    /// writes nothing to the shared resolution or the toolchain image.
    /// It is a source split, not authority to execute a declaration.
    /// An indirect reference to a code type through an alias needs the
    /// type checker's classification.
    pub fn expression_body(&self, id: ItemId) -> Option<ExpressionBody> {
        let item = self.world.item(id);
        if !matches!(item.kind, ItemKind::Macro | ItemKind::Fn) {
            return None;
        }
        let file = item.file;
        let tree = &self.world.file(file).parsed.tree;
        let decl = tree.node(item.node);
        decl.child(K::Block)?;
        let entry = item.kind == ItemKind::Macro;
        let uses = &self.files[file.0 as usize].uses;
        if !entry {
            self.world.lang_item("macros.expr")?;
            let stages = self.code_stages();
            let sequence = |id| {
                let item = self.world.item(id);
                item.kind == ItemKind::Type
                    && crate::package::fragment_alias_tag(&item.name)
                        .is_some_and(|tag| self.world.is_lang(id, tag))
            };
            if !decl
                .children()
                .filter(|n| matches!(n.kind(), K::Params | K::Ret))
                .any(|n| {
                    uses.within(n.index()..n.end_index())
                        .iter()
                        .any(|u| matches!(u.def, Def::Item(id) if stages.contains(&Some(id)) || sequence(id)))
                })
            {
                return None;
            }
        }
        self.split_computation(file, decl, entry)
    }

    pub fn callback_body(&self, file: FileId, at: u32) -> Option<ExpressionBody> {
        let src = self.world.file(file);
        let decl = src.parsed.tree.node(at);
        if !guest_declaration(&src.text, decl) {
            return None;
        }
        self.split_computation(file, decl, false)
    }

    fn split_computation(
        &self,
        file: FileId,
        decl: Node<'_>,
        entry: bool,
    ) -> Option<ExpressionBody> {
        let block = decl.child(K::Block)?;
        let uses = &self.files[file.0 as usize].uses;
        let mut body = ExpressionBody {
            file,
            entry,
            evaluation: vec![],
            templates: vec![],
            transitions: vec![],
        };
        let mut names = uses.within(block.index()..block.end_index());
        body.split(block, None, None, &mut names);
        let stages = &body.transitions;
        debug_assert!(names.is_empty());
        // Resolve each capture in the declaring quote's scope. Work
        // backwards so an intervening branch forwards even a binding
        // that it does not read itself.
        for i in (0..body.templates.len()).rev() {
            let (earlier, here) = body.templates.split_at_mut(i);
            let branch = &mut here[0];
            let Some(outer) = branch.outer else { continue };
            let Ok(index) = earlier.binary_search_by_key(&outer, |q| q.node) else {
                continue;
            };
            let parent = &mut earlier[index];
            for u in &branch.generated {
                if let Def::Local(l) = u.def
                    && !l.type_namespace
                    && l.decl < branch.node
                    && generated(stages, l.decl)
                {
                    branch.bindings.push(l.decl);
                }
            }
            branch.bindings.sort_unstable();
            branch.bindings.dedup();
            parent
                .bindings
                .extend(branch.bindings.iter().copied().filter(|&decl| decl < outer));
        }
        Some(body)
    }
}

fn generated(transitions: &[u32], at: u32) -> bool {
    transitions.partition_point(|&start| start <= at) % 2 == 1
}

impl ExpressionBody {
    /// Did the template introduce the binding, or can the evaluator
    /// read it? No lookup by spelling or walk to the file root.
    pub fn in_template(&self, at: u32) -> bool {
        generated(&self.transitions, at)
    }

    fn split(
        &mut self,
        n: Node<'_>,
        quote: Option<usize>,
        mut enclosing: Option<u32>,
        names: &mut &[Use],
    ) {
        let current = match n.kind() {
            K::TemplateExpr => {
                let index = self.templates.len();
                self.templates.push(Template {
                    node: n.index(),
                    splices: vec![],
                    generated: vec![],
                    outer: enclosing
                        .take()
                        .filter(|_| n.child(K::TemplateOpen).is_none()),
                    bindings: vec![],
                });
                Some(index)
            }
            K::Splice => {
                if let Some(i) = quote {
                    self.templates[i].splices.push(n.index());
                    enclosing = n
                        .child(K::IfExpr)
                        .or_else(|| n.child(K::MatchExpr))
                        .or_else(|| n.child(K::ForExpr))
                        .and_then(|code| code.child(K::Dollar))
                        .map(|_| self.templates[i].node);
                }
                None
            }
            _ => quote,
        };
        let crossing = current.is_some() != quote.is_some();
        if crossing {
            self.transitions.push(n.index());
        }
        while let Some((first, rest)) = names.split_first()
            && first.at == n.index()
        {
            match current {
                Some(i) => self.templates[i].generated.push(*first),
                None => self.evaluation.push(*first),
            }
            *names = rest;
        }
        for child in n.children() {
            self.split(child, current, enclosing, names);
        }
        if crossing {
            self.transitions.push(n.end_index());
        }
    }
}
