//! Logical code in typed trees: propositions, contract entries and the
//! terms they are made of (`logic.prop`, `fn.contract`).
//!
//! Everything elaboration needs is explicit in the tree. A runtime value
//! read in logical code is a `Model` node typed at its model; a `bool`
//! where a proposition is expected is `b === true`; a proof type carries
//! its proposition as a term of the declaration's term table.

use super::{Emit, R, fn_path, unsupported};
use crate::items::Mode;
use crate::ty::Kind;
use crate::{FnSig, GenericKind};
use proverb_resolve::Def;
use proverb_syntax::{Kind as K, Node};
use proverb_typed as t;

/// Resolved target of the implicit integer-to-natural call. A private
/// program needs the same declaration and proof obligation as a full one.
pub(super) fn nat_conversion(
    resolved: &super::Resolved,
    sigs: &super::Sigs,
) -> Option<super::FnId> {
    let item = resolved.world.lang_item("int.to_nat")?;
    sigs.fn_of_item.get(&item).copied()
}

/// What follows `by` (`logic.prove.strategy`).
pub(super) enum Evidence {
    Proof(Box<t::Expr>),
    /// None for std's `check`.
    Strategy(Option<t::Strategy>),
}

impl<'a> Emit<'a> {
    /// `@( P )`: the type of a proof of `P`, its proposition in the term
    /// table.
    pub(super) fn proof_ty(&mut self, pt: Node<'a>) -> R<t::TyId> {
        let term = if let Some(path) = pt.child(K::PathType) {
            self.named_prop(path)?
        } else {
            // `@true` and `@false` are `@(true)` and `@(false)`
            let Some(p) = pt.child(K::ParenExpr).or_else(|| pt.child(K::Lit)) else {
                return unsupported(pt, "a proposition named by its declaration");
            };
            let was = std::mem::replace(&mut self.logic, true);
            let term = self.prop(p);
            if let Ok(term) = &term {
                self.public_proposition(p, term.node);
            }
            self.logic = was;
            term?
        };
        let id = t::TermId(self.terms.len() as u32);
        self.terms.push(term);
        Ok(self.intern(t::Ty::Proof(id)))
    }

    /// `False` and `True`, the logic's own propositions: a literal at
    /// `Prop`, not a `bool` compared with `true`.
    fn prop_lit(&mut self, path: Node<'a>) -> Option<t::Expr> {
        let Some(Def::Planned(i)) = self.def_of_path(path) else {
            return None;
        };
        let name @ ("False" | "True") = proverb_resolve::names::PLANNED[i as usize].0 else {
            return None;
        };
        let ty = self.intern(t::Ty::Prop);
        Some(t::Expr {
            node: t::NodeId(path.index()),
            ty,
            role: t::Role::Prop,
            kind: t::ExprKind::Lit(t::Lit::Bool(name == "True")),
        })
    }

    /// `@p`: the proposition a local of this declaration names, a logical
    /// one as it is, a runtime `bool` as `c === true`.
    fn named_prop(&mut self, path: Node<'a>) -> R<t::Expr> {
        if let Some(e) = self.prop_lit(path) {
            return Ok(e);
        }
        if let Some(Def::Item(item)) = self.variant_def(path)
            && self.resolved.world.item(item).kind == proverb_resolve::ItemKind::Prop
        {
            return self.prop_app(path, item, path.child(K::ValueArgs));
        }
        let Some(Def::Local(l)) = self.def_of_path(path) else {
            return unsupported(path, "a proposition named by its declaration");
        };
        let Some(&id) = self.local_index.get(&l.decl) else {
            return unsupported(path, "a name bound outside this declaration");
        };
        let Some(&checked) = self.body.exprs.get(&path.index()) else {
            return unsupported(path, "an expression the compiler could not type");
        };
        let ty = self.locals[id.0 as usize].ty;
        let local = t::Expr {
            node: t::NodeId(path.index()),
            ty,
            role: self.role(ty),
            kind: t::ExprKind::Local(id),
        };
        if self.view.kind(checked).logical() {
            return Ok(self.as_expected(path, local));
        }
        let Some(model) = self.model_ty(path, checked)? else {
            return unsupported(path, "a value whose model the compiler does not compute");
        };
        let read = t::Expr {
            node: t::NodeId(path.index()),
            ty: model,
            role: t::Role::Term,
            kind: t::ExprKind::Model(Box::new(t::Expr {
                role: t::Role::Runtime,
                ..local
            })),
        };
        Ok(self.as_expected(path, read))
    }

    /// The tuple type written at `syntax` with named components, which
    /// checking found to have the parts `l`: one local per named
    /// component, declared for the types after it, each part as written.
    pub(super) fn dependent_tuple_ty(
        &mut self,
        syntax: Node<'a>,
        l: crate::ty::List,
    ) -> R<t::TyId> {
        let parts = self.view.list(l).to_vec();
        let written: Vec<(Option<Node<'a>>, Node<'a>)> = syntax
            .children()
            .filter_map(|c| match c.kind() {
                K::Param => Some((
                    c.child(K::Ident),
                    c.children().find(|t| t.kind().is_type_node())?,
                )),
                k if k.is_type_node() => Some((None, c)),
                _ => None,
            })
            .collect();
        if written.len() != parts.len() {
            return unsupported(
                syntax,
                "a tuple type with a part the compiler could not read",
            );
        }
        self.components.push(Vec::new());
        let lowered = (|| {
            let mut tys = Vec::with_capacity(parts.len());
            let mut names = Vec::with_capacity(parts.len());
            for ((name, w), part) in written.into_iter().zip(parts) {
                let ty = self.written_ty(w, part)?;
                let local = name.map(|n| self.declare(n, n.text(self.text), ty, false));
                if let Some(frame) = self.components.last_mut() {
                    frame.push(name.map_or(u32::MAX, |n| n.index()));
                }
                tys.push(ty);
                names.push(local);
            }
            Ok(self.intern(t::Ty::Dependent { parts: tys, names }))
        })();
        self.components.pop();
        lowered
    }

    /// The type written at `syntax`, which checking found to be `ty`: a
    /// proof type takes its proposition from what is written.
    pub(super) fn written_ty(&mut self, syntax: Node<'a>, ty: crate::ty::Ty) -> R<t::TyId> {
        let id = self.read_written_ty(syntax, ty)?;
        self.note_bounds(id, ty);
        Ok(id)
    }

    fn read_written_ty(&mut self, syntax: Node<'a>, ty: crate::ty::Ty) -> R<t::TyId> {
        let syntax = syntax.unparenthesized_type();
        if syntax.kind() == K::ProofType {
            return self.proof_ty(syntax);
        }
        if self.view.kind(ty) == Kind::Proof {
            // Snap is the identity on proofs. The compact type retains
            // only Proof, so recover its proposition under the resolved
            // constructor, including an imported alias or nested Snap.
            if let Some(Def::Builtin(i)) = self.def_of_path(syntax)
                && proverb_resolve::names::BUILTIN[i as usize].0 == "Snap"
                && let Some(args) = crate::items::last_args(syntax)
                && let Some(arg) = args.children().find(|c| c.kind().is_type_node())
            {
                return self.written_ty(arg, ty);
            }
            return unsupported(syntax, "a proof type inside another type");
        }
        // `&T` as a parameter's type: its mode is the parameter's
        if syntax.kind() == K::RefType
            && let Some(inner) = syntax.children().find(|c| c.kind().is_type_node())
        {
            return self.written_ty(inner, ty);
        }
        if syntax.kind() == K::ArrayType
            && let Kind::Array(elem, len) = self.view.kind(ty)
            && let Some(written) = syntax.children().find(|c| c.kind().is_type_node())
        {
            let len = self.length(syntax, len, None)?;
            let elem = self.written_ty(written, elem)?;
            return Ok(self.intern(t::Ty::Array { elem, len }));
        }
        // A proof in an arrow can mention an enclosing parameter. Its
        // compact type has forgotten which one, just as for a tuple.
        if syntax.kind() == K::ArrowType
            && let Kind::Arrow(param, ret) = self.view.kind(ty)
        {
            let mut parts = syntax.children().filter(|c| c.kind().is_type_node());
            if let (Some(a), Some(b)) = (parts.next(), parts.next()) {
                let param = self.written_ty(a, param)?;
                let ret = self.written_ty(b, ret)?;
                return Ok(self.intern(t::Ty::Arrow { param, ret }));
            }
        }
        // a tuple whose components have names: each name a local the
        // later components' types read (`types.tuple.dependent`)
        if dependent_tuple(syntax)
            && let Kind::Tuple(l) = self.view.kind(ty)
        {
            return self.dependent_tuple_ty(syntax, l);
        }
        if syntax.kind() == K::FnType
            && let Kind::FnPtr(list, ret, false) = self.view.kind(ty)
            && let Some(id) = self.written_pointer_ty(syntax, list, ret)?
        {
            return Ok(id);
        }
        // a tuple's parts, each as written
        if syntax.kind() == K::TupleType
            && let Kind::Tuple(l) = self.view.kind(ty)
        {
            let parts = self.view.list(l).to_vec();
            let written: Vec<Node<'a>> = syntax
                .children()
                .filter(|c| c.kind().is_type_node())
                .collect();
            if written.len() == parts.len() {
                let parts = written
                    .into_iter()
                    .zip(parts)
                    .map(|(w, p)| self.written_ty(w, p))
                    .collect::<R<Vec<_>>>()?;
                return Ok(self.intern(t::Ty::Tuple(parts)));
            }
        }
        // a generic type applied to a tuple with named components, such as
        // `Option<(x: u32, @(x < n))>`: each argument as written
        // (`types.tuple.dependent`)
        if syntax.kind() == K::PathType
            && let Kind::Adt(item, l) = self.view.kind(ty)
            && self
                .sigs
                .adts
                .get(&item)
                .is_some_and(|a| a.indices.is_empty())
            && let Some(args) = crate::items::last_args(syntax)
            && args.children().any(|a| names_components(a))
        {
            let parts = self.view.list(l).to_vec();
            let written: Vec<Node<'a>> = args
                .children()
                .filter(|c| c.kind().is_type_node())
                .collect();
            if written.len() == parts.len() {
                let args = written
                    .into_iter()
                    .zip(parts)
                    .map(|(w, p)| self.written_ty(w, p))
                    .collect::<R<Vec<_>>>()?;
                let path = self.path(super::item_path(self.resolved, self.sigs, item));
                return Ok(self.intern(t::Ty::Adt {
                    path,
                    args,
                    indices: vec![],
                }));
            }
        }
        // `ModelOf<X>`: `X` as written, so an indexed projection inside
        // (`ModelOf<Self::Inside<{k}>>`) keeps its index terms
        if syntax.kind() == K::PathType
            && let Kind::Associated(tr, _, l, _) = self.view.kind(ty)
            && Some(tr) == self.sigs.model_trait
            && let Some(Def::Planned(i)) = self.def_of_path(syntax)
            && proverb_resolve::names::PLANNED[i as usize].0 == "ModelOf"
            && let [inner] = self.view.list(l)[..]
            && let Some(args) = crate::items::last_args(syntax)
            && let [arg] = args
                .children()
                .filter(|c| c.kind().is_type_node())
                .collect::<Vec<_>>()[..]
        {
            let id = self.ty(syntax, ty)?;
            if let t::Ty::Assoc {
                r#trait,
                name,
                indices,
                ..
            } = self.tys[id.0 as usize].clone()
            {
                let inner = self.written_ty(arg, inner)?;
                return Ok(self.intern(t::Ty::Assoc {
                    r#trait,
                    name,
                    args: vec![inner],
                    indices,
                }));
            }
            return Ok(id);
        }
        if let Some(id) = self.written_logical_args(syntax, ty)? {
            return Ok(id);
        }
        let id = self.ty(syntax, ty)?;
        if let Kind::Adt(item, _) = self.view.kind(ty)
            && self
                .sigs
                .adts
                .get(&item)
                .is_some_and(|a| !a.indices.is_empty())
            && let t::Ty::Adt {
                path,
                args,
                indices,
            } = self.tys[id.0 as usize].clone()
        {
            if syntax.child(K::ValueArgs).is_none() {
                // `Self` in an implementation for an indexed record is the
                // record with the indices its header writes.
                if matches!(self.def_of_path(syntax), Some(Def::SelfType))
                    && let Some(own) = self.impl_self_ty(syntax, ty)?
                {
                    return Ok(own);
                }
                if !matches!(self.def_of_path(syntax), Some(Def::Item(id)) if id == item) {
                    return unsupported(syntax, "an indexed record behind an indirect type");
                }
                return Err(super::Unsupported {
                    node: syntax.index(),
                    what: "missing record indices".into(),
                    problem: Some(super::SourceProblem::MissingRecordIndices),
                });
            }
            return self.indexed_ty(syntax, path, args, indices);
        }
        self.with_indices(syntax, id)
    }

    /// A struct or enum type whose logical argument the signature could
    /// not read, `t: Token<k>` with `k` a field before it
    /// (`types.param.index`): each such argument as the term written,
    /// read in the scope of the locals declared so far. The same for a type
    /// with such an argument further in, `Option<Ref<k, T>>`. `None` when
    /// every argument is known.
    fn written_logical_args(&mut self, syntax: Node<'a>, ty: crate::ty::Ty) -> R<Option<t::TyId>> {
        let Kind::Adt(item, l) = self.view.kind(ty) else {
            return Ok(None);
        };
        let parts = self.view.list(l).to_vec();
        let Some(adt) = self.sigs.adts.get(&item) else {
            return Ok(None);
        };
        let logical: Vec<bool> = adt
            .generics
            .iter()
            .map(|g| g.kind == crate::items::GenericKind::Logical)
            .collect();
        let own = (parts.iter().zip(&logical))
            .any(|(&p, &lg)| lg && matches!(self.view.kind(p), Kind::Unknown));
        let inner = || {
            adt.indices.is_empty()
                && matches!(self.def_of_path(syntax), Some(Def::Item(id)) if id == item)
                && (parts.iter().zip(&logical)).any(|(&p, &lg)| !lg && self.unread_index(p))
        };
        if logical.len() != parts.len() || !(own || inner()) {
            return Ok(None);
        }
        let Some(written) = crate::items::last_args(syntax) else {
            return Ok(None);
        };
        let written: Vec<Node<'a>> = written
            .children()
            .filter(|c| !c.is_token() && c.kind() != K::TypeBinding)
            .collect();
        if written.len() != parts.len() {
            return Ok(None);
        }
        let (mut types, mut indices) = (Vec::new(), Vec::new());
        for ((&part, &lg), &w) in parts.iter().zip(&logical).zip(&written) {
            if !lg {
                types.push(self.written_ty(w, part)?);
            } else if matches!(self.view.kind(part), Kind::Unknown) {
                // a variable or a literal (`types.param.index`)
                let reader = crate::items::Reader::new(self.resolved);
                let term = match crate::items::index_binding(&reader, self.file, w) {
                    Some(decl) => match self.local_index.get(&decl) {
                        Some(&local) => t::Expr {
                            node: t::NodeId(w.index()),
                            ty: self.locals[local.0 as usize].ty,
                            role: t::Role::Term,
                            kind: t::ExprKind::Local(local),
                        },
                        None => return unsupported(w, "an index that is not a parameter in scope"),
                    },
                    None => {
                        let was = std::mem::replace(&mut self.logic, true);
                        let term = self.term(w);
                        self.logic = was;
                        term?
                    }
                };
                indices.push(t::TermId(self.terms.len() as u32));
                self.terms.push(term);
            } else {
                indices.push(self.index_arg(w, part)?);
            }
        }
        let path = self.path(super::item_path(self.resolved, self.sigs, item));
        Ok(Some(self.intern(t::Ty::Adt {
            path,
            args: types,
            indices,
        })))
    }

    /// Whether the signature could not read a logical argument somewhere in
    /// `ty`, which only what is written gives.
    fn unread_index(&self, ty: crate::ty::Ty) -> bool {
        match self.view.kind(ty) {
            Kind::Tuple(l) => self.view.list(l).iter().any(|&p| self.unread_index(p)),
            Kind::Array(elem, _) | Kind::Slice(elem) => self.unread_index(elem),
            Kind::Adt(item, l) => {
                let parts = self.view.list(l);
                self.sigs.adts.get(&item).is_some_and(|adt| {
                    adt.generics.len() == parts.len()
                        && (adt.generics.iter().zip(parts)).any(|(g, &p)| match g.kind {
                            crate::items::GenericKind::Logical => {
                                matches!(self.view.kind(p), Kind::Unknown)
                            }
                            _ => self.unread_index(p),
                        })
                })
            }
            _ => false,
        }
    }

    /// Keep checked index expressions in the local term table, distinct
    /// from the nominal type's ordinary type arguments.
    fn indexed_ty(
        &mut self,
        syntax: Node<'a>,
        path: t::PathId,
        type_args: Vec<t::TyId>,
        mut indices: Vec<t::TermId>,
    ) -> R<t::TyId> {
        let Some(args) = syntax.child(K::ValueArgs) else {
            return unsupported(syntax, "a permission without its indices");
        };
        for arg in args.children().filter(|c| !c.is_token()) {
            let was = std::mem::replace(&mut self.logic, true);
            let term = self.term(arg);
            self.logic = was;
            let term = term?;
            indices.push(t::TermId(self.terms.len() as u32));
            self.terms.push(term);
        }
        Ok(self.intern(t::Ty::Adt {
            path,
            args: type_args,
            indices,
        }))
    }

    /// An associated type written with index terms, `A::Bound<{P}>`: the
    /// type with them, each in the term table.
    pub(super) fn with_indices(&mut self, syntax: Node<'a>, id: t::TyId) -> R<t::TyId> {
        let uses = &self.resolved.files[self.file.0 as usize].uses;
        let names = |tok: u32| uses.def(tok);
        let Some(blocks) = crate::check::index_terms(syntax, &names) else {
            return Ok(id);
        };
        let t::Ty::Assoc {
            r#trait,
            name,
            args,
            ..
        } = self.tys[id.0 as usize].clone()
        else {
            return Ok(id);
        };
        let mut indices = Vec::new();
        for block in blocks {
            let was = std::mem::replace(&mut self.logic, true);
            let term = self.index_term(block);
            self.logic = was;
            let term = term?;
            indices.push(t::TermId(self.terms.len() as u32));
            self.terms.push(term);
        }
        Ok(self.intern(t::Ty::Assoc {
            r#trait,
            name,
            args,
            indices,
        }))
    }

    /// `{e}`: the term `e`; a bare name `p`: the term `p`.
    pub(super) fn index_term(&mut self, block: Node<'a>) -> R<t::Expr> {
        if block.kind() == K::PathType {
            return self.read(block);
        }
        let inner: Vec<Node<'a>> = block.children().filter(|c| !c.is_token()).collect();
        match inner[..] {
            [only] if only.kind() == K::ExprStmt => match only.children().find(|c| !c.is_token()) {
                Some(e) => self.term(e),
                None => unsupported(block, "an empty index term"),
            },
            [only] if only.kind() != K::LetStmt => self.term(only),
            _ => self.term(block),
        }
    }

    /// A proposition: a `bool` there is `b === true`.
    fn public_proposition(&mut self, p: Node<'a>, node: t::NodeId) {
        if self.public.is_none()
            && self.locals.iter().any(|l| {
                self.body.locals.get(&l.node.0).is_some_and(|local| {
                    self.opaque_paths(self.source_type(l.node.0, local.ty), None, &mut vec![])
                        .is_some()
                })
            })
        {
            // Re-read the proposition where source types are still available.
            // In particular an empty constructor has no operand from which
            // its type argument could be reconstructed.
            let names = self.local_index.clone();
            let locals = self.locals.clone();
            self.public = Some(vec![]);
            for (i, l) in locals.iter().enumerate() {
                if let Some(local) = self.body.locals.get(&l.node.0) {
                    let ty = self.source_type(l.node.0, local.ty);
                    if (self.opaque_paths(ty, None, &mut vec![]).is_some()
                        || matches!(self.view.kind(ty), Kind::Std(crate::ty::Std::Snap, _)))
                        && let Ok(ty) = self.ty(p, ty)
                    {
                        self.locals[i].ty = ty;
                    }
                }
            }
            let public = self.prop(p);
            let params = self.public.take().unwrap();
            self.local_index = names;
            self.locals[..locals.len()].clone_from_slice(&locals);
            if !params.is_empty()
                && let Ok(public) = public
            {
                let id = t::TermId(self.terms.len() as u32);
                self.terms.push(public);
                self.public_proofs.insert(node, id);
            }
        }
    }

    pub(super) fn prop(&mut self, n: Node<'a>) -> R<t::Expr> {
        let e = self.term(n)?;
        Ok(self.as_prop(n, e))
    }

    fn as_prop(&mut self, n: Node<'a>, e: t::Expr) -> t::Expr {
        if self.tys[e.ty.0 as usize] != t::Ty::Bool {
            return e;
        }
        let bool_ty = e.ty;
        let truth = t::Expr {
            node: t::NodeId(n.index()),
            ty: bool_ty,
            role: t::Role::Term,
            kind: t::ExprKind::Lit(t::Lit::Bool(true)),
        };
        let prop = self.intern(t::Ty::Prop);
        t::Expr {
            node: t::NodeId(n.index()),
            ty: prop,
            role: t::Role::Prop,
            kind: t::ExprKind::LogicOp {
                op: t::LogicOp::StrictEq,
                args: vec![e, truth],
            },
        }
    }

    fn role(&self, ty: t::TyId) -> t::Role {
        match self.tys[ty.0 as usize] {
            t::Ty::Prop => t::Role::Prop,
            t::Ty::Proof(_) => t::Role::Proof,
            _ => t::Role::Term,
        }
    }

    /// A term of logical code; a `bool` where a proposition is expected
    /// is that proposition, `b === true` (`types.logical.bool`).
    pub(super) fn term(&mut self, n: Node<'a>) -> R<t::Expr> {
        let e = self.term_as_written(n)?;
        Ok(self.as_expected(n, e))
    }

    /// `e` with the coercion the type checker found at `n`, if any.
    fn as_expected(&mut self, n: Node<'a>, mut e: t::Expr) -> t::Expr {
        if self.body.to_nat.binary_search(&n.index()).is_ok() {
            return self.convert_to_nat(n, e);
        }
        if self.body.props.binary_search(&n.index()).is_err() {
            return e;
        }
        match n.kind() {
            // the expectation reaches each branch, where each is coerced:
            // the whole is a proposition
            K::Block | K::IfExpr | K::MatchExpr | K::ParenExpr => {
                if self.tys[e.ty.0 as usize] == t::Ty::Bool {
                    e.ty = self.intern(t::Ty::Prop);
                    e.role = t::Role::Prop;
                }
                e
            }
            _ => self.as_prop(n, e),
        }
    }

    /// An `Int` where a `Nat` is expected: a call of std's `to_nat`, whose
    /// proof of `0 <= e` is a hole for search to fill
    /// (issues/narrowing-conversions.md).
    pub(super) fn convert_to_nat(&mut self, n: Node<'a>, e: t::Expr) -> t::Expr {
        let function = nat_conversion(self.resolved, self.sigs)
            .expect("the type checker converts only when std declares `to_nat`");
        let item = self.path(fn_path(self.resolved, self.sigs, function));
        let ty = self.intern(t::Ty::Nat);
        t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Term,
            kind: t::ExprKind::Call {
                callee: t::Callee {
                    outputs: vec![],
                    item,
                    types: Vec::new(),
                    logical: Vec::new(),
                    impls: Vec::new(),
                    agree: Vec::new(),
                },
                args: vec![e],
                needs: vec![t::Entry::Hole],
            },
        }
    }

    /// `a[i]` in logical code: a call of std's `List::get` on the list `a`
    /// is, or an array's or slice's model, at a `Nat`, its proof that `i`
    /// is within the list to be found (`logic.index`).
    fn logic_index(&mut self, n: Node<'a>) -> R<t::Expr> {
        let parts: Vec<_> = n.children().filter(|c| !c.is_token()).collect();
        let [base, idx] = parts[..] else {
            return unsupported(n, "an index with no base or no index");
        };
        if idx.kind() == K::RangeExpr {
            let range = idx;
            if range.child(K::DotDotEq).is_some() {
                return unsupported(n, "an inclusive range in logical code");
            }
            let (lo, hi) = super::range_ends(range)?;
            let base = self.term(base)?;
            let start = lo.map(|v| self.term(v).map(Box::new)).transpose()?;
            let end = hi.map(|v| self.term(v).map(Box::new)).transpose()?;
            return Ok(t::Expr {
                node: t::NodeId(n.index()),
                ty: base.ty,
                role: t::Role::Term,
                kind: t::ExprKind::IndexRange {
                    base: Box::new(base),
                    start,
                    end,
                    proof: None,
                },
            });
        }
        let Some(function) = self
            .resolved
            .world
            .lang_item("list.get")
            .and_then(|item| self.sigs.fn_of_item.get(&item).copied())
        else {
            return unsupported(n, "an index in logical code without std's `List`");
        };
        let list = self.term(base)?;
        // A captured sequence already holds snapshots. Reading one
        // element must not take its model or snapshot a second time.
        if let t::Ty::Snap(t) = self.tys[list.ty.0 as usize]
            && matches!(
                self.tys[t.0 as usize],
                t::Ty::Array { .. } | t::Ty::Slice(_)
            )
        {
            let ty = self.expr_ty(n)?;
            return Ok(t::Expr {
                node: t::NodeId(n.index()),
                ty,
                role: self.role(ty),
                kind: t::ExprKind::Builtin {
                    name: "sequence.snapshot_index".into(),
                    args: vec![list, self.term(idx)?],
                },
            });
        }
        let elem = match &self.tys[list.ty.0 as usize] {
            t::Ty::Adt { args, .. } if args.len() == 1 => args[0],
            _ => return unsupported(base, "an index of something other than a list"),
        };
        let index = self.term(idx)?;
        let item = self.path(fn_path(self.resolved, self.sigs, function));
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty: elem,
            role: self.role(elem),
            kind: t::ExprKind::Call {
                callee: t::Callee {
                    outputs: vec![],
                    item,
                    types: vec![elem],
                    logical: Vec::new(),
                    impls: Vec::new(),
                    agree: Vec::new(),
                },
                args: vec![list, index],
                needs: vec![t::Entry::Hole],
            },
        })
    }

    fn term_as_written(&mut self, n: Node<'a>) -> R<t::Expr> {
        let kind = match self.plain(n) {
            // A variable denotes a place, even inside a proposition.
            // Apply the same model conversion as for a written local.
            K::Splice
                if self.variable_splice(n)
                    || self.splice_of(n, "macros.payload")
                    || self.witnessed_splice(n) =>
            {
                return self.read(n);
            }
            K::Splice
                if self.splice_of(n, "macros.expr")
                    && let Some(form @ super::macro_code::Form::Quote(_)) = self.form
                    && self.body.exprs.get(&n.index()).is_some_and(|&ty| {
                        matches!(
                            self.view.kind(ty),
                            Kind::Prop | Kind::Proof | Kind::Std(crate::ty::Std::Snap, _)
                        ) || matches!(self.view.kind(ty), Kind::Associated(tr, ..) if Some(tr) == self.sigs.model_trait)
                    }) =>
            {
                return self.staged(n, form, false);
            }
            K::Splice if self.form.is_none() => {
                let Some(code) = Self::template_code(n) else {
                    return unsupported(n, "an empty logical splice");
                };
                if let Some(Def::Local(l)) = self.def_of_path(code)
                    && matches!(
                        l.kind,
                        proverb_resolve::LocalKind::Param | proverb_resolve::LocalKind::SelfValue
                    )
                    && self
                        .node(l.decl)
                        .parent()
                        .and_then(|n| n.parent())
                        .and_then(|n| n.parent())
                        .is_some_and(|n| n.kind() == K::Splice)
                {
                    return self.term(code);
                }
                let e = self.term(code)?;
                if !matches!(e.kind, t::ExprKind::Local(_)) || e.role != t::Role::Prop {
                    return unsupported(n, "a logical splice other than a proposition parameter");
                }
                return Ok(e);
            }
            K::ParenExpr | K::ModelExpr => {
                let Some(inner) = n.children().find(|c| !c.is_token()) else {
                    return unsupported(n, "empty parentheses");
                };
                return self.term(inner);
            }
            K::BinExpr => self.logic_binary(n)?,
            // `f(..)#(p)`: the call with the proofs given (`fn.contract.explicit`)
            K::WithPerms => return self.with_givens(n),
            K::ChainExpr => self.logic_chain(n)?,
            K::PrefixExpr if self.negative_lit_at(n) => return self.lit_term(n),
            K::PrefixExpr => self.logic_prefix(n)?,
            K::QuantExpr => self.quant(n)?,
            K::Lit => return self.lit_term(n),
            K::PathExpr if self.unit_variant(n).is_some() => self.unit_variant(n).unwrap(),
            K::FieldExpr if !self.field_of_place(n) => return self.logic_field(n),
            K::CallExpr | K::PathExpr
                if let Some(&(crate::BuiltinOp::Size(member), at)) =
                    self.body.builtins.get(&n.index()) =>
            {
                let Some(&of) = self.body.exprs.get(&at) else {
                    return unsupported(n, "a size of a type that is not known");
                };
                let of = self.ty(n, of)?;
                let args = match n.kind() {
                    K::CallExpr => Some(
                        n.child(K::Args)
                            .map(crate::check::exprs)
                            .unwrap_or_default()
                            .into_iter()
                            .map(|a| self.term(a))
                            .collect::<R<Vec<_>>>()?,
                    ),
                    _ => None,
                };
                let proof = args.is_some() && matches!(member, t::SizeMember::Equation(_));
                if let t::Ty::Adt { path, .. } = self.tys[of.0 as usize]
                    && !self.sized.contains(&path)
                {
                    self.sized.push(path);
                }
                let kind = t::ExprKind::Size { member, of, args };
                if proof {
                    let ty = self.proof_from_callee(n);
                    return Ok(t::Expr {
                        node: t::NodeId(n.index()),
                        ty,
                        role: t::Role::Proof,
                        kind,
                    });
                }
                kind
            }
            K::PathExpr if crate::items::pointer_width_path(n, self.text, |i| self.def_at(i)) => {
                return Ok(t::Expr {
                    node: t::NodeId(n.index()),
                    ty: self.intern(t::Ty::Nat),
                    role: t::Role::Term,
                    kind: t::ExprKind::LogicOp {
                        op: t::LogicOp::PointerWidth,
                        args: vec![],
                    },
                });
            }
            K::PathExpr
                if self.body.calls.contains_key(&n.index())
                    && self
                        .body
                        .exprs
                        .get(&n.index())
                        .is_some_and(|&ty| matches!(self.view.kind(ty), Kind::Arrow(..))) =>
            {
                t::ExprKind::FnItem(self.any_callee(n)?.1)
            }
            // a logical constant: a call of it (`const.logical`)
            K::PathExpr if self.calls_logic_fn(n) => t::ExprKind::Call {
                callee: self.any_callee(n)?.1,
                args: Vec::new(),
                needs: Vec::new(),
            },
            K::PathExpr | K::CallExpr if self.applied_prop(n).is_some() => {
                let item = self.applied_prop(n).expect("checked above");
                return self.prop_app(n, item, n.child(K::Args));
            }
            K::WitnessExpr => return self.build_proof(n),
            K::PathExpr => match self.prop_lit(n) {
                Some(e) => return Ok(e),
                None => {
                    if let Some(Def::Variant(id, v)) = self.variant_def(n) {
                        self.enum_variant(n, id, v)?;
                    }
                    return self.read(n);
                }
            },
            K::FieldExpr => return self.read(n),
            K::CallExpr if self.tuple_constructor(n).is_some() => {
                let id = self.tuple_constructor(n).unwrap();
                let adt = &self.sigs.adts[&id];
                let names = adt
                    .fields
                    .iter()
                    .map(|f| f.name.clone())
                    .collect::<Vec<_>>();
                let mut fields = Vec::new();
                for (arg, name) in n
                    .child(K::Args)
                    .into_iter()
                    .flat_map(|l| l.children())
                    .filter(|c| !c.is_token())
                    .zip(names)
                {
                    fields.push((name, self.term(arg)?));
                }
                t::ExprKind::Struct { fields, base: None, definition: None }
            }
            K::CallExpr if self.variant_callee(n).is_some() => self.logic_variant(n)?,
            K::CallExpr if self.applies_proof(n) => return self.apply_proof(n),
            K::CallExpr if self.applies_function(n) => self.apply_function(n)?,
            K::ClosureExpr => {
                let kind = self.lambda(n)?;
                // a proof of a `forall` or an implication: which one,
                // elaboration reads from where it stands
                if self.is_proof(n) {
                    let ty = self.proof_from_callee(n);
                    return Ok(t::Expr {
                        node: t::NodeId(n.index()),
                        ty,
                        role: t::Role::Proof,
                        kind,
                    });
                }
                kind
            }
            // These operations preserve the snapshot. As for a field,
            // project the result's model only after reading the bits.
            K::CallExpr | K::MethodCall
                if matches!(
                    self.body.builtins.get(&n.index()),
                    Some((
                        crate::BuiltinOp::FloatFromBits | crate::BuiltinOp::FloatToBits,
                        _
                    ))
                ) =>
            {
                return self.read(n);
            }
            K::MethodCall
                if matches!(
                    self.body.builtins.get(&n.index()),
                    Some((crate::BuiltinOp::SnapshotValue, _))
                ) =>
            {
                let recv = self.node(self.body.builtins[&n.index()].1);
                t::ExprKind::LogicOp {
                    op: t::LogicOp::SnapshotValue,
                    args: vec![self.term(recv)?],
                }
            }
            K::MethodCall
                if let Some(&(
                    op @ (crate::BuiltinOp::ArraySnapshots | crate::BuiltinOp::ArraySize),
                    recv,
                )) = self.body.builtins.get(&n.index()) =>
            {
                let proof = op == crate::BuiltinOp::ArraySize;
                let kind = t::ExprKind::Builtin {
                    name: if proof {
                        "array.size"
                    } else {
                        "array.snapshots"
                    }
                    .into(),
                    args: vec![self.term(self.node(recv))?],
                };
                if proof {
                    let ty = self.proof_from_callee(n);
                    return Ok(t::Expr {
                        node: t::NodeId(n.index()),
                        ty,
                        role: t::Role::Proof,
                        kind,
                    });
                }
                kind
            }
            K::MethodCall
                if let Some(&(
                    op @ (crate::BuiltinOp::SequenceUpdate | crate::BuiltinOp::SequenceSplice),
                    recv,
                )) = self.body.builtins.get(&n.index()) =>
            {
                let args: Vec<_> = n
                    .child(K::Args)
                    .into_iter()
                    .flat_map(|a| a.children())
                    .filter(|c| !c.is_token())
                    .collect();
                let (start, end, value) = match (op, args.as_slice()) {
                    (crate::BuiltinOp::SequenceUpdate, [i, x]) => (*i, None, *x),
                    (crate::BuiltinOp::SequenceSplice, [lo, hi, xs]) => (*lo, Some(*hi), *xs),
                    _ => return unsupported(n, "a malformed sequence update"),
                };
                let base = self.term(self.node(recv))?;
                return Ok(t::Expr {
                    node: t::NodeId(n.index()),
                    ty: base.ty,
                    role: t::Role::Term,
                    kind: t::ExprKind::SequenceWrite {
                        base: Box::new(base),
                        start: Box::new(self.term(start)?),
                        end: end.map(|v| self.term(v).map(Box::new)).transpose()?,
                        value: Box::new(self.term(value)?),
                    },
                });
            }
            K::MethodCall if self.builtin_len(n).is_some() => {
                let recv = self.builtin_len(n).expect("checked above");
                t::ExprKind::Len {
                    base: Box::new(self.term(recv)?),
                }
            }
            K::CallExpr | K::MethodCall => {
                let kind = self.logic_call(n)?;
                // a lemma's proof: its proposition is the callee's result
                // over these arguments, which elaboration reads from the
                // callee's signature, as for a `_` argument
                if self
                    .body
                    .exprs
                    .get(&n.index())
                    .is_some_and(|&ty| self.view.kind(ty) == Kind::Proof)
                {
                    let ty = self.proof_from_callee(n);
                    return Ok(t::Expr {
                        node: t::NodeId(n.index()),
                        ty,
                        role: t::Role::Proof,
                        kind,
                    });
                }
                self.decided_call(n, kind)?
            }
            K::StructExpr => self.logic_struct(n)?,
            K::RepeatExpr => {
                let Some(inner) = n.children().find(|c| !c.is_token()) else {
                    return unsupported(n, "a repeated array without a value");
                };
                let value = Box::new(self.term(inner)?);
                let ty = self.expr_ty(n)?;
                let array = match self.tys[ty.0 as usize] {
                    t::Ty::Snap(ty) => ty,
                    _ => ty,
                };
                let t::Ty::Array { len, .. } = self.tys[array.0 as usize].clone() else {
                    return unsupported(n, "a repeated value of another type than an array");
                };
                t::ExprKind::Repeat { value, len }
            }
            K::TupleExpr => t::ExprKind::Tuple(
                n.children()
                    .filter(|c| !c.is_token())
                    .map(|c| self.term(c))
                    .collect::<R<Vec<_>>>()?,
            ),
            // `()` written as a logical argument reads as the unit type,
            // and is its value (`types.param.index`)
            K::TupleType if n.children().all(Node::is_token) => {
                return Ok(t::Expr {
                    node: t::NodeId(n.index()),
                    ty: self.intern(t::Ty::Tuple(Vec::new())),
                    role: t::Role::Term,
                    kind: t::ExprKind::Tuple(Vec::new()),
                });
            }
            // a form whose value is a proof, as the block after `by`, is
            // that proof: a term of logical code
            K::MatchExpr | K::IfExpr | K::Block => {
                let mut e = self.expr_inner(n)?;
                if matches!(self.tys[e.ty.0 as usize], t::Ty::Proof(_)) {
                    e.role = t::Role::Proof;
                }
                return Ok(e);
            }
            K::OffsetExpr => self.field_offset(n)?,
            K::MatchesExpr => self.matches_form(n)?,
            K::ProveExpr | K::AssumeExpr => return self.prove(n),
            K::DecideExpr => match n.children().find(|c| !c.is_token()) {
                Some(p) => t::ExprKind::Decide(Box::new(self.term(p)?)),
                None => return unsupported(n, "`decide!` without a proposition"),
            },
            K::ClassicalExpr => match n.children().find(|c| !c.is_token()) {
                Some(p) => t::ExprKind::Classical(Box::new(self.term(p)?)),
                None => return unsupported(n, "`classical!` without a proposition"),
            },
            K::NamesExpr => self.names(n)?,
            K::UnfoldExpr => return self.unfold(n),
            K::FinalExpr => return self.final_value(n),
            K::SnapExpr => return self.snap_value(n),
            K::Hole => return self.hole(n),
            // A lossless cast between unsigned machine integers preserves
            // the Nat denoted by the operand. In particular a field test
            // can index with the same `n as usize` as its proposition.
            // Never erase a narrowing cast, including on a 32-bit target.
            K::CastExpr => {
                let Some(value) = n.children().find(|c| super::is_expr(c.kind())) else {
                    return unsupported(n, "a cast without its operand");
                };
                let int = |node: Node<'_>| {
                    self.body
                        .exprs
                        .get(&node.index())
                        .and_then(|&ty| match self.view.kind(ty) {
                            Kind::Int(i) if !i.signed() => Some(i.bits(self.sigs.target)),
                            _ => None,
                        })
                };
                if let (Some(from), Some(to)) = (int(value), int(n))
                    && from <= to
                {
                    return self.term(value);
                }
                return unsupported(n, "a cast that can change the number in logical code");
            }
            K::IndexExpr => return self.logic_index(n),
            _ => return unsupported(n, format!("this logical expression ({:?})", n.kind())),
        };
        let ty = self.value_type(n, &kind)?;
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: self.role(ty),
            kind,
        })
    }

    /// Whether a call's callee is a proof, `h(a)`.
    pub(super) fn applies_proof(&self, n: Node<'a>) -> bool {
        n.children()
            .find(|c| super::is_expr(c.kind()))
            .and_then(|callee| self.body.exprs.get(&callee.index()))
            .is_some_and(|&ty| self.view.kind(ty) == Kind::Proof)
    }

    /// Whether the typer typed `n` a proof.
    pub(super) fn is_proof(&self, n: Node<'a>) -> bool {
        self.body
            .exprs
            .get(&n.index())
            .is_some_and(|&ty| self.view.kind(ty) == Kind::Proof)
    }

    /// Whether `n` applies a term of a logical function type.
    pub(super) fn applies_function(&self, n: Node<'a>) -> bool {
        n.kind() == K::CallExpr
            && n.children()
                .find(|c| super::is_expr(c.kind()))
                .and_then(|callee| self.body.exprs.get(&callee.index()))
                .is_some_and(|&ty| matches!(self.view.kind(ty), Kind::Arrow(..)))
    }

    /// `p(a, ..)` where `p` is a function of the logic.
    fn apply_function(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let Some(callee) = n.children().find(|c| super::is_expr(c.kind())) else {
            return unsupported(n, "a call with no callee");
        };
        let fun = self.term(callee)?;
        let mut args = Vec::new();
        for a in n
            .child(K::Args)
            .into_iter()
            .flat_map(|a| a.children())
            .filter(|c| !c.is_token())
        {
            args.push(self.term(a)?);
        }
        Ok(t::ExprKind::Apply {
            fun: Box::new(fun),
            args,
        })
    }

    // In binder position a variable splice supplies a local, never
    // a variant pattern. Its type comes from this binder's annotation.
    fn logical_variable(&mut self, p: Node<'a>) -> R<Option<(t::LocalId, t::TyId)>> {
        let Some(pat) = p
            .child(K::MacroPat)
            .filter(|p| p.child(K::Splice).is_some())
        else {
            return Ok(None);
        };
        let Some(&raw) = self.body.pats.get(&pat.index()) else {
            return unsupported(pat, "an untyped variable binder");
        };
        let ty = self.ty(pat, raw)?;
        let t::PatKind::Bind { local, .. } = self.variable_pattern(pat, ty)? else {
            return unsupported(pat, "expected a variable binder");
        };
        Ok(Some((local, ty)))
    }

    /// `|x: A, ..| e` in logic (`logic.fn.closure`): its parameters are
    /// locals, with their types.
    fn lambda(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let mut params = Vec::new();
        for p in n
            .child(K::Params)
            .into_iter()
            .flat_map(|ps| ps.children())
            .filter(|c| c.kind() == K::ClosureParam)
        {
            if let Some(param) = self.logical_variable(p)? {
                params.push(param);
                continue;
            }
            let Some(name) = p.child(K::IdentPat).and_then(|i| i.child(K::Ident)) else {
                return unsupported(p, "a parameter of a logical closure that is not a name");
            };
            let Some(local) = self.body.locals.get(&name.index()).copied() else {
                return unsupported(name, "a binding the compiler could not type");
            };
            // a hypothesis: its proposition is the binder's it stands for
            let ty = if self.view.kind(local.ty) == Kind::Proof {
                self.proof_from_callee(name)
            } else if matches!(self.view.kind(local.ty), Kind::Var(_)) && self.is_proof(n) {
                // a parameter of a proof by closure that nothing types:
                // elaboration takes its type from the binder of the
                // proposition the closure proves (`logic.prop.forall`)
                self.intern(t::Ty::Infer)
            } else {
                self.ty(name, local.ty)?
            };
            params.push((self.declare(name, name.text(self.text), ty, false), ty));
        }
        let Some(body) = n
            .children()
            .filter(|c| !c.is_token() && c.kind() != K::Params)
            .last()
        else {
            return unsupported(n, "a closure with no body");
        };
        let body = self.term(body)?;
        Ok(t::ExprKind::Lambda {
            params,
            body: Box::new(body),
        })
    }

    /// `h(a, ..)`: a proof of a `forall` applied to terms
    /// (`logic.prop.forall`).
    pub(super) fn apply_proof(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Some(callee) = n.children().find(|c| super::is_expr(c.kind())) else {
            return unsupported(n, "a call with no callee");
        };
        let was = std::mem::replace(&mut self.logic, true);
        let applied = (|| {
            let proof = self.term(callee)?;
            let mut args = Vec::new();
            for a in n
                .child(K::Args)
                .into_iter()
                .flat_map(|a| a.children())
                .filter(|c| !c.is_token())
            {
                args.push(self.term(a)?);
            }
            Ok((proof, args))
        })();
        self.logic = was;
        let (proof, args) = applied?;
        let ty = self.proof_from_callee(n);
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Proof,
            kind: t::ExprKind::ApplyProof {
                proof: Box::new(proof),
                args,
            },
        })
    }

    /// A proof type whose proposition is a hole at `Prop`, to be read
    /// from the callee's signature or from where it stands.
    pub(super) fn proof_from_callee(&mut self, n: Node<'a>) -> t::TyId {
        let prop = self.intern(t::Ty::Prop);
        let id = t::TermId(self.terms.len() as u32);
        self.terms.push(t::Expr {
            node: t::NodeId(n.index()),
            ty: prop,
            role: t::Role::Prop,
            kind: t::ExprKind::Hole,
        });
        self.intern(t::Ty::Proof(id))
    }

    /// `_` where a proof is expected: a proof found later, of a
    /// proposition found with it (its own hole in the term table). Where
    /// the hole is an argument, elaboration reads the proposition from the
    /// callee's signature.
    pub(super) fn hole(&mut self, n: Node<'a>) -> R<t::Expr> {
        if !self
            .body
            .exprs
            .get(&n.index())
            .is_some_and(|&ty| self.view.kind(ty) == Kind::Proof)
        {
            return unsupported(n, "`_` where no proof is expected");
        }
        Ok(self.open_proof(n))
    }

    /// A proof at `n` that is found later.
    pub(super) fn open_proof(&mut self, n: Node<'a>) -> t::Expr {
        let prop = self.intern(t::Ty::Prop);
        let id = t::TermId(self.terms.len() as u32);
        self.terms.push(t::Expr {
            node: t::NodeId(n.index()),
            ty: prop,
            role: t::Role::Prop,
            kind: t::ExprKind::Hole,
        });
        let ty = self.intern(t::Ty::Proof(id));
        t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Proof,
            kind: t::ExprKind::Hole,
        }
    }

    /// What follows `by`, `e` (`logic.prove.strategy`).
    pub(super) fn evidence(&mut self, mut e: Node<'a>) -> R<Evidence> {
        while e.kind() == K::ParenExpr
            && let Some(inner) = e.children().find(|c| !c.is_token())
        {
            e = inner;
        }
        let strategy = self
            .body
            .exprs
            .get(&e.index())
            .is_some_and(|&ty| matches!(self.view.kind(ty), Kind::Arrow(..)));
        let was = std::mem::replace(&mut self.logic, true);
        let term = self.term(e);
        self.logic = was;
        let term = term?;
        if !strategy {
            return match term.role {
                t::Role::Proof => Ok(Evidence::Proof(Box::new(term))),
                _ => unsupported(e, "a proof after `by` that is not a proof"),
            };
        }
        // std's own `check`, `compute` and `linear` by themselves are run
        // without an evaluation
        let std = &self.resolved.world;
        let named = match self.body.calls.get(&e.index()) {
            Some(call) if matches!(term.kind, t::ExprKind::FnItem(_)) => {
                let f = call.function;
                ["check", "compute", "linear"].into_iter().find(|name| {
                    std.lang_item(&format!("proof.{name}"))
                        .and_then(|item| self.sigs.fn_of_item.get(&item))
                        == Some(&f)
                })
            }
            _ => None,
        };
        Ok(Evidence::Strategy(match named {
            // A derive marks its layout proof with an explicit call to
            // check. Only these generated proofs can apply the kernel's
            // field lemmas. In particular, a #[check] is user code.
            Some("check") if std.file(self.file).in_derive(e.span().start) => {
                Some(t::Strategy::ReaderField)
            }
            Some("check") => None,
            Some("compute") => Some(t::Strategy::Compute),
            Some(_) => Some(t::Strategy::Linear),
            None => Some(t::Strategy::Run(Box::new(term))),
        }))
    }

    /// Records what finds the proof at `n`; nothing for `check`.
    pub(super) fn found_by(&mut self, n: Node<'a>, strategy: Option<t::Strategy>) -> t::NodeId {
        let node = t::NodeId(n.index());
        if let Some(strategy) = strategy {
            self.strategies.insert(node, strategy);
        }
        node
    }

    /// `names!(f, ..)` (`logic.strategy.names`). A strategy opens the
    /// definitions it names, as `unfold!` does.
    fn names(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let mut names = Vec::new();
        for name in n.children().filter(|c| !c.is_token()) {
            let Some(&f) = self.body.names.get(&name.index()) else {
                return unsupported(name, "a name that is not of a logic fn");
            };
            let lemma = self.view.kind(self.sigs.fns[f.0 as usize].ret) == Kind::Proof;
            let path = self.path(fn_path(self.resolved, self.sigs, f));
            if !lemma && !self.opened_bodies.contains(&path) {
                self.opened_bodies.push(path);
            }
            names.push(t::StrategyName { path, lemma });
        }
        Ok(t::ExprKind::Names(names))
    }

    /// `prove!(P)` and `assume!(P)`: a proof of `P`, its type `@(P)`.
    /// The proof `prove!` stands for is found later, as for `_`, unless
    /// `by e` gives it. `prove!(_) by e` is of what is due where it stands.
    pub(super) fn prove(&mut self, n: Node<'a>) -> R<t::Expr> {
        let mut parts = n.children().filter(|c| !c.is_token());
        let Some(p) = parts.next() else {
            return unsupported(n, "a proof form with no proposition");
        };
        let by = match parts.next().filter(|by| by.kind() != K::Hole) {
            Some(by) => Some(self.evidence(by)?),
            None => None,
        };
        if crate::check::strategy::proves_due(n) {
            return match by {
                Some(Evidence::Proof(proof)) => Ok(*proof),
                Some(Evidence::Strategy(strategy)) => {
                    self.found_by(n, strategy);
                    self.hole(n)
                }
                None => unsupported(n, "`prove!(_)` with nothing after `by`"),
            };
        }
        let was = std::mem::replace(&mut self.logic, true);
        let prop = self.prop(p);
        if let Ok(prop) = &prop {
            self.public_proposition(p, prop.node);
        }
        self.logic = was;
        let prop = prop?;
        let id = t::TermId(self.terms.len() as u32);
        self.terms.push(prop.clone());
        let ty = self.intern(t::Ty::Proof(id));
        let kind = match (n.kind(), by) {
            // `prove!(P) by e`: `e` is the proof, at `P`; nothing is
            // searched (`logic.prove`), and Core checks that `e` proves `P`.
            (_, Some(Evidence::Proof(proof))) => t::ExprKind::ByProof(proof),
            (K::ProveExpr, by) => {
                if let Some(Evidence::Strategy(strategy)) = by {
                    self.found_by(n, strategy);
                }
                t::ExprKind::Prove(Box::new(prop))
            }
            _ => t::ExprKind::Assume(Box::new(prop)),
        };
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Proof,
            kind,
        })
    }

    /// `unfold!(f(args))`: a term of the call's type, one layer of the
    /// callee's body at the arguments, which elaboration opens
    /// (`logic.unfold.application`).
    pub(super) fn unfold(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Some(c) = n.children().find(|c| !c.is_token()) else {
            return unsupported(n, "`unfold!` with no call");
        };
        let was = std::mem::replace(&mut self.logic, true);
        let call = self.term(c);
        self.logic = was;
        let call = call?;
        let t::ExprKind::Call { callee, .. } = &call.kind else {
            return unsupported(
                c,
                "`unfold!` of something other than a call of a logic function",
            );
        };
        // The generic quote does not select a body. Placement must
        // resolve this member, check permission and record the body
        // dependency before elaboration opens it.
        if c.kind() == K::BinExpr && matches!(self.form, Some(super::macro_code::Form::Quote(_))) {
            return Ok(t::Expr {
                node: t::NodeId(n.index()),
                ty: call.ty,
                role: call.role,
                kind: t::ExprKind::Unfold {
                    call: Box::new(call),
                },
            });
        }
        // A trait call still names the interface in the term. Its
        // equation and body dependency belong to the selected method.
        let opened = if let Some(site) = self.body.calls.get(&c.index())
            && self.sigs.fns[site.function.0 as usize]
                .trait_owner
                .is_some()
            && self.sigs.fns[site.function.0 as usize].owner.is_none()
        {
            let sig = &self.sigs.fns[site.function.0 as usize];
            let Some(crate::check::CallImpl::Impl { id, .. }) =
                site.impls.as_deref().and_then(|is| is.first())
            else {
                return unsupported(c, "opening a member without a selected implementation");
            };
            let Some(&method) = self.sigs.impls[id.0 as usize]
                .methods
                .iter()
                .find(|m| self.sigs.fns[m.0 as usize].name == sig.name)
            else {
                return unsupported(c, "opening an inherited trait default");
            };
            self.path(fn_path(self.resolved, self.sigs, method))
        } else {
            callee.item
        };
        if !self.opened_bodies.contains(&opened) {
            self.opened_bodies.push(opened);
        }
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty: call.ty,
            role: call.role,
            kind: t::ExprKind::Unfold {
                call: Box::new(call),
            },
        })
    }

    /// `final!(x)`: the model of what the local `x` holds when its
    /// exclusive borrow ends.
    fn final_value(&mut self, n: Node<'a>) -> R<t::Expr> {
        self.mentions_final = true;
        let Some(place) = n.children().find(|c| !c.is_token()) else {
            return unsupported(n, "`final!` with no place");
        };
        let Some(Def::Local(l)) = self.def_of_path(place) else {
            return unsupported(place, "`final!` of something other than a local");
        };
        let Some(&id) = self.local_index.get(&l.decl) else {
            return unsupported(place, "a name bound outside this declaration");
        };
        let Some(&checked) = self.body.exprs.get(&n.index()) else {
            return unsupported(n, "an expression the compiler could not type");
        };
        let Some(model) = self.model_ty(n, checked)? else {
            return unsupported(n, "a value whose model the compiler does not compute");
        };
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty: model,
            role: t::Role::Term,
            kind: t::ExprKind::Final(id),
        })
    }

    /// A variant with no payload named in logical code: the value of the
    /// structural model with that variant (`types.logical.model.structural`).
    fn unit_variant(&mut self, n: Node<'a>) -> Option<t::ExprKind> {
        if matches!(self.def_of_path(n), Some(Def::Local(_))) {
            return None;
        }
        let Some(Def::Variant(id, v)) = self.variant_def(n) else {
            return None;
        };
        let variant = &self.sigs.adts.get(&id)?.variants[v as usize];
        variant.payload.is_empty().then(|| t::ExprKind::Variant {
            variant: variant.name.clone(),
            fields: Vec::new(),
        })
    }

    /// The variant a call in logical code constructs, if its callee is one.
    // Tuple struct literals are calls only in the syntax. A logical
    // constructor builds the same record as a named-field literal.
    fn tuple_constructor(&self, n: Node<'a>) -> Option<proverb_resolve::ItemId> {
        let f = n.children().find(|c| !c.is_token())?;
        if f.kind() != K::PathExpr {
            return None;
        }
        let Def::Item(id) = self.variant_def(f)? else {
            return None;
        };
        self.sigs.adts.get(&id)?.tuple.then_some(id)
    }

    fn variant_callee(&mut self, n: Node<'a>) -> Option<(proverb_resolve::ItemId, u32)> {
        let f = n.children().find(|c| !c.is_token())?;
        if f.kind() != K::PathExpr {
            return None;
        }
        match self.variant_def(f) {
            Some(Def::Variant(id, v)) => Some((id, v)),
            _ => None,
        }
    }

    /// `V(a, ..)` in logical code: the structural model's variant, its
    /// payload the terms written (`types.logical.model.structural`).
    fn logic_variant(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let (id, v) = self.variant_callee(n).expect("a variant callee");
        let variant = self.enum_variant(n, id, v)?;
        let name = variant.name.clone();
        let arity = variant.payload.len();
        let written: Vec<Node<'a>> = match n.child(K::Args) {
            Some(list) => list.children().filter(|c| !c.is_token()).collect(),
            None => Vec::new(),
        };
        if written.len() != arity {
            return unsupported(n, "a variant with a different number of values");
        }
        let fields = written
            .into_iter()
            .map(|a| self.term(a))
            .collect::<R<Vec<_>>>()?;
        Ok(t::ExprKind::Variant {
            variant: name,
            fields,
        })
    }

    /// `S { f: a, .. }` in logical code: the structural model's value.
    fn logic_struct(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        if matches!(self.form, Some(super::macro_code::Form::Quote(_)))
            && crate::templates::initializers::sequence(n).is_some()
        {
            return self.struct_expr(n);
        }
        if n.children().any(|c| c.kind() == K::DotDot) {
            return unsupported(n, "a struct literal with `..`");
        }
        let mut fields = Vec::new();
        for init in n.children().filter(|c| c.kind() == K::FieldInit) {
            let Some(name) = init.child(K::Ident) else {
                return unsupported(init, "a field with no name");
            };
            // `S { x }` reads `x`
            let value = match init.children().filter(|c| !c.is_token()).last() {
                Some(v) => self.term(v)?,
                None => self.shorthand(init, name)?,
            };
            fields.push((name.text(self.text).to_string(), value));
        }
        Ok(t::ExprKind::Struct {
            fields,
            definition: None,
            base: None,
        })
    }

    /// `S { x }` in logical code: the local `x`, read as its model when
    /// it is a runtime value.
    fn shorthand(&mut self, init: Node<'a>, name: Node<'a>) -> R<t::Expr> {
        let Some(Def::Local(l)) = self.def_at(name) else {
            return unsupported(init, "a field written by its name alone");
        };
        let (Some(&id), Some(local)) = (
            self.local_index.get(&l.decl),
            self.body.locals.get(&l.decl).copied(),
        ) else {
            return unsupported(init, "a name bound outside this declaration");
        };
        // A proof's checked kind no longer carries its proposition.
        // Read it from the binder, just as an explicit field expression does.
        let ty = if self.view.kind(local.ty) == Kind::Proof {
            self.locals[id.0 as usize].ty
        } else {
            self.ty(init, local.ty)?
        };
        let node = t::NodeId(name.index());
        if self.view.kind(local.ty).logical() {
            let role = self.role(ty);
            return Ok(t::Expr {
                node,
                ty,
                role,
                kind: t::ExprKind::Local(id),
            });
        }
        let Some(model) = self.model_ty(name, local.ty)? else {
            return unsupported(init, "a value whose model the compiler does not compute");
        };
        let place = t::Expr {
            node,
            ty,
            role: t::Role::Runtime,
            kind: t::ExprKind::Local(id),
        };
        Ok(t::Expr {
            node,
            ty: model,
            role: t::Role::Term,
            kind: t::ExprKind::Model(Box::new(place)),
        })
    }

    /// `snap!(x)`: the snapshot of the place `x`, which is the place as
    /// run-time code reads it (`logic.capture`).
    fn snap_value(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Some(place) = n.children().find(|c| !c.is_token()) else {
            return unsupported(n, "`snap!` with no place");
        };
        let ty = self.expr_ty(n)?;
        let was = std::mem::replace(&mut self.logic, false);
        let inner = if place.kind() == K::FinalExpr {
            self.final_value(place)
        } else {
            self.expr(place)
        };
        self.logic = was;
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Term,
            kind: t::ExprKind::Snap(Box::new(inner?)),
        })
    }

    fn negative_lit_at(&mut self, n: Node<'a>) -> bool {
        let operand = n.children().find(|c| !c.is_token());
        self.operator_token(n) == Some("-")
            && operand.is_some_and(|o| {
                o.kind() == K::Lit
                    && !self.body.exprs.contains_key(&o.index())
                    && o.children().next().is_some_and(|t| t.kind() == K::Int)
            })
    }

    /// A literal, `-N` included: a literal is its own model.
    fn lit_term(&mut self, n: Node<'a>) -> R<t::Expr> {
        let lit = match n.kind() {
            K::PrefixExpr => match self.negative_lit(n) {
                Some(lit) => lit?,
                None => return unsupported(n, "this literal"),
            },
            _ => self.lit(n)?,
        };
        let Some(&ty) = self.body.exprs.get(&n.index()) else {
            return unsupported(n, "an expression the compiler could not type");
        };
        let ty = match self.model_ty(n, ty)? {
            Some(m) => m,
            None => self.ty(n, ty)?,
        };
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: self.role(ty),
            kind: t::ExprKind::Lit(lit),
        })
    }

    /// The name of the const parameter declared at `decl`, as its `TyParam`
    /// has it.
    pub(super) fn const_name(&self, decl: u32) -> Option<String> {
        let i = self
            .generics
            .iter()
            .position(|g| g.decl == decl && g.kind == crate::items::GenericKind::Const)?;
        Some(super::param_name(self.generics, i))
    }

    /// The const parameter declared at `decl`, read at `node` in logical
    /// code: its number (`types.param.const.value`).
    pub(super) fn const_term(&mut self, node: u32, decl: u32) -> Option<t::Expr> {
        let name = self.const_name(decl)?;
        Some(t::Expr {
            node: t::NodeId(node),
            ty: self.intern(t::Ty::Nat),
            role: t::Role::Term,
            kind: t::ExprKind::ConstParam(name),
        })
    }

    /// A name or field read in logical code: a logical value as it is, a
    /// runtime one as its model (`logic.capture`).
    fn read(&mut self, n: Node<'a>) -> R<t::Expr> {
        if let Some(Def::Local(l)) = self.def_of_path(n)
            && let Some(term) = self.const_term(n.index(), l.decl)
        {
            return Ok(term);
        }
        let Some(&checked) = self.body.exprs.get(&n.index()) else {
            return unsupported(n, "an expression the compiler could not type");
        };
        if matches!(self.view.kind(checked), Kind::Tuple(_) | Kind::Proof)
            && let Some(expr) = self.evidence_place(n)
        {
            return Ok(expr);
        }
        if let Some(Def::Local(l)) = self.def_of_path(n) {
            let Some(&id) = self.local_index.get(&l.decl) else {
                return unsupported(n, "a name bound outside this declaration");
            };
            // The declaration retains propositions erased from the
            // compact type, including either side of a logical arrow; a
            // proof closure's parameter that nothing types is read at the
            // type elaboration finds for it.
            if matches!(self.view.kind(checked), Kind::Proof | Kind::Arrow(..))
                || self.tys[self.locals[id.0 as usize].ty.0 as usize] == t::Ty::Infer
            {
                let ty = self.locals[id.0 as usize].ty;
                return Ok(t::Expr {
                    node: t::NodeId(n.index()),
                    ty,
                    role: self.role(ty),
                    kind: t::ExprKind::Local(id),
                });
            }
        }
        let mut e = if self.variable_splice(n)
            || self.splice_of(n, "macros.payload")
            || self.witnessed_splice(n)
        {
            // Model the bound local. A computed expression cannot supply
            // a local here and fails the existing place check at placement.
            let staged = self.staged(n, self.form.unwrap(), false)?;
            match staged.kind {
                t::ExprKind::Use { place, .. } => *place,
                _ => staged,
            }
        } else {
            let was = std::mem::replace(&mut self.logic, false);
            let e = self.expr(n);
            self.logic = was;
            let mut e = e?;
            // A local is read at its declared type, which keeps what the
            // compact type forgets, such as an indexed member's index terms
            // (`x: Self::Inside<{k}>`).
            if let t::ExprKind::Local(id) = e.kind {
                e.ty = self.locals[id.0 as usize].ty;
            }
            e
        };
        // The checked expression may already have normalized an
        // associated type. The model and its operand must both use
        // the source projection when reading the public proposition.
        let checked = if self.public.is_some()
            && let t::ExprKind::Local(id) = e.kind
        {
            let decl = self.locals[id.0 as usize].node.0;
            self.source_type(decl, checked)
        } else {
            checked
        };
        // a logical value, of a built-in or a declared logical type
        let Some(model) = self.model_ty(n, checked)? else {
            e.role = self.role(e.ty);
            return Ok(e);
        };
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty: model,
            role: t::Role::Term,
            kind: t::ExprKind::Model(Box::new(e)),
        })
    }

    /// The model of a runtime type, where this stage computes it: `Nat`
    /// for an unsigned integer and `char`, `Int` for a signed integer,
    /// `bool` and a raw pointer as they are. `None` for a logical type.
    fn model_ty(&mut self, at: Node<'a>, ty: crate::ty::Ty) -> R<Option<t::TyId>> {
        let m = match self.view.kind(ty) {
            Kind::Int(i) if i.signed() => t::Ty::IntLogic,
            Kind::Int(_) | Kind::Char => t::Ty::Nat,
            Kind::Float(w) => t::Ty::Float { width: w as u32 },
            Kind::Bool => t::Ty::Bool,
            // a raw pointer is read as itself: its address and its location
            Kind::Std(crate::ty::Std::Ptr, _) => return Ok(Some(self.ty(at, ty)?)),
            // a handle is read as the value it leads to (`types.static`)
            Kind::Std(crate::ty::Std::Static, l) => {
                let target = self.view.list(l)[0];
                match self.model_ty(at, target)? {
                    Some(m) => return Ok(Some(m)),
                    None => return Ok(Some(self.ty(at, target)?)),
                }
            }
            k if k.logical() => return Ok(None),
            Kind::Param(i) if self.generics.get(i as usize).is_some_and(|g| g.logical) => {
                return Ok(None);
            }
            Kind::Adt(id, _) if self.sigs.adts.get(&id).is_some_and(|a| a.logical) => {
                return Ok(None);
            }
            // array and slice contents: std's `List` of the elements'
            // models (`types.logical.model.structural`)
            Kind::Array(e, _) | Kind::Slice(e) => {
                let elem = match self.model_ty(at, e)? {
                    Some(m) => m,
                    None => self.ty(at, e)?,
                };
                self.list_model(at, elem)?
            }
            Kind::Str => {
                let byte = self.intern(t::Ty::Nat);
                self.list_model(at, byte)?
            }
            // a tuple's model is the tuple of its components' models, and
            // `()` is its own (`types.logical.model.structural`)
            Kind::Tuple(l) => {
                let parts = self.view.list(l).to_vec();
                let mut models = Vec::with_capacity(parts.len());
                for p in parts {
                    models.push(match self.model_ty(at, p)? {
                        Some(m) => m,
                        None => self.ty(at, p)?,
                    });
                }
                t::Ty::Tuple(models)
            }
            // a model is its own model
            Kind::Associated(id, ..) if Some(id) == self.sigs.model_trait => return Ok(None),
            // a member bounded by `Logical` names a logical type, as a
            // scope's `Key` (`types.logical.opaque`)
            Kind::Associated(id, token, ..)
                if self.sigs.traits.get(&id).is_some_and(|tr| {
                    tr.associated.iter().any(|a| a.token == token && a.logical)
                }) =>
            {
                return Ok(None);
            }
            // a parameter's, a projection's and a run-time struct's or
            // enum's model, `Self`'s included, is its projection
            // `<T as Model>::M` (`types.logical.model.structural`)
            Kind::Param(_) | Kind::Associated(..) | Kind::Opaque(..) | Kind::Adt(..) => {
                match self.model_projection(at, ty)? {
                    Some(m) => m,
                    None => {
                        return unsupported(
                            at,
                            "a value whose model the compiler does not compute",
                        );
                    }
                }
            }
            Kind::Var(_) => return unsupported(at, "a number whose type inference did not settle"),
            _ => return unsupported(at, "a value whose model the compiler does not compute"),
        };
        Ok(Some(self.intern(m)))
    }

    fn list_model(&mut self, at: Node<'a>, elem: t::TyId) -> R<t::Ty> {
        let Some(list) = self.resolved.world.lang_item("list") else {
            return unsupported(at, "a value whose model the compiler does not compute");
        };
        Ok(t::Ty::Adt {
            path: self.path(super::item_path(self.resolved, self.sigs, list)),
            args: vec![elem],
            indices: Vec::new(),
        })
    }

    /// Whether `n`, a field, is of a place, which is read as run-time code.
    /// An element of a logical `List` is a value of the logic, not a place.
    fn field_of_place(&self, n: Node<'a>) -> bool {
        self.base(n)
            .is_some_and(|base| self.place_expr(base) && !self.in_logical_list(base))
    }

    /// Whether the path `n` goes through an element of a logical `List`.
    fn in_logical_list(&self, n: Node<'a>) -> bool {
        let Some(base) = self.base(n) else {
            return false;
        };
        let list = n.kind() == K::IndexExpr
            && self.body.exprs.get(&base.index()).is_some_and(|&ty| {
                matches!(self.view.kind(ty), Kind::Adt(id, _)
                    if Some(id) == self.resolved.world.lang_item("list"))
            });
        match n.kind() {
            K::FieldExpr | K::IndexExpr | K::ParenExpr => list || self.in_logical_list(base),
            _ => false,
        }
    }

    /// Field `field` of the value at `base`, of type `ty` there, as a
    /// term (`types.param.index`): another field of a value whose field
    /// type writes it.
    pub(super) fn field_of(
        &mut self,
        at: Node<'_>,
        base: Node<'a>,
        field: u32,
        ty: crate::ty::Ty,
    ) -> R<t::Expr> {
        // a snapshot's field is the field of the value it snapshots
        let base_kind = self
            .body
            .exprs
            .get(&base.index())
            .map(|&b| match self.view.kind(b) {
                Kind::Std(crate::ty::Std::Snap, l) => match self.view.list(l) {
                    [inner] => self.view.kind(*inner),
                    _ => Kind::Unknown,
                },
                kind => kind,
            });
        let name = match base_kind {
            Some(Kind::Adt(item, _)) => self
                .sigs
                .adts
                .get(&item)
                .and_then(|a| a.fields.get(field as usize))
                .map(|f| f.name.clone()),
            Some(Kind::Tuple(_)) => Some(field.to_string()),
            _ => None,
        };
        let Some(name) = name else {
            return unsupported(at, "a field of a value that is not a struct");
        };
        // the place itself, as a parameter or local written as an index
        // is (`index_expr`)
        let base_term = self.expr(base)?;
        let ty = self.ty(base, ty)?;
        Ok(t::Expr {
            node: t::NodeId(base.index()),
            ty,
            role: t::Role::Term,
            kind: t::ExprKind::Field {
                base: Box::new(base_term),
                field: name,
            },
        })
    }

    /// A field of a logical value that is not a place, as of `final!(x)`:
    /// the field of the term, at its model type.
    fn logic_field(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Some(base) = n.children().find(|c| !c.is_token()) else {
            return unsupported(n, "a field with no value");
        };
        let Some(field) = n
            .children()
            .filter(|c| matches!(c.kind(), K::Ident | K::Int))
            .last()
        else {
            return unsupported(n, "a field with no name");
        };
        let base = self.term(base)?;
        let Some(&checked) = self.body.exprs.get(&n.index()) else {
            return unsupported(n, "an expression the compiler could not type");
        };
        let ty = match self.model_ty(n, checked)? {
            Some(m) => m,
            None => self.ty(n, checked)?,
        };
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: self.role(ty),
            kind: t::ExprKind::Field {
                base: Box::new(base),
                field: field.text(self.text).to_string(),
            },
        })
    }

    /// `<T as Model>::M` of std's `Model` (language item `model`).
    fn model_projection(&mut self, at: Node<'a>, ty: crate::ty::Ty) -> R<Option<t::Ty>> {
        let world = &self.resolved.world;
        let Some(id) = world.lang_item("model") else {
            return Ok(None);
        };
        let item = world.item(id);
        let file = world.file(item.file);
        let name = file
            .parsed
            .tree
            .node(item.node)
            .child(K::ItemList)
            .into_iter()
            .flat_map(|l| l.children())
            .find(|m| m.kind() == K::TypeItem)
            .and_then(|m| m.child(K::Ident))
            .map(|m| m.text(&file.text).to_string());
        let Some(name) = name else {
            return Ok(None);
        };
        let path = self.path(super::item_path(self.resolved, self.sigs, id));
        let arg = self.ty(at, ty)?;
        Ok(Some(t::Ty::Assoc {
            r#trait: path,
            name,
            args: vec![arg],
            indices: Vec::new(),
        }))
    }

    /// A call of a logic function: a logical argument is a term, a
    /// runtime one is passed as the value it is.
    fn logic_call(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let (sig, mut callee) = self.any_callee(n)?;
        // `<R(j) as Tr>::m`: the receiver as written, with its indices,
        // which the solver's types leave out
        if let Some(q) = n.children().find(|c| c.kind() == K::QualifiedExpr)
            && let Some(written) = q.children().find(|c| !c.is_token())
            && written.child(K::ValueArgs).is_some()
            && let Some(at) = sig
                .generics
                .iter()
                .position(|g| g.kind != GenericKind::Logical)
            && let Some(&ty) = self
                .body
                .calls
                .get(&n.index())
                .and_then(|c| c.arguments.get(at))
            && !callee.types.is_empty()
        {
            // the solver's type with the indices written, each read as an
            // index term is (`index_term`), as the checker leaves them
            let id = self.ty(written, ty)?;
            if let t::Ty::Adt { path, args, .. } = self.tys[id.0 as usize].clone()
                && let Some(values) = written.child(K::ValueArgs)
            {
                let mut indices = vec![];
                for arg in values.children().filter(|c| !c.is_token()) {
                    let term = match self.def_of_path(arg) {
                        // a name the checker leaves unchecked here
                        Some(Def::Local(l)) if !self.body.exprs.contains_key(&arg.index()) => {
                            let Some(&id) = self.local_index.get(&l.decl) else {
                                return unsupported(arg, "a name bound outside this declaration");
                            };
                            t::Expr {
                                node: t::NodeId(arg.index()),
                                ty: self.locals[id.0 as usize].ty,
                                role: t::Role::Term,
                                kind: t::ExprKind::Local(id),
                            }
                        }
                        _ => self.index_term(arg)?,
                    };
                    indices.push(t::TermId(self.terms.len() as u32));
                    self.terms.push(term);
                }
                callee.types[0] = self.intern(t::Ty::Adt {
                    path,
                    args,
                    indices,
                });
            }
        }
        // `unreachable(p)` is the one run-time function logical code calls
        // (`logic.unreachable.logic`): its type is the expected one
        let unreachable = self
            .body
            .calls
            .get(&n.index())
            .is_some_and(|c| self.sigs.is_unreachable(c.function));
        if !sig.logic && !unreachable {
            let mut error =
                super::Unsupported::new(n.index(), "a call of a runtime function in logical code");
            error.problem = Some(super::SourceProblem::RuntimeCallInLogic);
            return Err(error);
        }
        let mut written: Vec<Node<'a>> = Vec::new();
        let mut params: Vec<crate::ty::Ty> = Vec::new();
        let mut modes: Vec<Mode> = Vec::new();
        if n.kind() == K::MethodCall {
            let Some(recv) = n.children().find(|c| super::is_expr(c.kind())) else {
                return unsupported(n, "a method call with no receiver");
            };
            let (Some(_), Some(self_ty)) = (sig.receiver, sig.written_receiver.or(sig.self_ty))
            else {
                return unsupported(n, "a method call of a function with no `self`");
            };
            written.push(recv);
            params.push(self_ty);
            modes.push(sig.receiver.map_or(Mode::Val, |(m, _)| m));
        } else if let (Some((mode, _)), Some(self_ty)) =
            (sig.receiver, sig.written_receiver.or(sig.self_ty))
        {
            // a method called by its path, `Self::ready(self)`: the
            // receiver is the first argument written
            params.push(self_ty);
            modes.push(mode);
        }
        written.extend(
            n.child(K::Args)
                .into_iter()
                .flat_map(|a| a.children())
                .filter(|c| !c.is_token()),
        );
        params.extend(sig.params.iter().map(|p| p.ty));
        modes.extend(sig.params.iter().map(|p| p.mode));
        if written.len() != params.len() {
            return unsupported(n, "a call with a different number of arguments");
        }
        let mut args = Vec::new();
        let instance = self.body.calls.get(&n.index()).map(|c| &c.arguments);
        let at_param: Vec<Option<u32>> = params
            .iter()
            .map(|&p| match self.view.kind(p) {
                Kind::Param(i) => Some(i),
                _ => None,
            })
            .collect();
        for ((a, p), m) in written.into_iter().zip(params).zip(modes) {
            // a parameter's type in the callee's own terms: logical or not
            // is all that is asked of it here; a type parameter is what
            // the call instantiates it with
            // a model, `ModelOf<T>`, is a logical value
            let model = self.sigs.model_trait;
            let logical = |k: Kind| match k {
                Kind::Associated(id, ..) => Some(id) == model,
                k => k.logical(),
            };
            let logical = match self.view.kind(p) {
                Kind::Param(i) => instance
                    .and_then(|ts| ts.get(i as usize))
                    .is_some_and(|t| logical(self.view.kind(*t))),
                k => logical(k),
            };
            // a run-time value passed where a snapshot is taken
            // (`self: Snap<Self>`) is passed as its snapshot, the value as
            // run-time code reads it (`types.logical.snapshot`)
            let is_snap = |k: Kind| matches!(k, Kind::Std(crate::ty::Std::Snap, _));
            if is_snap(self.view.kind(p))
                && m == Mode::Val
                && let Some(&ty) = self.body.exprs.get(&a.index())
                && !is_snap(self.view.kind(ty))
            {
                // An exit receiver denotes the place at the end of the
                // borrow, just like the operand of snap!(final!(x)).
                let mut place = a;
                while place.kind() == K::ParenExpr
                    && let Some(inner) = place.children().find(|c| !c.is_token())
                {
                    place = inner;
                }
                let k = self.view.kind(ty);
                // Normalization can hide the model binder: ModelOf<Ptr<T>>
                // is Ptr<T>. Pass the logical local itself (core.check.snapshot.ptr).
                if matches!(k, Kind::Std(crate::ty::Std::Ptr, _) | Kind::Bool)
                    && place.kind() == K::PathExpr
                    && let Some(Def::Local(l)) = self.def_of_path(place)
                    && let Some(&id) = self.local_index.get(&l.decl)
                    && let declared = self.locals[id.0 as usize].ty
                    && let t::Ty::Assoc { r#trait, .. } = self.tys[declared.0 as usize]
                    && let Some(model) = self.sigs.model_trait
                    && self.paths[r#trait.0 as usize].as_str()
                        == super::item_path(self.resolved, self.sigs, model)
                {
                    args.push(t::Expr {
                        node: t::NodeId(place.index()),
                        ty: declared,
                        role: t::Role::Term,
                        kind: t::ExprKind::Local(id),
                    });
                    continue;
                }
                // A reduced Snap<T> need not carry a Snap type constructor.
                // An explicit capture or a logic call already yields a term.
                if matches!(place.kind(), K::SnapExpr | K::ModelExpr)
                    || self.calls_logic_fn(place)
                    || self.sigs.logical_value(k)
                    || matches!(k, Kind::Param(i) if self.generics.get(i as usize).is_some_and(|g| g.logical))
                {
                    args.push(self.term(a)?);
                    continue;
                }
                let was = std::mem::replace(&mut self.logic, false);
                let inner = if place.kind() == K::FinalExpr {
                    self.final_value(place)
                } else {
                    self.value(a)
                };
                self.logic = was;
                let inner = inner?;
                let of = self.expr_ty(a)?;
                let ty = self.intern(t::Ty::Snap(of));
                args.push(t::Expr {
                    node: t::NodeId(a.index()),
                    ty,
                    role: t::Role::Term,
                    kind: t::ExprKind::Snap(Box::new(inner)),
                });
                continue;
            }
            // a struct written in logic is built there, as a logical
            // value: its fields are terms (a closure among them). What a
            // borrow holds at its end is no place of this call either
            let built = m == Mode::Val && matches!(a.kind(), K::StructExpr | K::FinalExpr);
            // A logical index reads the list model. Even when inference
            // chose an opaque element, there is no runtime Index call.
            let indexed = m == Mode::Val
                && a.kind() == K::IndexExpr
                && !self.body.calls.contains_key(&a.index());
            args.push(if logical || built || indexed {
                // a logical value has no place: `&v` passed to a borrowed
                // parameter is `v` itself, as a borrowed parameter of a
                // logical type reads its argument's value
                let a = match a.children().find(|c| !c.is_token()) {
                    Some(inner) if m != Mode::Val && a.kind() == K::RefExpr => inner,
                    _ => a,
                };
                self.term(a)?
            } else {
                // a borrowed parameter is passed the place it reads
                // (`&value`), as a run-time call passes it
                let was = std::mem::replace(&mut self.logic, false);
                let e = match m {
                    Mode::Val => self.value(a),
                    m => self.argument(a, m),
                };
                self.logic = was;
                e?
            });
        }
        self.indexed_type_args(sig, &mut callee, &at_param, &args);
        self.unsized_measure(n, &mut callee, &mut args)?;
        let needs = self.call_needs(n, sig, &callee.types)?;
        Ok(t::ExprKind::Call {
            callee,
            args,
            needs,
        })
    }

    /// For a transparent unsized record only the tail contributes to
    /// its extent. A stored borrow still has its own descriptor layout.
    fn unsized_measure(
        &mut self,
        n: Node<'a>,
        callee: &mut t::Callee,
        values: &mut [t::Expr],
    ) -> R<()> {
        let [ty] = callee.types.as_mut_slice() else {
            return Ok(());
        };
        let Some(call) = self.body.calls.get(&n.index()) else {
            return Ok(());
        };
        let [arg] = call.arguments.as_slice() else {
            return Ok(());
        };
        if !crate::unsized_kind(self.sigs, self.view.kind(*arg)) {
            return Ok(());
        }
        let Some(tag) = [
            "layout.align",
            "layout.fits",
            "bytes.fits",
            "bytes.value_size",
        ]
        .into_iter()
        .find(|tag| {
            self.resolved
                .world
                .lang_item(tag)
                .and_then(|id| self.sigs.fn_of_item.get(&id))
                == Some(&call.function)
        }) else {
            return Ok(());
        };
        let mut prefix = Vec::new();
        if let Kind::Adt(id, _) = self.view.kind(*arg) {
            let (field, earlier) = self.sigs.adts[&id]
                .fields
                .split_last()
                .expect("unsized tail");
            let t::Ty::Adt { args, .. } = self.tys[ty.0 as usize].clone() else {
                return unsupported(n, "the type of an unsized field");
            };
            if tag == "layout.fits" {
                // A zero-sized field (e.g. [Huge; 0]) can contain an
                // out-of-range part. Keep it in the range calculation.
                for part in earlier.iter().filter(|f| !f.logical) {
                    prefix.push(self.ty_with(n, part.ty, &args)?);
                }
            }
            *ty = self.ty_with(n, field.ty, &args)?;
            if tag == "bytes.value_size"
                && let [x] = values
            {
                *x = t::Expr {
                    node: x.node,
                    ty: self.intern(t::Ty::Snap(*ty)),
                    role: t::Role::Term,
                    kind: t::ExprKind::Field {
                        base: Box::new(x.clone()),
                        field: field.name.clone(),
                    },
                };
            }
        }
        // For the two layout queries the element determines the
        // answer. The byte queries instead distinguish slices and text.
        if matches!(tag, "layout.align" | "layout.fits") {
            *ty = match self.tys[ty.0 as usize] {
                t::Ty::Slice(elem) => elem,
                t::Ty::Str => self.intern(t::Ty::Int(t::IntTy::U8)),
                _ => return unsupported(n, "the layout of an unsized field"),
            };
            if !prefix.is_empty() {
                // Each preceding field has zero size and alignment one,
                // so adding them cannot alter the element's own extent.
                prefix.push(*ty);
                *ty = self.intern(t::Ty::Tuple(prefix));
            }
        }
        Ok(())
    }

    /// A type argument that is an indexed record, its indices read from an
    /// argument at a parameter of that type: indices are outside type
    /// identity (`types.logical.opaque`), so the call's type arguments
    /// have none, and an argument's type has them. Elaboration passes an
    /// implementation's index parameters from them (`gen.impl.coherence`);
    /// Core checks each argument against them.
    fn indexed_type_args(
        &self,
        sig: &FnSig,
        callee: &mut t::Callee,
        at_param: &[Option<u32>],
        args: &[t::Expr],
    ) {
        for (i, a) in at_param.iter().zip(args) {
            let Some(i) = *i else { continue };
            let i = i as usize;
            if sig
                .generics
                .get(i)
                .is_none_or(|g| g.kind != GenericKind::Type)
            {
                continue;
            }
            // the call's types leave out its logical parameters
            let slot = sig.generics[..i]
                .iter()
                .filter(|g| g.kind != GenericKind::Logical)
                .count();
            let Some(&u) = callee.types.get(slot) else {
                continue;
            };
            match (self.tys[u.0 as usize].clone(), &self.tys[a.ty.0 as usize]) {
                (
                    t::Ty::Adt {
                        path,
                        args,
                        indices,
                    },
                    t::Ty::Adt {
                        path: p2,
                        args: a2,
                        indices: i2,
                    },
                ) if indices.is_empty() && !i2.is_empty() && path == *p2 && args == *a2 => {
                    callee.types[slot] = a.ty;
                }
                _ => {}
            }
        }
    }

    /// `call`, the call at `n`, with the decider that `decide!` takes for it
    /// where its fn has `#[decidable(p)]` (`logic.decide.fn.proof`).
    fn decided_call(&mut self, n: Node<'a>, call: t::ExprKind) -> R<t::ExprKind> {
        let site = crate::check::decider_site(n).filter(|s| self.body.calls.contains_key(s));
        let Some(site) = site else {
            return Ok(call);
        };
        let tree = &self.resolved.world.file(self.file).parsed.tree;
        let (_, by) = self.any_callee(tree.node(site))?;
        let call = t::Expr {
            node: t::NodeId(n.index()),
            ty: self.intern(t::Ty::Prop),
            role: t::Role::Prop,
            kind: call,
        };
        Ok(t::ExprKind::Decided {
            call: Box::new(call),
            by,
        })
    }

    fn logic_binary(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        use t::LogicOp as L;
        let mut operands = n.children().filter(|c| !c.is_token());
        let (Some(a), Some(b)) = (operands.next(), operands.next()) else {
            return unsupported(n, "an operator with a missing operand");
        };
        // an operator on operands other than numbers: its trait's member
        // (`ops.trait.logic`), or what decides an equation in `decide!`
        // (`logic.decide.forms`)
        if self.body.calls.contains_key(&n.index()) {
            let (sig, callee) = self.any_callee(n)?;
            let args = vec![self.term(a)?, self.term(b)?];
            let token = self.operator_token(n);
            let call = if matches!(token, Some("===" | "!==")) {
                t::ExprKind::Same { callee, args }
            } else {
                let needs = self.call_needs(n, sig, &callee.types)?;
                t::ExprKind::Call {
                    callee,
                    args,
                    needs,
                }
            };
            if matches!(token, Some("!=" | "!==")) {
                return Ok(t::ExprKind::LogicOp {
                    op: L::Not,
                    args: vec![t::Expr {
                        node: t::NodeId(n.index()),
                        ty: self.intern(t::Ty::Prop),
                        role: t::Role::Prop,
                        kind: call,
                    }],
                });
            }
            return Ok(call);
        }
        let token = self.operator_token(n).unwrap_or("");
        if let Some(operands) = self.named_chain(n, token) {
            return self.logic_named_chain(n, token, &operands);
        }
        let (op, props) = match token {
            "&&" => (L::And, true),
            "||" => (L::Or, true),
            "==>" => (L::Implies, true),
            "<==>" => (L::Iff, true),
            "+" => (L::Add, false),
            "-" => (L::Sub, false),
            "*" => (L::Mul, false),
            "/" => (L::Div, false),
            "%" => (L::Rem, false),
            "&" => (L::BitAnd, false),
            "|" => (L::BitOr, false),
            "^" => (L::BitXor, false),
            "<<" => (L::Shl, false),
            ">>" => (L::Shr, false),
            "==" => (L::Eq, false),
            "!=" => (L::Ne, false),
            "<" => (L::Lt, false),
            "<=" => (L::Le, false),
            ">" => (L::Gt, false),
            ">=" => (L::Ge, false),
            "===" => (L::StrictEq, false),
            "!==" => (L::StrictNe, false),
            _ => return unsupported(n, format!("the operator `{token}` in logical code")),
        };
        let args = if props {
            vec![self.prop(a)?, self.prop(b)?]
        } else {
            vec![self.term(a)?, self.term(b)?]
        };
        Ok(t::ExprKind::LogicOp { op, args })
    }

    /// A chain of `&&`, `||` or `==>` that names an operand, right-nested
    /// (`logic.facts.flow.named`): `(h: c) op d` is `op[Named{h, c}, d]`,
    /// `h` proving `c`, or `!c` under `||`, in `d`.
    fn logic_named_chain(
        &mut self,
        n: Node<'a>,
        token: &str,
        operands: &[Node<'a>],
    ) -> R<t::ExprKind> {
        use t::LogicOp as L;
        let op = match token {
            "&&" => L::And,
            "||" => L::Or,
            _ => L::Implies,
        };
        let prop = self.intern(t::Ty::Prop);
        let node = t::NodeId(n.index());
        let mut firsts = Vec::with_capacity(operands.len());
        let (last, before) = operands.split_last().expect("a chain has operands");
        for &o in before {
            let named = match (o.kind(), o.child(K::Ident)) {
                (K::NamedCond, Some(h)) => Some(h),
                _ => None,
            };
            let Some(h) = named else {
                firsts.push(self.prop(o)?);
                continue;
            };
            let Some(inner) = o.children().find(|c| !c.is_token()) else {
                return unsupported(o, "a name on nothing");
            };
            let cond = self.prop(inner)?;
            let proves = if op == L::Or {
                t::Expr {
                    node: cond.node,
                    ty: prop,
                    role: t::Role::Prop,
                    kind: t::ExprKind::LogicOp {
                        op: L::Not,
                        args: vec![cond.clone()],
                    },
                }
            } else {
                cond.clone()
            };
            let local = self.proof_local(h, proves);
            firsts.push(t::Expr {
                node: t::NodeId(o.index()),
                ty: prop,
                role: t::Role::Prop,
                kind: t::ExprKind::Named {
                    local,
                    cond: Box::new(cond),
                },
            });
        }
        let mut acc = self.prop(*last)?;
        while let Some(first) = firsts.pop() {
            let kind = t::ExprKind::LogicOp {
                op,
                args: vec![first, acc],
            };
            if firsts.is_empty() {
                return Ok(kind);
            }
            acc = t::Expr {
                node,
                ty: prop,
                role: t::Role::Prop,
                kind,
            };
        }
        unsupported(n, "a chain with one operand")
    }

    /// A comparison chain in logical code: the conjunction of its links
    /// (`ops.compare.chain.eval`), each link the comparison it is alone.
    fn logic_chain(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        use t::LogicOp as L;
        let (operands, links) = crate::check::chain::parts(n, self.text);
        if operands.len() != links.len() + 1 || links.is_empty() {
            return unsupported(n, "a chain with a missing operand");
        }
        let terms = operands
            .iter()
            .map(|o| self.term(*o))
            .collect::<R<Vec<_>>>()?;
        let prop = self.intern(t::Ty::Prop);
        let mut out: Option<t::Expr> = None;
        for (i, link) in links.iter().enumerate() {
            let args = vec![terms[i].clone(), terms[i + 1].clone()];
            let kind = if self.body.calls.contains_key(&link.key) {
                let site = self
                    .resolved
                    .world
                    .file(self.file)
                    .parsed
                    .tree
                    .node(link.key);
                let (sig, callee) = self.any_callee(site)?;
                if link.op == "===" {
                    t::ExprKind::Same { callee, args }
                } else {
                    let needs = self.call_needs(site, sig, &callee.types)?;
                    t::ExprKind::Call {
                        callee,
                        args,
                        needs,
                    }
                }
            } else {
                let op = match link.op.as_str() {
                    "==" => L::Eq,
                    "<" => L::Lt,
                    "<=" => L::Le,
                    ">" => L::Gt,
                    ">=" => L::Ge,
                    "===" => L::StrictEq,
                    other => return unsupported(n, format!("`{other}` in a chain")),
                };
                t::ExprKind::LogicOp { op, args }
            };
            let e = t::Expr {
                node: t::NodeId(link.key),
                ty: prop,
                role: t::Role::Prop,
                kind,
            };
            out = Some(match out {
                None => e,
                Some(acc) => t::Expr {
                    node: t::NodeId(n.index()),
                    ty: prop,
                    role: t::Role::Prop,
                    kind: t::ExprKind::LogicOp {
                        op: L::And,
                        args: vec![acc, e],
                    },
                },
            });
        }
        Ok(out.expect("a chain has a link").kind)
    }

    fn logic_prefix(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let token = self.operator_token(n).unwrap_or("");
        let Some(operand) = n.children().find(|c| !c.is_token()) else {
            return unsupported(n, "an operator with a missing operand");
        };
        // on an operand other than a number: its trait's member
        // (`ops.trait.logic`)
        if self.body.calls.contains_key(&n.index()) {
            let (sig, callee) = self.any_callee(n)?;
            let args = vec![self.term(operand)?];
            let needs = self.call_needs(n, sig, &callee.types)?;
            return Ok(t::ExprKind::Call {
                callee,
                args,
                needs,
            });
        }
        let (op, arg) = match token {
            "!" if {
                let ty = self.expr_ty(n)?;
                self.tys[ty.0 as usize] == t::Ty::IntLogic
            } =>
            {
                (t::LogicOp::Complement, self.term(operand)?)
            }
            // on a `bool`, its negation, a `bool`
            "!" if {
                let ty = self.expr_ty(n)?;
                self.tys[ty.0 as usize] == t::Ty::Bool
            } =>
            {
                (t::LogicOp::Not, self.term(operand)?)
            }
            "!" => (t::LogicOp::Not, self.prop(operand)?),
            "-" => (t::LogicOp::Neg, self.term(operand)?),
            _ => return unsupported(n, format!("the prefix `{token}` in logical code")),
        };
        Ok(t::ExprKind::LogicOp {
            op,
            args: vec![arg],
        })
    }

    /// `forall |x: T| P` and `exists |x: T| P`: each binder a local.
    fn quant(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        let quantifier = if n.child(K::Exists).is_some() {
            t::Quantifier::Exists
        } else {
            t::Quantifier::Forall
        };
        let mut binders = Vec::new();
        for p in n
            .child(K::Params)
            .into_iter()
            .flat_map(|ps| ps.children())
            .filter(|c| c.kind() == K::ClosureParam)
        {
            if let Some((local, _)) = self.logical_variable(p)? {
                binders.push(local);
                continue;
            }
            let Some(name) = p.child(K::IdentPat).and_then(|i| i.child(K::Ident)) else {
                return unsupported(p, "a quantifier binder that is not a name");
            };
            let Some(local) = self.body.locals.get(&name.index()).copied() else {
                return unsupported(name, "a binding the compiler could not type");
            };
            let ty = match p.proof_annotation() {
                Some(pt) => self.proof_ty(pt)?,
                None => self.ty(name, local.ty)?,
            };
            binders.push(self.declare(name, name.text(self.text), ty, false));
        }
        let Some(body) = n
            .children()
            .filter(|c| !c.is_token() && c.kind() != K::Params)
            .last()
        else {
            return unsupported(n, "a quantifier with no body");
        };
        let body = self.prop(body)?;
        Ok(t::ExprKind::Quant {
            quantifier,
            binders,
            body: Box::new(body),
        })
    }
}

/// Whether a type node is, or holds, a tuple type with named components
/// (`types.tuple.dependent`).
fn names_components(n: Node<'_>) -> bool {
    dependent_tuple(n) || n.children().filter(|c| !c.is_token()).any(names_components)
}

/// Whether `n` is a tuple type whose components may be claims about
/// others or what is around it (`types.tuple.dependent`): one with a named
/// component, or with a proof beside a run-time part. A tuple of proofs
/// alone is evidence, their conjunction.
pub(super) fn dependent_tuple(n: Node<'_>) -> bool {
    if n.kind() != K::TupleType {
        return false;
    }
    let parts = || {
        n.children()
            .filter(|c| c.kind().is_type_node())
            .map(Node::unparenthesized_type)
    };
    n.child(K::Param).is_some()
        || (parts().any(|c| c.kind() == K::ProofType) && parts().any(|c| c.kind() != K::ProofType))
}
