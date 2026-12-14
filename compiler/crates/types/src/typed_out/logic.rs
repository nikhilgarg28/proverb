//! Logical code in typed trees: propositions, contract entries and the
//! terms they are made of (`logic.prop`, `fn.contract`).
//!
//! Everything elaboration needs is explicit in the tree. A runtime value
//! read in logical code is a `Model` node typed at its model; a `bool`
//! where a proposition is expected is `b === true`; a proof type carries
//! its proposition as a term of the declaration's term table.

use super::{Emit, R, fn_path, unsupported};
use crate::ty::{Kind, Std};
use proverb_resolve::Def;
use proverb_syntax::{Kind as K, Node};
use proverb_typed as t;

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
        if let Some(Def::Item(item)) = self.def_of_path(path)
            && self.resolved.world.item(item).kind == proverb_resolve::ItemKind::Prop
        {
            return self.prop_app(path, item);
        }
        let Some(Def::Local(l)) = self.def_of_path(path) else {
            return unsupported(path, "a proposition named by its declaration");
        };
        let Some(&id) = self.local_index.get(&l.decl) else {
            return unsupported(path, "a name bound outside this declaration");
        };
        let Some(&checked) = self.body.exprs.get(&path.index()) else {
            return unsupported(path, "an expression this stage did not type");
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
            return unsupported(path, "a value whose model is not computed yet");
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

    /// `Dead(k)` of a declared `prop Dead(k: Lifetime)`: the proposition
    /// at its arguments, each a term (`logic.prop.decl`).
    fn prop_app(&mut self, path: Node<'a>, item: proverb_resolve::ItemId) -> R<t::Expr> {
        let mut args = Vec::new();
        if let Some(written) = path.child(K::ValueArgs) {
            for arg in written.children().filter(|c| !c.is_token()) {
                let was = std::mem::replace(&mut self.logic, true);
                let term = self.term(arg);
                self.logic = was;
                args.push(term?);
            }
        }
        let prop = self.path(super::item_path(self.resolved, item));
        let ty = self.intern(t::Ty::Prop);
        Ok(t::Expr {
            node: t::NodeId(path.index()),
            ty,
            role: t::Role::Prop,
            kind: t::ExprKind::PropApp { prop, args },
        })
    }

    /// The type written at `syntax`, which checking found to be `ty`: a
    /// proof type takes its proposition from what is written.
    pub(super) fn written_ty(&mut self, syntax: Node<'a>, ty: crate::ty::Ty) -> R<t::TyId> {
        if syntax.kind() == K::ProofType {
            return self.proof_ty(syntax);
        }
        if self.view.kind(ty) == Kind::Proof {
            return unsupported(syntax, "a proof type inside another type");
        }
        // `&T` as a parameter's type: its mode is the parameter's
        if syntax.kind() == K::RefType
            && let Some(inner) = syntax.children().find(|c| c.kind().is_type_node())
        {
            return self.written_ty(inner, ty);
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
        if let Kind::Std(Std::Deed, l) = self.view.kind(ty) {
            return self.deed_ty(syntax, self.view.list(l)[0]);
        }
        let id = self.ty(syntax, ty)?;
        self.with_indices(syntax, id)
    }

    /// `Deed<C>(asset, stake)` as written: its indices are the terms
    /// written (`perm.deed`).
    fn deed_ty(&mut self, syntax: Node<'a>, charter: crate::ty::Ty) -> R<t::TyId> {
        let Some(args) = syntax.child(K::ValueArgs) else {
            return unsupported(syntax, "a type of the standard library's permissions");
        };
        let charter = self.ty(syntax, charter)?;
        let mut indices = Vec::new();
        for arg in args.children().filter(|c| !c.is_token()) {
            let was = std::mem::replace(&mut self.logic, true);
            let term = self.term(arg);
            self.logic = was;
            let term = term?;
            indices.push(t::TermId(self.terms.len() as u32));
            self.terms.push(term);
        }
        let path = self.lang_path("deed");
        Ok(self.intern(t::Ty::Adt {
            path,
            args: vec![charter],
            indices,
        }))
    }

    /// An associated type written with index terms, `A::Bound<{P}>`: the
    /// type with them, each in the term table.
    pub(super) fn with_indices(&mut self, syntax: Node<'a>, id: t::TyId) -> R<t::TyId> {
        let uses = &self.resolved.files[self.file.0 as usize].uses;
        let names = |tok: u32| {
            uses.binary_search_by_key(&tok, |u| u.at)
                .ok()
                .map(|i| uses[i].def)
        };
        // A record keeps its stable value indices in the permission
        // type. The other fields belong to the current snapshot.
        if let Some(arguments) = syntax.child(K::ValueArgs)
            && let Some(Def::Item(item)) =
                crate::items::last_segment(syntax).and_then(|n| names(n.index()))
            && self.sigs.has_permission_indices(item)
            && let t::Ty::Adt { path, args, .. } = self.tys[id.0 as usize].clone()
        {
            let mut indices = Vec::new();
            for arg in arguments.children().filter(|n| !n.is_token()) {
                let was = std::mem::replace(&mut self.logic, true);
                let term = self.term(arg);
                self.logic = was;
                indices.push(t::TermId(self.terms.len() as u32));
                self.terms.push(term?);
            }
            return Ok(self.intern(t::Ty::Adt {
                path,
                args,
                indices,
            }));
        }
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
    fn convert_to_nat(&mut self, n: Node<'a>, e: t::Expr) -> t::Expr {
        let world = &self.resolved.world;
        let function = world
            .lang_item("int.to_nat")
            .and_then(|item| self.sigs.fn_of_item.get(&item).copied())
            .expect("the type checker converts only when std declares `to_nat`");
        let item = self.path(fn_path(self.resolved, self.sigs, function));
        let ty = self.intern(t::Ty::Nat);
        t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Term,
            kind: t::ExprKind::Call {
                callee: t::Callee {
                    record_binds: vec![],
                    item,
                    types: Vec::new(),
                    logical: Vec::new(),
                    impls: Vec::new(),
                },
                args: vec![e],
                needs: vec![t::Entry::Hole],
            },
        }
    }

    /// A structural field path rooted in `final!(x)`. Keep the checked
    /// array type at the subscript so its length survives until elaboration.
    /// A custom model need not represent the fields of the original value.
    fn final_path(&self, e: &t::Expr) -> bool {
        match &e.kind {
            t::ExprKind::Final(_) => true,
            t::ExprKind::Field { base, .. } => {
                self.body.exprs.get(&base.node.0).is_some_and(|&ty| {
                    !crate::projection::replaced_model(self.sigs, self.view.kind(ty))
                }) && self.final_path(base)
            }
            _ => false,
        }
    }

    fn indexed_snapshot(&mut self, base: Node<'a>, list: &t::Expr) -> R<Option<Box<t::Expr>>> {
        if let t::ExprKind::Model(array) = &list.kind {
            return Ok(Some(array.clone()));
        }
        if self.final_path(list)
            && let Some(&ty) = self.body.exprs.get(&base.index())
            && matches!(self.view.kind(ty), Kind::Array(..) | Kind::Slice(_))
        {
            return Ok(Some(Box::new(t::Expr {
                ty: self.ty(base, ty)?,
                ..list.clone()
            })));
        }
        Ok(None)
    }

    /// `a[i]` in logical code: a call of std's `List::get` on the list `a`
    /// is, or an array's or slice's model, at a `Nat`, its proof that `i`
    /// is within the list to be found (`logic.index`).
    fn logic_index(&mut self, n: Node<'a>) -> R<t::Expr> {
        let parts: Vec<Node<'a>> = n
            .children()
            .filter(|c| super::is_expr(c.kind()) || c.kind() == K::FinalExpr)
            .collect();
        let [base, idx] = parts[..] else {
            return unsupported(n, "an index with no base or no index");
        };
        if idx.kind() == K::RangeExpr {
            return unsupported(n, "a range of a list in logical code");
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
        let elem = match &self.tys[list.ty.0 as usize] {
            t::Ty::Adt { args, .. } if args.len() == 1 => args[0],
            _ => return unsupported(base, "an index of something other than a list"),
        };
        let index = self.term(idx)?;
        // A fixed, in-bounds subscript of a runtime array can project
        // the snapshot before taking its model. This retains the union
        // tag used by place selection, including under a field path.
        // Project first on both sides of a symbolic array conversion.
        // For an unknown index, getting a value from the mapped list
        // cannot reduce to the model of the underlying element. Both
        // projections still have to prove the index is in bounds.
        // Keep each dimension of a nested slot array as a snapshot.
        // Modeling the outer row first would lose the bounds and
        // variant information needed at the innermost subscript.
        let slots = self.body.exprs.get(&base.index()).is_some_and(|&ty| {
            let (Kind::Array(mut elem, _) | Kind::Slice(mut elem)) = self.view.kind(ty) else {return false};
            while let Kind::Array(child, _) = self.view.kind(elem) {
                elem = child;
            }
            matches!(self.view.kind(elem), Kind::Adt(id, _) if self.resolved.world.is_lang(id,"slot"))
        });
        // Sibling snapshots in a proof field have the same slot tags
        // as parameters of a run-time function.
        let mut at = &list;
        while let t::ExprKind::Use { place, .. } = &at.kind {
            at = place;
        }
        let captured = if let t::ExprKind::Local(x) = &at.kind {
            self.captured_arrays.get(x).map(|&(saved, ty)| {
                Box::new(t::Expr {
                    node: at.node,
                    ty,
                    role: t::Role::Term,
                    kind: t::ExprKind::Local(saved),
                })
            })
        } else {
            None
        };
        let saved = captured.is_some();
        if (saved || self.returning.is_some() || slots)
            && let Some(array) = captured.or(self.indexed_snapshot(base, &list)?)
            && let Some(element) = match &self.tys[array.ty.0 as usize] {
                t::Ty::Slice(element) if slots => Some(*element),
                t::Ty::Array { elem: element, len } => {
                    let direct = match (&index.kind, len) {
                        (t::ExprKind::Lit(t::Lit::Int(raw)), t::LenKey::Lit(n_elems)) => {
                            raw.parse::<u128>().is_ok_and(|i| i < u128::from(*n_elems))
                        }
                        _ => saved || slots || matches!(len, t::LenKey::Param(_)),
                    };
                    direct.then_some(*element)
                }
                _ => None,
            }
        {
            let node = t::NodeId(n.index());
            return Ok(t::Expr {
                node,
                ty: elem,
                role: t::Role::Term,
                kind: t::ExprKind::Model(Box::new(t::Expr {
                    node,
                    ty: element,
                    role: t::Role::Runtime,
                    kind: t::ExprKind::Index {
                        base: array,
                        index: Box::new(index),
                        via: None,
                    },
                })),
            });
        }
        let item = self.path(fn_path(self.resolved, self.sigs, function));
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty: elem,
            role: self.role(elem),
            kind: t::ExprKind::Call {
                callee: t::Callee {
                    record_binds: vec![],
                    item,
                    types: vec![elem],
                    logical: Vec::new(),
                    impls: Vec::new(),
                },
                args: vec![list, index],
                needs: vec![t::Entry::Hole],
            },
        })
    }

    fn term_as_written(&mut self, n: Node<'a>) -> R<t::Expr> {
        let kind = match n.kind() {
            K::ParenExpr => {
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
            K::PathExpr => match self.prop_lit(n) {
                Some(e) => return Ok(e),
                None => return self.read(n),
            },
            K::FieldExpr => return self.read(n),
            K::CallExpr
                if matches!(
                    self.body.partial_conversions.get(&n.index()),
                    Some(crate::PartialOp::Full)
                ) =>
            {
                let Some(arg) = n
                    .child(K::Args)
                    .and_then(|a| a.children().find(|c| !c.is_token()))
                else {
                    return unsupported(n, "a fullness predicate with no argument");
                };
                // Fullness belongs to the snapshot, even if the type
                // supplies a coarser model. This read never moves a value.
                let place = if arg.kind() == K::FinalExpr {
                    let mut place = self.final_value(arg)?;
                    place.ty = self.expr_ty(arg)?;
                    place
                } else {
                    self.snapshot_place(arg)?
                };
                t::ExprKind::PartialFull(Box::new(place))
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
            K::MethodCall if self.builtin_len(n).is_some() => {
                let recv = self.builtin_len(n).expect("checked above");
                let list = self.term(recv)?;
                let base = self
                    .indexed_snapshot(recv, &list)?
                    .unwrap_or_else(|| Box::new(list));
                t::ExprKind::Len { base }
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
                kind
            }
            K::StructExpr => self.logic_struct(n)?,
            K::TupleExpr => t::ExprKind::Tuple(
                n.children()
                    .filter(|c| !c.is_token())
                    .map(|c| self.term(c))
                    .collect::<R<Vec<_>>>()?,
            ),
            K::MatchExpr | K::IfExpr | K::Block => return self.expr_inner(n),
            K::MatchesExpr => self.matches_form(n)?,
            K::ProveExpr | K::AssumeExpr => return self.prove(n),
            K::UnfoldExpr => return self.unfold(n),
            K::FinalExpr => return self.final_value(n),
            K::ModelExpr => {
                let Some(place) = n.children().find(|c| !c.is_token()) else {
                    return unsupported(n, "a model capture with no place");
                };
                return self.term(place);
            }
            K::SnapExpr => return self.snap_value(n),
            K::Hole => return self.hole(n),
            K::IndexExpr => return self.logic_index(n),
            _ => return unsupported(n, format!("this logical expression ({:?})", n.kind())),
        };
        let ty = self.expr_ty(n)?;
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
        n.children()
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
            let Some(name) = p.child(K::IdentPat).and_then(|i| i.child(K::Ident)) else {
                return unsupported(p, "a parameter of a logical closure that is not a name");
            };
            let Some(local) = self.body.locals.get(&name.index()).copied() else {
                return unsupported(name, "a binding this stage did not type");
            };
            // a hypothesis: its proposition is the binder's it stands for
            let ty = if self.view.kind(local.ty) == Kind::Proof {
                self.proof_from_callee(name)
            } else if matches!(self.view.kind(local.ty), Kind::Var(_)) && self.is_proof(n) {
                return unsupported(name, "a parameter of a proof by closure that nothing types");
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
    pub(super) fn proof_from_callee(&mut self, n: Node<'_>) -> t::TyId {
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
        let prop = self.intern(t::Ty::Prop);
        let id = t::TermId(self.terms.len() as u32);
        self.terms.push(t::Expr {
            node: t::NodeId(n.index()),
            ty: prop,
            role: t::Role::Prop,
            kind: t::ExprKind::Hole,
        });
        let ty = self.intern(t::Ty::Proof(id));
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Proof,
            kind: t::ExprKind::Hole,
        })
    }

    /// `prove!(P)` and `assume!(P)`: a proof of `P`, its type `@(P)`.
    /// The proof `prove!` stands for is found later, as for `_`, unless
    /// `by e` gives it.
    pub(super) fn prove(&mut self, n: Node<'a>) -> R<t::Expr> {
        let mut parts = n.children().filter(|c| !c.is_token());
        let Some(p) = parts.next() else {
            return unsupported(n, "a proof form with no proposition");
        };
        let by = parts.next().filter(|by| by.kind() != K::Hole);
        if let Some(by) = by
            && by.kind() == K::ComputeProof
        {
            return unsupported(by, "a named proof procedure");
        }
        let was = std::mem::replace(&mut self.logic, true);
        let prop = self.prop(p);
        let proof = by.map(|by| self.term(by));
        self.logic = was;
        let prop = prop?;
        let id = t::TermId(self.terms.len() as u32);
        self.terms.push(prop.clone());
        let ty = self.intern(t::Ty::Proof(id));
        // `prove!(P) by e`: `e` is the proof, at `P`; nothing is searched
        // (`logic.prove`), and Core checks that `e` proves `P`.
        if let Some(proof) = proof {
            let mut proof = proof?;
            if proof.role != t::Role::Proof {
                return unsupported(n, "a proof after `by` that is not a proof");
            }
            proof.ty = ty;
            return Ok(proof);
        }
        let kind = match n.kind() {
            K::ProveExpr => t::ExprKind::Prove(Box::new(prop)),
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
        if !matches!(call.kind, t::ExprKind::Call { .. }) {
            return unsupported(
                c,
                "`unfold!` of something other than a call of a logic function",
            );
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
            return unsupported(n, "an expression this stage did not type");
        };
        let model = match self.view.kind(checked) {
            Kind::Adt(item, _) if self.sigs.has_permission_indices(item) => {
                self.locals[id.0 as usize].ty
            }
            _ => match self.model_ty(n, checked)? {
                Some(model) => model,
                None => return unsupported(n, "a value whose model is not computed yet"),
            },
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
        let variant = &self.sigs.adts[&id].variants[v as usize];
        variant.payload.is_empty().then(|| t::ExprKind::Variant {
            variant: variant.name.clone(),
            fields: Vec::new(),
        })
    }

    /// The variant a call in logical code constructs, if its callee is one.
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
        let variant = &self.sigs.adts[&id].variants[v as usize];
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
        Ok(t::ExprKind::Struct { fields, base: None })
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
        let ty = self.ty(init, local.ty)?;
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
            return unsupported(init, "a value whose model is not computed yet");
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

    fn snapshot_place(&mut self, place: Node<'a>) -> R<t::Expr> {
        // A final value is a place version in a signature. Keep the
        // version for snapshot lowering, before applying any Model.
        if place.kind() == K::FinalExpr {
            return self.final_value(place);
        }
        // Snapshot the indexed place itself. The index remains a
        // logical Nat, even in snap!(final!(xs)[i]). Modeling the
        // element first could discard data that is not in its Model.
        if place.kind() == K::IndexExpr {
            let mut parts = place.children().filter(|c| !c.is_token());
            if let (Some(base), Some(index)) = (parts.next(), parts.next())
                && index.kind() != K::RangeExpr
                && let Some(&ty) = self.body.exprs.get(&base.index())
                && matches!(self.view.kind(ty), Kind::Slice(_) | Kind::Array(..))
            {
                let mut parent = self.snapshot_place(base)?;
                parent.ty = self.ty(base, ty)?;
                let element = match &self.tys[parent.ty.0 as usize] {
                    t::Ty::Slice(t) | t::Ty::Array { elem: t, .. } => *t,
                    _ => return unsupported(base, "an unsupported indexed snapshot"),
                };
                return Ok(t::Expr {
                    node: t::NodeId(place.index()),
                    ty: element,
                    role: t::Role::Runtime,
                    kind: t::ExprKind::Index {
                        base: Box::new(parent),
                        index: Box::new(self.term(index)?),
                        via: None,
                    },
                });
            }
        }
        let was = std::mem::replace(&mut self.logic, false);
        let inner = self.expr(place);
        self.logic = was;
        inner
    }

    /// `snap!(x)`: the snapshot of the place `x`, which is the place as
    /// run-time code reads it (`logic.capture`).
    fn snap_value(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Some(place) = n.children().find(|c| !c.is_token()) else {
            return unsupported(n, "`snap!` with no place");
        };
        let ty = self.expr_ty(n)?;
        let inner = self.snapshot_place(place)?;
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Term,
            kind: t::ExprKind::Snap(Box::new(inner)),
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
            return unsupported(n, "an expression this stage did not type");
        };
        // A whole share uses the ordinary checked body in std. Emit a
        // real call for dependency tracking and for Core type checking.
        if let Kind::Adt(id, _) = self.view.kind(ty)
            && self.resolved.world.is_std_item(id, "mem", "Frac")
        {
            let Some(function) = self
                .resolved
                .world
                .lang_item("mem.frac.one")
                .and_then(|i| self.sigs.fn_of_item.get(&i).copied())
                .filter(|_| matches!(&lit, t::Lit::Int(v) if v == "1"))
            else {
                return unsupported(n, "a fraction without its standard constructor");
            };
            let item = self.path(fn_path(self.resolved, self.sigs, function));
            return Ok(t::Expr {
                node: t::NodeId(n.index()),
                ty: self.ty(n, ty)?,
                role: t::Role::Term,
                kind: t::ExprKind::Call {
                    callee: t::Callee {
                        record_binds: vec![],
                        item,
                        types: Vec::new(),
                        logical: Vec::new(),
                        impls: Vec::new(),
                    },
                    args: Vec::new(),
                    needs: Vec::new(),
                },
            });
        }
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

    /// A name or field read in logical code: a logical value as it is, a
    /// runtime one as its model (`logic.capture`).
    fn read(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Some(&checked) = self.body.exprs.get(&n.index()) else {
            return unsupported(n, "an expression this stage did not type");
        };
        if let Some(Def::Local(l)) = self.def_of_path(n) {
            if let Some(g) = self
                .generics
                .iter()
                .find(|g| g.kind == super::GenericKind::Length && g.decl == l.decl)
            {
                return Ok(t::Expr {
                    node: t::NodeId(n.index()),
                    ty: self.intern(t::Ty::Nat),
                    role: t::Role::Term,
                    kind: t::ExprKind::ConstLen(t::LenKey::Param(g.name.clone())),
                });
            }
            let Some(&id) = self.local_index.get(&l.decl) else {
                return unsupported(n, "a name bound outside this declaration");
            };
            // a proof local: its type, with its proposition, is declared
            if self.view.kind(checked) == Kind::Proof {
                let ty = self.locals[id.0 as usize].ty;
                return Ok(t::Expr {
                    node: t::NodeId(n.index()),
                    ty,
                    role: t::Role::Proof,
                    kind: t::ExprKind::Local(id),
                });
            }
        }
        let was = std::mem::replace(&mut self.logic, false);
        let e = self.expr(n);
        self.logic = was;
        let mut e = e?;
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
    /// `bool` for `bool`, and the exact snapshot for a float.
    /// `None` for a logical type.
    fn model_ty(&mut self, at: Node<'a>, ty: crate::ty::Ty) -> R<Option<t::TyId>> {
        let m = match self.view.kind(ty) {
            Kind::Int(i) if i.signed() => t::Ty::IntLogic,
            Kind::Int(_) | Kind::Char => t::Ty::Nat,
            Kind::Float(_) => t::Ty::Snap(self.ty(at, ty)?),
            Kind::Bool => t::Ty::Bool,
            k if k.logical() => return Ok(None),
            Kind::Adt(id, _) if self.sigs.adts.get(&id).is_some_and(|a| a.logical) => {
                return Ok(None);
            }
            // array and slice contents: std's `List` of the elements'
            // models (`types.logical.model.structural`)
            Kind::Array(e, _) | Kind::Slice(e) => {
                let Some(list) = self.resolved.world.lang_item("list") else {
                    return unsupported(at, "a value whose model is not computed yet");
                };
                let elem = match self.model_ty(at, e)? {
                    Some(m) => m,
                    None => self.ty(at, e)?,
                };
                t::Ty::Adt {
                    path: self.path(super::item_path(self.resolved, list)),
                    args: vec![elem],
                    indices: Vec::new(),
                }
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
            // a parameter's, a projection's and a run-time struct's or
            // enum's model, `Self`'s included, is its projection
            // `<T as Model>::M` (`types.logical.model.structural`)
            Kind::Param(_) | Kind::Associated(..) | Kind::Adt(..) => {
                match self.model_projection(at, ty)? {
                    Some(m) => m,
                    None => return unsupported(at, "a value whose model is not computed yet"),
                }
            }
            Kind::Var(_) => return unsupported(at, "a number whose type inference did not settle"),
            _ => return unsupported(at, "a value whose model is not computed yet"),
        };
        Ok(Some(self.intern(m)))
    }

    /// Whether `n`, a field, is of a place, which is read as run-time code.
    fn field_of_place(&self, n: Node<'a>) -> bool {
        n.children()
            .find(|c| !c.is_token())
            .is_some_and(|base| self.place_expr(base))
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
            return unsupported(n, "an expression this stage did not type");
        };
        let model = self.model_ty(n, checked)?;
        let node = t::NodeId(n.index());
        let field = field.text(self.text).to_string();
        // Project a final slot before computing its model, just like a
        // subscript into an array of slots. This exposes its actual tag.
        // Scalar fields of records containing arrays also use this path
        // to avoid modeling every unrelated array.
        let slot = matches!(self.view.kind(checked), Kind::Adt(id, _)
            if self.resolved.world.is_lang(id, "slot"));
        let scalar = matches!(
            self.view.kind(checked),
            Kind::Int(_) | Kind::Bool | Kind::Char
        );
        if let Some(ty) = model
            && (slot || scalar)
            && self.final_path(&base)
            && let Some(&parent) = self.body.exprs.get(&base.node.0)
            && let Kind::Adt(id, _) = self.view.kind(parent)
            && !crate::projection::replaced_model(self.sigs, self.view.kind(parent))
            && (slot
                || self.sigs.adts.get(&id).is_some_and(|adt| {
                    adt.fields
                        .iter()
                        .any(|f| matches!(self.view.kind(f.ty), Kind::Array(..)))
                }))
        {
            return Ok(t::Expr {
                node,
                ty,
                role: self.role(ty),
                kind: t::ExprKind::Model(Box::new(t::Expr {
                    node,
                    ty: self.ty(n, checked)?,
                    role: t::Role::Runtime,
                    kind: t::ExprKind::Field {
                        base: Box::new(base),
                        field,
                    },
                })),
            });
        }
        let ty = match model {
            Some(m) => m,
            None => self.ty(n, checked)?,
        };
        Ok(t::Expr {
            node,
            ty,
            role: self.role(ty),
            kind: t::ExprKind::Field {
                base: Box::new(base),
                field,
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
        let path = self.path(super::item_path(self.resolved, id));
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
        let (sig, callee) = self.any_callee(n)?;
        // `unreachable(p)` is the one run-time function logical code calls
        // (`logic.unreachable.logic`): its type is the expected one
        let unreachable = self.body.calls.get(&n.index()).is_some_and(|c| {
            let lang = self.sigs.unreachable;
            lang.and_then(|id| self.sigs.fn_of_item.get(&id)) == Some(&c.function)
        });
        if (!sig.logic || sig.permission_step) && !unreachable {
            return unsupported(n, "a call of a runtime function in logical code");
        }
        let mut written: Vec<Node<'a>> = Vec::new();
        let mut params: Vec<crate::ty::Ty> = Vec::new();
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
        }
        written.extend(
            n.child(K::Args)
                .into_iter()
                .flat_map(|a| a.children())
                .filter(|c| !c.is_token()),
        );
        params.extend(sig.params.iter().map(|p| p.ty));
        if written.len() != params.len() {
            return unsupported(n, "a call with a different number of arguments");
        }
        let mut args = Vec::new();
        let instance = self.body.calls.get(&n.index()).map(|c| &c.arguments);
        for (a, p) in written.into_iter().zip(params) {
            // a parameter's type in the callee's own terms: logical or not
            // is all that is asked of it here; a type parameter is what
            // the call instantiates it with
            // a model, `ModelOf<T>`, is a logical value
            // Declared logical types such as List can be read from
            // final snapshots. Permission arguments still carry a mode.
            let logical = |k: Kind| {
                self.sigs.logical_value(k)
                    && !matches!(k, Kind::Adt(id, _) if self.sigs.has_permission_indices(id))
            };
            let logical = match self.view.kind(p) {
                Kind::Param(i) => instance
                    .and_then(|ts| ts.get(i as usize))
                    .is_some_and(|t| logical(self.view.kind(*t))),
                k => logical(k),
            };
            args.push(if logical {
                self.term(a)?
            } else {
                let was = std::mem::replace(&mut self.logic, false);
                let e = self.value(a);
                self.logic = was;
                e?
            });
        }
        let needs = self.call_needs(n, sig, &callee.types)?;
        Ok(t::ExprKind::Call {
            callee,
            args,
            needs,
        })
    }

    fn logic_binary(&mut self, n: Node<'a>) -> R<t::ExprKind> {
        use t::LogicOp as L;
        let mut operands = n.children().filter(|c| !c.is_token());
        let (Some(a), Some(b)) = (operands.next(), operands.next()) else {
            return unsupported(n, "an operator with a missing operand");
        };
        // an operator on operands other than numbers: its trait's member
        // (`ops.trait.logic`)
        if self.body.calls.contains_key(&n.index()) {
            let (sig, callee) = self.any_callee(n)?;
            let args = vec![self.term(a)?, self.term(b)?];
            let needs = self.call_needs(n, sig, &callee.types)?;
            return Ok(t::ExprKind::Call {
                callee,
                args,
                needs,
            });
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
            let op = match link.op.as_str() {
                "==" => L::Eq,
                "<" => L::Lt,
                "<=" => L::Le,
                ">" => L::Gt,
                ">=" => L::Ge,
                "===" => L::StrictEq,
                other => return unsupported(n, format!("`{other}` in a chain")),
            };
            let e = t::Expr {
                node: t::NodeId(n.index()),
                ty: prop,
                role: t::Role::Prop,
                kind: t::ExprKind::LogicOp {
                    op,
                    args: vec![terms[i].clone(), terms[i + 1].clone()],
                },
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
            let Some(name) = p.child(K::IdentPat).and_then(|i| i.child(K::Ident)) else {
                return unsupported(p, "a quantifier binder that is not a name");
            };
            let Some(local) = self.body.locals.get(&name.index()).copied() else {
                return unsupported(name, "a binding this stage did not type");
            };
            // A quantified proof binds its proposition, which can
            // depend on the preceding binders of the same quantifier.
            let ty = match p.child(K::ProofType) {
                Some(prop) => self.proof_ty(prop)?,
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
