//! Declared propositions in the typed tree (`logic.prop.decl`): their
//! arms, their applications, proofs built from an arm, and patterns that
//! take a proof apart.

use super::{Emit, R, is_pattern, item_path, unsupported};
use crate::items::{ArmSig, condition_parts};
use proverb_resolve::{Def, ItemId, ItemKind};
use proverb_syntax::{Kind as K, Node, identity::is_declaration};
use proverb_typed as t;

impl<'a> Emit<'a> {
    /// An arm of a declared proposition: its witnesses, what its block
    /// binds, and the parts of its condition.
    pub(super) fn prop_arm(&mut self, node: Node<'a>, arm: &ArmSig) -> R<t::PropArm> {
        let mut witnesses = Vec::new();
        for (w, (token, written)) in arm
            .witnesses
            .iter()
            .zip(crate::items::written_parameters(node))
        {
            let ty = self.written_ty(written, w.ty)?;
            witnesses.push(self.declare(token, &w.name, ty, false));
        }
        let Some(block) = node.child(K::Block) else {
            return unsupported(node, "a way to prove a proposition with no condition");
        };
        let mut stmts = Vec::new();
        let written: Vec<Node<'a>> = block.children().filter(|c| !c.is_token()).collect();
        for s in written.iter().take(written.len().saturating_sub(1)) {
            match s.kind() {
                K::LetStmt => stmts.push(self.let_stmt(*s)?),
                // it is checked on its own (`mod.names.block`)
                k if is_declaration(k) => {}
                _ => return unsupported(*s, "a statement before the condition"),
            }
        }
        let parts = condition_parts(node, self.text)
            .into_iter()
            .map(|part| {
                let (name, inner) = match part.kind() {
                    K::NamedCond => (
                        part.child(K::Ident),
                        part.children().find(|c| !c.is_token()).unwrap_or(part),
                    ),
                    _ => (None, part),
                };
                let prop = self.prop(inner)?;
                let name = name.map(|h| self.proof_local(h, prop.clone()));
                Ok(t::PropPart { name, prop })
            })
            .collect::<R<Vec<_>>>()?;
        if parts.is_empty() {
            return unsupported(node, "a way to prove a proposition with no condition");
        }
        Ok(t::PropArm {
            name: arm.name.clone(),
            witnesses,
            stmts,
            parts,
        })
    }

    /// `Reachable<A>(a, b)`, written at `n`: the declared proposition
    /// `item` at its type arguments and its arguments `args`, each a term.
    pub(super) fn prop_app(
        &mut self,
        n: Node<'a>,
        item: ItemId,
        args: Option<Node<'a>>,
    ) -> R<t::Expr> {
        let (types, impls) = match self.body.prop_types.get(&n.index()) {
            Some(found) => {
                let types = found
                    .types
                    .iter()
                    .map(|&ty| self.ty(n, ty))
                    .collect::<R<Vec<_>>>()?;
                let impls = self.impl_refs(
                    n,
                    &self.sigs.props[&item].bounds,
                    &[],
                    (0, 0),
                    found.impls.iter(),
                )?;
                (types, impls)
            }
            None if self.sigs.props[&item].generics.is_empty() => (vec![], vec![]),
            None => return unsupported(n, "a proposition with no type arguments found"),
        };
        let mut terms = Vec::new();
        for arg in args
            .into_iter()
            .flat_map(|a| a.children())
            .filter(|c| !c.is_token())
        {
            let was = std::mem::replace(&mut self.logic, true);
            let term = self.term(arg);
            self.logic = was;
            terms.push(term?);
        }
        let prop = self.path(item_path(self.resolved, self.sigs, item));
        let ty = self.intern(t::Ty::Prop);
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Prop,
            kind: t::ExprKind::PropApp {
                prop,
                types,
                impls,
                args: terms,
            },
        })
    }

    /// The declared proposition a call or a path in logical code applies.
    pub(super) fn applied_prop(&self, n: Node<'a>) -> Option<ItemId> {
        let path = match n.kind() {
            K::CallExpr => n.children().find(|c| !c.is_token())?,
            _ => n,
        };
        if path.kind() != K::PathExpr {
            return None;
        }
        match self.variant_def(path) {
            Some(Def::Item(id)) if self.resolved.world.item(id).kind == ItemKind::Prop => Some(id),
            _ => None,
        }
    }

    /// The arm of a declared proposition a path or a pattern names.
    fn arm_named(&self, n: Node<'a>) -> Option<(ItemId, &'a ArmSig)> {
        let sigs = self.sigs;
        match self.variant_def(n) {
            Some(Def::Variant(id, i)) => {
                Some((id, sigs.props.get(&id)?.arms.as_ref()?.get(i as usize)?))
            }
            _ => None,
        }
    }

    /// `P::Arm(w, ..) @ h` and `P::Arm(w, ..) @ (h1, .., hn)`
    /// (`logic.prop.build`).
    pub(super) fn build_proof(&mut self, n: Node<'a>) -> R<t::Expr> {
        let Some(built) = n.children().find(|c| !c.is_token()) else {
            return unsupported(n, "a proof built from nothing");
        };
        let (path, written) = match built.kind() {
            K::CallExpr => (
                built.children().find(|c| !c.is_token()).unwrap_or(built),
                built.child(K::Args),
            ),
            _ => (built, None),
        };
        let Some((item, arm)) = self.arm_named(path) else {
            return unsupported(n, "a proof built from something other than an arm");
        };
        let was = std::mem::replace(&mut self.logic, true);
        let parts = (|| {
            let witnesses = written
                .into_iter()
                .flat_map(|a| a.children())
                .filter(|c| !c.is_token())
                .map(|w| self.term(w))
                .collect::<R<Vec<_>>>()?;
            let after = n.children().skip_while(|c| c.kind() != K::At).skip(1);
            let mut proofs = Vec::new();
            for h in after {
                match h.kind() {
                    K::Args => {
                        for p in h.children().filter(|c| !c.is_token()) {
                            proofs.push(self.term(p)?);
                        }
                    }
                    K::Underscore => {
                        let ty = self.proof_from_callee(h);
                        proofs.push(t::Expr {
                            node: t::NodeId(h.index()),
                            ty,
                            role: t::Role::Proof,
                            kind: t::ExprKind::Hole,
                        });
                    }
                    K::Ident => proofs.push(self.named_proof(h)?),
                    _ => {}
                }
            }
            Ok((witnesses, proofs))
        })();
        self.logic = was;
        let (witnesses, proofs) = parts?;
        let prop = self.path(item_path(self.resolved, self.sigs, item));
        let ty = self.proof_from_callee(n);
        Ok(t::Expr {
            node: t::NodeId(n.index()),
            ty,
            role: t::Role::Proof,
            kind: t::ExprKind::PropBuild {
                prop,
                arm: arm.name.clone(),
                witnesses,
                proofs,
            },
        })
    }

    /// The proof the token `h` names.
    fn named_proof(&mut self, h: Node<'a>) -> R<t::Expr> {
        let Some(Def::Local(l)) = self.def_at(h) else {
            return unsupported(h, "a proof that is not a local");
        };
        let Some(&id) = self.local_index.get(&l.decl) else {
            return unsupported(h, "a name bound outside this declaration");
        };
        Ok(t::Expr {
            node: t::NodeId(h.index()),
            ty: self.locals[id.0 as usize].ty,
            role: t::Role::Proof,
            kind: t::ExprKind::Local(id),
        })
    }

    /// Whether `n` is a `match` on a proof (`logic.prop.match`): it gives a
    /// proof, also in running code.
    pub(super) fn matches_proof(&self, n: Node<'a>) -> bool {
        n.kind() == K::MatchExpr
            && self.is_proof(n)
            && n.children()
                .filter(|arm| arm.kind() == K::MatchArm)
                .filter_map(|arm| arm.children().find(|c| is_pattern(c.kind())))
                .any(|p| self.proof_arm(p).is_some())
    }

    /// The arm of a declared proposition that the pattern `p` names, if it
    /// names one.
    fn proof_arm(&self, p: Node<'a>) -> Option<(Node<'a>, (ItemId, &'a ArmSig))> {
        let arm = match p.kind() {
            K::WitnessPat | K::BindPat => p.children().find(|c| is_pattern(c.kind()))?,
            K::TupleStructPat | K::PathPat => p,
            _ => return None,
        };
        Some((arm, self.arm_named(arm)?))
    }

    /// A pattern that takes a proof apart (`logic.prop.match`), if `p` is
    /// one.
    pub(super) fn arm_pattern(&mut self, p: Node<'a>) -> R<Option<t::PatKind>> {
        let Some((arm_pat, (item, arm))) = self.proof_arm(p) else {
            return Ok(None);
        };
        let mut witnesses = Vec::new();
        if arm_pat.kind() == K::TupleStructPat {
            for w in arm_pat.children().filter(|c| is_pattern(c.kind())) {
                witnesses.push(self.witness(w)?);
            }
        }
        let mut names = Vec::new();
        for h in p.children().skip_while(|c| c.kind() != K::At).skip(1) {
            let token = match h.kind() {
                K::Ident | K::Underscore => h,
                K::IdentPat => h.child(K::Ident).unwrap_or(h),
                K::WildPat => h,
                _ => continue,
            };
            names.push(if token.kind() == K::Ident {
                let ty = self.proof_from_callee(token);
                Some(self.declare(token, token.text(self.text), ty, false))
            } else {
                None
            });
        }
        let prop = self.path(item_path(self.resolved, self.sigs, item));
        Ok(Some(t::PatKind::Proof {
            prop,
            arm: arm.name.clone(),
            witnesses,
            names,
        }))
    }

    /// A witness's pattern: a name or `_`. Where nothing in the source
    /// fixes its type, elaboration takes it from the proposition.
    fn witness(&mut self, w: Node<'a>) -> R<t::Pat> {
        let open = self
            .body
            .pats
            .get(&w.index())
            .is_none_or(|&ty| matches!(self.view.kind(ty), crate::ty::Kind::Var(_)));
        let name = w
            .child(K::Ident)
            .filter(|n| matches!(self.def_at(*n), None | Some(Def::Local(_))));
        let kind = match (w.kind(), name) {
            (K::WildPat, _) => t::PatKind::Wild,
            (K::IdentPat, Some(name)) => {
                let ty = if open {
                    self.intern(t::Ty::Infer)
                } else {
                    let ty = self.body.pats[&w.index()];
                    match self.view.kind(ty) {
                        // a proof among the values: its proposition is the
                        // arm's
                        crate::ty::Kind::Proof => self.proof_from_callee(w),
                        _ => self.ty(w, ty)?,
                    }
                };
                t::PatKind::Bind {
                    local: self.declare(name, name.text(self.text), ty, false),
                    mode: t::BindMode::ByValue,
                    sub: None,
                }
            }
            _ => return unsupported(w, "a pattern in the place of a witness's name"),
        };
        let ty = match &kind {
            t::PatKind::Bind { local, .. } => self.locals[local.0 as usize].ty,
            _ => self.intern(t::Ty::Infer),
        };
        Ok(t::Pat {
            node: t::NodeId(w.index()),
            ty,
            kind,
        })
    }
}
