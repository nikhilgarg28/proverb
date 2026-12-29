//! Type information from a proof whose values belong to another scope.
//!
//! Use the ordinary selected call or field. The proof itself still carries
//! its arguments, receiver and captured state into elaboration. Substituting
//! a current local for a captured value here would lose its version.

use super::*;
use proverb_resolve::LocalKind;

pub(super) struct Pending<'r> {
    pub(super) due: u32,
    pub(super) source: Node<'r>,
    pub(super) arg: Node<'r>,
}

/// Reused across all proof arguments of a call. Only visit the slots
/// actually mentioned by each proposition. Clearing a dense row for each
/// argument would make a lemma with N separate witnesses quadratic.
pub(super) struct Slots<'r> {
    open: Vec<bool>,
    by_decl: Option<FastMap<u32, usize>>,
    hits: Vec<(usize, Node<'r>)>,
}

impl<'r> Slots<'r> {
    pub(super) fn record(&mut self, f: &FnSig, decl: u32, at: Node<'r>) {
        let i = match &self.by_decl {
            Some(index) => index.get(&decl).copied(),
            None => f
                .generics
                .iter()
                .position(|g| g.decl == decl && g.kind == GenericKind::Logical),
        };
        if let Some(i) = i
            && self.open[i]
        {
            self.open[i] = false;
            self.hits.push((i, at));
        }
    }

    pub(super) fn drain(&mut self) -> impl Iterator<Item = (usize, Node<'r>)> + '_ {
        self.hits.drain(..).inspect(|&(i, _)| self.open[i] = true)
    }
}

#[derive(Clone, Copy)]
enum Origin {
    Condition {
        expr: u32,
        then: Span,
    },
    /// Index in the body's append-only call table. None means the
    /// ordinary return type, Some the selected gives slot's proof.
    Signature {
        slot: usize,
        proof: Option<u32>,
    },
    Field {
        item: ItemId,
        index: usize,
        args: List,
        view: Option<View>,
    },
}

#[derive(Default)]
pub(super) struct Sources {
    by_node: FastMap<u32, Origin>,
    /// Resolved declaration tokens and their types, once per struct
    /// used for stored evidence in this body.
    fields: FastMap<ItemId, Vec<(u32, u32)>>,
}

impl Sources {
    pub(super) fn condition(&mut self, name: Node<'_>, cond: Node<'_>, then: Node<'_>) {
        self.by_node.insert(
            name.index(),
            Origin::Condition {
                expr: cond.index(),
                then: then.span(),
            },
        );
    }

    pub(super) fn returned(&mut self, name: Node<'_>, slot: usize, proof: Node<'_>) {
        self.by_node.insert(
            name.index(),
            Origin::Signature {
                slot,
                proof: Some(proof.index()),
            },
        );
    }

    pub(super) fn call(&mut self, call: Node<'_>, slot: usize) {
        self.by_node
            .insert(call.index(), Origin::Signature { slot, proof: None });
    }

    pub(super) fn field(
        &mut self,
        expr: Node<'_>,
        item: ItemId,
        index: usize,
        args: List,
        view: Option<View>,
        reader: &Reader<'_>,
    ) {
        self.fields.entry(item).or_insert_with(|| {
            let it = reader.item(item);
            named_fields(reader.node(it.file, it.node))
                .into_iter()
                .map(|(name, ty)| (name.index(), ty.index()))
                .collect()
        });
        self.by_node.insert(
            expr.index(),
            Origin::Field {
                item,
                index,
                args,
                view,
            },
        );
    }
}

impl<'r> Fcx<'_, 'r> {
    pub(super) fn proof_slots(&self, f: &FnSig, targs: &[Ty]) -> Option<Slots<'r>> {
        let open: Vec<_> = f
            .generics
            .iter()
            .enumerate()
            .map(|(i, g)| {
                g.kind == GenericKind::Logical
                    && g.opaque_index.is_none()
                    && targs
                        .get(i)
                        .is_some_and(|&ty| matches!(self.kind(ty), Kind::Var(_)))
            })
            .collect();
        if !open.contains(&true) {
            return None;
        }
        // For a short signature the fixed-size scan is cheaper than a map.
        let by_decl = (open.len() > 8).then(|| {
            let mut index = FastMap::default();
            for (i, g) in f.generics.iter().enumerate() {
                if g.kind == GenericKind::Logical {
                    index.entry(g.decl).or_insert(i);
                }
            }
            index
        });
        Some(Slots {
            open,
            by_decl,
            hits: Vec::new(),
        })
    }

    /// Read only a source that checking this body has already selected.
    /// A name is keyed by declaration, never by spelling.
    fn evidence_claim(&self, source: Node<'r>) -> Option<(Origin, FileId, Node<'r>)> {
        let key = if source.kind() == K::PathExpr {
            index_binding(&self.cx.reader, self.file, source)?
        } else {
            source.index()
        };
        let origin = *self.evidence.by_node.get(&key)?;
        let reader = &self.cx.reader;
        let (file, proof) = match origin {
            Origin::Condition { expr, then } => {
                // The else branch binds the same token to the negation.
                let at = source.span();
                return (then.start <= at.start && at.end <= then.end)
                    .then(|| (origin, self.file, reader.node(self.file, expr)));
            }
            Origin::Signature { slot, proof } => {
                let (_, id, _) = self.calls.get(slot)?;
                let sig = &self.cx.sigs.fns[id.0 as usize];
                let proof = match proof {
                    Some(at) => reader.node(sig.file, at),
                    None => reader
                        .node(sig.file, sig.node)
                        .child(K::Ret)?
                        .proof_annotation()?,
                };
                (sig.file, proof)
            }
            Origin::Field { item, index, .. } => {
                let file = reader.item(item).file;
                let (_, ty) = *self.evidence.fields.get(&item)?.get(index)?;
                (file, reader.node(file, ty).unparenthesized_type())
            }
        };
        Some((origin, file, proposition_of(reader, file, proof)?))
    }

    /// Recover the type at a matched leaf using the existing substitution.
    /// Never interpret a declaration node number in the caller's file.
    fn evidence_type(&mut self, origin: Origin, file: FileId, at: Node<'r>) -> Option<Ty> {
        let at = unparen(at);
        let ty = match origin {
            Origin::Condition { .. } => self.term_type(at)?,
            Origin::Signature { slot, .. } => {
                let [seg] = segments(at)[..] else { return None };
                let Def::Local(local) = self.cx.reader.def(file, seg.index())? else {
                    return None;
                };
                let (_, id, args) = self.calls.get(slot)?;
                let sig = &self.cx.sigs.fns[id.0 as usize];
                let ty = match local.kind {
                    LocalKind::Param => sig.params.iter().find(|p| p.decl == local.decl)?.ty,
                    LocalKind::Result => {
                        let decl = self.cx.reader.node(file, sig.node);
                        let names = crate::items::result_names(decl);
                        let i = names.iter().position(|&d| d == local.decl)?;
                        if names.len() == 1 {
                            sig.ret
                        } else if let Kind::Tuple(ts) = self.tys.kind(sig.ret) {
                            *self.tys.list(ts).get(i)?
                        } else {
                            return None;
                        }
                    }
                    LocalKind::Generic => {
                        let i = sig.generics.iter().position(|g| g.decl == local.decl)?;
                        sig.logical_tys.get(i).copied().flatten()?
                    }
                    _ => return None,
                };
                self.tys.subst(ty, args)
            }
            Origin::Field {
                item, args, view, ..
            } => {
                let decl = index_binding(&self.cx.reader, file, at)?;
                let i = self
                    .evidence
                    .fields
                    .get(&item)?
                    .iter()
                    .position(|&(key, _)| key == decl)?;
                let field = self.cx.sigs.adts[&item].fields.get(i)?;
                let args = self.tys.list(args).to_vec();
                let ty = self.tys.subst(field.ty, &args);
                if let Some(view) = view {
                    return Some(self.part_model(view, ty));
                }
                ty
            }
        };
        Some(self.scalar_model(ty, false).unwrap_or(ty))
    }

    /// An application of a quantified guarantee consumes one written
    /// binder or premise for each argument. Only an actual argument can
    /// supply a caller term. The rest of the contract describes captured
    /// values and stays in the proof itself.
    fn applied_claim(
        &mut self,
        source: Node<'r>,
        bindings: &mut FastMap<u32, (Node<'r>, Ty)>,
    ) -> Option<(Origin, FileId, Node<'r>)> {
        if source.kind() != K::CallExpr {
            return None;
        }
        let callee = unparen(first_expr(source)?);
        let (origin, file, mut claim) = self.evidence_claim(callee)?;
        let Origin::Signature {
            slot,
            proof: Some(_),
        } = origin
        else {
            return None;
        };
        let (_, id, _) = self.calls.get(slot)?;
        let sig = &self.cx.sigs.fns[id.0 as usize];
        let actuals = exprs(source.child(K::Args)?);
        let mut actuals = actuals.into_iter().peekable();
        while actuals.peek().is_some() {
            claim = unparen(claim);
            if claim.kind() == K::BinExpr && claim.child(K::Implies).is_some() {
                actuals.next();
                claim = *exprs(claim).get(1)?;
                continue;
            }
            if claim.kind() != K::QuantExpr || claim.child(K::Forall).is_none() {
                return None;
            }
            for p in claim
                .child(K::Params)?
                .children()
                .filter(|n| n.kind() == K::ClosureParam)
            {
                let arg = actuals.next()?;
                let Some(name) = p.child(K::IdentPat).and_then(|p| p.child(K::Ident)) else {
                    continue;
                };
                let ty = p.children().find(|n| is_type_node(n.kind()))?;
                if ty.kind() != K::PathType || ty.child(K::ValueArgs).is_some() {
                    continue;
                }
                // Lower the written type in the signature's namespace,
                // with no indices, defaults or diagnostics from the caller.
                let mut diagnostics = vec![];
                let mut lower = self.type_lowerer();
                lower.file = file;
                lower.generics = &sig.generics;
                lower.scoped_indices = None;
                lower.body_locals = false;
                lower.self_ty = sig.self_ty;
                lower.trait_context = None;
                lower.extra_bounds = &[];
                lower.filled = None;
                lower.diags = &mut diagnostics;
                let ty = lower.ty(ty);
                if diagnostics.is_empty() {
                    let ty = self.tys.subst(ty, &self.calls[slot].2);
                    bindings.insert(name.index(), (arg, ty));
                }
            }
            claim = first_expr(claim)?;
        }
        Some((origin, file, claim))
    }

    pub(super) fn infer_from_evidence(
        &mut self,
        f: &FnSig,
        args: &[Node<'r>],
        targs: &mut [Ty],
        pending: Vec<Pending<'r>>,
    ) {
        let Some(mut found) = self.proof_slots(f, targs) else {
            return;
        };
        for Pending {
            due: proof,
            source,
            arg,
        } in pending
        {
            let mut bindings = FastMap::default();
            let Some((origin, file, claim)) = self
                .evidence_claim(source)
                .or_else(|| self.applied_claim(source, &mut bindings))
            else {
                continue;
            };
            let Some(due) =
                proposition_of(&self.cx.reader, f.file, self.cx.reader.node(f.file, proof))
            else {
                continue;
            };
            self.match_proposition(f, args, due, (file, claim), &mut found);
            for (i, at) in found.drain() {
                let Some(Some(lt)) = f.logical_tys.get(i) else {
                    continue;
                };
                let binding = (!bindings.is_empty())
                    .then(|| index_binding(&self.cx.reader, file, unparen(at)))
                    .flatten()
                    .and_then(|decl| bindings.get(&decl).copied());
                let ty = match binding {
                    Some((value, ty)) => {
                        // A local introduced in this block is out of scope at
                        // the enclosing call. A hole supplies no argument.
                        if matches!(self.kind(targs[i]), Kind::Var(_))
                            && matches!(unparen(value).kind(), K::PathExpr | K::Lit)
                            && !self.binds_inside(value, arg)
                        {
                            targs[i] = self.value_argument(value);
                        }
                        ty
                    }
                    None => {
                        let Some(ty) = self.evidence_type(origin, file, at) else {
                            continue;
                        };
                        ty
                    }
                };
                let lt = self.tys.subst(*lt, targs);
                self.unify(lt, ty);
            }
        }
    }
}
