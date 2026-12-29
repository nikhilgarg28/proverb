//! Type information from a proof whose values belong to another scope.
//!
//! Use the ordinary selected call or field. The proof itself still carries
//! its arguments, receiver and captured state into elaboration. Substituting
//! a current local for a captured value here would lose its version.

use super::*;
use proverb_resolve::LocalKind;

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
                let ty = self.tys.subst(field.ty, &self.tys.list(args).to_vec());
                if let Some(view) = view {
                    return Some(self.part_model(view, ty));
                }
                ty
            }
        };
        Some(self.scalar_model(ty, false).unwrap_or(ty))
    }

    pub(super) fn infer_from_evidence(
        &mut self,
        f: &FnSig,
        args: &[Node<'r>],
        targs: &[Ty],
        pending: Vec<(u32, Node<'r>)>,
    ) {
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
        for (proof, source) in pending {
            let Some((origin, file, claim)) = self.evidence_claim(source) else {
                continue;
            };
            let Some(due) =
                proposition_of(&self.cx.reader, f.file, self.cx.reader.node(f.file, proof))
            else {
                continue;
            };
            let mut found = vec![None; open.len()];
            self.match_proposition(f, args, due, (file, claim), &open, &mut found);
            for (i, at) in found.into_iter().enumerate() {
                if let Some(at) = at
                    && let Some(Some(lt)) = f.logical_tys.get(i)
                    && let Some(ty) = self.evidence_type(origin, file, at)
                {
                    let lt = self.tys.subst(*lt, targs);
                    self.unify(lt, ty);
                }
            }
        }
    }
}
