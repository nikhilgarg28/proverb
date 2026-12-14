//! Restore dependent proof fields after edits to the data they describe.
//! Replace only the named proof fields. Repacking retains every runtime
//! field and the original record's own linear and destruction obligations.
use super::*;

fn edit(stmt: &t::Stmt) -> Option<(&t::Expr, &str, Option<&t::Expr>)> {
    use t::ExprKind as K;
    let e = match stmt {
        t::Stmt::Expr(e) => e,
        // Taking a field often starts the repair. A by-value result
        // remains a local of the surrounding block after repacking.
        t::Stmt::Let {
            pat,
            init: Some(e),
            els: None,
            name: None,
        } if !binds_alias(pat) && matches!(e.kind, K::Call { .. }) => e,
        _ => return None,
    };
    let (mut p, mut rhs) = match &e.kind {
        K::Assign { place, value } => (&**place, Some(&**value)),
        K::Call { args, .. } => {
            let K::Borrow {
                mode: t::Mode::Mut,
                place,
            } = &args.first()?.kind
            else {
                return None;
            };
            (&**place, None)
        }
        _ => return None,
    };
    loop {
        match &p.kind {
            K::Field { base, field } if matches!(base.kind, K::Local(_)) => {
                return Some((base, field, rhs));
            }
            K::Field { base, .. } | K::Index { base, .. } => p = base,
            _ => return None,
        }
        rhs = None;
    }
}

/// Keep whole uses on the ordinary path, which diagnoses the first
/// stale write before the use. Field reads are valid while unpacked.
fn local_computation(e: &t::Expr, root: t::LocalId) -> bool {
    use t::ExprKind as K;
    let allowed = |x| local_computation(x, root);
    match &e.kind {
        // A block ends its own field loans before the next edit.
        // Uses of the open record in the block still go through Core.
        K::Lit(_) | K::ConstLen(_) | K::Static(_) | K::Block(_) => true,
        K::Local(id) => *id != root,
        K::Field { base, .. } => matches!(base.kind, K::Local(_)) || allowed(base),
        K::Index { base, index, .. } => allowed(base) && allowed(index),
        K::Use { place, .. } | K::Borrow { place, .. } => allowed(place),
        K::Cast { value } => allowed(value),
        K::Call { args, .. } | K::Prim { args, .. } => args.iter().all(allowed),
        _ => false,
    }
}

struct Edits<'s> {
    root: &'s t::Expr,
    runtime: usize,
    branch: Option<&'s t::Expr>,
    proofs: BTreeMap<&'s str, &'s t::Expr>,
}

pub(super) struct Repack<'s> {
    place: c::Place,
    fields: Vec<(String, &'s t::Expr)>,
}

fn branch(stmt: &t::Stmt) -> Option<&t::Expr> {
    let t::Stmt::Expr(e) = stmt else { return None };
    let t::ExprKind::If { cond, .. } = &e.kind else {
        return None;
    };
    (!matches!(cond.kind, t::ExprKind::Matches { .. })).then_some(e)
}

// If the branch starts the edit, its condition can still use the
// whole record. Put the proof assignments at the end of each arm and
// let the ordinary block lowering open the record at the first edit.
fn with_proofs(mut block: t::Block, proofs: &[t::Stmt]) -> t::Block {
    if let Some(tail) = block.tail.take() {
        block.stmts.push(t::Stmt::Expr(*tail));
    }
    block.stmts.extend_from_slice(proofs);
    block
}

fn branch_with_proofs(e: &t::Expr, proofs: &[t::Stmt]) -> t::Stmt {
    let mut result = e.clone();
    let t::ExprKind::If { then, els, .. } = &mut result.kind else {
        unreachable!()
    };
    *then = with_proofs(then.clone(), proofs);
    let other = match els.take().map(|expr| *expr) {
        Some(t::Expr {
            kind: t::ExprKind::Block(b),
            ..
        }) => b,
        other => t::Block {
            node: e.node,
            ty: e.ty,
            stmts: vec![],
            tail: other.map(Box::new),
        },
    };
    *els = Some(Box::new(t::Expr {
        node: other.node,
        ty: e.ty,
        role: t::Role::Runtime,
        kind: t::ExprKind::Block(with_proofs(other, proofs)),
    }));
    t::Stmt::Expr(result)
}

impl Body<'_> {
    /// Field updates and local computations followed by explicit proof
    /// assignments. Lower the computations in order while the record is
    /// open, so a use of the whole record still requires a valid invariant.
    fn edits<'s>(&self, stmts: &'s [t::Stmt]) -> Option<Edits<'s>> {
        let first = stmts.first()?;
        let (root, _, _) = if branch(first).is_some() {
            // A proof assignment immediately after the branch names
            // the place whose invariant each arm must restore.
            edit(stmts.get(1)?)?
        } else {
            edit(first)?
        };
        let t::ExprKind::Local(id) = root.kind else {
            return None;
        };
        let t::Ty::Adt { path, .. } = self.tys.d.ty(root.ty) else {
            return None;
        };
        let fields = &self.tys.env.structs.get(self.tys.d.path_of(*path))?.fields;
        if !fields.iter().any(|(_, logical)| *logical) || self.aliases.contains_key(&id) {
            return None;
        }
        let mut proofs = BTreeMap::new();
        let mut runtime = 0;
        let mut split = None;
        for stmt in stmts {
            // Keep let-else on the block path. A plain field borrow
            // uses stmt's usual alias scope and release rules.
            if proofs.is_empty()
                && split.is_none()
                && let Some(e) = branch(stmt)
            {
                split = Some(e);
                continue;
            }
            if proofs.is_empty()
                && split.is_none()
                && matches!(
                    stmt,
                    t::Stmt::Expr(t::Expr {
                        kind: t::ExprKind::Block(_),
                        ..
                    })
                )
            {
                runtime += 1;
                continue;
            }
            if proofs.is_empty()
                && split.is_none()
                && let t::Stmt::Let {
                    init: Some(init),
                    els: None,
                    name: None,
                    ..
                } = stmt
                && local_computation(init, id)
            {
                runtime += 1;
                continue;
            }
            let Some((base, field, value)) = edit(stmt) else {
                break;
            };
            if !matches!(base.kind, t::ExprKind::Local(x) if x == id) {
                break;
            }
            if fields.iter().any(|(f, logical)| *logical && f == field) {
                if proofs.insert(field, value?).is_some() {
                    return None;
                }
            } else if proofs.is_empty() && split.is_none() {
                runtime += 1;
            } else {
                break;
            }
        }
        (!proofs.is_empty()).then_some(Edits {
            root,
            runtime,
            branch: split,
            proofs,
        })
    }

    pub(super) fn repair_fields(&mut self, stmts: &[t::Stmt]) -> R<usize> {
        // A previous statement may have returned from this arm.
        // An unreachable proof assignment cannot open its record.
        if self.ended() {
            return Ok(0);
        }
        let Some(Edits {
            root,
            runtime,
            branch: split,
            proofs,
        }) = self.edits(stmts)
        else {
            return Ok(0);
        };
        let count = runtime + usize::from(split.is_some()) + proofs.len();
        if runtime == 0
            && let Some(e) = split
        {
            self.stmt(&branch_with_proofs(e, &stmts[1..count]))?;
            return Ok(count);
        }
        let p = self.place(root)?;
        let ty = self.ty(root)?;
        let fields = self.fields_of(&ty)?;
        let depth = self.seg.flow.scope.len();
        self.push(Frame::Unpack { p: p.clone() });
        for stmt in &stmts[..runtime] {
            self.stmt(stmt)?;
            if self.ended() {
                return Ok(count);
            }
        }
        // Write the named proof fields in declaration order. Repack
        // checks the actual type of every untouched field at its new
        // indices. An implicit hole may never replace stale evidence.
        let mut fields_to_restore = vec![];
        for (f, u) in fields {
            if u.is_logical()
                && let Some(rhs) = proofs.get(f.as_str())
            {
                fields_to_restore.push((f, *rhs));
            }
        }
        let restore = Repack {
            place: p,
            fields: fields_to_restore,
        };
        if let Some(e) = split {
            let t::ExprKind::If {
                cond,
                then,
                els,
                name,
            } = &e.kind
            else {
                unreachable!()
            };
            self.at = e.node;
            let held = self.holds.len();
            self.if_(
                cond,
                then,
                els.as_deref(),
                *name,
                Dest::Discard,
                Some(&restore),
            )?;
            self.released(held)?;
        } else {
            self.repack(&restore)?;
        }
        if !self.ended() {
            self.end_temps(depth)?;
        }
        Ok(count)
    }

    // Check the same source proof in the local context of each
    // continuing arm. An early exit still has its ordinary obligations.
    pub(super) fn repack(&mut self, restore: &Repack<'_>) -> R<()> {
        if !self.ended() {
            let mut logical = vec![];
            for (name, rhs) in &restore.fields {
                logical.push((name.clone(), self.logic_id(rhs)?));
            }
            // Replacing evidence updates the logical snapshot, even
            // in an arm which did not change a runtime field.
            if let Some(x) = root(&restore.place) {
                self.seg.written.insert(x.to_owned());
            }
            self.push(Frame::Repack {
                p: restore.place.clone(),
                logical,
            });
        }
        Ok(())
    }
}
