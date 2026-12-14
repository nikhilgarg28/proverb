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
        K::Lit(_) | K::ConstLen(_) | K::Static(_) => true,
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
    proofs: BTreeMap<&'s str, &'s t::Expr>,
}

impl Body<'_> {
    /// Field updates and local computations followed by explicit proof
    /// assignments. Lower the computations in order while the record is
    /// open, so a use of the whole record still requires a valid invariant.
    fn edits<'s>(&self, stmts: &'s [t::Stmt]) -> Option<Edits<'s>> {
        let (root, _, _) = edit(stmts.first()?)?;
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
        for stmt in stmts {
            // A let-else or a borrowed binding can own the continuation.
            // Keep those on the block path. Never defer a proof assignment
            // past a computation which could change its meaning.
            if proofs.is_empty()
                && let t::Stmt::Let {
                    pat,
                    init: Some(init),
                    els: None,
                    name: None,
                } = stmt
                && !binds_alias(pat)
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
            } else if proofs.is_empty() {
                runtime += 1;
            } else {
                break;
            }
        }
        (!proofs.is_empty()).then_some(Edits {
            root,
            runtime,
            proofs,
        })
    }

    pub(super) fn repair_fields(&mut self, stmts: &[t::Stmt]) -> R<usize> {
        let Some(Edits {
            root,
            runtime,
            proofs,
        }) = self.edits(stmts)
        else {
            return Ok(0);
        };
        let p = self.place(root)?;
        let ty = self.ty(root)?;
        let fields = self.fields_of(&ty)?;
        let depth = self.seg.flow.scope.len();
        self.push(Frame::Unpack { p: p.clone() });
        for stmt in &stmts[..runtime] {
            self.stmt(stmt)?;
            if self.ended() {
                return Ok(runtime + proofs.len());
            }
        }
        // Write the named proof fields in declaration order. Repack
        // checks the actual type of every untouched field at its new
        // indices. An implicit hole may never replace stale evidence.
        let mut logical = vec![];
        for (f, u) in fields {
            if u.is_logical()
                && let Some(rhs) = proofs.get(f.as_str())
            {
                logical.push((f, self.logic_id(rhs)?));
            }
        }
        self.push(Frame::Repack { p, logical });
        self.end_temps(depth)?;
        Ok(runtime + proofs.len())
    }
}
