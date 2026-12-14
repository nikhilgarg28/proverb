//! Restore dependent proof fields after edits to the data they describe.
//! Reuse unpack, checked construction and clear. No new Core authority is
//! needed, and no proof may refer to a whole value while it is open.
use super::*;

fn edit(stmt: &t::Stmt) -> Option<(&t::Expr, &str, Option<&t::Expr>)> {
    use t::ExprKind as K;
    let t::Stmt::Expr(e) = stmt else { return None };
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

struct Edits<'s> {
    root: &'s t::Expr,
    runtime: usize,
    proofs: BTreeMap<&'s str, &'s t::Expr>,
}

impl Body<'_> {
    /// A contiguous run of field updates followed by explicit proof
    /// assignments. A whole use, control transfer, or intervening statement
    /// cannot cross the run. Leave ordinary writes on their usual path.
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
        if self.linear_struct(&root.ty) || self.drop_impl(&ty).is_some() {
            return unsupported(
                root.node,
                "reconstructing a linear record or a record with Drop",
            );
        }
        let fields = self.fields_of(&ty)?;
        // Unassigned proof fields retain their original terms. Capture
        // them before opening and recheck each one at reconstruction.
        // In particular, no solver may silently replace a stale proof.
        let mut inherited = BTreeMap::new();
        if fields
            .iter()
            .any(|(f, u)| u.is_logical() && !proofs.contains_key(f.as_str()))
        {
            let c::TmTree::ShapeTy { s } = self.tys.snapshot_type(root.node, root.ty)? else {
                return unsupported(root.node, "a record without a structural snapshot");
            };
            let x = self.fresh("before");
            let Some(snapshot) = self.place_snapshot(&p) else {
                return unsupported(root.node, "a dependent write through this place");
            };
            let value = self.id(&snapshot);
            let ty = c::LogicalTy::Snap {
                s: c::tree::shape_id(self.st, &s),
            };
            self.push(Frame::LetE {
                x: x.clone(),
                ty,
                value,
            });
            for (f, u) in &fields {
                if u.is_logical() && !proofs.contains_key(f.as_str()) {
                    let proof = c::TmTree::Field {
                        t: Box::new(c::tree::var(&x)),
                        f: f.clone(),
                    };
                    inherited.insert(f.clone(), self.id(&proof));
                }
            }
        }
        let depth = self.seg.flow.scope.len();
        self.push(Frame::Unpack { p: p.clone() });
        for stmt in &stmts[..runtime] {
            self.stmt(stmt)?;
            if self.ended() {
                return Ok(runtime + proofs.len());
            }
        }
        let mut values = vec![];
        let mut logical = vec![];
        for (f, u) in fields {
            if u.is_logical() {
                let proof = match proofs.get(f.as_str()) {
                    Some(rhs) => self.logic_id(rhs)?,
                    None => inherited[&f],
                };
                logical.push((f, proof));
            } else {
                let q = c::Place::Field {
                    p: Box::new(p.clone()),
                    f: f.clone(),
                };
                values.push((
                    f,
                    if self.copy(&u) {
                        c::Operand::Copy { p: q }
                    } else {
                        c::Operand::Move { p: q }
                    },
                ));
            }
        }
        let tmp = self.temp(ty.clone());
        let next = c::Place::Loc { x: tmp.clone() };
        self.write_at(
            root.node,
            next.clone(),
            c::RVal::Struct {
                ty: ty.clone(),
                fields: values,
                logical,
            },
        );
        self.push(Frame::Clear { p: p.clone() });
        let o = if self.copy(&ty) {
            c::Operand::Copy { p: next }
        } else {
            self.seg.flow.whole.remove(&tmp);
            c::Operand::Move { p: next }
        };
        self.write_at(root.node, p, c::RVal::Use { o });
        self.end_temps(depth)?;
        Ok(runtime + proofs.len())
    }
}
