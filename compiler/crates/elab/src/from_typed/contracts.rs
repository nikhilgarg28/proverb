//! Resolve omitted record arguments at the call's exact indices
//! (`fn.contract.find`, `fn.contract.find.choice`). Core independently
//! checks the actual place, mode and substituted contract type.

use super::{
    Body, Col, R, SourceError, Types, Unsupported, c, holes, local_names, logic, t, unsupported,
};

/// A declared type before index substitution. Include the hidden
/// identity and snapshot type of every payload alongside written terms.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct Requirement {
    position: usize,
    name: String,
    indices: Vec<c::TmTree>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(super) struct Requests {
    types: Vec<String>,
    pub(super) generics: Vec<String>,
    params: Vec<String>,
    ordinary: Vec<Requirement>,
    needs: Vec<Requirement>,
    gives: Vec<Requirement>,
}

#[derive(Default)]
pub(super) struct Actual {
    pub(super) needs: Vec<(usize, c::LogicalTy)>,
    pub(super) gives: Vec<(usize, c::LogicalTy)>,
}

/// Permissions still available on this path, including unnamed
/// results of earlier calls. Core separately checks every transfer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Live {
    pub(super) name: String,
    pub(super) ty: c::LogicalTy,
    pub(super) mode: c::Mode,
    pub(super) binding: Option<t::LocalId>,
}

impl Types<'_> {
    pub(super) fn record_requests(&self, f: &t::FnDecl) -> R<Requests> {
        self.check_record_contract(f)?;
        let names = local_names(f);
        let logical = self.runtime_contract(f);
        let modeled = self
            .runtime_params(f)
            .1
            .iter()
            .map(|p| p.local)
            .collect::<Vec<_>>();
        let mut scope = logic::Scope::new(&logical, &modeled, &names);
        let mut collect = |entries: &mut dyn Iterator<Item = t::TyId>| {
            let mut out = vec![];
            for (position, ty) in entries.enumerate() {
                if !self.record_ty(ty) {
                    continue;
                }
                let (logic::Entry::Perm { name, indices }, _) =
                    self.entry_type(self.d.node, ty, &mut scope)?
                else {
                    return unsupported(self.d.node, "a contract without permission indices");
                };
                out.push(Requirement {
                    position,
                    name,
                    indices,
                });
            }
            Ok(out)
        };
        let ordinary = collect(&mut f.params.iter().map(|p| p.ty))?;
        let needs = collect(&mut f.needs.iter().map(|q| q.ty))?;
        let gives = collect(&mut f.gives.iter().map(|q| q.ty))?;
        Ok(Requests {
            types: f.type_params.iter().map(|p| p.name.clone()).collect(),
            generics: f
                .generic
                .iter()
                .map(|(x, _)| names[x.0 as usize].clone())
                .collect(),
            params: f
                .params
                .iter()
                .map(|p| names[p.local.0 as usize].clone())
                .collect(),
            ordinary,
            needs,
            gives,
        })
    }
}

impl Body<'_> {
    /// A written permission is evidence for a direct logical parameter.
    /// Never infer from an omitted entry or invert an index expression.
    pub(super) fn solve_record_indices(
        &mut self,
        req: &Requests,
        args: &[t::Expr],
        needs: &[t::Entry],
        solved: &mut Vec<(String, Option<c::TmTree>)>,
    ) -> R<()> {
        let ordinary = req
            .ordinary
            .iter()
            .filter_map(|q| Some((q, args.get(q.position)?)));
        let explicit = req
            .needs
            .iter()
            .filter_map(|q| match needs.get(q.position)? {
                t::Entry::Given(arg) => Some((q, arg.as_ref())),
                _ => None,
            });
        for (q, arg) in ordinary.chain(explicit) {
            let have = written_type(self.st, &self.tys, &self.seg.flow.records, arg)?;
            if let Some(c::LogicalTy::Perm { name, indices }) = &have
                && *name == q.name
            {
                for (pattern, given) in q.indices.iter().zip(indices) {
                    if matches!(pattern, c::TmTree::Var { .. }) {
                        logic::first_order_match(pattern, &c::tree::tree(self.st, *given), solved);
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn known_integer(&self, arg: &t::Expr) -> Option<c::Integer> {
        match &arg.kind {
            t::ExprKind::Lit(t::Lit::Int(digits)) => digits.parse().ok(),
            _ => self
                .integer_literals
                .get(&logic::named_local(arg)?)
                .copied(),
        }
    }

    fn copied_pointer(&self, e: &t::Expr) -> Option<t::LocalId> {
        let x = logic::named_local(e)?;
        if self.locals[x.0 as usize].mutable || !matches!(self.tys.d.ty(e.ty), t::Ty::Ptr(_)) {
            return None;
        }
        Some(self.pointer_copies.get(&x).copied().unwrap_or(x))
    }

    pub(super) fn remember_pointers(&mut self, x: t::LocalId, e: &t::Expr) {
        if self.locals[x.0 as usize].mutable {
            return;
        }
        if let Some(p) = self.copied_pointer(e) {
            self.pointer_copies.insert(x, p);
        } else if let t::ExprKind::Struct { fields, .. } = &e.kind {
            for (f, v) in fields {
                if let Some(p) = self.copied_pointer(v) {
                    self.pointer_fields.insert((x, f.clone()), p);
                }
            }
        }
    }

    pub(super) fn instantiate_requests(
        &mut self,
        callee: &t::Callee,
        args: &[t::Expr],
        indices: &[c::TmTree],
    ) -> R<Actual> {
        let Some(req) = self
            .tys
            .env
            .record_requests
            .get(&self.tys.path(callee.item))
        else {
            return Ok(Actual::default());
        };
        let t::DeclKind::Fn(f) = &self.tys.d.kind else {
            return unsupported(self.at, "a record argument outside a function");
        };
        let modeled = self
            .tys
            .runtime_params(f)
            .1
            .iter()
            .map(|p| p.local)
            .collect::<Vec<_>>();
        let mut scope = logic::Scope::new(&self.contract, &modeled, &self.names);
        let used = |x: &str| {
            req.needs
                .iter()
                .chain(&req.gives)
                .any(|q| q.indices.iter().any(|t| t.any_var(&|v| v == x)))
        };
        let mut subst: Vec<_> = req
            .generics
            .iter()
            .cloned()
            .zip(indices.iter().cloned())
            .collect();
        for (name, &ty) in req.types.iter().zip(&callee.types) {
            let identity = format!("{name}::identity");
            if used(&identity) {
                subst.push((identity, self.tys.permission_identity(self.at, ty)?));
            }
            if used(name) {
                subst.push((name.clone(), self.tys.snapshot_type(self.at, ty)?));
            }
        }
        for (name, arg) in req.params.iter().zip(args) {
            if used(name) {
                let value = match (self.tys.d.ty(arg.ty), self.known_integer(arg)) {
                    (t::Ty::Int(i), Some(value)) => {
                        let (width, signed) = self.tys.int(*i);
                        c::tree::int_const(value, width, signed)
                    }
                    // A pattern can bind the pointer and its permission
                    // together. Use that same local name for lookup at a
                    // subsequent call. Core checks the actual value.
                    _ if let Some(id) =
                        self.copied_pointer(arg).or_else(|| logic::named_local(arg)) =>
                    {
                        let name = self
                            .field_indices
                            .get(&id)
                            .cloned()
                            .unwrap_or_else(|| self.local(id));
                        c::tree::var(&name)
                    }
                    _ => self.tys.snapshot(arg, &mut scope)?,
                };
                subst.push((name.clone(), value));
            }
        }
        let mut apply = |q: &Requirement| {
            let indices = q
                .indices
                .iter()
                .map(|x| {
                    let index = holes::subst_under(x, &subst);
                    let value = super::search::projected_numeral(&index);
                    c::tree::id(self.st, value.as_ref().unwrap_or(&index))
                })
                .collect();
            (
                q.position,
                c::LogicalTy::Perm {
                    name: q.name.clone(),
                    indices,
                },
            )
        };
        Ok(Actual {
            needs: req.needs.iter().map(&mut apply).collect(),
            gives: req.gives.iter().map(apply).collect(),
        })
    }

    /// A field of a runtime owner is already a Core place. Borrow
    /// that place so its parent participates in overlap checks and
    /// exclusive restoration. A field of a logical permission instead
    /// borrows its parent in the permission context.
    pub(super) fn borrow_record_field(&mut self, e: &t::Expr) -> R<Option<c::LArg>> {
        if let t::ExprKind::Borrow { place, mode } = &e.kind
            && let t::ExprKind::Field { base, .. } = &place.kind
            && !self.tys.record_ty(base.ty)
        {
            return Ok(Some(c::LArg::Place {
                p: self.place(place)?,
                exclusive: *mode == t::Mode::Mut,
            }));
        }
        Ok(field_loan(self.st, &self.tys, &self.seg.flow.records, e)?.map(|l| l.arg))
    }

    /// A local bound in the body has no logical entry binder. Freeze
    /// its index while the owner is still whole, before taking any
    /// sibling. Do not attach a branch-local binder to an outer alias.
    fn field_index(
        &mut self,
        place: &c::Place,
        field: &str,
        pat: &t::Pat,
        local: t::LocalId,
    ) -> R<String> {
        let source = self.pointer_copies.get(&local).copied().unwrap_or(local);
        if let Some(index) = self.field_indices.get(&source) {
            return Ok(index.clone());
        }
        if matches!(&self.tys.d.kind, t::DeclKind::Fn(f)
            if f.params.iter().any(|p| p.local == source && p.mode != t::Mode::Mut)
                && !self.locals[source.0 as usize].mutable)
        {
            return Ok(self.local(source));
        }
        let p = c::Place::Field {
            p: Box::new(place.clone()),
            f: field.into(),
        };
        let Some(value) = self.place_snapshot(&p) else {
            return unsupported(pat.node, "the snapshot of a permission index");
        };
        let ty = self.tys.snapshot_type(pat.node, pat.ty)?;
        let index = self.fresh("field");
        self.let_fact(index.clone(), &ty, &value);
        self.pointer_copies.remove(&local);
        self.field_indices.insert(local, index.clone());
        Ok(index)
    }

    /// An owned destructuring binding takes each permission out at
    /// its current indices. Substitute the names bound by the pattern
    /// for sibling references in the declaration, including renamings.
    /// This type is used for lookup only. Core derives the permission
    /// independently from the actual field at Take.
    pub(super) fn take_fields(
        &mut self,
        pattern: &t::Pat,
        init: &t::Expr,
        place: c::Place,
        fields: &[(String, t::Pat)],
    ) -> R<()> {
        let node = pattern.node;
        let owner = init.ty;
        let t::Ty::Adt { path, args, .. } = self.tys.d.ty(owner) else {
            return unsupported(node, "a permission in a non-struct pattern");
        };
        let Some(decl) = self
            .tys
            .env
            .adts
            .0
            .iter()
            .find(|d| d.name == self.tys.d.path_of(*path))
        else {
            return unsupported(node, "a permission in an unknown struct");
        };
        let mut bindings = Vec::new();
        let mut subst = Vec::new();
        for (field, pat) in fields {
            let t::PatKind::Bind {
                local,
                mode: t::BindMode::ByValue,
                sub: None,
            } = pat.kind
            else {
                return unsupported(pat.node, "a nested pattern with a permission field");
            };
            let name = self.local(local);
            if !self.locals[local.0 as usize].mutable
                && let Some(owner) = logic::named_local(init)
                && let Some(&p) = self.pointer_fields.get(&(owner, field.clone()))
            {
                self.pointer_copies.insert(local, p);
            }
            let used = decl.fields.iter().any(|(_, ty)| {
                matches!(ty, c::Ty::Logical { ty: c::LogicalTy::Perm { indices, .. } }
                    if indices.iter().any(|i| i.any_var(self.st, &|x| field == x)))
            });
            if used {
                let index = self.field_index(&place, field, pat, local)?;
                subst.push((field.clone(), c::tree::var(&index)));
            }
            bindings.push((field, pat, local, name));
        }
        let c::Ty::Named { indices, .. } = self.tys.ty(self.st, node, owner)? else {
            return unsupported(node, "a non-struct permission owner");
        };
        for (name, value) in decl.indices.iter().zip(indices) {
            subst.push((name.clone(), c::tree::tree(self.st, value)));
        }
        self.open_product(&Col {
            place: place.clone(),
            by_value: true,
            ty: init.ty,
            pat: pattern,
            known: None,
            copied: false,
        })?;
        for (field, pat, local, x) in bindings {
            let p = c::Place::Field {
                p: Box::new(place.clone()),
                f: field.clone(),
            };
            if !self.tys.record_ty(pat.ty) {
                let ty = self.tys.ty(self.st, pat.node, pat.ty)?;
                let o = if self.copy(&ty) {
                    c::Operand::Copy { p }
                } else {
                    self.moved(pat.node, &p)?;
                    c::Operand::Move { p }
                };
                self.declare(x.clone(), ty);
                self.write_at(pat.node, c::Place::Loc { x }, c::RVal::Use { o });
                continue;
            }
            self.moved(pat.node, &p)?;
            let Some((
                _,
                c::Ty::Logical {
                    ty: c::LogicalTy::Perm { name, indices },
                },
            )) = decl.fields.iter().find(|(f, _)| f == field)
            else {
                return unsupported(pat.node, "an unrecognized permission field");
            };
            let written: Vec<_> = indices
                .iter()
                .map(|&id| c::tree::tree(self.st, id))
                .collect();
            let uses = |x: &str| written.iter().any(|t| t.any_var(&|v| v == x));
            let mut terms = subst.clone();
            for (param, &arg) in decl.type_params.iter().zip(args) {
                let id = format!("{}::identity", param.name);
                if uses(&id) {
                    terms.push((id, self.tys.permission_identity(pat.node, arg)?));
                }
                if uses(&param.name) {
                    terms.push((param.name.clone(), self.tys.snapshot_type(pat.node, arg)?));
                }
            }
            let indices = written
                .iter()
                .map(|t| c::tree::id(self.st, &holes::subst_under(t, &terms)))
                .collect();
            let ty = c::LogicalTy::Perm {
                name: name.clone(),
                indices,
            };
            self.push(super::Frame::Take { p, k: x.clone() });
            self.seg.flow.records.push(Live {
                name: x,
                ty,
                mode: c::Mode::Val,
                binding: Some(local),
            });
        }
        Ok(())
    }

    /// Installing a record consumes the named permission. Its actual
    /// indices follow it into the field. Core checks them against the
    /// sibling values when it packs the enclosing struct.
    pub(super) fn install_record(&mut self, arg: &t::Expr) -> R<String> {
        let (id, mode) = written_record(arg)?;
        let live = &mut self.seg.flow.records;
        let Some(i) = live.iter().position(|r| r.binding == Some(id)) else {
            return Err(moved_permission(self.tys.d.file, arg.node));
        };
        if mode != c::Mode::Val || live[i].mode != c::Mode::Val {
            return Err(Unsupported {
                node: arg.node,
                construct: "a borrowed permission field",
                diagnostic: Some(SourceError {
                    file: self.tys.d.file,
                    code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                    message: "this field needs ownership of the permission",
                    help: "Pass the permission by value to store it in the struct.".into(),
                }),
                internal: false,
            });
        }
        Ok(live.remove(i).name)
    }

    pub(super) fn take_record<'r>(
        &mut self,
        node: t::NodeId,
        wanted: &c::LogicalTy,
        mode: c::Mode,
        binding: Option<t::LocalId>,
        reserved: impl Iterator<Item = &'r c::LArg> + Clone,
    ) -> R<c::LArg> {
        take_record(
            &mut self.seg.flow.records,
            self.tys.d.file,
            node,
            wanted,
            mode,
            binding,
            reserved,
        )
    }

    /// Pass each owned record as a Core join parameter. The first
    /// predecessor fixes the order. Another arm can supply a freshly
    /// returned record at the same type. Borrowed records stay lent.
    pub(super) fn jump_records(&mut self, j: &str, args: &mut Vec<c::LArg>) -> R<()> {
        let live = &mut self.seg.flow.records;
        let count = live.iter().filter(|r| r.mode == c::Mode::Val).count();
        if count == 0 && !self.join_records.contains_key(j) {
            return Ok(());
        }
        let slots = self.join_records.entry(j.to_string()).or_insert_with(|| {
            live.iter()
                .filter(|r| r.mode == c::Mode::Val)
                .enumerate()
                .map(|(i, r)| (format!("{j}.record.{i}"), r.ty.clone()))
                .collect()
        });
        let mismatch = || Unsupported {
            node: self.at,
            construct: "incompatible record transfers at a join",
            diagnostic: Some(SourceError {
                file: self.tys.d.file,
                code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                message: "the branches leave different permissions in scope",
                help:
                    "Return the same number of owned permissions at the same indices on every path."
                        .into(),
            }),
            internal: false,
        };
        if slots.len() != count {
            return Err(mismatch());
        }
        let mut taken = vec![false; live.len()];
        for (name, ty) in slots {
            let Some((i, r)) = live
                .iter_mut()
                .enumerate()
                .find(|(i, r)| !taken[*i] && r.mode == c::Mode::Val && &r.ty == ty)
            else {
                return Err(mismatch());
            };
            taken[i] = true;
            args.push(c::LArg::Perm {
                k: std::mem::replace(&mut r.name, name.clone()),
                mode: c::Mode::Val,
            });
        }
        Ok(())
    }

    pub(super) fn join_params(&mut self, j: &str) -> Vec<(String, c::LogicalTy)> {
        let mut params = self.join_proofs.remove(j).unwrap_or_default();
        if let Some(records) = self.join_records.remove(j) {
            params.extend(records);
        }
        params
    }

    pub(super) fn returned_records(
        &mut self,
        node: t::NodeId,
        callee: &t::Callee,
        actual: Actual,
        binds: &mut [String],
    ) -> R<()> {
        for (at, ty) in actual.gives {
            let Some(name) = binds.get_mut(at) else {
                return unsupported(node, "a delayed accessor permission result");
            };
            let binding = callee
                .record_binds
                .iter()
                .find(|(i, _)| *i == at)
                .map(|(_, x)| *x);
            if let Some(x) = binding {
                name.clone_from(&self.names[x.0 as usize]);
            }
            self.seg.flow.records.push(Live {
                name: name.clone(),
                ty,
                mode: c::Mode::Val,
                binding,
            });
        }
        Ok(())
    }
}

/// An explicit field loan carries the checked child's indices and
/// state. The root stays live and is the name reserved for this call.
pub(super) struct FieldLoan {
    pub(super) arg: c::LArg,
    pub(super) ty: c::LogicalTy,
    pub(super) snapshot: c::Tm,
}

pub(super) fn moved_permission(file: u32, node: t::NodeId) -> Unsupported {
    Unsupported {
        node,
        construct: "a moved permission",
        diagnostic: Some(SourceError {
            file,
            code: crate::codes::USED_MOVED.0,
            message: "this permission has already been moved",
            help: "Use the permission returned by the earlier step, or borrow it if that step only inspects it.".into(),
        }),
        internal: false,
    }
}

pub(super) fn field_loan(
    st: &mut super::Store,
    tys: &Types<'_>,
    live: &[Live],
    arg: &t::Expr,
) -> R<Option<FieldLoan>> {
    let t::ExprKind::Borrow {
        place,
        mode: t::Mode::Shr,
    } = &arg.kind
    else {
        return Ok(None);
    };
    let t::ExprKind::Field { base, field } = &place.kind else {
        return Ok(None);
    };
    let Some(binding) = logic::named_local(base) else {
        return unsupported(arg.node, "a permission field without a local parent");
    };
    let parent = live
        .iter()
        .find(|r| r.binding == Some(binding))
        .ok_or_else(|| moved_permission(tys.d.file, arg.node))?;
    if let c::LogicalTy::Perm { name, indices } = &parent.ty
        && let Some(record) = tys.env.records.get(name)
        && let Some((ty, snapshot)) = {
            let snap = c::terms::mk::var(st, &parent.name);
            record.borrowed_field(st, indices, snap, field, |n| tys.env.records.get(n))
        }
    {
        let p = c::Place::Field {
            p: Box::new(c::Place::Loc {
                x: parent.name.clone(),
            }),
            f: field.clone(),
        };
        return Ok(Some(FieldLoan {
            arg: c::LArg::Place {
                p,
                exclusive: false,
            },
            ty,
            snapshot,
        }));
    }
    unsupported(arg.node, "a field without a borrowable permission")
}

pub(super) fn written_type(
    st: &mut super::Store,
    tys: &Types<'_>,
    live: &[Live],
    arg: &t::Expr,
) -> R<Option<c::LogicalTy>> {
    if let Some(loan) = field_loan(st, tys, live, arg)? {
        return Ok(Some(loan.ty));
    }
    let (x, _) = written_record(arg)?;
    Ok(live
        .iter()
        .find(|r| r.binding == Some(x))
        .map(|r| r.ty.clone()))
}

/// The source has already checked the spelling of the argument mode.
pub(super) fn written_record(e: &t::Expr) -> R<(t::LocalId, c::Mode)> {
    let (place, mode) = match &e.kind {
        t::ExprKind::Borrow { place, mode } => (&**place, super::mode(*mode)),
        _ => (e, c::Mode::Val),
    };
    match logic::named_local(place) {
        Some(local) => Ok((local, mode)),
        None => unsupported(e.node, "a permission argument that is not a local"),
    }
}

pub(super) fn permits(have: c::Mode, wanted: c::Mode) -> bool {
    match wanted {
        c::Mode::Val => have == c::Mode::Val,
        c::Mode::Mut => have != c::Mode::Shr,
        c::Mode::Shr => true,
    }
}

/// Prefer the most recent unnamed candidate to any named one. Reserve
/// non-shared places before searching, including later explicit arguments.
/// Runtime contracts and erased steps use the same choice order.
pub(super) fn select_record<'a, 'b>(
    mode: c::Mode,
    candidates: impl DoubleEndedIterator<Item = (bool, &'a str, &'a c::LogicalTy)>,
    reserved: impl Iterator<Item = &'b c::LArg> + Clone,
    wanted: &c::LogicalTy,
) -> Option<c::LArg> {
    let mut named = None;
    for (unnamed, name, ty) in candidates.rev() {
        let conflict = |arg: &c::LArg| match arg {
            c::LArg::Perm { k, mode: taken } => {
                k == name && (mode != c::Mode::Shr || *taken != c::Mode::Shr)
            }
            c::LArg::Place {
                p: c::Place::Field { p, .. },
                exclusive,
            } => {
                matches!(&**p, c::Place::Loc { x } if x == name)
                    && (mode != c::Mode::Shr || *exclusive)
            }
            _ => false,
        };
        if ty != wanted || reserved.clone().any(conflict) {
            continue;
        }
        let arg = c::LArg::Perm {
            k: name.to_string(),
            mode,
        };
        if unnamed {
            return Some(arg);
        }
        named.get_or_insert(arg);
    }
    named
}

/// Both kinds of body share one lookup and move discipline. In particular
/// a borrow acquired on entry cannot become owned by crossing a step.
pub(super) fn take_record<'r>(
    live: &mut Vec<Live>,
    file: u32,
    node: t::NodeId,
    wanted: &c::LogicalTy,
    mode: c::Mode,
    binding: Option<t::LocalId>,
    reserved: impl Iterator<Item = &'r c::LArg> + Clone,
) -> R<c::LArg> {
    let candidates = live
        .iter()
        .filter(|r| (binding.is_none() || binding == r.binding) && permits(r.mode, mode))
        .map(|r| (r.binding.is_none(), r.name.as_str(), &r.ty));
    let Some(arg) = select_record(mode, candidates, reserved, wanted) else {
        let c::LogicalTy::Perm { name, .. } = wanted else {
            return unsupported(node, "a missing permission type");
        };
        return Err(Unsupported {
            node,
            construct: "a missing indexed permission",
            diagnostic: Some(SourceError {
                file,
                code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                message: "no available permission matches the required indices and mode",
                help: format!(
                    "Provide {} {name} permission for the same arguments.",
                    match mode {
                        c::Mode::Val => "an owned",
                        c::Mode::Shr => "a shared",
                        c::Mode::Mut => "an exclusive",
                    }
                ),
            }),
            internal: false,
        });
    };
    if let c::LArg::Perm {
        k,
        mode: c::Mode::Val,
    } = &arg
    {
        live.retain(|r| &r.name != k);
    }
    Ok(arg)
}
