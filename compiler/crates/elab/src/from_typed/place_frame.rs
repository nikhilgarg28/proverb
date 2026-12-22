//! Structural inputs to the place laws (RFC 0082, D166).
//! Walk the Core declaration, not the model: an erased permission can
//! have a unit model, while its index still designates a live claim.

use super::{Env, Store, c};
use c::context::RProj;
use c::kernel::Kernel;
use c::terms::{ShapeView, Terms, View, mk};
use c::{Tm, Ty};

/// The stake expression and frame components share the same traversal.
/// A consumer must compare record indices, variant tags and kept types
/// as well as values. In particular, comparing only the unit snapshots
/// of foreign permissions would lose their indices.
#[derive(Debug, PartialEq, Eq)]
pub enum Projection {
    /// One live claim of the selected issuer. Only its stake can change.
    Claim(Tm),
    /// Runtime data, an unrelated erased field or a foreign permission.
    Keep(Ty, Tm),
    /// Erased state beside a direct claim of the selected issuer.
    Erased,
    Record {
        ty: Ty,
        fields: Vec<(String, Projection)>,
    },
    /// Exactly one arm contributes, including for Option. In a symbolic
    /// case each arm binds its payload fields in declaration order.
    Case { ty: Ty, value: Tm, arms: Vec<Arm> },
}

#[derive(Debug, PartialEq, Eq)]
pub struct Arm {
    pub variant: String,
    pub binders: usize,
    pub fields: Vec<Projection>,
}

/// Operations specialized to the selected issuer's Charter. The carrier
/// may live above the snapshot universe (e.g. HeapStake). These terms
/// come from the implementation dictionary, never from a place method.
#[derive(Clone, Copy)]
struct StakeOps {
    carrier: Tm,
    level: u32,
    empty: Tm,
    join: Tm,
}

impl StakeOps {
    fn under(self, st: &mut Store, n: u32) -> Self {
        Self {
            carrier: c::terms::shift(st, self.carrier, n),
            empty: c::terms::shift(st, self.empty, n),
            join: c::terms::shift(st, self.join, n),
            level: self.level,
        }
    }

    /// Fold in declaration order. Skip structurally empty fields so
    /// wrappers with one grant inherit its law by conversion alone.
    fn fold(
        self,
        k: &Kernel<'_>,
        st: &mut Store,
        parts: &mut dyn Iterator<Item = &Projection>,
    ) -> Option<Option<Tm>> {
        let mut result = None;
        for part in parts {
            let x = match part {
                Projection::Keep(..) | Projection::Erased => continue,
                Projection::Claim(stake) => *stake,
                Projection::Record { fields, .. } => {
                    let Some(x) = self.fold(k, st, &mut fields.iter().map(|(_, p)| p))? else {
                        continue;
                    };
                    x
                }
                Projection::Case { ty, value, arms } => {
                    if let View::Variant { v, .. } = st.tm_view(*value) {
                        let [arm] = arms.as_slice() else { return None };
                        if arm.binders != 0 || st.name(v) != arm.variant {
                            return None;
                        }
                        let Some(x) = self.fold(k, st, &mut arm.fields.iter())? else {
                            continue;
                        };
                        x
                    } else {
                        let shape = k.shape_of_ty(st, ty)?;
                        let ShapeView::Enum { variants, .. } = st.shape_view(shape) else {
                            return None;
                        };
                        let layouts = mk::parts_named(st, variants);
                        if layouts.len() != arms.len() {
                            return None;
                        }
                        let mut branches = Vec::new();
                        let mut live = false;
                        for ((name, payload), arm) in layouts.into_iter().zip(arms) {
                            let ShapeView::Record { fields, .. } = st.shape_view(payload) else {
                                return None;
                            };
                            let domains = mk::parts_named(st, fields);
                            if name != arm.variant || domains.len() != arm.binders {
                                return None;
                            }
                            let inner = self.under(st, u32::try_from(arm.binders).ok()?);
                            let branch = inner.fold(k, st, &mut arm.fields.iter())?;
                            live |= branch.is_some();
                            let mut body = branch.unwrap_or(inner.empty);
                            for (_, domain) in domains.into_iter().rev() {
                                let ty = mk::shape_ty(st, domain);
                                body = mk::lam(st, ty, body);
                            }
                            branches.push(body);
                        }
                        if !live {
                            continue;
                        }
                        let domain = mk::shape_ty(st, shape);
                        let codomain = c::terms::shift(st, self.carrier, 1);
                        let family = mk::lam(st, domain, codomain);
                        mk::cases(st, shape, *value, family, self.level, &branches)
                    }
                }
            };
            result = Some(match result {
                None => x,
                Some(y) => mk::apps(st, self.join, [y, x]),
            });
        }
        Some(result)
    }

    fn stakes(self, k: &Kernel<'_>, st: &mut Store, projection: &Projection) -> Option<Tm> {
        Some(
            self.fold(k, st, &mut std::iter::once(projection))?
                .unwrap_or(self.empty),
        )
    }
}

/// A single access in the implementation's open context. In particular
/// the post-stake is computed at the setter selected by the witness,
/// never at a post-state supplied by the proof author.
#[derive(Debug)]
pub struct AccessTerms {
    pub address: Tm,
    pub ready: Tm,
    pub value: Tm,
    pub before: Tm,
    pub replacement: Option<Replacement>,
}

#[derive(Debug)]
pub struct Replacement {
    pub incoming: Tm,
    pub updated: Tm,
    pub after: Tm,
}

struct Dictionary<'a> {
    iface: &'a super::Interface,
    args: Vec<Tm>,
}

impl<'a> Dictionary<'a> {
    fn new(st: &Store, iface: &'a super::Interface, witness: Tm, prefix: &str) -> Option<Self> {
        let (head, args) = mk::spine(st, witness);
        (mk::as_const(st, head)? == format!("{prefix}{}.mk", iface.name)
            && args.len() == iface.params.len() + iface.members.len())
        .then_some(Self { iface, args })
    }

    fn member(&self, name: &str) -> Option<Tm> {
        let i = self.iface.members.iter().position(|(n, _)| n == name)?;
        self.args.get(self.iface.params.len() + i).copied()
    }

    fn parent(&self, path: &str) -> Option<Tm> {
        let start = self
            .iface
            .params
            .len()
            .checked_sub(self.iface.supers.len())?;
        let i = self.iface.supers.iter().position(|(n, _)| n == path)?;
        self.args.get(start + i).copied()
    }
}

impl Env {
    /// Build the inputs of the read/write obligations. The caller still
    /// has to check those proofs and the setter frame. A mutable witness
    /// carries the read dictionary it used in set_ready and set_value.
    pub fn place_access(
        &self,
        k: &Kernel<'_>,
        st: &mut Store,
        issuer: &Ty,
        imp: &c::Impl,
        [owner, proof]: [Tm; 2],
        incoming: Option<Tm>,
    ) -> Option<AccessTerms> {
        const READ: &str = "foundation::mem::Place";
        const WRITE: &str = "foundation::mem::PlaceMut";
        let [address] = imp.trait_indices.as_slice() else {
            return None;
        };
        let address = *address;
        let before = self.place_stakes(k, st, issuer, &imp.ty, owner)?;
        let (reader, replacement) = match (imp.r#trait.as_str(), incoming) {
            (READ, None) => (imp.witness, None),
            (WRITE, Some(incoming)) => {
                let writer = Dictionary::new(st, self.interfaces.get(WRITE)?, imp.witness, "")?;
                let updated = mk::apps(st, writer.member("set")?, [address, owner, incoming]);
                let after = self.place_stakes(k, st, issuer, &imp.ty, updated)?;
                (
                    writer.parent(READ)?,
                    Some(Replacement {
                        incoming,
                        updated,
                        after,
                    }),
                )
            }
            _ => return None,
        };
        let reader = Dictionary::new(st, self.interfaces.get(READ)?, reader, "")?;
        Some(AccessTerms {
            address,
            ready: mk::apps(st, reader.member("ready")?, [address, owner]),
            value: mk::apps(st, reader.member("value")?, [address, owner, proof]),
            before,
            replacement,
        })
    }
}

impl Env {
    /// Obtain the Charter from the very same issuer implementation as
    /// memory operations. Only closed dictionaries can be used directly.
    fn stake_ops(&self, k: &Kernel<'_>, st: &mut Store, issuer: &Ty) -> Option<StakeOps> {
        let (interface, associated, _) = self.memory_bound.as_ref()?;
        let (imp, prefix, level) = match k.impl_of(st, issuer, interface, &[]) {
            Some(i) => (i, "", 1),
            None => (
                k.impl_of(st, issuer, &format!("$semantic.{interface}"), &[])?,
                "$semantic.",
                2,
            ),
        };
        if imp.ty != *issuer || !imp.type_params.is_empty() || !imp.indices.is_empty() {
            return None;
        }
        let (_, stake) = imp.assoc_tys.iter().find(|(name, _)| name == associated)?;
        let tr = format!("{prefix}Charter");
        let charter = k.impl_of(st, stake, &tr, &[])?;
        if charter.ty != *stake || !charter.type_params.is_empty() || !charter.indices.is_empty() {
            return None;
        }
        let (path, _) = self
            .bound
            .iter()
            .find(|(_, name)| name.as_str() == "Charter")?;
        let iface = self.interfaces.get(path)?;
        let dict = Dictionary::new(st, iface, charter.witness, prefix)?;
        if iface.params.len() != 1 {
            return None;
        }
        Some(StakeOps {
            carrier: dict.args[0],
            level,
            empty: dict.member("empty")?,
            join: dict.member("join")?,
        })
    }

    /// The statement of an access law must use this projection for each
    /// snapshot, including the result of the actual mutable setter.
    pub fn place_stakes(
        &self,
        k: &Kernel<'_>,
        st: &mut Store,
        issuer: &Ty,
        ty: &Ty,
        value: Tm,
    ) -> Option<Tm> {
        let ops = self.stake_ops(k, st, issuer)?;
        if matches!(st.tm_view(value), View::App { .. }) {
            // The kernel reads the shape of a field from its receiver.
            // Keep the setter result in a typed let, so even a dependent
            // projection retains that shape after lowering.
            let shape = k.shape_of_ty(st, ty)?;
            let domain = mk::shape_ty(st, shape);
            let root = mk::bound(st, 0);
            let lifted = ty.map_free(st, 0, &mut |st, j, depth| mk::bound(st, depth + j + 1));
            let projection = self.place_projection(k, st, issuer, &lifted, root)?;
            let body = ops.under(st, 1).stakes(k, st, &projection)?;
            return Some(mk::let_e(st, domain, value, body));
        }
        let projection = self.place_projection(k, st, issuer, ty, value)?;
        ops.stakes(k, st, &projection)
    }
}

impl Projection {
    /// Definitional frame equality. Compare only projections of the same
    /// declaration at the same issuer. No claim may turn into a kept field
    /// (or vice versa) when the owner is updated.
    fn same_frame(
        &self,
        other: &Self,
        k: &Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
    ) -> bool {
        match (self, other) {
            (Self::Claim(_), Self::Claim(_)) | (Self::Erased, Self::Erased) => true,
            (Self::Keep(t, x), Self::Keep(u, y)) => {
                if k.conv_ty(st, l, t, u) && k.same(st, l, x, y) {
                    return true;
                }
                // A wrapper can carry evidence about a nested claim (e.g.
                // Initialized.full). The new slot needs its own evidence.
                // This is proof restoration, not equality between proofs
                // of different propositions. Prop-valued data, snapshots
                // and all other logical state still require conversion.
                let (Ty::Logical { ty: a }, Ty::Logical { ty: b }) = (t, u) else {
                    return false;
                };
                k.proof_type(st, l, a)
                    && k.proof_type(st, l, b)
                    && k.has_type(st, l, x, a)
                    && k.has_type(st, l, y, b)
            }
            (Self::Record { ty: t, fields: xs }, Self::Record { ty: u, fields: ys }) => {
                k.conv_ty(st, l, t, u)
                    && xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys)
                        .all(|((f, x), (g, y))| f == g && x.same_frame(y, k, st, l))
            }
            (
                Self::Case {
                    ty: t,
                    value: x,
                    arms: xs,
                },
                Self::Case {
                    ty: u,
                    value: y,
                    arms: ys,
                },
            ) => {
                if !k.conv_ty(st, l, t, u) {
                    return false;
                }
                match (xs.as_slice(), ys.as_slice()) {
                    ([a], [b]) if a.binders == 0 && b.binders == 0 => {
                        a.variant == b.variant
                            && a.fields.len() == b.fields.len()
                            && a.fields
                                .iter()
                                .zip(&b.fields)
                                .all(|(x, y)| x.same_frame(y, k, st, l))
                    }
                    // Never compare free payload binders outside their arms.
                    // Changing a symbolic sum needs an explicit case proof.
                    _ => k.same(st, l, x, y),
                }
            }
            _ => false,
        }
    }
}

impl Env {
    /// Compute both sides from one owner type. This can discharge
    /// set_frame by conversion; load and store remain separate obligations.
    pub fn place_frame_converts(
        &self,
        k: &Kernel<'_>,
        st: &mut Store,
        l: &[(String, c::LogicalTy)],
        issuer: &Ty,
        ty: &Ty,
        values: [Tm; 2],
    ) -> bool {
        let mut locals = l.to_vec();
        let mut values = values;
        for v in &mut values {
            if matches!(st.tm_view(*v), View::App { .. }) {
                let Some(shape) = k.shape_of_ty(st, ty) else {
                    return false;
                };
                let domain = c::LogicalTy::Ty {
                    r#type: mk::shape_ty(st, shape),
                };
                if !k.has_type(st, &locals, v, &domain) {
                    return false;
                }
                let mut name = "$place".to_owned();
                while locals.iter().any(|(x, _)| x == &name) {
                    name.push('$');
                }
                locals.push((
                    name.clone(),
                    c::LogicalTy::Defined {
                        r#type: domain.into(),
                        value: *v,
                    },
                ));
                *v = mk::var(st, &name);
            }
        }
        let [Some(before), Some(after)] =
            values.map(|v| self.place_projection(k, st, issuer, ty, v))
        else {
            return false;
        };
        before.same_frame(&after, k, st, &locals)
    }
}

impl Env {
    /// Decompose a checked snapshot at a closed memory issuer. Missing
    /// metadata, open ownership and unsupported representations fail
    /// closed. This query alone never authorizes a memory operation.
    pub fn place_projection(
        &self,
        k: &Kernel<'_>,
        st: &mut Store,
        issuer: &Ty,
        ty: &Ty,
        value: Tm,
    ) -> Option<Projection> {
        let (_, _, record) = self.memory_bound.as_ref()?;
        let Ty::Named { args, indices, .. } = issuer else {
            return None;
        };
        if !args.is_empty() || !indices.is_empty() {
            return None;
        }
        Walk { k, record, issuer }.project(st, ty, value, 64)
    }
}

struct Walk<'a, 'p> {
    k: &'a Kernel<'p>,
    record: &'a str,
    issuer: &'a Ty,
}

impl Walk<'_, '_> {
    fn project(&self, st: &mut Store, ty: &Ty, value: Tm, fuel: usize) -> Option<Projection> {
        let next = fuel.checked_sub(1)?;
        match ty {
            Ty::Named {
                name,
                args,
                indices,
            } if name == self.record || name.strip_prefix("$semantic.") == Some(self.record) => {
                let ([_, owner], [stake]) = (args.as_slice(), indices.as_slice()) else {
                    return None;
                };
                return Some(if owner == self.issuer {
                    Projection::Claim(*stake)
                } else {
                    Projection::Keep(ty.clone(), value)
                });
            }
            Ty::Named { .. } | Ty::Tuple { .. } => {}
            // Never follow a pointer, open a snapshot or count a proof.
            Ty::Ptr { .. }
            | Ty::Logical { .. }
            | Ty::Int { .. }
            | Ty::Bool
            | Ty::Char
            | Ty::Float { .. }
            | Ty::FnPtr { .. }
            | Ty::ExternFn { .. } => return Some(Projection::Keep(ty.clone(), value)),
            _ => return None,
        }
        if let Some(decls) = self.k.fields_at_snapshot(st, ty, value) {
            let mut fields = Vec::with_capacity(decls.len());
            for (name, field) in decls {
                let part = self.k.part(st, &value, &RProj::Field(name.clone()));
                fields.push((name, self.project(st, &field, part, next)?));
            }
            // A nested claim does not make the wrapper's logical
            // state mutable. Only direct sibling claims do.
            if fields
                .iter()
                .any(|(_, p)| matches!(p, Projection::Claim(_)))
            {
                for (_, p) in &mut fields {
                    if matches!(p, Projection::Keep(Ty::Logical { .. }, _)) {
                        *p = Projection::Erased;
                    }
                }
            }
            return Some(Projection::Record {
                ty: ty.clone(),
                fields,
            });
        }
        let variants = self.k.variants(st, ty)?;
        let known = match st.tm_view(value) {
            View::Variant { v, values, .. } => Some((st.name(v).to_owned(), st.tms_items(values))),
            _ => None,
        };
        let mut arms = vec![];
        for (variant, payload) in variants {
            if let Some((active, values)) = &known {
                if active != &variant {
                    continue;
                }
                if values.len() != payload.len() {
                    return None;
                }
            }
            let binders = if known.is_some() { 0 } else { payload.len() };
            let mut fields = Vec::with_capacity(payload.len());
            for (i, field) in payload.iter().enumerate() {
                let part = match &known {
                    Some((_, values)) => values[i],
                    None => mk::bound(st, (binders - i - 1) as u32),
                };
                let lifted = field.map_free(st, 0, &mut |st, j, depth| {
                    mk::bound(st, depth + j + binders as u32)
                });
                fields.push(self.project(st, &lifted, part, next)?);
            }
            arms.push(Arm {
                variant,
                binders,
                fields,
            });
        }
        if arms.is_empty() {
            return None;
        }
        Some(Projection::Case {
            ty: ty.clone(),
            value,
            arms,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use c::{LogicalTy, Program, StructDecl};

    fn named(name: &str, indices: Vec<Tm>) -> Ty {
        Ty::Named {
            name: name.into(),
            args: vec![],
            indices,
        }
    }

    fn claim(name: &str, owner: &Ty, x: Tm) -> Ty {
        Ty::Named {
            name: name.into(),
            args: vec![Ty::Bool, owner.clone()],
            indices: vec![x],
        }
    }

    fn env() -> Env {
        let mut env = Env::empty(64);
        env.memory_bound = Some(("book".into(), "index".into(), "ledger::Ticket".into()));
        env
    }

    #[test]
    fn frame_uses_the_typed_setter_result_without_capturing_a_local() {
        let mut st = c::new_store();
        let k = Kernel::new(&mut st, c::prelude());
        let ty = Ty::Tuple {
            elems: vec![Ty::Bool],
            proofs: vec![],
        };
        let shape = k.shape_of_ty(&mut st, &ty).unwrap();
        let domain = mk::shape_ty(&mut st, shape);
        let l = [("$place".to_string(), LogicalTy::Ty { r#type: domain })];
        let original = mk::var(&mut st, "$place");
        let issuer = named("issuer", vec![]);
        let bound = mk::bound(&mut st, 0);
        let same = mk::lam(&mut st, domain, bound);
        let yes = mk::c(&mut st, "Bool.true", &[]);
        let replacement = mk::record(&mut st, shape, &[yes]);
        let changed = mk::lam(&mut st, domain, replacement);
        for (setter, expected) in [(same, true), (changed, false)] {
            let applied = mk::app(&mut st, setter, original);
            assert_eq!(
                env().place_frame_converts(&k, &mut st, &l, &issuer, &ty, [original, applied]),
                expected
            );
        }
    }

    #[test]
    fn nested_evidence_is_rechecked_at_the_new_index() {
        let mut st = c::new_store();
        let k = Kernel::new(&mut st, c::prelude());
        let nat = mk::c(&mut st, "Nat", &[]);
        let zero = mk::nat(&mut st, 0);
        let one = mk::nat(&mut st, 1);
        let old = c::kernel::eq(&mut st, nat, zero, zero);
        let new = c::kernel::eq(&mut st, nat, one, one);
        let first = c::kernel::refl(&mut st, nat, zero);
        let second = c::kernel::refl(&mut st, nat, one);
        let keep = |t, v| {
            Projection::Keep(
                Ty::Logical {
                    ty: LogicalTy::Ty { r#type: t },
                },
                v,
            )
        };
        assert!(keep(old, first).same_frame(&keep(new, second), &k, &mut st, &[]));
        assert!(!keep(old, first).same_frame(&keep(new, first), &k, &mut st, &[]));
        assert!(!keep(old, second).same_frame(&keep(new, second), &k, &mut st, &[]));
        let prop = mk::sort(&mut st, 0);
        assert!(!keep(prop, old).same_frame(&keep(prop, new), &k, &mut st, &[]));
        assert!(!keep(nat, zero).same_frame(&keep(nat, one), &k, &mut st, &[]));
    }

    #[test]
    fn siblings_do_not_capture_a_callers_index_or_open_a_snapshot() {
        let mut st = c::new_store();
        let mut p = Program::default();
        let owner = named("owner", vec![]);
        let other = named("other", vec![]);
        let count = mk::var(&mut st, "count");
        let n = mk::var(&mut st, "n");
        let raw = mk::var(&mut st, "account");
        let ghost = Ty::Logical {
            ty: LogicalTy::Ty { r#type: raw },
        };
        p.structs.push(StructDecl {
            name: "bundle".into(),
            c_abi: false,
            type_params: vec![],
            indices: vec!["n".into()],
            fields: vec![
                ("count".into(), ghost.clone()),
                (
                    "local".into(),
                    claim("$semantic.ledger::Ticket", &owner, count),
                ),
                ("foreign".into(), claim("ledger::Ticket", &other, n)),
                ("counter".into(), Ty::Bool),
                (
                    "ptr".into(),
                    Ty::Ptr {
                        target: Box::new(claim("ledger::Ticket", &owner, n)),
                    },
                ),
            ],
            proofs: vec![],
            plain: false,
            linear: true,
            copy: false,
            drop: None,
            model: None,
            own: None,
            phantom: false,
            sealed: Some("private".into()),
        });
        let k = Kernel::new(&mut st, &p);
        let ty = Ty::Tuple {
            elems: vec![ghost.clone(), named("bundle", vec![count])],
            proofs: vec![],
        };
        let e = env();
        let Projection::Record { fields, .. } =
            e.place_projection(&k, &mut st, &owner, &ty, raw).unwrap()
        else {
            panic!()
        };
        assert_eq!(
            fields[0].1,
            Projection::Keep(ghost, mk::field(&mut st, raw, "0"))
        );
        let Projection::Record { fields, .. } = &fields[1].1 else {
            panic!()
        };
        let inner = mk::field(&mut st, raw, "1");
        assert_eq!(fields[0].1, Projection::Erased);
        assert_eq!(
            fields[1].1,
            Projection::Claim(mk::field(&mut st, inner, "count"))
        );
        assert_eq!(
            fields[2].1,
            Projection::Keep(
                claim("ledger::Ticket", &other, count),
                mk::field(&mut st, inner, "foreign")
            )
        );
        assert!(matches!(fields[3].1, Projection::Keep(Ty::Bool, _)));
        assert!(matches!(fields[4].1, Projection::Keep(Ty::Ptr { .. }, _)));
        let with = |st: &mut Store, field: &str| {
            let v = mk::nat(st, 999);
            let updated = mk::set_field(st, inner, field, v);
            mk::set_field(st, raw, "1", updated)
        };
        let local = with(&mut st, "count");
        assert!(e.place_frame_converts(&k, &mut st, &[], &owner, &ty, [raw, local]));
        for name in ["ptr", "counter", "foreign"] {
            let bad = with(&mut st, name);
            assert!(!e.place_frame_converts(&k, &mut st, &[], &owner, &ty, [raw, bad]));
        }
        // The same sealed unit snapshot cannot justify a change of the
        // foreign claim index when the sibling on which it depends changes.
        assert!(!e.place_frame_converts(&k, &mut st, &[], &other, &ty, [raw, local]));
        let fake = claim("other::Ticket", &owner, n);
        assert!(
            e.place_projection(&k, &mut st, &owner, &fake, raw)
                .is_none()
        );
        assert!(
            e.place_projection(&k, &mut st, &owner, &named("ledger::Ticket", vec![]), raw)
                .is_none()
        );
    }

    #[test]
    fn alternatives_never_contribute_together() {
        let mut st = c::new_store();
        let mut p = c::prelude().clone();
        let issuer = named("owner", vec![]);
        let x = mk::bound(&mut st, 0);
        let stake = mk::nat(&mut st, 7);
        let ty = named("choice", vec![]);
        p.structs.push(StructDecl {
            name: "ledger::Ticket".into(),
            c_abi: false,
            type_params: ["S", "C"]
                .map(|name| c::TyParam {
                    name: name.into(),
                    bounds: vec![],
                    maybe_linear: false,
                    copy: false,
                    phantom: false,
                })
                .into(),
            indices: vec!["stake".into()],
            fields: vec![],
            proofs: vec![],
            plain: false,
            linear: true,
            copy: false,
            drop: None,
            model: None,
            own: None,
            phantom: true,
            sealed: Some("private".into()),
        });
        p.enums.push(c::EnumDecl {
            name: "choice".into(),
            type_params: vec![],
            linear: false,
            plain: false,
            copy: false,
            drop: None,
            model: None,
            union: false,
            phantom: false,
            variants: vec![
                ("none".into(), vec![]),
                ("some".into(), vec![claim("ledger::Ticket", &issuer, stake)]),
            ],
        });
        let k = Kernel::new(&mut st, &p);
        let e = env();
        let Projection::Case { arms, .. } =
            e.place_projection(&k, &mut st, &issuer, &ty, x).unwrap()
        else {
            panic!()
        };
        let ops = StakeOps {
            carrier: mk::c(&mut st, "Nat", &[]),
            level: 1,
            empty: mk::nat(&mut st, 0),
            join: mk::c(&mut st, "Nat.add", &[]),
        };
        assert_eq!(arms.len(), 2);
        assert!(arms[0].fields.is_empty());
        assert_eq!(arms[1].fields, [Projection::Claim(stake)]);
        assert_eq!(arms[1].binders, 1);
        let symbolic = e.place_projection(&k, &mut st, &issuer, &ty, x).unwrap();
        let term = ops.stakes(&k, &mut st, &symbolic).unwrap();
        let View::Cases { t, arms, .. } = st.tm_view(term) else {
            panic!()
        };
        assert_eq!(t, x);
        let branches = st.tms_items(arms);
        assert_eq!(branches[0], ops.empty);
        assert!(matches!(st.tm_view(branches[1]), View::Lam { body, .. } if body == stake));
        let s = k.shape_of_ty(&mut st, &ty).unwrap();
        let none = mk::variant(&mut st, s, "none", &[]);
        let Projection::Case { arms, .. } =
            e.place_projection(&k, &mut st, &issuer, &ty, none).unwrap()
        else {
            panic!()
        };
        assert_eq!(arms.len(), 1);
        assert_eq!(arms[0].variant, "none");
        assert!(arms[0].fields.is_empty());
        let ticket = claim("ledger::Ticket", &issuer, stake);
        let value = k.struct_(&mut st, &ticket, &[]);
        let some = mk::variant(&mut st, s, "some", &[value]);
        for (case, expected) in [(none, ops.empty), (some, stake)] {
            let applied = c::terms::instantiate(&mut st, term, case);
            let carrier = LogicalTy::Ty {
                r#type: ops.carrier,
            };
            assert!(k.has_type(&mut st, &[], &applied, &carrier));
            assert!(k.same(&mut st, &[], &applied, &expected));
        }
        let absent = e.place_projection(&k, &mut st, &issuer, &ty, none).unwrap();
        assert_eq!(ops.stakes(&k, &mut st, &absent), Some(ops.empty));
    }
}
