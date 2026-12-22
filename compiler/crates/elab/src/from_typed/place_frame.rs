//! Structural inputs to the place laws (RFC 0082, D166).
//! Walk the Core declaration, not the model: an erased permission can
//! have a unit model, while its index still designates a live claim.

use super::{Env, Store, c};
use c::context::RProj;
use c::kernel::Kernel;
use c::terms::{Terms, View, mk};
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
        let [Some(before), Some(after)] =
            values.map(|v| self.place_projection(k, st, issuer, ty, v))
        else {
            return false;
        };
        before.same_frame(&after, k, st, l)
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
        let mut p = Program::default();
        let issuer = named("owner", vec![]);
        let x = mk::var(&mut st, "x");
        let ty = named("choice", vec![]);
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
                ("some".into(), vec![claim("ledger::Ticket", &issuer, x)]),
            ],
        });
        let k = Kernel::new(&mut st, &p);
        let e = env();
        let Projection::Case { arms, .. } =
            e.place_projection(&k, &mut st, &issuer, &ty, x).unwrap()
        else {
            panic!()
        };
        assert_eq!(arms.len(), 2);
        assert!(arms[0].fields.is_empty());
        assert_eq!(arms[1].fields, [Projection::Claim(x)]);
        assert_eq!(arms[1].binders, 1);
        let s = mk::enum_shape(&mut st, "choice", &[]);
        let none = mk::variant(&mut st, s, "none", &[]);
        let Projection::Case { arms, .. } =
            e.place_projection(&k, &mut st, &issuer, &ty, none).unwrap()
        else {
            panic!()
        };
        assert_eq!(arms.len(), 1);
        assert_eq!(arms[0].variant, "none");
        assert!(arms[0].fields.is_empty());
    }
}
