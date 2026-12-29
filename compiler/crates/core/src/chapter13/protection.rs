//! The conservative occurrence plan of CoreSpec.Kernel.Protection.
//!
//! This is a list of positions, not evidence of access or a transfer.
//! The value at each position must be carried intact with all its
//! obligations. Even an empty plan says nothing about Copy or whether
//! the bytes are initialized. Never infer these facts from layout.
use super::{LogicalTy, StructDecl, Ty, kernel::Kernel, lookup::declared};
use proverb_store::terms::Store;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Treatment {
    Data,
    Pure,
    Intact,
    Refuse,
}

/// Kept exhaustive so adding a Core type requires a classification.
pub fn treatment(ty: &Ty) -> Treatment {
    match ty {
        Ty::Int { .. } | Ty::Bool | Ty::Char | Ty::Float { .. } => Treatment::Data,
        Ty::Logical {
            ty: LogicalTy::Ty { .. },
            ..
        } => Treatment::Pure,
        Ty::Ptr { .. }
        | Ty::Named { .. }
        | Ty::Param { .. }
        | Ty::Tuple { .. }
        | Ty::Array { .. }
        | Ty::Assoc { .. } => Treatment::Intact,
        Ty::Never
        | Ty::Const { .. }
        | Ty::Any { .. }
        | Ty::Slice { .. }
        | Ty::Str
        | Ty::FnPtr { .. }
        | Ty::ExternFn { .. }
        | Ty::Logical { .. } => Treatment::Refuse,
    }
}

fn select(fields: Vec<(String, Ty)>) -> Option<Vec<(usize, Ty)>> {
    let mut slots = Vec::new();
    for (i, (_, ty)) in fields.into_iter().enumerate() {
        match treatment(&ty) {
            Treatment::Refuse => return None,
            Treatment::Data | Treatment::Pure => {}
            Treatment::Intact => slots.push((i, ty)),
        }
    }
    Some(slots)
}

fn opens(d: &StructDecl) -> bool {
    d.fixed_layout && !d.c_abi && d.plain && !d.linear && d.drop.is_none() && !d.phantom
}

/// Only project the fields whose declaration the caller can open.
/// No result confers the authority to change a place or free a block.
pub fn record(
    k: &Kernel<'_>,
    st: &mut Store,
    module: Option<&str>,
    ty: &Ty,
) -> Option<Vec<(usize, Ty)>> {
    let Ty::Named { name, .. } = ty else {
        return None;
    };
    let decl = declared(&k.program.structs, name)?;
    if !opens(decl) || !k.destructible(ty, module) {
        return None;
    }
    let fields = k.fields_of_named(st, ty)?;
    for (_, t) in &fields {
        if matches!(treatment(t), Treatment::Pure | Treatment::Data)
            && !(k.copy(st, t) && k.plain(st, t))
        {
            return None;
        }
    }
    select(fields)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chapter13::{Len, Program};
    fn named(name: &str) -> Ty {
        Ty::Named {
            name: name.to_owned(),
            args: vec![],
            indices: vec![],
            evidence: Default::default(),
        }
    }

    #[test]
    fn record_duties_are_nominal_and_caller_scoped() {
        let mut p = Program::default();
        let decl = StructDecl {
            fixed_layout: true,
            c_abi: false,
            coerce_field: None,
            name: "Boxed".into(),
            type_params: vec![],
            indices: vec![],
            fields: vec![("grant".into(), named("Grant"))],
            proofs: vec![],
            proof_indices: vec![],
            plain: true,
            linear: false,
            copy: false,
            drop: None,
            model: None,
            own: None,
            phantom: false,
            sealed: Some("vault".into()),
            align: None,
        };
        for mutate in [
            |d: &mut StructDecl| d.linear = true,
            |d: &mut StructDecl| d.drop = Some("empty".into()),
            |d: &mut StructDecl| d.phantom = true,
            |d: &mut StructDecl| d.c_abi = true,
            |d: &mut StructDecl| d.fixed_layout = false,
            |d: &mut StructDecl| d.plain = false,
        ] {
            let mut bad = decl.clone();
            mutate(&mut bad);
            assert!(!opens(&bad));
        }
        p.structs.push(StructDecl {
            name: "Envelope".into(),
            sealed: None,
            fields: vec![
                ("tag".into(), Ty::Bool),
                ("owner".into(), named("Grant")),
                ("again".into(), named("Grant")),
            ],
            ..decl.clone()
        });
        p.structs.push(decl);
        let mut st = Store::new();
        let k = Kernel::new(&mut st, &p);
        assert_eq!(
            record(&k, &mut st, None, &named("Envelope")),
            Some(vec![(1, named("Grant")), (2, named("Grant"))])
        );
        let ty = named("Boxed");
        assert_eq!(record(&k, &mut st, None, &ty), None);
        assert_eq!(
            record(&k, &mut st, Some("vault"), &ty),
            Some(vec![(0, named("Grant"))])
        );
    }

    #[test]
    fn preserve_every_occurrence_even_if_zero_sized() {
        let choices = [
            Ty::Bool,
            Ty::Char,
            named("Claim"),
            named("OneThread"),
            named("Grant"),
            Ty::Ptr {
                target: Box::new(named("OneThread")),
            },
            Ty::Array {
                elem: Box::new(named("Ticket")),
                len: Len::Lit { n: 0 },
            },
            Ty::Param { name: "T".into() },
            named("Ref"),
            named("Pinned"),
            named("Atomic"),
            named("Foreign"),
            named("Held"),
            named("RefMut"),
            named("DropGuard"),
            named("Linear"),
            Ty::Tuple {
                elems: vec![named("Grant"), named("Claim")],
                proofs: vec![],
            },
        ];
        let mut seed = 187u64;
        for n in 0..1024 {
            let mut fields = Vec::new();
            let mut expected = Vec::new();
            for i in 0..n % 47 {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                let idx = (seed >> 32) as usize % choices.len();
                let ty = choices[idx].clone();
                if idx >= 2 {
                    expected.push((i, ty.clone()));
                }
                fields.push((format!("f{i}"), ty));
            }
            assert_eq!(select(fields.clone()), Some(expected));
            fields.insert(
                n % (fields.len() + 1),
                (
                    "unsupported".into(),
                    Ty::ExternFn {
                        params: vec![],
                        ret: Box::new(Ty::Bool),
                    },
                ),
            );
            assert_eq!(select(fields), None);
        }
    }
}
