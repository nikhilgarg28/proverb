//! Interface of the structural certificate (CoreSpec.PartsContract).
//! The authority is for the specific laws proved by a route. A bare
//! definition named `coerces` cannot choose what the certificate proves.
//! Regenerate with `lake env lean --run PartsContractMain.lean --write`
//! in lean/. Without --write the same command checks both inputs.
use crate::chapter13::{Program, lookup::declared};
use crate::proof_kernel::Term;
use std::sync::LazyLock;

type Statement = (String, (Term, Option<Term>));

#[derive(serde::Deserialize)]
pub(in crate::chapter13) struct Contract(Vec<Statement>, (Term, Term));

pub(in crate::chapter13) fn at(width: u32) -> Option<&'static Contract> {
    static WORD32: LazyLock<Contract> =
        LazyLock::new(|| serde_json::from_str(include_str!("parts32.json")).unwrap());
    static WORD64: LazyLock<Contract> =
        LazyLock::new(|| serde_json::from_str(include_str!("parts64.json")).unwrap());
    match width {
        32 => Some(&WORD32),
        64 => Some(&WORD64),
        _ => None,
    }
}

impl Contract {
    pub(in crate::chapter13) fn bodies(&self) -> impl Iterator<Item = &str> {
        self.0
            .iter()
            .filter_map(|(name, (_, body))| body.as_ref().map(|_| name.as_str()))
    }

    pub(in crate::chapter13) fn installed(&self, p: &Program) -> bool {
        let Self(defs, (exists, witness)) = self;
        let Some(d) = declared(&p.inductives, "foundation::logical::Exists") else {
            return false;
        };
        if d.params != 2
            || &*d.r#type != exists
            || !matches!(&d.ctors[..], [c] if c.name == "foundation::logical::Exists.Witness" && &*c.r#type == witness)
        {
            return false;
        }
        let table = &p.definitions;
        defs.iter().all(|(name, (ty, body))| {
            let Some(d) = table.position(name).and_then(|i| table.get(i)) else {
                return false;
            };
            &*d.r#type == ty
                && match body {
                    Some(t) => !d.opaque_body && &*d.value == t,
                    // The two list bridges are checked theorems. A library
                    // image stores only their statements. The primitive
                    // relations must be opaque in both forms of the library.
                    None => d.opaque_body || name.starts_with("foundation::logical::"),
                }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof_kernel::{Ctor, Definition, Inductive};

    // This test supplies syntax trees to the interface matcher only.
    // Actual admission of the bodies and proof terms is independent.
    fn fixture(contract: &Contract) -> Program {
        let Contract(defs, (ty, ctor)) = contract;
        let mut p = Program::default();
        p.inductives.push(Inductive {
            name: "foundation::logical::Exists".into(),
            params: 2,
            r#type: ty.clone().into(),
            ctors: vec![Ctor {
                name: "foundation::logical::Exists.Witness".into(),
                r#type: ctor.clone().into(),
            }],
            after: None,
            level_params: 0,
            group: vec![],
        });
        for (name, (ty, body)) in defs {
            p.definitions.push(Definition {
                name: name.clone(),
                r#type: ty.clone().into(),
                value: body
                    .clone()
                    .unwrap_or(Term::Sort { level: 0.into() })
                    .into(),
                opaque_body: body.is_none(),
                level_params: 0,
            });
        }
        p
    }

    #[test]
    fn a_name_alone_never_authorizes_the_structural_laws() {
        assert!(at(0).is_none());
        for width in [32, 64] {
            let contract = at(width).unwrap();
            let p = fixture(contract);
            assert!(contract.installed(&p));
            assert!(!at(96 - width).unwrap().installed(&p));
            assert_eq!(contract.bodies().count(), 6);
            for (i, d) in p.definitions.iter().enumerate() {
                let mut q = p.clone();
                let wrong = Term::Sort { level: 3.into() };
                q.definitions[i].r#type = wrong.clone().into();
                assert!(!contract.installed(&q), "wrong type of {}", d.name);
                let mut q = p.clone();
                if d.opaque_body {
                    if d.name.starts_with("foundation::logical::") {
                        continue;
                    }
                    q.definitions[i].opaque_body = false;
                } else {
                    q.definitions[i].value = wrong.into();
                }
                assert!(!contract.installed(&q), "wrong definition of {}", d.name);
            }
            let mut q = p.clone();
            q.inductives[0].ctors[0].r#type = Term::Sort { level: 0.into() }.into();
            assert!(!contract.installed(&q));
        }
    }
}
