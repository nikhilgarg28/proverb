//! Receipts for successful checks of runtime bodies in a prepared core program.
use crate::syntax::{FnDecl, Program, TypeParameter};
use serde::Serialize;
use std::collections::BTreeSet;

pub struct CheckMemo {
    context: [u8; 32],
    prior: BTreeSet<[u8; 32]>,
    current: BTreeSet<[u8; 32]>,
    pub reused: usize,
    pub checked: usize,
}

impl CheckMemo {
    pub fn new(context: [u8; 32], prior: BTreeSet<[u8; 32]>) -> Self {
        Self {
            context,
            prior,
            current: BTreeSet::new(),
            reused: 0,
            checked: 0,
        }
    }

    /// Retrieve receipts only after a successful program check.
    pub fn receipts(self) -> BTreeSet<[u8; 32]> {
        self.current
    }

    pub(crate) fn plan(
        &mut self,
        program: &Program,
        abstract_types: &[TypeParameter],
        discard_types: &[(String, bool)],
    ) -> Vec<usize> {
        let mut environment = blake3::Hasher::new();
        environment.update(&self.context);
        let Program {
            logical_definitions,
            generics,
            target,
            type_exports,
            structs,
            enums,
            perms,
            fns,
            scopes,
            statics,
        } = program;
        encode(
            &mut environment,
            &(
                logical_definitions,
                generics,
                target,
                type_exports,
                structs,
                enums,
                perms,
                scopes,
                statics,
                abstract_types,
                discard_types,
            ),
        );
        for f in fns {
            let FnDecl {
                name,
                linkage,
                params,
                lparams,
                needs,
                needs_p,
                ret,
                gives,
                gives_p,
                typed_postcondition,
                body,
                lresults,
                ret_mode,
            } = f;
            encode(
                &mut environment,
                &(
                    name,
                    linkage,
                    params,
                    lparams,
                    needs,
                    needs_p,
                    ret,
                    gives,
                    gives_p,
                    typed_postcondition,
                    body.is_some(),
                    lresults,
                    ret_mode,
                ),
            );
        }
        let mut pending = Vec::new();
        for (index, f) in fns.iter().enumerate() {
            let mut item = environment.clone();
            encode(&mut item, &(index, &f.body));
            let key = *item.finalize().as_bytes();
            if self.prior.contains(&key) {
                self.reused += 1;
            } else {
                self.checked += 1;
                pending.push(index);
            }
            self.current.insert(key);
        }
        pending
    }
}

fn encode(hash: &mut blake3::Hasher, input: &impl Serialize) {
    serde_json::to_writer(hash, input).expect("core syntax is serializable");
}
