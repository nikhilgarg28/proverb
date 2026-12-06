//! Receipts for successful checks of runtime bodies in a prepared core program.
use crate::intern::FxMap;
use crate::source_fact_scope::Code;
use crate::syntax::{FnDecl, Program, TypeParameter};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub const CACHE_REVISION: Option<&str> = option_env!("PROVERB_CHECK_REVISION");

type Revision = [u8; 32];

#[derive(Serialize, Deserialize)]
pub struct CheckReceipt {
    item: Revision,
    signatures: BTreeMap<String, Option<Revision>>,
}

pub struct CheckMemo {
    context: Revision,
    prior: FxMap<Revision, CheckReceipt>,
    current: FxMap<Revision, CheckReceipt>,
    pub reused: usize,
    pub checked: usize,
}

impl CheckMemo {
    pub fn new(context: Revision, prior: Vec<CheckReceipt>) -> Self {
        Self {
            context,
            prior: prior.into_iter().map(|r| (r.item, r)).collect(),
            current: FxMap::default(),
            reused: 0,
            checked: 0,
        }
    }

    /// Retrieve receipts only after a successful program check.
    pub fn receipts(self) -> Vec<CheckReceipt> {
        let mut receipts: Vec<_> = self.current.into_values().collect();
        receipts.sort_unstable_by_key(|r| r.item);
        receipts
    }

    pub(crate) fn plan<'p>(
        &mut self,
        program: &'p Program,
        abstract_types: &[TypeParameter],
        discard_types: &[(String, bool)],
        shape_slots: &BTreeMap<String, Vec<String>>,
        sources: &crate::source_fact_scope::PreparedScopes<'_>,
    ) -> CheckPlan<'p> {
        let mut environment = blake3::Hasher::new();
        environment.update(&self.context);
        let Program {
            // Admission checks the logical environment and all typed
            // certificates before consulting runtime body receipts.
            logical_definitions: _,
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
        let mut encoded = Vec::new();
        encode(
            &mut encoded,
            &mut environment,
            &(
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
                shape_slots,
            ),
        );
        let mut plan = CheckPlan {
            signatures: FxMap::default(),
            items: Vec::with_capacity(fns.len()),
            pending: Vec::new(),
        };
        // Match the prepared checker's first-declaration lookup rule.
        let signatures: Vec<_> = fns
            .iter()
            .map(|f| {
                let revision = signature(f, &mut encoded);
                plan.signatures.entry(&f.name).or_insert(revision);
                revision
            })
            .collect();
        for (index, (f, signature)) in fns.iter().zip(signatures).enumerate() {
            let mut item = environment.clone();
            item.update(&signature);
            encode(&mut encoded, &mut item, &f.body);
            // Successful checking of the erased body alone says nothing
            // about the additional lexical restrictions of a source overlay.
            if let Some((_, scope)) = sources.get(&index) {
                encoded.clear();
                scope_shape(&mut encoded, scope);
                item.update(b"source scope shape v1");
                item.update(&encoded);
            }
            let key = *item.finalize().as_bytes();
            plan.items.push(key);
            if self.current.get(&key).is_some_and(|r| plan.agrees(r)) {
                self.reused += 1;
            } else if let Some(receipt) = self.prior.remove(&key)
                && plan.agrees(&receipt)
            {
                self.reused += 1;
                self.current.insert(key, receipt);
            } else {
                self.checked += 1;
                plan.pending.push(index);
            }
        }
        plan
    }

    pub(crate) fn record(&mut self, receipts: Vec<CheckReceipt>) {
        self.current
            .extend(receipts.into_iter().map(|r| (r.item, r)));
    }
}

pub(crate) struct CheckPlan<'p> {
    signatures: FxMap<&'p str, Revision>,
    items: Vec<Revision>,
    pub pending: Vec<usize>,
}

impl CheckPlan<'_> {
    fn agrees(&self, receipt: &CheckReceipt) -> bool {
        receipt
            .signatures
            .iter()
            .all(|(name, previous)| self.signatures.get(name.as_str()).copied() == *previous)
    }

    pub(crate) fn receipt(
        &self,
        index: usize,
        names: impl Iterator<Item = String>,
    ) -> CheckReceipt {
        CheckReceipt {
            item: self.items[index],
            signatures: names
                .map(|name| {
                    let revision = self.signatures.get(name.as_str()).copied();
                    (name, revision)
                })
                .collect(),
        }
    }
}

/// The checker has already validated that `code` erases to this exact body.
/// Hash its control shape and scope IDs without encoding operands and
/// statements again. Location IDs are only used to report failed checks.
fn scope_shape(bytes: &mut Vec<u8>, code: &Code) {
    match code {
        Code::Leaf(_) => bytes.push(0),
        Code::Block(children) => {
            bytes.push(1);
            bytes.extend_from_slice(&(children.len() as u64).to_le_bytes());
            for child in children {
                scope_shape(bytes, child);
            }
        }
        Code::Ite(_, yes, no) => {
            bytes.push(2);
            scope_shape(bytes, yes);
            scope_shape(bytes, no);
        }
        Code::Case(_, arms) | Code::CasePlace(_, _, arms) => {
            bytes.push(3);
            bytes.extend_from_slice(&(arms.len() as u64).to_le_bytes());
            for arm in arms {
                scope_shape(bytes, &arm.body);
            }
        }
        Code::Loop(_, body) => {
            bytes.push(4);
            scope_shape(bytes, body);
        }
        Code::Scope(id, body) => {
            bytes.push(5);
            bytes.extend_from_slice(&id.to_le_bytes());
            scope_shape(bytes, body);
        }
        Code::Located(_, body) => {
            bytes.push(6);
            scope_shape(bytes, body);
        }
    }
}

/// Hash the declaration fields used when constructing `decls::Sig`.
/// Typed certificates are checked separately from the runtime memo.
fn signature(f: &FnDecl, encoded: &mut Vec<u8>) -> Revision {
    let FnDecl {
        name,
        trusted,
        intrinsic,
        resource_step,
        linkage,
        params,
        lparams,
        needs,
        needs_p,
        ret,
        gives,
        gives_p,
        typed_postcondition,
        body: _,
        lresults,
        ret_mode,
    } = f;
    let mut hash = blake3::Hasher::new();
    encode(
        encoded,
        &mut hash,
        &(
            name,
            trusted,
            intrinsic,
            resource_step,
            linkage,
            params,
            lparams,
            needs,
            needs_p,
            ret,
            gives,
            gives_p,
            typed_postcondition.is_some(),
            typed_postcondition
                .as_ref()
                .is_some_and(|post| post.requirement.is_some()),
            lresults,
            ret_mode,
        ),
    );
    *hash.finalize().as_bytes()
}

fn encode(bytes: &mut Vec<u8>, hash: &mut blake3::Hasher, input: &impl Serialize) {
    // Preserve the existing byte stream while batching the encoder's many
    // short writes into one hash update. Reuse the allocation across bodies.
    bytes.clear();
    serde_json::to_writer(&mut *bytes, input).expect("core syntax is serializable");
    hash.update(bytes);
}
