//! Erasure's function directory owns only positions. Core has already
//! checked that each name has one signature and at most one body.
use super::c;
use hashbrown::HashTable;
use proverb_core::intern::FxHasher;
use std::hash::{Hash, Hasher};
use std::sync::OnceLock;

fn hash(name: &str) -> u64 {
    let mut h = FxHasher::default();
    name.hash(&mut h);
    h.finish()
}

struct Row {
    signature: usize,
    body: Option<usize>,
}

#[derive(Default)]
pub(super) struct Rows(HashTable<Row>);

impl Rows {
    fn new(p: &c::Program) -> Self {
        let mut table = HashTable::with_capacity(p.fns.len());
        for (signature, name) in p.fns.names().enumerate() {
            table.insert_unique(
                hash(name),
                Row {
                    signature,
                    body: None,
                },
                |r| hash(p.fns.name(r.signature)),
            );
        }
        for (i, name) in p.bodies.names().enumerate() {
            let row = table
                .find_mut(hash(name), |r| p.fns.name(r.signature) == name)
                .expect("checked body has a signature");
            row.body = Some(i);
        }
        Self(table)
    }

    fn get(&self, p: &c::Program, name: &str) -> Option<&Row> {
        self.0.find(hash(name), |r| p.fns.name(r.signature) == name)
    }
}

/// A live delta can preserve signature order and body membership while
/// reordering definitions. Check the requested slot against this revision.
/// Repair once on the first moved body, even under concurrent lowering.
pub(super) struct Functions {
    rows: Rows,
    reordered: OnceLock<Rows>,
}

impl Functions {
    pub(super) fn new(p: &c::Program, prior: Option<Rows>) -> Self {
        Self {
            rows: prior.unwrap_or_else(|| Rows::new(p)),
            reordered: OnceLock::new(),
        }
    }

    pub(super) fn finish(self) -> Rows {
        self.reordered.into_inner().unwrap_or(self.rows)
    }
}

impl<'p> super::Cx<'p> {
    pub(super) fn fn_id(&self, name: &str) -> Option<usize> {
        Some(self.functions.rows.get(self.p, name)?.signature)
    }

    pub(super) fn body(&self, name: &str) -> Option<&'p c::Stmt> {
        Some(&self.p.bodies[self.body_slot(name)?].1)
    }

    pub(super) fn body_slot(&self, name: &str) -> Option<usize> {
        let p = self.p;
        let index = &self.functions;
        let slot = index.rows.get(p, name)?.body?;
        if p.bodies.name(slot) == name {
            return Some(slot);
        }
        let repaired = index.reordered.get_or_init(|| Rows::new(p));
        repaired.get(p, name)?.body
    }
}
