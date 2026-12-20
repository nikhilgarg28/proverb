//! Module-numbered PVIR. AOT shares the counted instruction stream with
//! localized Jitter units. The module already supplies all declaration tables.
//! Only the checked compiler can construct a bytecode image here.
use crate::{
    Prepared, Result,
    optimize::{Plan, Rewrite},
};
use proverb_erase::*;
use std::{
    borrow::Borrow,
    collections::HashMap,
    sync::{Arc, Mutex, OnceLock},
};

/// Append the PVIR instruction section. Offsets are process-local, never
/// trusted from disk. Jitter uses sequential decoding and needs no index.
pub(crate) fn write_code(
    mut bytes: Vec<u8>,
    statements: impl ExactSizeIterator<Item = impl Borrow<Stmt>>,
    mut index: impl FnMut(usize, &Stmt),
) -> Result<Vec<u8>> {
    bytes = postcard::to_extend(&statements.len(), bytes).map_err(|e| e.to_string())?;
    for statement in statements {
        let s = statement.borrow();
        index(bytes.len(), s);
        bytes = postcard::to_extend(s, bytes).map_err(|e| e.to_string())?;
    }
    Ok(bytes)
}

/// Random access to structured bytecode without rebuilding a Vec<Stmt>.
/// Indices are the selected body's original StmtIds, including empty blocks.
pub struct Bytecode {
    bytes: Vec<u8>,
    offsets: Vec<usize>,
    breaks: Vec<usize>,
    continues: Vec<usize>,
    calls: Vec<(StmtId, usize)>,
    result_limit: Option<u32>,
}

impl Bytecode {
    pub fn encode(f: &Function) -> Result<Self> {
        let mut offsets = Vec::with_capacity(f.statements.len());
        let mut breaks = Vec::new();
        let mut continues = Vec::new();
        let mut calls = Vec::new();
        let bytes = write_code(
            Vec::with_capacity(f.statements.len() * 10),
            f.statements.iter(),
            |pos, s| {
                match s {
                    Stmt::Break(id) => breaks.push(*id),
                    Stmt::Continue(id) => continues.push(*id),
                    Stmt::Assign(_, Value::Call(id, _)) => calls.push((StmtId(offsets.len()), *id)),
                    _ => (),
                }
                offsets.push(pos);
            },
        )?;
        Ok(Self {
            bytes,
            offsets,
            breaks,
            continues,
            calls,
            result_limit: f.result_limit(),
        })
    }

    /// No untrusted bytes enter this path. The serializer and reader use
    /// the same Stmt definition in the same process.
    pub fn read(&self, site: StmtId) -> Stmt {
        let end = self
            .offsets
            .get(site.0 + 1)
            .copied()
            .unwrap_or(self.bytes.len());
        postcard::from_bytes(&self.bytes[self.offsets[site.0]..end]).expect("compiler-encoded PVIR")
    }
    pub fn result_limit(&self) -> Option<u32> {
        self.result_limit
    }
    pub fn breaks(&self) -> &[usize] {
        &self.breaks
    }
    pub fn continues(&self) -> &[usize] {
        &self.continues
    }
    pub fn calls(&self) -> &[(StmtId, usize)] {
        &self.calls
    }
    pub fn instructions(&self) -> impl ExactSizeIterator<Item = Stmt> + '_ {
        (0..self.offsets.len()).map(|i| self.read(StmtId(i)))
    }
}

// Plain bodies depend only on the unchanged item. A replacement instead
// lives with its Plan and inherits the plan's caller/dependency invalidation.
pub(crate) type Slot = OnceLock<Result<Arc<Bytecode>>>;
#[derive(Default)]
pub(crate) struct Cache(Mutex<HashMap<usize, Arc<Slot>>>);
impl Cache {
    fn get(&self, id: usize, f: &Function) -> Result<Arc<Bytecode>> {
        let slot = self
            .0
            .lock()
            .expect("bytecode index")
            .entry(id)
            .or_default()
            .clone();
        slot.get_or_init(|| Bytecode::encode(f).map(Arc::new))
            .clone()
    }
    pub fn after_patch(&self, changed: &[usize]) -> Self {
        let mut slots = self.0.lock().expect("bytecode index").clone();
        for id in changed {
            slots.remove(id);
        }
        slots.retain(|_, slot| slot.get().is_some());
        Self(Mutex::new(slots))
    }
}

/// Same declaration environment for all policies. A partition may bar
/// rewrites that would depend on a helper in another object.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Policy {
    Original,
    Scalar,
    Optimized,
}

/// Only this stage needs access to other function bodies for rewriting.
pub struct Planned<'a> {
    id: usize,
    index: Option<&'a crate::SelectionIndex>,
    original: &'a Function,
    plan: Option<Arc<Plan>>,
    scalar: bool,
}

/// The statement stream and supporting summaries share one body identity.
pub struct Packed<'a> {
    original: &'a Function,
    plan: Option<Arc<Plan>>,
    scalar: bool,
    code: Arc<Bytecode>,
}

impl Packed<'_> {
    pub fn code(&self) -> &Bytecode {
        &self.code
    }
    pub fn rewrite(&self) -> Option<Rewrite<'_>> {
        self.plan.as_ref().map(|plan| plan.rewrite(self.scalar))
    }
    pub fn header(&self) -> &Function {
        self.rewrite()
            .and_then(|r| r.body())
            .unwrap_or(self.original)
    }
}

impl<'p> Prepared<'p> {
    /// Plan on the verified linked arena while callees are still visible.
    /// Freeze one portable body before choosing a target implementation.
    pub fn plan_body(&self, id: usize, policy: Policy) -> Planned<'p> {
        let original = &self.program().functions[id];
        let scalar = policy != Policy::Original
            && (self.scalar_candidate(id)
                || (policy == Policy::Optimized && self.table_candidate(id)));
        let plan = if scalar || policy == Policy::Optimized {
            self.optimization(id).map(|a| a.plan)
        } else {
            None
        };
        Planned {
            id,
            index: self.interface.index,
            original,
            plan,
            scalar,
        }
    }
}

impl<'p> Planned<'p> {
    pub fn pack(self) -> Result<Packed<'p>> {
        let Self {
            id,
            index,
            original,
            plan,
            scalar,
        } = self;
        let code = if let Some(plan) = &plan
            && let Some(body) = plan.rewrite(scalar).body()
        {
            plan.packed
                .get_or_init(|| Bytecode::encode(body).map(Arc::new))
                .clone()?
        } else if let Some(index) = index {
            index
                .bytecode
                .get_or_init(Cache::default)
                .get(id, original)?
        } else {
            Arc::new(Bytecode::encode(original)?)
        };
        Ok(Packed {
            original,
            plan,
            scalar,
            code,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::num::NonZeroU32;

    #[test]
    fn counted_stream_and_index_survive_only_unchanged_items() {
        let mut f = Function {
            name: "answer".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(0),
            locals: vec![],
            body: Some(StmtId(1)),
            statements: vec![
                Stmt::Unreachable,
                Stmt::ReturnBelow(Operand::U32(256), NonZeroU32::new(257).unwrap()),
            ],
        };
        let cache = Cache::default();
        let first = cache.get(0, &f).unwrap();
        assert_eq!(first.bytes, postcard::to_allocvec(&f.statements).unwrap());
        assert_eq!(first.read(StmtId(1)), f.statements[1]);
        assert_eq!(first.result_limit(), Some(257));
        let unchanged = cache.after_patch(&[1]).get(0, &f).unwrap();
        assert!(Arc::ptr_eq(&first, &unchanged));
        f.statements[1] = Stmt::Return(Operand::U32(300));
        let changed = cache.after_patch(&[0]).get(0, &f).unwrap();
        assert_eq!(changed.result_limit(), None);
        assert_eq!(changed.read(StmtId(1)), f.statements[1]);
        assert_eq!(first.result_limit(), Some(257));
    }
}
