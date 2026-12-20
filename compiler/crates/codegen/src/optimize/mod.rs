//! Target-independent plans over verified, erased functions. Analysis cannot
//! mutate the IR or make a candidate mandatory. A backend may decline any plan.
mod affine;
mod bounded;
mod byte_map;
mod facts;
mod fuse;
mod guards;
mod orders;
mod pipeline;
mod progression;
mod reduce;
mod rolling;
mod scan;
pub use scan::{ByteRange, Predicate, Scan};

use crate::Prepared;
pub use affine::{Fill, Step};
pub use bounded::{ByteMap, Table};
pub use byte_map::DenseMap;
pub use facts::{Projection, wrapping_constant};
pub use fuse::Fusion;
use proverb_erase::*;
pub use reduce::{
    Diffusion, Dot, Input, Reduction, Sad, Sample, Stream, Threshold, ThresholdOp, Window,
    WindowInput, WindowOp,
};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, Mutex, OnceLock};

/// Reduction and fill IDs refer to the input function. Scalar alternatives
/// are self-contained replacement bodies with their own statement IDs.
#[derive(Default)]
pub struct Plan {
    pub(crate) packed: crate::packed::Slot,
    pub table: Option<Table>,
    byte_maps: Vec<ByteMap>,
    dense: Option<DenseMap>,
    scan: Option<Box<Scan>>,
    dependencies: Vec<usize>,
    pub reduction: Option<Reduction>,
    pub scalar: Option<Fusion>,
    pub without_repeat: Option<Arc<Function>>,
    pub rank: Option<Arc<Function>>,
    guards: Option<Arc<Function>>,
    fills: Vec<(StmtId, Fill)>,
}
impl Plan {
    /// Select the shared body before any target decision. Closed reductions
    /// describe the entire function and remain valid for either body.
    pub fn rewrite(&self, enabled: bool) -> Rewrite<'_> {
        Rewrite {
            original: self,
            enabled,
            table: if enabled { self.table.as_ref() } else { None },
            body: if enabled {
                self.scalar
                    .as_ref()
                    .and_then(Fusion::selected)
                    .or(self.rank.as_ref())
                    .or(self.without_repeat.as_ref())
                    .or(self.guards.as_ref())
            } else {
                None
            },
        }
    }
    pub fn fill(&self, stmt: StmtId) -> Option<&Fill> {
        self.fills
            .binary_search_by_key(&stmt.0, |(id, _)| id.0)
            .ok()
            .map(|i| &self.fills[i].1)
    }
    pub fn fills(&self) -> impl Iterator<Item = (StmtId, &Fill)> {
        self.fills.iter().map(|(id, f)| (*id, f))
    }
    fn analyze(p: &Program, f: &Function) -> Self {
        let mut plan = Self::default();
        let Some(facts) = facts::Facts::new(f) else {
            return plan;
        };
        plan.scan = scan::recognize(p, &facts).map(Box::new);
        if bounded::candidate(f) {
            plan.table = bounded::table(p, &facts, &mut plan.dependencies);
        }
        if bounded::scan_candidate(p, f) {
            plan.dense = byte_map::recognize(p, &facts);
            if plan.dense.is_none() {
                plan.byte_maps = bounded::byte_maps(p, f);
            }
        }
        for info in &facts.loops {
            if let Some(fill) = affine::recognize(p, f, info) {
                plan.fills.push((info.id, fill));
            }
        }
        if !facts.loops.is_empty() {
            plan.reduction = reduce::recognize(p, &facts, &plan);
            plan.scalar = fuse::fuse(p, &facts);
            // Do not detach an existing vector fill or override a prior
            // decision about the cost of a multi-read alternative.
            if f.statements.len() <= 192
                && f.locals.len() <= 96
                && plan.fills.is_empty()
                && plan.reduction.is_none()
                && plan.scalar.is_none()
            {
                plan.rank = progression::rewrite(p, &facts).map(Arc::new);
                if plan.rank.is_none() {
                    plan.without_repeat = pipeline::remove_repeat(p, &facts).map(Arc::new);
                }
            }
        }
        if plan.rewrite(true).body().is_none()
            && plan.scalar.is_none()
            && plan.fills.is_empty()
            && plan.reduction.is_none()
            && plan.table.is_none()
            && plan.byte_maps.is_empty()
            && plan.dense.is_none()
            && guards::candidate(f)
        {
            plan.guards = guards::rewrite(p, f).map(Arc::new);
        }
        plan
    }
}

/// A backend can consume the shared body as is, or specialize a closed
/// reduction. A statement ID can only name a fill in the original arena.
#[derive(Clone, Copy)]
pub struct Rewrite<'a> {
    original: &'a Plan,
    enabled: bool,
    pub table: Option<&'a Table>,
    body: Option<&'a Arc<Function>>,
}
impl<'a> Rewrite<'a> {
    pub fn scan(self) -> Option<&'a Scan> {
        self.original
            .scan
            .as_deref()
            .filter(|_| self.enabled && self.body.is_none())
    }
    pub fn dense(self, site: StmtId) -> Option<&'a DenseMap> {
        self.original
            .dense
            .as_ref()
            .filter(|d| self.enabled && self.body.is_none() && d.site == site)
    }
    pub fn byte_maps(self) -> &'a [ByteMap] {
        if self.enabled && self.body.is_none() {
            &self.original.byte_maps
        } else {
            &[]
        }
    }
    pub fn body(self) -> Option<&'a Function> {
        self.body.map(Arc::as_ref)
    }
    /// Number of consecutive u32 elements read unconditionally by the
    /// removed producer, starting at element zero of this shared input.
    pub fn readable_words(self, input: LocalId) -> Option<u64> {
        let fusion = self.original.scalar.as_ref()?;
        if !Arc::ptr_eq(self.body?, &fusion.body) {
            return None;
        }
        fusion
            .readable
            .iter()
            .find(|(id, _)| *id == input)
            .map(|(_, n)| *n)
    }
    pub fn fill(self, site: StmtId) -> Option<&'a Fill> {
        if self.body.is_some() {
            return None;
        }
        self.original.fill(site)
    }
    pub fn reduction(self) -> Option<&'a Reduction> {
        self.original.reduction.as_ref()
    }
    /// Producer references inside a closed reduction always belong to the
    /// original plan, independent of how its scalar implementation was built.
    pub fn producer(self, id: StmtId) -> Option<&'a Fill> {
        self.original.fill(id)
    }
}

pub struct Analysis {
    pub plan: Arc<Plan>,
    pub reused: bool,
}

impl Prepared<'_> {
    /// Release builds opt in. Verification, roots and the selected call graph
    /// always refer to the original functions.
    pub fn with_scalar_fusion(mut self, enabled: bool) -> Self {
        self.scalar_fusion = enabled;
        self
    }

    /// Avoid planning unrelated functions on scalar-only paths.
    pub fn scalar_candidate(&self, id: usize) -> bool {
        self.scalar_fusion
            && self.program().functions.get(id).is_some_and(|f| {
                guards::candidate(f)
                    || f.statements.len() <= 192
                        && f.statements.iter().any(|s| {
                            matches!(s, Stmt::Assign(_, Value::ArrayRepeat(Operand::U32(_))))
                        })
            })
    }

    pub fn table_candidate(&self, id: usize) -> bool {
        self.scalar_fusion
            && self.program().functions.get(id).is_some_and(|f| {
                bounded::candidate(f) || bounded::scan_candidate(self.program(), f)
            })
    }

    pub fn scalar_body(&self, id: usize) -> Option<Arc<Function>> {
        if !self.scalar_candidate(id) {
            return None;
        }
        self.optimization(id)?.plan.rewrite(true).body.cloned()
    }

    /// Only call for a selected function in a profile that consumes plans.
    /// Skip unrelated loop-free functions and bodies beyond the work cap.
    pub fn optimization(&self, id: usize) -> Option<Analysis> {
        let p = self.program();
        let f = p.functions.get(id)?;
        if f.body.is_none()
            || f.statements.len() > 512
            || f.params.len() > 128
            || (!bounded::candidate(f)
                && !guards::candidate(f)
                && !f.statements.iter().any(|s| matches!(s, Stmt::Loop(..))))
        {
            return None;
        }
        Some(if let Some(index) = self.interface.index {
            index.optimizations.get_or_init(Cache::default).get(p, id)
        } else {
            Analysis {
                plan: Arc::new(Plan::analyze(p, f)),
                reused: false,
            }
        })
    }
}

// Live verified images own this sparse index. No global keys or retained IR.
// A request owns its slot before it starts work, so unrelated functions never
// wait for analysis under the directory lock.
struct Cached {
    plan: Arc<Plan>,
    callees: Vec<usize>,
}
type Slot = Arc<OnceLock<Cached>>;
#[derive(Default)]
pub(super) struct Cache(Mutex<HashMap<usize, Slot>>);
impl Cache {
    fn get(&self, p: &Program, id: usize) -> Analysis {
        let slot = self
            .0
            .lock()
            .expect("optimization index")
            .entry(id)
            .or_default()
            .clone();
        let mut reused = true;
        let cached = slot.get_or_init(|| {
            reused = false;
            let f = &p.functions[id];
            let callees = f
                .statements
                .iter()
                .filter_map(|s| match s {
                    Stmt::Assign(_, Value::Call(callee, _)) => Some(*callee),
                    _ => None,
                })
                .collect();
            Cached {
                plan: Arc::new(Plan::analyze(p, f)),
                callees,
            }
        });
        Analysis {
            plan: cached.plan.clone(),
            reused,
        }
    }

    // Called only after type, import and publication identity checks. The
    // evaluator records transitive reads even for failed candidates. A signature
    // match alone cannot preserve that fact. Invalidate misses as well.
    pub(super) fn after_patch(&self, changed: &[usize]) -> Self {
        let changed: HashSet<_> = changed.iter().copied().collect();
        let mut snapshot = self.0.lock().expect("optimization index").clone();
        snapshot.retain(|id, slot| {
            !changed.contains(id)
                && slot.get().is_some_and(|c| {
                    !c.callees
                        .iter()
                        .chain(&c.plan.dependencies)
                        .any(|i| changed.contains(i))
                })
        });
        Self(Mutex::new(snapshot))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn invalidate_transitive_evaluation_even_on_failure() {
        let cache = Cache::default();
        let slot = Slot::default();
        slot.get_or_init(|| Cached {
            callees: vec![1],
            plan: Arc::new(Plan {
                dependencies: vec![1, 2],
                ..Plan::default()
            }),
        });
        cache.0.lock().unwrap().insert(0, slot);
        assert!(cache.after_patch(&[2]).0.lock().unwrap().is_empty());
        assert!(cache.after_patch(&[3]).0.lock().unwrap().contains_key(&0));
    }

    #[test]
    fn a_rewritten_body_cannot_inherit_original_statement_ids() {
        let site = StmtId(0);
        let body = Function {
            name: "scalar".into(),
            linkage: Linkage::Internal,
            params: vec![],
            locals: vec![],
            result: TypeId(0),
            body: Some(site),
            statements: vec![Stmt::Return(Operand::U32(0))],
        };
        let plan = Plan {
            packed: OnceLock::new(),
            without_repeat: None,
            rank: None,
            guards: None,
            table: None,
            byte_maps: vec![],
            dense: None,
            scan: None,
            dependencies: vec![],
            scalar: Some(Fusion {
                body: Arc::new(body),
                reads: 1,
                steps: 1,
                distance: 0,
                stages: 1,
                promoted: 0,
                hoisted: 0,
                readable: vec![(LocalId(1), 64)],
            }),
            fills: vec![(
                site,
                Fill {
                    index: LocalId(0),
                    state: LocalId(1),
                    limit: 1024,
                    step: Step { mul: 1, add: 1 },
                    outputs: vec![(LocalId(2), 24)],
                },
            )],
            reduction: Some(Reduction::Dot(Dot {
                producer: site,
                seed: LocalId(1),
            })),
        };
        assert!(plan.rewrite(false).body().is_none());
        assert_eq!(plan.rewrite(false).readable_words(LocalId(1)), None);
        assert_eq!(plan.rewrite(true).readable_words(LocalId(1)), Some(64));
        assert_eq!(plan.rewrite(true).readable_words(LocalId(2)), None);
        assert!(plan.rewrite(false).fill(site).is_some());
        let rewrite = plan.rewrite(true);
        assert!(rewrite.body().is_some());
        assert!(rewrite.fill(site).is_none());
        let Some(Reduction::Dot(dot)) = rewrite.reduction() else {
            panic!()
        };
        assert!(rewrite.producer(dot.producer).is_some());
    }

    #[test]
    fn patch_rechecks_callers_even_for_a_cached_miss() {
        let helper = Function {
            name: "helper".into(),
            linkage: Linkage::Internal,
            params: vec![],
            result: TypeId(0),
            locals: vec![],
            body: Some(StmtId(0)),
            statements: vec![Stmt::Return(Operand::U32(0))],
        };
        let caller = Function {
            name: "caller".into(),
            locals: vec![Local {
                name: "value".into(),
                ty: TypeId(0),
            }],
            body: Some(StmtId(2)),
            statements: vec![
                Stmt::Assign(Place::local(LocalId(0)), Value::Call(0, vec![])),
                Stmt::Return(Operand::Read(Place::local(LocalId(0)))),
                Stmt::Block(vec![StmtId(0), StmtId(1)]),
            ],
            ..helper.clone()
        };
        let mut ir = Program {
            types: vec![Type::U32],
            functions: vec![helper, caller],
            ..Default::default()
        };
        let cache = Cache::default();
        let first = cache.get(&ir, 1);
        assert!(!first.reused);
        assert!(cache.get(&ir, 1).reused);
        let unchanged = cache.after_patch(&[]);
        assert!(Arc::ptr_eq(&first.plan, &unchanged.get(&ir, 1).plan));
        assert!(!cache.after_patch(&[1]).get(&ir, 1).reused);
        ir.functions[0].statements[0] = Stmt::Return(Operand::U32(7));
        let patched = cache.after_patch(&[0]);
        assert!(!patched.get(&ir, 1).reused);
        assert!(Arc::ptr_eq(&first.plan, &cache.get(&ir, 1).plan));
    }
}
