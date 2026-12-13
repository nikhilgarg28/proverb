//! Live reuse for fully filled Core. Never deserialize a check verdict or
//! treat an instance key alone as proof that lowering inputs are unchanged.
use super::{
    Checked13, Erasure, Instance, RuntimeType, Specialization, body::Lowered, c, link, rejected,
};
use crate::{Program, Result};
use proverb_core::intern::FxMap;
use proverb_store::terms::Store;
use proverb_target::Target;
use std::sync::Arc;

/// A sequence of checks against the same live store. Consumers can pin
/// an earlier revision's IR while later edits are being checked.
#[derive(Default)]
pub struct LiveSession {
    checker: c::check::Session,
    last: Option<Snapshot>,
}

type Key = (String, Vec<RuntimeType>);
struct Entry {
    input: Instance,
    body: Lowered,
}
struct Snapshot {
    target: Target,
    policy: Specialization,
    forced: std::collections::HashSet<String>,
    entries: FxMap<Key, Arc<Entry>>,
    ir: Arc<Program>,
}

/// Checked Core and linked runtime IR. Backend interface, binding and
/// entry checks are still required before execution.
pub struct Revision<'p> {
    checked: Checked13<'p>,
    ir: Arc<Program>,
    pub retained_checks: usize,
    pub retained_instances: usize,
    pub lowered_instances: usize,
}

impl<'p> Revision<'p> {
    pub fn checked(&self) -> &Checked13<'p> {
        &self.checked
    }

    pub fn ir(&self) -> &Arc<Program> {
        &self.ir
    }
}

impl LiveSession {
    pub fn update<'p>(
        &mut self,
        st: &'p mut Store,
        program: &'p c::Program,
        target: Target,
        policy: Specialization,
        threads: usize,
    ) -> Result<Revision<'p>> {
        // Rejection leaves the old pair intact. Once checking advances,
        // take the old snapshot: even a failed erasure must never let the
        // next check's delta apply to IR from two revisions ago.
        let (checked, retained_checks) =
            Checked13::in_session(st, program, &mut self.checker, threads).map_err(rejected)?;
        let edits = self.checker.changed_bodies();
        let last = self
            .last
            .take()
            .filter(|old| old.target == target && old.policy == policy && edits.is_some());
        if let Some(old) = last.as_ref()
            && edits.is_some_and(|names| names.is_empty())
        {
            let revision = Revision {
                checked,
                ir: old.ir.clone(),
                retained_checks,
                retained_instances: old.entries.len(),
                lowered_instances: 0,
            };
            self.last = last;
            return Ok(revision);
        }

        let plan = Erasure::new(&checked, target, policy)?;
        let cx = &plan.cx;
        // Lowering consults the current definition's body and the complete
        // declaration environment. Other definitions influence its policy
        // through the forced-specialization fixed point. Recompute that
        // summary on edits, and reset if its membership changed.
        let previous = last.filter(|old| old.forced == cx.forced);
        let mut entries = FxMap::default();
        let mut retained_instances = 0;
        let ir = link::link_with(
            cx,
            threads,
            |input| {
                if let Some(old) = previous.as_ref().and_then(|p| p.entries.get(&input.key))
                    && old.input == input
                    && edits.is_some_and(|names| !names.contains(&input.name))
                {
                    return Ok((old.body.clone(), (old.clone(), true)));
                }
                let body = link::lower_one(cx, policy, &input)?;
                let entry = Arc::new(Entry {
                    input,
                    body: body.clone(),
                });
                Ok((body, (entry, false)))
            },
            |(entry, hit)| {
                retained_instances += usize::from(hit);
                entries.insert(entry.input.key.clone(), entry);
            },
        )?;
        let ir = Arc::new(ir);
        let lowered_instances = entries.len() - retained_instances;
        self.last = Some(Snapshot {
            target,
            policy,
            forced: plan.cx.forced,
            entries,
            ir: ir.clone(),
        });
        Ok(Revision {
            checked,
            ir,
            retained_checks,
            retained_instances,
            lowered_instances,
        })
    }
}
