//! Live reuse for checked and freshly elaborated Core. Never deserialize a check verdict or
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
pub struct LiveSession<C = c::check::Session> {
    checker: C,
    link: LinkSession,
}

#[derive(Default)]
struct LinkSession {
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
    // A Core static may be erased, and witness data follows the runtime
    // statics. Retain only the source and linked slots for scalar values.
    scalars: Vec<(usize, usize)>,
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
        let (checked, retained) =
            Checked13::in_session(st, program, &mut self.checker, threads).map_err(rejected)?;
        self.link
            .prepare(checked, retained, self.checker.changes())
            .erase(target, policy, threads)
    }

    /// For source revisions. Bind search and library once, keeping their
    /// results separate from a strict session that requires explicit Core.
    pub fn with_search<S: c::check::Search>(
        search: S,
        library: Option<&c::kernel::LibraryKernel>,
    ) -> LiveSession<c::check::FillingSession<'_, S>> {
        LiveSession {
            checker: c::check::FillingSession::new(search, library),
            link: LinkSession::default(),
        }
    }
}

impl<S: c::check::Search> LiveSession<c::check::FillingSession<'_, S>> {
    /// Check and fill the new revision before reusing or producing IR.
    pub fn update_and_fill<'p>(
        &mut self,
        st: &'p mut Store,
        program: &'p mut c::Program,
        target: Target,
        policy: Specialization,
        threads: usize,
    ) -> Result<Revision<'p>> {
        self.check_and_fill(st, program, threads)
            .map_err(rejected)?
            .erase(target, policy, threads)
    }

    /// Preserve the checker's exact diagnostic. Clients can inspect the
    /// checked signatures and enforce warning policy before requesting IR.
    pub fn check_and_fill<'s, 'p, 'a>(
        &'s mut self,
        st: &'p mut Store,
        program: &'p mut c::Program,
        schedule: impl Into<c::check::BodySchedule<'a>>,
    ) -> std::result::Result<PendingRevision<'s, 'p>, c::error::CoreError> {
        let retained = self.checker.check_and_fill(st, program, schedule)?;
        Ok(self
            .link
            .prepare(Checked13 { st, program }, retained, self.checker.changes()))
    }
}

/// An admitted revision waiting for the caller's remaining validation.
/// The borrow ties the body delta to exactly one previous IR snapshot.
pub struct PendingRevision<'s, 'p> {
    checked: Checked13<'p>,
    pub retained_checks: usize,
    edits: Option<&'s c::check::Changes>,
    last: Option<Snapshot>,
    publish: &'s mut Option<Snapshot>,
}

impl LinkSession {
    fn prepare<'s, 'p>(
        &'s mut self,
        checked: Checked13<'p>,
        retained_checks: usize,
        edits: Option<&'s c::check::Changes>,
    ) -> PendingRevision<'s, 'p> {
        // Checking has advanced. Even dropping the request before erasure
        // must prevent applying the next delta to an older IR snapshot.
        PendingRevision {
            checked,
            retained_checks,
            edits,
            last: self.last.take(),
            publish: &mut self.last,
        }
    }
}

impl<'p> PendingRevision<'_, 'p> {
    pub fn checked(&self) -> &Checked13<'p> {
        &self.checked
    }

    pub fn erase(
        self,
        target: Target,
        policy: Specialization,
        threads: usize,
    ) -> Result<Revision<'p>> {
        let Self {
            checked,
            retained_checks,
            edits,
            last,
            publish,
        } = self;
        let mut last =
            last.filter(|old| old.target == target && old.policy == policy && edits.is_some());
        if let (Some(old), Some(delta)) = (last.as_mut(), edits)
            && delta.bodies.is_empty()
        {
            // The checker established unchanged types, positions, body
            // solutions and string lengths. No call, layout, table or
            // specialization decision depends on a scalar value. Use the
            // same constant conversion as data::source. make_mut preserves
            // pinned revisions and invalidates weak publication handles.
            if delta.initializers {
                let ir = Arc::make_mut(&mut old.ir);
                for &(src, dst) in &old.scalars {
                    let decl = &checked.program.statics[src];
                    debug_assert_eq!(ir.statics[dst].name, decl.name);
                    ir.statics[dst].init[0] = super::body::constant(&decl.init)?;
                }
            }
            let revision = Revision {
                checked,
                ir: old.ir.clone(),
                retained_checks,
                retained_instances: old.entries.len(),
                lowered_instances: 0,
            };
            *publish = last;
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
                    && edits.is_some_and(|c| !c.bodies.contains(&input.name))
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
        let scalars = checked
            .program
            .statics
            .iter()
            .enumerate()
            .filter(|(_, decl)| !matches!(decl.init, c::Const::Str { .. }))
            .filter_map(|(src, decl)| Some((src, *cx.static_ids.get(decl.name.as_str())?)))
            .collect();
        *publish = Some(Snapshot {
            scalars,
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
