//! Live reuse for checked and freshly elaborated Core. Never deserialize a check verdict or
//! treat an instance key alone as proof that lowering inputs are unchanged.
use super::{
    Checked13, Cx, Erasure, Instance, InstanceKey, Policy, body::Lowered, c, link, rejected,
};
use crate::{Program, Result};
use proverb_core::intern::FxMap;
use proverb_store::terms::Store;
use proverb_target::Target;
use std::collections::HashSet;
use std::sync::{Arc, Weak};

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

/// Local runtime bodies shared by targets built over one admitted library.
/// Never share a dense relocation, a proof decision or a client instance.
pub struct LibraryInstances {
    library: Arc<c::kernel::LibraryKernel>,
    target: Target,
    policy: Policy,
    instances: std::sync::OnceLock<Published>,
}

// Compare the complete extension, including declaration order. A shared
// store prefix does not give sibling terms after the prefix a common ID.
struct Published {
    structs: Vec<c::StructDecl>,
    enums: Vec<c::EnumDecl>,
    entries: FxMap<InstanceKey, Arc<Entry>>,
    closed: bool,
}

#[derive(Clone, Copy)]
struct Extension<'a> {
    base: &'a c::Program,
    program: &'a c::Program,
    cache: &'a LibraryInstances,
    prior: Option<&'a Published>,
}

impl Published {
    // A closed library needs no client to lower any of its concrete
    // roots. Check the complete import graph in the filtered publication,
    // including exact logical inputs. Decline witness recipes for now.
    fn covers(base: &c::Program, entries: &FxMap<InstanceKey, Arc<Entry>>) -> bool {
        let mut pending: Vec<_> = base
            .fns
            .iter()
            .filter_map(|(name, sig)| Instance::root(name, sig))
            .collect();
        let mut seen = HashSet::new();
        while let Some(input) = pending.pop() {
            let Some(entry) = entries.get(&input.key) else {
                return false;
            };
            if entry.input != input || !entry.body.slots.tables.is_empty() {
                return false;
            }
            if seen.insert(input.key) {
                pending.extend(entry.body.slots.callees.iter().cloned());
            }
        }
        true
    }
}

impl Extension<'_> {
    fn structs(&self) -> impl Iterator<Item = &c::StructDecl> {
        self.program.structs.iter().skip(self.base.structs.len())
    }
    fn enums(&self) -> impl Iterator<Item = &c::EnumDecl> {
        self.program.enums.iter().skip(self.base.enums.len())
    }
    fn independent(&self) -> bool {
        self.structs().all(|d| {
            d.type_params.is_empty()
                && d.own.is_none()
                && d.drop.is_none()
                && d.fields.iter().all(|(_, t)| store_independent(t))
        }) && self.enums().all(|d| {
            d.type_params.is_empty()
                && d.drop.is_none()
                && d.variants
                    .iter()
                    .all(|(_, ts)| ts.iter().all(store_independent))
        })
    }
    fn publish(&self, entries: impl FnOnce() -> FxMap<InstanceKey, Arc<Entry>>) {
        self.cache.instances.get_or_init(|| {
            let entries = entries();
            Published {
                structs: self.structs().cloned().collect(),
                enums: self.enums().cloned().collect(),
                closed: Published::covers(self.base, &entries),
                entries,
            }
        });
    }
}

// A sibling can assign the same term ID to a different logical index.
// Keep such arguments local even when their erased runtime keys agree.
// The declaration and its own terms already belong to the frozen prefix.
fn store_independent(ty: &c::Ty) -> bool {
    use c::Ty;
    !super::ty::any_component(ty, &|t| match t {
        Ty::Named { indices, .. } | Ty::Assoc { indices, .. } => !indices.is_empty(),
        Ty::Logical { .. } | Ty::Any { .. } | Ty::Param { .. } => true,
        Ty::Array { len, .. } => matches!(len, c::Len::Param { .. }),
        Ty::Int { .. }
        | Ty::Bool
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Ptr { .. }
        | Ty::Slice { .. }
        | Ty::Str
        | Ty::Tuple { .. }
        | Ty::FnPtr { .. }
        | Ty::ExternFn { .. }
        | Ty::Never => false,
    })
}

impl LibraryInstances {
    pub fn new(
        library: Arc<c::kernel::LibraryKernel>,
        target: Target,
        policy: impl Into<Policy>,
    ) -> Self {
        Self {
            library,
            target,
            policy: policy.into(),
            instances: Default::default(),
        }
    }

    /// Validate exactly the publication we read. A concurrent first
    /// publisher may win the race while we are lowering our own entries.
    fn lookup<'a>(&'a self, cx: &Cx<'a>, policy: Policy) -> Option<Extension<'a>> {
        if cx.target != self.target || policy != self.policy {
            return None;
        }
        let p = cx.p;
        let base = self.library.prefix(cx.st, p)?;
        let extension = Extension {
            base,
            program: p,
            cache: self,
            prior: self.instances.get(),
        };
        if p.traits.len() != base.traits.len()
            || p.impls.len() != base.impls.len()
            || !extension.independent()
        {
            return None;
        }
        // No new definition of a previously bodyless library function.
        for name in p.bodies.names().skip(base.bodies.len()) {
            if cx.fn_id(name)? < base.fns.len() {
                return None;
            }
        }
        if let Some(old) = extension.prior
            && (!extension.structs().eq(&old.structs) || !extension.enums().eq(&old.enums))
        {
            return None;
        }
        Some(extension)
    }

    // The same eligibility test guards both batch and live publication.
    fn exportable(cx: &Cx<'_>, base: &c::Program, input: &Instance, body: &Lowered) -> bool {
        let Some(i) = cx.fn_id(&input.name) else {
            return false;
        };
        // Even an erased call can read a signature. A negative read can
        // acquire an answer in another target. Every successful static read
        // registers a relocation, including embedded string lengths.
        let n = base.fns.len();
        i < n
            && body.reads.iter().all(|id| id.is_some_and(|id| id < n))
            && body.slots.data.iter().all(|data| match data {
                super::body::Data::Static(name) => base.statics.iter().any(|d| d.name == *name),
                super::body::Data::Table(_) => true,
            })
            && matches!(
                input.key,
                InstanceKey::Function { .. } | InstanceKey::Shared(_)
            )
            && input.types.iter().all(store_independent)
    }

    /// Collect a one-shot target. Share only closed library instances, keeping
    /// client functions and link state out of the cache. Return the number
    /// of local functions reused. All imports are linked in this target.
    pub fn collect(
        &self,
        checked: &Checked13<'_>,
        target: Target,
        policy: impl Into<Policy>,
        threads: usize,
    ) -> Result<(Program, usize)> {
        let policy = policy.into();
        use super::body::LocalSlots;
        enum Source<'a> {
            Local(LocalSlots),
            Candidate(Arc<Entry>),
            Hit(&'a LocalSlots),
        }
        let mut plan = Erasure::new(checked, target, policy)?;
        let Some(extension) = self.lookup(&plan.cx, policy) else {
            return Ok((plan.collect(threads)?, 0));
        };
        let base = extension.base;
        let instances = extension.prior.map(|old| &old.entries);
        plan.cx.track_reads = instances.is_none();
        let cx = &plan.cx;
        let mut pending = FxMap::default();
        let mut hits = 0;
        let (ir, _) = link::link_with(
            cx,
            (link::Roots::All(None), policy.entries),
            threads.into(),
            |input| {
                let old = instances?.get(&input.key)?;
                (old.input == *input)
                    .then(|| Ok((old.body.function.clone(), Source::Hit(&old.body.slots))))
            },
            |input| {
                let body = link::lower_one(cx, policy, &input)?;
                if instances.is_none() && Self::exportable(cx, base, &input, &body) {
                    Ok((
                        body.function.clone(),
                        Source::Candidate(Arc::new(Entry { input, body })),
                    ))
                } else {
                    Ok((body.function, Source::Local(body.slots)))
                }
            },
            |source| match source {
                Source::Local(slots) => slots,
                Source::Candidate(entry) => &entry.body.slots,
                Source::Hit(slots) => slots,
            },
            |source, _, _| match source {
                Source::Candidate(entry) => {
                    pending.insert(entry.input.key.clone(), entry);
                }
                Source::Hit(_) => hits += 1,
                Source::Local(_) => {}
            },
        )?;
        extension.publish(|| pending);
        Ok((ir, hits))
    }
}

struct Slot {
    entry: Arc<Entry>,
    relocations: link::Relocations,
}
impl Slot {
    fn replace(&mut self, body: Lowered) {
        if let Some(entry) = Arc::get_mut(&mut self.entry) {
            entry.body = body;
        } else {
            self.entry = Arc::new(Entry {
                input: self.entry.input.clone(),
                body,
            });
        }
    }
}
struct Entry {
    input: Instance,
    body: Lowered,
}
/// The function positions at which lowering can read something new.
#[derive(Default)]
struct Signatures {
    positions: HashSet<usize>,
    /// Whether some name may have a function that had none. It gives an
    /// answer to a lookup that found nothing.
    named: bool,
}
impl Signatures {
    fn is_empty(&self) -> bool {
        self.positions.is_empty()
    }
}
impl Entry {
    fn reads_changed(&self, cx: &Cx<'_>, signatures: &Signatures) -> bool {
        let changed = |i: &usize| signatures.positions.contains(i);
        cx.fn_id(&self.input.name).is_some_and(|i| changed(&i))
            || self.body.reads.iter().any(|read| match read {
                Some(i) => changed(i),
                None => signatures.named,
            })
    }
}

struct Snapshot {
    index: link::Discovery,
    target: Target,
    policy: Policy,
    constraints: super::body::Constraints,
    // Same order as ir.functions. One source body can own multiple
    // specializations and a shared body.
    slots: Vec<Slot>,
    by_name: FxMap<String, Vec<usize>>,
    // A Core static may be erased, and witness data follows the runtime
    // statics. Retain only the source and linked slots for scalar values.
    scalars: Vec<(usize, usize)>,
    ir: Arc<Program>,
}

impl Snapshot {
    fn refresh_scalars(&mut self, program: &c::Program, changed: &[usize]) -> Result<Vec<usize>> {
        let mut written = Vec::new();
        // Checking established unchanged positions, types and string lengths.
        // make_mut preserves pinned revisions and invalidates weak handles.
        for &src in changed {
            // Source positions are sorted at link time. An erased
            // declaration has no slot and need not detach a pinned IR.
            let Ok(i) = self.scalars.binary_search_by_key(&src, |&(s, _)| s) else {
                continue;
            };
            let dst = self.scalars[i].1;
            let ir = Arc::make_mut(&mut self.ir);
            let decl = &program.statics[src];
            debug_assert_eq!(ir.statics[dst].name, decl.name);
            ir.statics[dst].init[0] = super::body::constant(&decl.init)?;
            written.push(dst);
        }
        Ok(written)
    }

    /// With the same roots and environment, unchanged ordered imports
    /// reproduce every discovery and relocation decision by induction.
    /// On a changed edge, keep the newly lowered bodies for rediscovery
    /// but discard all dense indices. A speculative error must go through
    /// the normal collector too: the instance might no longer be reachable.
    fn patch(
        &mut self,
        cx: &Cx<'_>,
        edits: &c::check::Changes,
        signatures: &Signatures,
        plan: c::check::BodySchedule<'_>,
    ) -> Result<Option<(usize, LinkedPatch)>> {
        let mut dirty: Vec<_> = edits
            .bodies
            .iter()
            .filter_map(|name| self.by_name.get(name))
            .flatten()
            .copied()
            .collect();
        if !signatures.is_empty() {
            dirty.extend(
                self.slots
                    .iter()
                    .enumerate()
                    .filter_map(|(i, slot)| slot.entry.reads_changed(cx, signatures).then_some(i)),
            );
        }
        dirty.sort_unstable();
        dirty.dedup();
        let mut updates = Vec::with_capacity(dirty.len());
        let slots = &self.slots;
        plan.schedule.discover(
            dirty.into_iter(),
            |&i| link::shard(&slots[i].entry.input),
            |&i| slots[i].entry.input.key.scheduling_key(plan),
            |i| link::lower_one(cx, self.policy, &slots[i].entry.input).map(|body| (i, body)),
            |_, result, _| {
                let (i, body) = result?;
                updates.push((i, body));
                Ok::<_, crate::Error>(())
            },
        )?;
        // Stage every change before writing. A signature miss must leave
        // the prior local bodies, relocation maps and linked image paired
        // for comparison during full rediscovery.
        let lowered = updates.len();
        let mut pending = Vec::with_capacity(lowered);
        for (i, body) in &updates {
            let slot = &self.slots[*i];
            let old = &slot.entry.body;
            // A literal or proof edit normally keeps every import. In
            // that case the existing map needs neither copying nor repair.
            let mut relocations = (old.slots != body.slots).then(|| slot.relocations.clone());
            if let Some(map) = &mut relocations
                && !map.retarget(&old.slots, &body.slots, &self.index, cx)
            {
                if signatures.is_empty() {
                    // Body-only fallback uses local entries, never old maps.
                    for (i, body) in updates {
                        self.slots[i].replace(body);
                    }
                }
                return Ok(None);
            }
            let function = if relocations.is_none() && old.function == body.function {
                None
            } else {
                let map = relocations.as_ref().unwrap_or(&slot.relocations);
                Some(map.apply(&self.ir.types, body.function.clone())?)
            };
            pending.push((relocations, function));
        }
        let mut linked = LinkedPatch {
            statics: self.refresh_scalars(cx.p, &edits.initializers)?,
            ..Default::default()
        };
        for ((i, body), (relocations, function)) in updates.into_iter().zip(pending) {
            if let Some(function) = function {
                let dst = &mut Arc::make_mut(&mut self.ir).functions[i];
                linked.functions.push(i);
                linked.replaced.push(std::mem::replace(dst, function));
            }
            let slot = &mut self.slots[i];
            if let Some(map) = relocations {
                slot.relocations = map;
            }
            slot.replace(body);
        }
        Ok(Some((lowered, linked)))
    }
}

/// Ordered slots written by a local link, in the same dense space as
/// the exact preceding program. Only scalar static initializers can change.
#[derive(Default)]
pub struct LinkedPatch {
    pub functions: Vec<usize>,
    pub statics: Vec<usize>,
    replaced: Vec<crate::Function>,
}

impl LinkedPatch {
    /// Old signatures are needed until the new image is verified. Move
    /// the displaced rows here instead of pinning the entire previous IR.
    pub fn replaced(&self) -> impl Iterator<Item = (usize, &crate::Function)> {
        self.functions.iter().copied().zip(&self.replaced)
    }
}

/// Checked Core and linked runtime IR. Backend interface, binding and
/// entry checks are still required before execution.
pub struct Revision<'p> {
    checked: Checked13<'p>,
    ir: Arc<Program>,
    // Only a successful local patch has a predecessor. A weak handle
    // distinguishes allocation identity without keeping the old IR alive.
    patch: Option<(Weak<Program>, LinkedPatch)>,
    // A failed signature patch leaves the old slots intact. Move the untouched
    // image here for comparison during publication, never into the session.
    relinked_from: Option<Arc<Program>>,
    pub retained_checks: usize,
    pub retained_instances: usize,
    pub lowered_instances: usize,
    /// Functions relocated on this revision, including full rediscovery.
    pub linked_instances: usize,
    /// Positive evidence from a complete link, before interface verification.
    pub closed_library: bool,
}

impl<'p> Revision<'p> {
    /// Function and data slots written by a local patch, only relative to
    /// the exact input allocation. A full link never carries this evidence.
    pub fn patch_since(&self, previous: &Weak<Program>) -> Option<&LinkedPatch> {
        let (base, patch) = self.patch.as_ref()?;
        base.ptr_eq(previous).then_some(patch)
    }

    /// Borrow the exact prior input for a full comparison. This gives no
    /// evidence about which slots, if any, survived the relink.
    pub fn relinked_since(&self, previous: &Weak<Program>) -> Option<&Program> {
        self.relinked_from
            .as_ref()
            .filter(|old| previous.ptr_eq(&Arc::downgrade(old)))
            .map(Arc::as_ref)
    }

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
        policy: impl Into<Policy>,
        threads: usize,
    ) -> Result<Revision<'p>> {
        let (checked, retained) =
            Checked13::in_session(st, program, &mut self.checker, threads).map_err(rejected)?;
        self.link
            .prepare(
                checked,
                retained,
                self.checker.admission_work(),
                self.checker.changes(),
            )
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
        policy: impl Into<Policy>,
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
        let (retained, functions) = self.checker.check_and_fill_indexed(st, program, schedule)?;
        Ok(self.link.prepare(
            Checked13 {
                st,
                program,
                functions,
            },
            retained,
            self.checker.admission_work(),
            self.checker.changes(),
        ))
    }
}

/// An admitted revision waiting for the caller's remaining validation.
/// The borrow ties the body delta to exactly one previous IR snapshot.
pub struct PendingRevision<'s, 'p> {
    pub sparse: bool,
    checked: Checked13<'p>,
    pub retained_checks: usize,
    pub admission_reused: bool,
    pub definition_reuse: (usize, usize),
    pub primitive_reuse: (usize, usize),
    edits: Option<&'s c::check::Changes>,
    last: Option<Snapshot>,
    publish: &'s mut Option<Snapshot>,
    projected: bool,
}

/// Compare parameters separately. Elsewhere only logical term payloads
/// may differ. Keep every permission and logical result. In particular, the
/// lifetime operations inspect the permission rows of their contracts.
/// Core has already rechecked the changed signatures and their readers.
fn same_except_parameters(old: &c::FnSig, new: &c::FnSig) -> bool {
    macro_rules! same {
        ($($field:ident),+ $(,)?) => {{
            let c::FnSig { params: _, needs: _, gives: _, $($field),+ } = old;
            true $(&& $field == &new.$field)+
        }};
    }
    if !same!(
        type_params,
        generic,
        ret,
        result,
        results,
        scope_enter,
        scope_exit,
        c_abi,
        drop_def,
        erased,
        intrinsic,
        closed,
        module
    ) || old.needs.len() != new.needs.len()
        || old.gives.len() != new.gives.len()
    {
        return false;
    }
    let terms = |x: &c::LogicalTy, y: &c::LogicalTy| {
        matches!((x, y), (c::LogicalTy::Ty { .. }, c::LogicalTy::Ty { .. }))
    };
    old.needs.iter().zip(&new.needs).all(|(a, b)| {
        let c::NeedsParam { name, ty } = a;
        a == b || (name == &b.name && terms(ty, &b.ty))
    }) && old
        .gives
        .iter()
        .zip(&new.gives)
        .enumerate()
        .all(|(i, (a, b))| a == b || (i >= old.results && a.0 == b.0 && terms(&a.1, &b.1)))
}

impl LinkSession {
    fn prepare<'s, 'p>(
        &'s mut self,
        checked: Checked13<'p>,
        retained_checks: usize,
        work: c::check::AdmissionWork,
        edits: Option<&'s c::check::Changes>,
    ) -> PendingRevision<'s, 'p> {
        // Checking has advanced. Even dropping the request before erasure
        // must prevent applying the next delta to an older IR snapshot.
        PendingRevision {
            sparse: work.sparse,
            checked,
            retained_checks,
            admission_reused: work.admission_reused,
            definition_reuse: work.definition_reuse,
            primitive_reuse: work.primitive_reuse,
            edits,
            last: self.last.take(),
            publish: &mut self.last,
            projected: false,
        }
    }
}

impl<'p> PendingRevision<'_, 'p> {
    pub fn checked(&self) -> &Checked13<'p> {
        &self.checked
    }

    pub fn erase<'a>(
        self,
        target: Target,
        policy: impl Into<Policy>,
        schedule: impl Into<c::check::BodySchedule<'a>>,
    ) -> Result<Revision<'p>> {
        self.erase_with_library(target, policy, schedule, None)
    }

    /// Collect every client root and its imports. Only for a body
    /// projection of a previously verified target with a closed library.
    /// Never apply or publish a whole-program patch across that boundary.
    pub fn project_client(mut self) -> Self {
        self.last = None;
        self.projected = true;
        self
    }

    /// Offer the same immutable library instances to independent client targets.
    /// The normal collector still visits and relocates every reachable import.
    pub fn erase_with_library<'a>(
        self,
        target: Target,
        policy: impl Into<Policy>,
        schedule: impl Into<c::check::BodySchedule<'a>>,
        library: Option<&LibraryInstances>,
    ) -> Result<Revision<'p>> {
        let (policy, schedule) = (policy.into(), schedule.into());
        let Self {
            checked,
            retained_checks,
            edits,
            last,
            publish,
            projected,
            ..
        } = self;
        let mut last =
            last.filter(|old| old.target == target && old.policy == policy && edits.is_some());
        // Changing only the parameters of an ordinary concrete root keeps
        // its discovery input fixed. Recompute sharing and all readers of
        // those signatures before attempting to keep any dense slots.
        let mut signatures = Signatures::default();
        let mut parameters_only = true;
        if let Some(delta) = edits {
            for (i, old) in &delta.previous_signatures {
                let new = checked.program.fns.get(*i);
                let (Some((_, old)), Some((name, new))) = (
                    old.as_ref()
                        .filter(|(old, _)| new.is_some_and(|(name, _)| old == name)),
                    new,
                ) else {
                    // The function is new, gone or in the place of another
                    // one. The set of roots has changed.
                    signatures.positions.insert(*i);
                    signatures.named |= new.is_some();
                    parameters_only = false;
                    continue;
                };
                let same = same_except_parameters(old, new);
                if same && old.params == new.params {
                    continue;
                }
                signatures.positions.insert(*i);
                parameters_only &=
                    same && new.generic.is_empty() && Instance::root(name, new).is_some();
            }
        }
        let local = edits.filter(|_| signatures.is_empty());
        if let (Some(old), Some(delta)) = (last.as_mut(), local)
            && delta.bodies.is_empty()
        {
            let base = Arc::downgrade(&old.ir);
            let statics = old.refresh_scalars(checked.program, &delta.initializers)?;
            let revision = Revision {
                checked,
                ir: old.ir.clone(),
                retained_checks,
                retained_instances: old.slots.len(),
                lowered_instances: 0,
                linked_instances: 0,
                relinked_from: None,
                closed_library: false,
                patch: Some((
                    base,
                    LinkedPatch {
                        statics,
                        ..Default::default()
                    },
                )),
            };
            *publish = last;
            return Ok(revision);
        }

        let prior = last
            .as_mut()
            .zip(local)
            .map(|(old, delta)| (std::mem::take(&mut old.constraints), delta));
        let (mut plan, changed) = Erasure::prepare(&checked, target, policy, prior, projected)?;
        plan.cx.track_reads = true;
        let cx = &plan.cx;
        // An adapter may become a direct implementation or vice versa.
        // Rediscover the graph in that case, without trying obsolete
        // shared instances. An unreachable change needs no rediscovery.
        let mut patched = false;
        if let (Some(old), Some(delta)) = (last.as_mut(), edits)
            && parameters_only
            && !changed.iter().any(|name| old.by_name.contains_key(name))
            && (signatures.is_empty()
                || old
                    .by_name
                    .keys()
                    .all(|name| old.constraints.contains(name) == cx.forced(name)))
        {
            let base = Arc::downgrade(&old.ir);
            match old.patch(cx, delta, &signatures, schedule) {
                Ok(Some((lowered, linked))) => {
                    let revision = Revision {
                        checked,
                        ir: old.ir.clone(),
                        retained_checks,
                        retained_instances: old.slots.len() - lowered,
                        lowered_instances: lowered,
                        linked_instances: linked.functions.len(),
                        relinked_from: None,
                        closed_library: false,
                        patch: Some((base, linked)),
                    };
                    old.constraints = plan.cx.constraints.into_complete();
                    *publish = last;
                    return Ok(revision);
                }
                Ok(None) => patched = signatures.is_empty(),
                // Discard speculative work. The collector will diagnose
                // a failure if the edited instance is still reachable.
                Err(_) => {}
            }
        }
        // Only a completed patch refreshed the edited entries. In every
        // case check the full input too: the same runtime key may now
        // carry different logical arguments.
        let shared = library.and_then(|cache| cache.lookup(cx, policy));
        let instances = shared.and_then(|ext| ext.prior).map(|old| &old.entries);
        let prior = |input: &Instance| {
            let snapshot = last.as_ref()?;
            let slot = *snapshot.index.functions.get(&input.key)?;
            let entry = &snapshot.slots[slot].entry;
            if entry.input != *input || changed.contains(&input.name) {
                return None;
            }
            let name = input.name.as_str();
            if !signatures.is_empty()
                && (entry.reads_changed(cx, &signatures)
                    || snapshot.constraints.contains(name) != cx.forced(name))
            {
                return None;
            }
            Some((snapshot, slot, entry))
        };
        let mut slots = vec![];
        let mut by_name = FxMap::<String, Vec<usize>>::default();
        let mut retained_instances = 0;
        let mut relocated = 0;
        let roots = match shared {
            Some(ext) if projected => link::Roots::Client(ext.base.fns.len()),
            _ => link::Roots::All(None),
        };
        let (ir, index) = link::link_with(
            cx,
            (roots, policy.entries),
            schedule,
            |input| {
                if let Some((snapshot, slot, old)) = prior(input) {
                    let hit = edits.is_some_and(|c| !c.bodies.contains(&input.name));
                    if hit || patched {
                        // Signature misses keep the snapshot intact. Body-only
                        // misses can have refreshed just the local entries.
                        let candidate = if signatures.is_empty() {
                            link::Candidate::Local(old.body.function.clone())
                        } else {
                            link::Candidate::Linked {
                                function: snapshot.ir.functions[slot].clone(),
                                local: &old.body.function,
                                slots: &snapshot.slots[slot].relocations,
                                globals: &snapshot.ir.types,
                            }
                        };
                        return Some(Ok((candidate, (old.clone(), hit))));
                    }
                }
                if let Some(entry) = instances.and_then(|r| r.get(&input.key))
                    && entry.input == *input
                {
                    return Some(Ok((
                        entry.body.function.clone().into(),
                        (entry.clone(), true),
                    )));
                }
                None
            },
            |input| {
                let body = link::lower_one(cx, policy, &input)?;
                let function = body.function.clone();
                let entry = Arc::new(Entry { input, body });
                Ok((function.into(), (entry, false)))
            },
            |(entry, _)| &entry.body.slots,
            |(entry, hit), relocations, reused| {
                relocated += usize::from(!reused);
                retained_instances += usize::from(hit);
                by_name
                    .entry(entry.input.name.clone())
                    .or_default()
                    .push(slots.len());
                slots.push(Slot { entry, relocations });
            },
        )?;
        if let Some(extension) = shared.filter(|_| !projected) {
            extension.publish(|| {
                slots
                    .iter()
                    .map(|s| &s.entry)
                    .filter(|e| LibraryInstances::exportable(cx, extension.base, &e.input, &e.body))
                    .map(|e| (e.input.key.clone(), e.clone()))
                    .collect()
            });
        }
        let ir = Arc::new(ir);
        let lowered_instances = slots.len() - retained_instances;
        let scalars = checked
            .program
            .statics
            .iter()
            .enumerate()
            .filter(|(_, decl)| !matches!(decl.init, c::Const::Str { .. }))
            .filter_map(|(src, decl)| Some((src, *cx.static_ids.get(decl.name.as_str())?)))
            .collect();
        *publish = (!projected).then(|| Snapshot {
            index,
            scalars,
            target,
            policy,
            constraints: plan.cx.constraints.into_complete(),
            slots,
            by_name,
            ir: ir.clone(),
        });
        Ok(Revision {
            checked,
            ir,
            retained_checks,
            retained_instances,
            lowered_instances,
            linked_instances: relocated,
            closed_library: !projected
                && shared.is_some_and(|ext| ext.cache.instances.get().is_some_and(|p| p.closed)),
            patch: None,
            relinked_from: last
                .filter(|old| !signatures.is_empty() && Arc::weak_count(&old.ir) != 0)
                .map(|old| old.ir),
        })
    }
}

#[test]
fn sibling_arguments_exclude_nested_store_local_indices() {
    let mut st = c::new_store();
    let arg = |indices| c::Ty::FnPtr {
        modes: vec![],
        params: vec![],
        ret: Box::new(c::Ty::Tuple {
            elems: vec![c::Ty::Named {
                name: "Family".into(),
                args: vec![c::Ty::Bool],
                indices,
            }],
            proofs: vec![],
        }),
    };
    assert!(store_independent(&arg(vec![])));
    assert!(!store_independent(&arg(vec![c::terms::mk::nat(
        &mut st, 1
    )])));
}
