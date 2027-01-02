//! Live reuse for checked and freshly elaborated Core. Never deserialize a check verdict or
//! treat an instance key alone as proof that lowering inputs are unchanged.
use super::limits::limits;
use super::mentions::Mentions;
use super::{
    Checked13, Cx, Erasure, Instance, InstanceKey, Key, Overridden, Policy, Roots, Specialization,
    body::{Data, LocalSlots, Lowered},
    c, link, rejected,
};
use crate::{Program, Result};
use proverb_core::intern::{FxMap, FxSet, Name};
use proverb_core::proof_kernel::CheckedLogicEnv;
use proverb_store::terms::Store;
use proverb_target::Target;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::{Arc, Mutex, OnceLock, Weak};

/// A sequence of checks against the same live store. Consumers can pin
/// an earlier revision's IR while later edits are being checked.
#[derive(Default)]
pub struct LiveSession<C = c::check::Session> {
    checker: C,
    link: LinkSession,
}

#[derive(Default)]
struct LinkSession {
    /// The program that revisions asked for.
    last: Option<Snapshot>,
    /// Every function that can start a program with what it reaches, without
    /// bodies: only to tell what cannot be translated.
    rest: Option<Snapshot>,
    /// The revision that both are at.
    at: Option<Checkpoint>,
}

/// A checked revision whose functions were asked for, for one target.
struct Checkpoint {
    functions: c::check::FunctionPositions,
    target: Target,
    policy: Policy,
    constraints: super::body::Constraints,
    /// If a body needed it.
    overridden: Option<Arc<Overridden>>,
}

/// Local runtime bodies shared by targets built over one admitted library.
/// Never share a dense relocation, a proof decision or a client instance.
pub struct LibraryInstances {
    library: Arc<c::kernel::LibraryKernel>,
    target: Target,
    policy: Policy,
    instances: Mutex<Option<Arc<Published>>>,
}

// Compare the complete extension, including declaration order. A shared
// store prefix does not give sibling terms after the prefix a common ID.
struct Published {
    structs: Vec<c::StructDecl>,
    enums: Vec<c::EnumDecl>,
    entries: FxMap<Key, Arc<Unlinked>>,
}

struct Extension<'a> {
    base: &'a c::Program,
    program: &'a c::Program,
    cache: &'a LibraryInstances,
    prior: Option<Arc<Published>>,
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
    /// The instance that an earlier target lowered. Check the full input too:
    /// the same runtime key may now carry different logical arguments.
    fn known(&self, input: &Instance) -> Option<Arc<Unlinked>> {
        let known = self.prior.as_ref()?.entries.get(&input.key)?;
        (known.input == *input).then(|| known.clone())
    }

    /// Add what this target lowered, unless another one did so meanwhile.
    fn publish(self, new: FxMap<Key, Arc<Unlinked>>) {
        if new.is_empty() {
            return;
        }
        let mut entries = new;
        if let Some(old) = &self.prior {
            let old = old.entries.iter();
            entries.extend(old.map(|(key, entry)| (*key, entry.clone())));
        }
        let published = Published {
            structs: self.structs().cloned().collect(),
            enums: self.enums().cloned().collect(),
            entries,
        };
        let mut last = self.cache.instances.lock().expect("library instances");
        if last.as_ref().map(Arc::as_ptr) == self.prior.as_ref().map(Arc::as_ptr) {
            *last = Some(Arc::new(published));
        }
    }
}

// A sibling can assign the same term ID to a different logical index.
// Keep such arguments local even when their erased runtime keys agree.
// The declaration and its own terms already belong to the frozen prefix.
fn store_independent(ty: &c::Ty) -> bool {
    use c::Ty;
    !super::ty::any_component(ty, &|t| match t {
        Ty::Named {
            indices, evidence, ..
        }
        | Ty::Assoc {
            indices, evidence, ..
        } => !indices.is_empty() || !evidence.0.iter().all(evidence_independent),
        Ty::Logical { .. } | Ty::Any { .. } | Ty::Param { .. } => true,
        Ty::Array { len, .. } | Ty::Const { arg: len } => len.param().is_some(),
        Ty::Int { .. }
        | Ty::Bool
        | Ty::Char
        | Ty::Float { .. }
        | Ty::Ptr { .. }
        | Ty::Static { .. }
        | Ty::Slice { .. }
        | Ty::Str
        | Ty::Tuple { .. }
        | Ty::FnPtr { .. }
        | Ty::ExternFn { .. }
        | Ty::Never => false,
    })
}

fn evidence_independent(e: &c::Ev) -> bool {
    match e {
        c::Ev::Impl {
            types,
            indices,
            reqs,
            ..
        } => {
            indices.is_empty()
                && types.iter().all(store_independent)
                && reqs.iter().all(evidence_independent)
        }
        c::Ev::Bound { .. } => false,
    }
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
            prior: self.instances.lock().expect("library instances").clone(),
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
        let same = |old: &Published| {
            c::exactly(|| extension.structs().eq(&old.structs) && extension.enums().eq(&old.enums))
        };
        (extension.prior.as_deref().is_none_or(same)).then_some(extension)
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
                *input.key,
                InstanceKey::Function { .. } | InstanceKey::Shared(_)
            )
            && input.types.iter().all(store_independent)
            && input.evidence.iter().all(evidence_independent)
    }

    /// Collect a one-shot target from these functions, or from all of its
    /// own ones.
    /// Share only closed library instances, keeping
    /// client functions and link state out of the cache. Return the number
    /// of local functions reused. All imports are linked in this target.
    pub fn collect(
        &self,
        checked: &Checked13<'_>,
        only: Option<&Roots>,
        target: Target,
        policy: impl Into<Policy>,
        threads: usize,
    ) -> Result<(Program, usize)> {
        let policy = policy.into();
        enum Source {
            Local(Box<LocalSlots>),
            Candidate(Arc<Unlinked>),
            Hit(Arc<Unlinked>),
        }
        let mut plan = Erasure::new(checked, target, policy)?.beside(Some(&self.library));
        let Some(extension) = self.lookup(&plan.cx, policy) else {
            return Ok((plan.collect_from(only, threads)?, 0));
        };
        let base = extension.base;
        plan.cx.track_reads = true;
        let cx = &plan.cx;
        let roots = only.map_or(link::Roots::All(None), |Roots(only)| {
            link::Roots::Selected(only)
        });
        let mut pending = FxMap::default();
        let mut hits = 0;
        let (ir, _) = link::link_with(
            cx,
            (roots, policy.entries),
            threads,
            |input| {
                let old = extension.known(input)?;
                Some(Ok((old.body.function.clone(), Source::Hit(old))))
            },
            |input| {
                let body = link::lower_one(cx, &input)?;
                if Self::exportable(cx, base, &input, &body) {
                    Ok((
                        body.function.clone(),
                        Source::Candidate(Arc::new(Unlinked { input, body })),
                    ))
                } else {
                    Ok((body.function, Source::Local(Box::new(body.slots))))
                }
            },
            |source| match source {
                Source::Local(slots) => slots,
                Source::Candidate(entry) | Source::Hit(entry) => &entry.body.slots,
            },
            |_, source| match source {
                Source::Candidate(entry) => {
                    pending.insert(entry.input.key, entry);
                }
                Source::Hit(_) => hits += 1,
                Source::Local(_) => {}
            },
        )?;
        extension.publish(pending);
        Ok((ir, hits))
    }
}

/// A lowered function before any program has numbered what it refers to.
struct Unlinked {
    input: Instance,
    body: Lowered,
}

/// What an edit asks about a function of the linked program.
struct Entry {
    input: Instance,
    /// The positions of the signatures that its lowering read, none for a
    /// function that was not there.
    reads: Vec<Option<usize>>,
    statics: Vec<String>,
    /// As in [`LocalSlots`].
    defaults: Vec<(Name, Name)>,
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
    fn new(input: Instance, reads: Vec<Option<usize>>, slots: &LocalSlots) -> Self {
        let statics = slots.data.iter().filter_map(|data| match data {
            Data::Static(name) => Some(name.clone()),
            Data::Table(_) => None,
        });
        Self {
            input,
            reads,
            statics: statics.collect(),
            defaults: slots.defaults.clone(),
        }
    }

    fn refers_to(&self, statics: &HashSet<&str>) -> bool {
        (self.statics.iter()).any(|name| statics.contains(name.as_str()))
    }

    #[cfg(debug_assertions)]
    fn reads_changed(&self, cx: &Cx<'_>, signatures: &Signatures) -> bool {
        let changed = |i: &usize| signatures.positions.contains(i);
        cx.fn_id(&self.input.name).is_some_and(|i| changed(&i))
            || self.reads.iter().any(|read| match read {
                Some(i) => changed(i),
                None => signatures.named,
            })
    }
}

/// The slots whose lowering read the signature at each position, in order,
/// and those that looked for a function that is not there.
#[derive(Default)]
struct Readers {
    of: Vec<Vec<u32>>,
    missed: Vec<u32>,
}

impl Readers {
    fn list(&mut self, read: Option<usize>) -> &mut Vec<u32> {
        let Some(i) = read else {
            return &mut self.missed;
        };
        if self.of.len() <= i {
            self.of.resize_with(i + 1, Vec::new);
        }
        &mut self.of[i]
    }

    fn add(&mut self, slot: usize, entry: &Entry) {
        let slot = slot as u32;
        for &read in &entry.reads {
            let list = self.list(read);
            if list.last().is_none_or(|&last| last < slot) {
                list.push(slot);
            } else if let Err(at) = list.binary_search(&slot) {
                list.insert(at, slot);
            }
        }
    }

    fn remove(&mut self, slot: usize, entry: &Entry) {
        for &read in &entry.reads {
            let list = self.list(read);
            if let Ok(at) = list.binary_search(&(slot as u32)) {
                list.remove(at);
            }
        }
    }

    /// The slots that looked for the function at this position, or for one
    /// that is not there.
    fn of_function(&self, read: Option<usize>) -> &[u32] {
        match read {
            Some(i) => self.of.get(i).map_or(&[], Vec::as_slice),
            None => &self.missed,
        }
    }

    fn of_changed(&self, signatures: &Signatures) -> impl Iterator<Item = usize> {
        let missed = signatures.named.then_some(&self.missed);
        let changed = signatures.positions.iter().filter_map(|&i| self.of.get(i));
        changed.chain(missed).flatten().map(|&slot| slot as usize)
    }
}

struct Snapshot {
    /// Whether every function that can start a program is in it, or only
    /// those that a revision asked for.
    whole: bool,
    index: link::Index,
    policy: Policy,
    // Same order as ir.functions, with none in a vacant slot. One source
    // body can own multiple specializations and a shared body.
    slots: Vec<Option<Entry>>,
    by_name: FxMap<Name, Vec<usize>>,
    readers: Readers,
    /// The slots of the functions made for a type or a trait.
    mentions: Mentions<usize>,
    ir: Arc<Program>,
    /// The program as a revision had it last.
    given: Weak<Program>,
    due: Due,
}

/// What revisions left to do since a program was last brought up to date.
#[derive(Default)]
struct Due {
    /// The functions to lower again. Their entries are still there.
    slots: BTreeSet<usize>,
    /// The positions that got a function with another signature.
    declared: BTreeSet<usize>,
    /// The statics that say something else.
    statics: BTreeSet<String>,
    /// The functions that are gone, whose slots are still empty.
    removed: Vec<usize>,
    forgotten: link::Forgotten,
    /// The functions that member tables may need other entries for.
    rechosen: FxSet<Name>,
    /// What stood in the slots that were written.
    written: BTreeMap<usize, Option<Arc<crate::Function>>>,
}

impl Due {
    fn is_empty(&self) -> bool {
        let Self {
            slots,
            declared,
            statics,
            removed,
            forgotten,
            rechosen,
            written: _,
        } = self;
        slots.is_empty()
            && declared.is_empty()
            && statics.is_empty()
            && removed.is_empty()
            && forgotten.tables.is_empty()
            && rechosen.is_empty()
    }
}

/// Whether the instances of a function stay instances of it under another
/// signature: they are named by its type arguments alone.
fn same_instances(name: &str, old: &c::FnSig, new: &c::FnSig) -> bool {
    let root = |sig| Instance::root(name, sig).is_some();
    root(old) == root(new)
        && c::exactly(|| old.type_params == new.type_params)
        && old.generic == new.generic
        && (old.erased, &old.intrinsic) == (new.erased, &new.intrinsic)
}

impl Snapshot {
    /// Whether these functions are in the program, or every one that can
    /// start it.
    fn has(&self, wanted: Option<&[Instance]>) -> bool {
        let there = |root: &Instance| self.index.function(&root.key).is_some();
        wanted.map_or(self.whole, |wanted| wanted.iter().all(there))
    }

    /// The functions whose lowering can give another result than before.
    fn affected(
        &self,
        cx: &Cx<'_>,
        edits: &c::check::Changes,
        signatures: &Signatures,
        (constraints, overridden): (&HashSet<String>, &Overridden),
    ) -> Vec<usize> {
        // A function that refers to a static has its type and the length
        // of a text in it.
        let shape = |d: &c::StaticDecl| (d.ty.clone(), d.init.text().map(str::len));
        let statics: HashSet<_> = (edits.previous_statics.iter())
            .filter_map(|(_, old)| old.as_ref())
            .filter(|old| {
                let now = cx.static_ids.get(old.name.as_str());
                now.is_some_and(|&i| c::exactly(|| shape(cx.statics[i].decl) != shape(old)))
            })
            .map(|old| old.name.as_str())
            .collect();
        let declared = signatures.positions.iter();
        let declared = declared.filter_map(|&i| Some(&cx.p.fns.get(i)?.0));
        let mut slots: Vec<_> = edits
            .bodies
            .iter()
            .chain(constraints)
            .chain(declared)
            .filter_map(|name| self.by_name.get(&Name::new(name)))
            .flatten()
            .copied()
            .chain(self.readers.of_changed(signatures))
            .collect();
        let entries =
            || (self.slots.iter().enumerate()).filter_map(|(i, e)| Some((i, e.as_ref()?)));
        if !statics.is_empty() {
            let refers = entries().filter(|(_, entry)| entry.refers_to(&statics));
            slots.extend(refers.map(|(i, _)| i));
        }
        if !overridden.is_empty() {
            let calls = |entry: &Entry| entry.defaults.iter().any(|m| overridden.contains(m));
            slots.extend(entries().filter(|(_, entry)| calls(entry)).map(|(i, _)| i));
        }
        // Whether a function is shared decides how it is called
        // (`Cx::shares`).
        let mut called: Vec<&String> = constraints.iter().collect();
        if let Specialization::Threshold(_) = self.policy.specialization {
            called.extend(&edits.bodies);
        }
        for callee in called {
            let readers = self.readers.of_function(cx.fn_id(callee));
            slots.extend(readers.iter().map(|&slot| slot as usize));
        }
        slots.sort_unstable();
        slots.dedup();
        #[cfg(debug_assertions)]
        for (i, entry) in entries().filter(|(_, entry)| entry.reads_changed(cx, signatures)) {
            assert!(slots.binary_search(&i).is_ok(), "{}", entry.input.name);
        }
        slots
    }

    /// Forget what an edit replaced, and note what it asks to lower again.
    /// The functions whose sharing it changed are given, and the members
    /// that some implementation overrides now and none did, or the reverse.
    fn follow(
        &mut self,
        cx: &Cx<'_>,
        edits: &c::check::Changes,
        signatures: &Signatures,
        (constraints, overridden): (&HashSet<String>, &Overridden),
    ) {
        let mut removed = vec![];
        if let Some(reached) = &edits.retyped {
            self.forget(&reached.names, &mut removed);
            let forgotten = self.index.forget(&reached.names);
            self.due.forgotten.tables.extend(forgotten.tables);
            self.due.forgotten.types.extend(forgotten.types);
            let runtime = |name: &&String| cx.static_ids.contains_key(name.as_str());
            let statics = reached.names.iter().filter(runtime);
            self.due.statics.extend(statics.cloned());
        }
        let affected = self.affected(cx, edits, signatures, (constraints, overridden));
        for (_, old) in &edits.previous_signatures {
            let Some((name, old)) = old else { continue };
            let new = cx.fn_id(name).map(|i| &cx.p.fns[i].1);
            // the function that converts its result goes with a signature
            // that needs none
            let converts = |sig| super::body::result::converts(cx, sig).unwrap_or(false);
            if !new
                .is_some_and(|new| same_instances(name, old, new) && converts(old) == converts(new))
            {
                self.remove(name, |_| true, &mut removed);
                self.due.rechosen.insert(name.as_str().into());
            }
        }
        for name in constraints.iter().filter(|name| cx.forced(name)) {
            let shared =
                |key: &_| matches!(key, InstanceKey::Shared(_) | InstanceKey::Entry { .. });
            self.remove(name, shared, &mut removed);
        }
        let mut sharing: Vec<_> = constraints.iter().collect();
        if let Specialization::Threshold(_) = self.policy.specialization {
            sharing.extend(&edits.bodies);
        }
        let sharing = sharing.into_iter().map(|name| Name::new(name));
        self.due.rechosen.extend(sharing);
        let due = &mut self.due;
        for &i in &removed {
            let ir = Arc::make_mut(&mut self.ir);
            let old = ir.functions.replace(i, self.index.empty());
            ir.generated_symbols.remove(&i);
            ir.imported_instances.remove(&i);
            ir.rust_calls.remove(&i);
            due.written.entry(i).or_insert(Some(old));
            due.slots.remove(&i);
        }
        due.removed.extend(removed);
        let there = |i: &usize| self.slots[*i].is_some();
        due.slots.extend(affected.into_iter().filter(there));
        let declared = edits.previous_signatures.iter().map(|(i, _)| *i);
        due.declared.extend(declared);
        let statics = edits.previous_statics.iter();
        let statics = statics.filter_map(|(i, _)| cx.p.statics.get(*i));
        due.statics.extend(statics.map(|decl| decl.name.clone()));
    }

    /// Lower what is due and link just that, with what it newly refers to,
    /// and those of the `wanted` functions that are not there yet. That is
    /// every function without such a list. A function that only the old
    /// bodies used stays in the program until the next full link: nothing
    /// runs it.
    ///
    /// An error may come from such a function, so the caller has to link
    /// everything to know. Nothing here is of use after one.
    fn lower(
        &mut self,
        cx: &Cx<'_>,
        wanted: Option<&[Instance]>,
        threads: usize,
    ) -> Result<(usize, LinkedPatch)> {
        let Due {
            slots: due,
            declared,
            statics,
            removed,
            forgotten,
            rechosen,
            mut written,
        } = std::mem::take(&mut self.due);
        let mut jobs = Vec::with_capacity(due.len());
        for &i in &due {
            let entry = self.slots[i].take().expect("a function");
            self.readers.remove(i, &entry);
            jobs.push((i, entry.input));
        }
        let before = Extent::of(&self.ir);
        let policy = self.policy;
        let mut linker = link::Linker::new(cx, policy.entries, &mut self.index, &mut self.ir);
        let drawings = link::Drawings::for_workers(threads);
        linker.drawings = drawings.as_ref();
        for slot in forgotten.tables {
            linker.vacate(slot);
        }
        let mut start = |(name, sig): &(String, c::FnSig), jobs: &mut Vec<_>| -> Result<()> {
            let Some(root) = Instance::root(name, sig) else {
                return Ok(());
            };
            jobs.extend(linker.job(&root));
            jobs.extend(linker.result_job(cx, name, sig)?);
            Ok(())
        };
        if self.whole {
            for &i in &declared {
                if let Some(f) = cx.p.fns.get(i) {
                    start(f, &mut jobs)?;
                }
            }
        } else if wanted.is_none() {
            for f in (cx.prebuilt.fns..cx.p.fns.len()).map(|i| &cx.p.fns[i]) {
                start(f, &mut jobs)?;
            }
            for i in 0..cx.statics.len() {
                linker.source(i);
                linker.callbacks(i, |job| jobs.push(job))?;
            }
            self.whole = true;
        }
        for name in &statics {
            if let Some(&id) = cx.static_ids.get(name.as_str()) {
                linker.callbacks(id, |job| jobs.push(job))?;
            }
        }
        let wanted = wanted.unwrap_or_default().iter();
        jobs.extend(wanted.filter_map(|root| linker.job(root)));
        if !rechosen.is_empty() {
            let mut pending = proverb_work::Pending::default();
            linker.rechoose(&rechosen, &mut pending)?;
            jobs.extend(pending);
        }
        // An unchanged function that refers to one with another signature
        // is still part of the patch.
        let every = !declared.is_empty();
        let (slots, by_name) = (&mut self.slots, &mut self.by_name);
        let (readers, mentions) = (&mut self.readers, &mut self.mentions);
        let mut lowered = 0;
        proverb_work::discover(
            jobs.into_iter(),
            threads,
            |(slot, input)| {
                let body = link::lower_one(cx, &input);
                if let (Some(drawings), Ok(body)) = (&drawings, &body) {
                    drawings.make(cx, &body.slots);
                }
                (slot, body.map(|body| (input, body)))
            },
            |_, (slot, lowered_body), pending| {
                let (input, body) = lowered_body?;
                let Lowered {
                    function,
                    slots: l,
                    reads,
                } = body;
                let imports = linker.discover(&l, pending)?;
                let function = linker.relocate(slot, function, &l, &imports)?;
                let entry = Entry::new(input, reads, &l);
                lowered += 1;
                let new = !due.contains(&slot);
                if new {
                    let slots = by_name.entry(entry.input.name).or_default();
                    slots.push(slot);
                    mentions.add(&slot, |each| entry.input.names(each));
                }
                readers.add(slot, &entry);
                let entry = Some(entry);
                if slot == slots.len() {
                    linker.image().functions.push(function);
                    slots.push(entry);
                    written.insert(slot, None);
                    return Ok(());
                }
                slots[slot] = entry;
                if new || every || linker.program().functions[slot] != function {
                    let old = linker.image().functions.replace(slot, function);
                    written.insert(slot, (!new).then_some(old));
                }
                Ok::<_, crate::Error>(())
            },
        )?;
        for name in &statics {
            linker.redefine(name, self.whole);
        }
        let statics = linker.define_data()?;
        #[cfg(debug_assertions)]
        assert!(self.leads_nowhere(&removed, &forgotten.types));
        self.index.reuse(removed);
        let (functions, replaced) = written.into_iter().unzip();
        let patch = LinkedPatch {
            functions,
            statics,
            replaced,
            before,
        };
        Ok((lowered, patch))
    }

    /// Forget the functions made for a type, or for a trait, that says
    /// something else now. What calls one of them is lowered again.
    fn forget(&mut self, names: &FxSet<String>, removed: &mut Vec<usize>) {
        let mut slots: Vec<_> = self.mentions.of(names).into_iter().collect();
        slots.sort_unstable();
        for &i in &slots {
            let entry = self.slots[i].take().expect("a function");
            self.index.remove(&entry.input.key);
            self.readers.remove(i, &entry);
            self.mentions.remove(&i, |each| entry.input.names(each));
            let all = self.by_name.get_mut(&entry.input.name);
            all.expect("a function by name").retain(|&other| other != i);
        }
        removed.extend(slots);
        #[cfg(debug_assertions)]
        for entry in self.slots.iter().flatten() {
            let any = super::mentions::any(names, |each| entry.input.names(each));
            assert!(!any, "{}", entry.input.name);
        }
    }

    /// Whether no function or table refers to a function that is gone, nor
    /// to a type of a declaration as it was.
    #[cfg(debug_assertions)]
    fn leads_nowhere(&self, removed: &[usize], types: &HashSet<crate::TypeId>) -> bool {
        use crate::ir::GlobalRef;
        let removed: HashSet<_> = removed.iter().collect();
        let vacant = |i: usize| self.ir.statics[i].name.is_empty();
        let gone = |o: &crate::Operand| match o {
            crate::Operand::Function(i) | crate::Operand::ForeignFn(i) => removed.contains(i),
            crate::Operand::Address(i) => vacant(*i),
            _ => false,
        };
        !(self.ir.statics.iter()).any(|table| table.init.iter().any(gone))
            && self.ir.functions.iter().all(|f| {
                let mut locals = f.locals.iter().map(|local| local.ty).chain([f.result]);
                let mut statements = f.statements.iter();
                !locals.any(|t| types.contains(&t))
                    && statements.all(|stmt| {
                        let fresh = stmt.try_for_each_global(|r| {
                            let stale = match r {
                                GlobalRef::Function(i) | GlobalRef::ForeignFn(i) => {
                                    removed.contains(i)
                                }
                                GlobalRef::Type(t) => types.contains(t),
                                GlobalRef::Static(_)
                                | GlobalRef::Struct(_)
                                | GlobalRef::Enum(_) => false,
                            };
                            if stale { Err(()) } else { Ok(()) }
                        });
                        fresh.is_ok()
                    })
            })
    }

    /// Forget the instances of a function that `gone` picks.
    fn remove(
        &mut self,
        name: &str,
        gone: impl Fn(&InstanceKey) -> bool,
        removed: &mut Vec<usize>,
    ) {
        let Some(all) = self.by_name.get_mut(&Name::new(name)) else {
            return;
        };
        all.retain(|&i| {
            // A table's entries can have the name of a function too.
            let entry = self.slots[i].as_ref().expect("a function");
            let key = &entry.input.key;
            let own = matches!(
                **key,
                InstanceKey::Function { .. }
                    | InstanceKey::Shared(_)
                    | InstanceKey::Entry { .. }
                    | InstanceKey::CResult { .. }
            );
            if !own || !gone(key) {
                return true;
            }
            self.index.remove(key);
            self.readers.remove(i, entry);
            self.mentions.remove(&i, |each| entry.input.names(each));
            self.slots[i] = None;
            removed.push(i);
            false
        });
    }
}

/// The sizes of a program's tables. A session only ever adds to them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Extent {
    pub types: usize,
    pub structs: usize,
    pub enums: usize,
}

impl Extent {
    pub fn of(p: &Program) -> Self {
        Self {
            types: p.types.len(),
            structs: p.structs.len(),
            enums: p.enums.len(),
        }
    }
}

/// What a session wrote into the exact preceding program: the slots of
/// functions and of data, in order. A slot that existed before still
/// stands for the same thing, or for nothing. Every function that refers to
/// one with another signature is among them, and so is each one removed.
#[derive(Default)]
pub struct LinkedPatch {
    pub functions: Vec<usize>,
    pub statics: Vec<usize>,
    replaced: Vec<Option<Arc<crate::Function>>>,
    /// The types before these were there already.
    pub before: Extent,
}

impl LinkedPatch {
    /// A patch that writes nothing into `ir`.
    pub fn of(ir: &Program) -> Self {
        Self {
            before: Extent::of(ir),
            ..Self::default()
        }
    }

    /// The functions as they were, none in a new slot. Move the displaced
    /// rows here instead of pinning the entire previous IR.
    pub fn replaced(&self) -> impl Iterator<Item = (usize, Option<&crate::Function>)> {
        self.functions
            .iter()
            .copied()
            .zip(self.replaced.iter().map(Option::as_deref))
    }

    /// Bring a copy of the preceding program up to date with `ir`.
    pub fn apply(&self, copy: &mut Program, ir: &Program) {
        fn symbols<T: Clone>(
            copy: &mut BTreeMap<usize, T>,
            new: &BTreeMap<usize, T>,
            slots: &[usize],
        ) {
            for i in slots {
                match new.get(i) {
                    Some(symbol) => copy.insert(*i, symbol.clone()),
                    None => copy.remove(i),
                };
            }
        }
        copy.functions.update(&ir.functions, &self.functions);
        symbols(
            &mut copy.generated_symbols,
            &ir.generated_symbols,
            &self.functions,
        );
        symbols(
            &mut copy.imported_instances,
            &ir.imported_instances,
            &self.functions,
        );
        symbols(&mut copy.rust_calls, &ir.rust_calls, &self.functions);
        copy.statics.update(&ir.statics, &self.statics);
        symbols(&mut copy.generated_data, &ir.generated_data, &self.statics);
        copy.types.extend_from_slice(&ir.types[self.before.types..]);
        copy.structs
            .extend_from_slice(&ir.structs[self.before.structs..]);
        copy.enums.extend_from_slice(&ir.enums[self.before.enums..]);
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
    pub retained_checks: usize,
    pub retained_instances: usize,
    pub lowered_instances: usize,
    /// Functions relocated on this revision, including full rediscovery.
    pub linked_instances: usize,
}

impl<'p> Revision<'p> {
    /// What this revision wrote, only relative to the exact input
    /// allocation. A full link never carries this evidence.
    pub fn patch_since(&self, previous: &Weak<Program>) -> Option<&LinkedPatch> {
        let (base, patch) = self.patch.as_ref()?;
        base.ptr_eq(previous).then_some(patch)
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
    /// The logic that elaborating the next revision left
    /// ([`c::check::FillingSession::start_from`]).
    pub fn start_from(&mut self, logic: Option<CheckedLogicEnv>) {
        self.checker.start_from(logic);
    }

    /// Get ready for the next edit
    /// ([`c::check::FillingSession::prepare`]).
    pub fn prepare(&mut self, st: &mut Store) {
        self.checker.prepare(st);
    }
}

impl<C> LiveSession<C> {
    /// The position in `ir` of the function of this name, if it is the
    /// program that this session linked last.
    pub fn position(&self, ir: &Program, name: &str) -> Option<usize> {
        let slots = self.link.last.as_ref()?.by_name.get(&Name::new(name))?;
        let named = |i: &usize| ir.functions.get(*i).is_some_and(|f| f.name == name);
        slots.iter().copied().find(named)
    }
}

impl<C> LiveSession<C> {
    /// Translate what no request for this revision asked for, and give it to
    /// `verify`. Returns nothing if nothing is left to do. The session keeps
    /// what it has to know of each function to redo only what later edits
    /// lead to, but no bodies unless it is told so (`keep`).
    ///
    /// After a request that was projected ([`PendingRevision::project_client`])
    /// it keeps nothing.
    pub fn check_rest<'p, R, E: From<crate::Error>>(
        &mut self,
        checked: Checked13<'p>,
        (target, policy): (Target, Policy),
        keep: bool,
        library: Option<&LibraryInstances>,
        threads: usize,
        verify: impl FnOnce(&Revision<'p>) -> std::result::Result<R, E>,
    ) -> std::result::Result<Option<R>, E> {
        let link = &mut self.link;
        let same = |at: &Checkpoint| {
            Arc::ptr_eq(&at.functions, &checked.functions)
                && (at.target, at.policy) == (target, policy)
        };
        if !link.at.as_ref().is_some_and(same) {
            let (plan, _) = Erasure::prepare(&checked, target, policy, None)?;
            let mut plan = plan.beside(library.map(|known| &*known.library));
            plan.cx.track_reads = true;
            let roots = (None, true);
            let (revision, _) = Snapshot::link(checked, &plan, roots, library, threads)?;
            return verify(&revision).map(Some);
        }
        if link.last.as_ref().is_some_and(|last| last.whole) {
            link.rest = None;
            return Ok(None);
        }
        if link.rest.as_ref().is_some_and(|rest| rest.due.is_empty()) {
            return Ok(None);
        }
        let at = link.at.take().expect("the same revision");
        let rest = link.rest.take();
        let mut plan =
            Erasure::with(&checked, target, policy)?.beside(library.map(|known| &*known.library));
        plan.cx.constraints = std::sync::Mutex::new(at.constraints);
        plan.cx.overridden = at.overridden.map(OnceLock::from).unwrap_or_default();
        plan.cx.track_reads = true;
        let roots = (None, false);
        let linked = Snapshot::advance(rest, checked, &plan, roots, library, threads);
        link.at = Some(Checkpoint {
            constraints: plan
                .cx
                .constraints
                .into_inner()
                .expect("sharing constraints"),
            overridden: plan.cx.overridden.into_inner(),
            ..at
        });
        let (revision, mut rest) = linked?;
        let result = verify(&revision)?;
        let written = revision.patch.map(|(_, patch)| patch.functions);
        drop(revision.ir);
        if !keep {
            rest.strip(written, threads);
        }
        link.rest = Some(rest);
        Ok(Some(result))
    }
}

impl<S: c::check::Search> LiveSession<c::check::FillingSession<'_, S>> {
    /// Check each body in as many passes, instead of two.
    pub fn with_passes(self, passes: c::check::Passes) -> Self {
        Self {
            checker: self.checker.with_passes(passes),
            ..self
        }
    }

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
    pub fn check_and_fill<'s, 'p>(
        &'s mut self,
        st: &'p mut Store,
        program: &'p mut c::Program,
        threads: usize,
    ) -> std::result::Result<PendingRevision<'s, 'p>, c::error::CoreError> {
        self.check_and_fill_written(st, program, threads, None)
    }

    /// [`Self::check_and_fill`] of a program whose functions are not in the
    /// order of their source: `written` gives that order.
    pub fn check_and_fill_written<'s, 'p>(
        &'s mut self,
        st: &'p mut Store,
        program: &'p mut c::Program,
        threads: usize,
        written: Option<c::check::Written<'_>>,
    ) -> std::result::Result<PendingRevision<'s, 'p>, c::error::CoreError> {
        let (retained, functions) =
            (self.checker).check_and_fill_written(st, program, threads, written)?;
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
    edits: Option<&'s c::check::Changes>,
    last: LinkSession,
    publish: &'s mut LinkSession,
    projected: bool,
    only: Option<Roots>,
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
            edits,
            last: std::mem::take(self),
            publish: self,
            projected: false,
            only: None,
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
        policy: impl Into<Policy>,
        threads: usize,
    ) -> Result<Revision<'p>> {
        self.erase_with_library(target, policy, threads, None)
    }

    /// For a body projection of a previously verified target. Never apply or
    /// publish a whole-program patch across that boundary.
    pub fn project_client(mut self) -> Self {
        self.last = LinkSession::default();
        self.projected = true;
        self
    }

    /// Link only these concrete functions with what they reach. Others that
    /// the session linked before can still be in the program. Nothing says
    /// so if one that is not there cannot be translated.
    pub fn only(mut self, roots: Roots) -> Self {
        self.only = Some(roots);
        self
    }

    /// Offer the same immutable library instances to independent client targets.
    /// The normal collector still visits and relocates every reachable import.
    pub fn erase_with_library(
        self,
        target: Target,
        policy: impl Into<Policy>,
        threads: usize,
        library: Option<&LibraryInstances>,
    ) -> Result<Revision<'p>> {
        let policy = policy.into();
        let Self {
            checked,
            retained_checks,
            edits,
            last,
            publish,
            projected,
            only,
            ..
        } = self;
        let LinkSession { last, rest, at } = last;
        let known = |at: &Checkpoint| at.target == target && at.policy == policy;
        let known = at.filter(known).zip(edits);
        let (mut last, mut rest) = known.as_ref().map_or((None, None), |_| (last, rest));
        let wanted = only.as_ref().map(|Roots(only)| &**only);
        let mut signatures = Signatures::default();
        for (i, old) in edits.iter().flat_map(|delta| &delta.previous_signatures) {
            let new = checked.program.fns.get(*i);
            if let (Some((name, old)), Some((at, new))) = (old, new)
                && name == at
                && c::exactly(|| same_except_parameters(old, new) && old.params == new.params)
                && limits(checked.st, &old.needs) == limits(checked.st, &new.needs)
            {
                continue;
            }
            signatures.positions.insert(*i);
            signatures.named |=
                new.is_some_and(|(at, _)| old.as_ref().is_none_or(|(name, _)| name != at));
        }
        let reached = edits.and_then(|delta| delta.retyped.as_ref());
        let restated = reached.iter().flat_map(|reached| &reached.signatures);
        signatures.positions.extend(restated);
        let local = edits.filter(|_| signatures.is_empty() && reached.is_none());
        if let (Some(old), Some(delta)) = (&last, local)
            && delta.bodies.is_empty()
            && delta.previous_statics.is_empty()
            && old.has(wanted)
        {
            let revision = Revision {
                checked,
                ir: old.ir.clone(),
                retained_checks,
                retained_instances: old.index.held(),
                lowered_instances: 0,
                linked_instances: 0,
                patch: Some((old.given.clone(), LinkedPatch::of(&old.ir))),
            };
            let at = known.map(|(at, _)| Checkpoint {
                functions: revision.checked.functions.clone(),
                ..at
            });
            *publish = LinkSession { last, rest, at };
            return Ok(revision);
        }

        let (prior, before) = known.map_or((None, None), |(at, delta)| {
            (Some((at.constraints, delta)), at.overridden)
        });
        let (plan, changed) = Erasure::prepare(&checked, target, policy, prior)?;
        let mut plan = plan.beside(library.map(|known| &*known.library));
        plan.cx.track_reads = true;
        let mut overridden = Overridden::default();
        if let Some(before) = before {
            if reached.is_some() {
                let now = plan.cx.overridden();
                overridden.extend(before.symmetric_difference(now));
            } else {
                plan.cx.overridden = before.into();
            }
        }
        let cx = &plan.cx;
        if let Some(delta) = edits {
            for old in [&mut last, &mut rest].into_iter().flatten() {
                old.follow(cx, delta, &signatures, (&changed, &overridden));
            }
        }
        let functions = checked.functions.clone();
        let roots = (wanted, projected);
        let linked = Snapshot::advance(last, checked, &plan, roots, library, threads);
        if projected {
            return linked.map(|(revision, _)| Revision {
                retained_checks,
                ..revision
            });
        }
        // The rest of the program is of use after an error here too.
        publish.rest = rest;
        publish.at = Some(Checkpoint {
            functions,
            constraints: plan
                .cx
                .constraints
                .into_inner()
                .expect("sharing constraints"),
            overridden: plan.cx.overridden.into_inner(),
            target,
            policy,
        });
        let (revision, last) = linked?;
        publish.last = Some(last);
        Ok(Revision {
            retained_checks,
            ..revision
        })
    }
}

impl Snapshot {
    /// Bring a program up to date, or link another one if there is none.
    fn advance<'p>(
        old: Option<Self>,
        checked: Checked13<'p>,
        plan: &Erasure<'p>,
        roots: (Option<&[Instance]>, bool),
        library: Option<&LibraryInstances>,
        threads: usize,
    ) -> Result<(Revision<'p>, Self)> {
        // Discard an error. The collector will diagnose a failure if the
        // function is still reachable.
        let patched = old.and_then(|mut old| {
            let patch = old.lower(&plan.cx, roots.0, threads).ok()?;
            Some((old, patch))
        });
        let Some((mut old, (lowered, patch))) = patched else {
            return Self::link(checked, plan, roots, library, threads);
        };
        debug_assert_eq!(old.index.held(), old.slots.iter().flatten().count());
        let base = std::mem::replace(&mut old.given, Arc::downgrade(&old.ir));
        let revision = Revision {
            checked,
            ir: old.ir.clone(),
            retained_checks: 0,
            retained_instances: old.index.held() - lowered,
            lowered_instances: lowered,
            linked_instances: patch.functions.len(),
            patch: Some((base, patch)),
        };
        Ok((revision, old))
    }

    /// Link these functions, or every one that can start a program, with
    /// what they reach.
    fn link<'p>(
        checked: Checked13<'p>,
        plan: &Erasure<'p>,
        (wanted, projected): (Option<&[Instance]>, bool),
        library: Option<&LibraryInstances>,
        threads: usize,
    ) -> Result<(Revision<'p>, Self)> {
        let (cx, policy) = (&plan.cx, plan.policy);
        let whole = wanted.is_none();
        let shared = library.and_then(|cache| cache.lookup(cx, policy));
        let exporting = shared.as_ref().filter(|_| !projected);
        enum Source {
            Local(Box<(Entry, LocalSlots)>),
            Library(Arc<Unlinked>, bool),
        }
        let mut published = FxMap::default();
        let mut slots = vec![];
        let mut by_name = FxMap::<Name, Vec<usize>>::default();
        let mut readers = Readers::default();
        let mut mentions = Mentions::default();
        let mut retained_instances = 0;
        let roots = wanted.map_or(link::Roots::All(None), link::Roots::Selected);
        let (ir, index) = link::link_with(
            cx,
            (roots, policy.entries),
            threads,
            |input| {
                let old = shared.as_ref()?.known(input)?;
                Some(Ok((old.body.function.clone(), Source::Library(old, true))))
            },
            |input| {
                let body = link::lower_one(cx, &input)?;
                if exporting
                    .is_some_and(|ext| LibraryInstances::exportable(cx, ext.base, &input, &body))
                {
                    let function = body.function.clone();
                    let body = Arc::new(Unlinked { input, body });
                    return Ok((function, Source::Library(body, false)));
                }
                let entry = Entry::new(input, body.reads, &body.slots);
                Ok((body.function, Source::Local(Box::new((entry, body.slots)))))
            },
            |source| match source {
                Source::Local(local) => &local.1,
                Source::Library(unlinked, _) => &unlinked.body.slots,
            },
            |slot, source| {
                let entry = match source {
                    Source::Local(local) => local.0,
                    Source::Library(old, hit) => {
                        retained_instances += usize::from(hit);
                        let body = &old.body;
                        let entry = Entry::new(old.input.clone(), body.reads.clone(), &body.slots);
                        if !hit {
                            published.insert(old.input.key, old);
                        }
                        entry
                    }
                };
                let name = entry.input.name;
                by_name.entry(name).or_default().push(slot);
                readers.add(slot, &entry);
                mentions.add(&slot, |each| entry.input.names(each));
                slots.push(Some(entry));
            },
        )?;
        if let Some(shared) = shared.filter(|_| !projected) {
            shared.publish(published);
        }
        let ir = Arc::new(ir);
        let revision = Revision {
            checked,
            ir: ir.clone(),
            retained_checks: 0,
            retained_instances,
            lowered_instances: slots.len() - retained_instances,
            linked_instances: ir.functions.len(),
            patch: None,
        };
        let snapshot = Self {
            whole,
            index,
            policy,
            slots,
            by_name,
            readers,
            mentions,
            given: Arc::downgrade(&ir),
            ir,
            due: Due::default(),
        };
        Ok((revision, snapshot))
    }

    /// Keep only what a caller has to know of these functions, or of all.
    /// They have been verified.
    fn strip(&mut self, slots: Option<Vec<usize>>, threads: usize) {
        let functions = &mut Arc::make_mut(&mut self.ir).functions;
        let strip = |function: &mut crate::ir::Function| {
            let params = function.params.iter().map(|param| param.local.0 + 1);
            function.locals.truncate(params.max().unwrap_or(0));
            function.locals.shrink_to_fit();
            function.statements = vec![];
        };
        match slots {
            None => functions.for_each_mut(threads, strip),
            Some(slots) => {
                for slot in slots {
                    functions.get_mut(slot).map(strip);
                }
            }
        }
    }
}

#[test]
fn sibling_arguments_exclude_nested_store_local_indices() {
    let mut st = c::new_store();
    let arg = |indices| c::Ty::FnPtr {
        modes: c::List::new(),
        params: c::List::new(),
        ret: Box::new(c::Ty::Tuple {
            elems: c::List::from([c::Ty::Named {
                name: "Family".into(),
                args: [c::Ty::Bool].into(),
                indices,
                evidence: c::Evidence::default(),
            }]),
            proofs: c::List::new(),
        }),
    };
    assert!(store_independent(&arg(c::List::new())));
    assert!(!store_independent(&arg(c::List::from([
        c::terms::mk::nat(&mut st, 1)
    ]))));
}
