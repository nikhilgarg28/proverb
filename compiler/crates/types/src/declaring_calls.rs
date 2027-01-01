//! Calls and written header dependencies of the declaring closure (`macro.fn.tier`).
//!
//! No template here executes a helper during signature collection. It is
//! therefore sufficient to validate the direct and transitive calls before
//! accepting the provisional batch. Consume the call summaries the ordinary
//! checker already made. Follow named signatures in the resolver's use
//! table without rechecking helpers. A trait call can name the trait's
//! method and select a generated body only in its evidence.

use crate::{
    FnId, ImplId, Sigs, codes,
    ty::{FastMap, Kind, Ty, Types},
};
use proverb_resolve::{Def, FileId, ItemKind, Resolved, World};
use proverb_syntax::{Diagnostic, Kind as K, hash::FastSet};
use std::sync::Arc;

/// A declaration provided by a shared template belongs to its *receiver's*
/// package. Its definition may be in a different package. Recover that
/// fact from the call's first type argument, including on a portable hit.
pub(crate) fn first_read(
    world: &World,
    sigs: &Sigs,
    caller: &crate::FnSig,
    tys: &Types<'_>,
    calls: impl Iterator<Item = (u32, FnId, Option<Ty>)>,
) -> Option<u32> {
    let methods = &sigs.declaring_methods;
    if methods.is_empty() {
        return None;
    }
    let package = |file| world.module(world.file(file).module).package;
    calls
        .filter_map(|(node, f, receiver)| {
            if !methods.contains(&f.0) {
                return None;
            }
            let target = if let Some(key) = sigs.generated_fn(f) {
                sigs.generated_source(&key)?.subject
            } else {
                let Kind::Adt(id, _) = tys.kind(receiver?) else {
                    return None;
                };
                id
            };
            let owner = sigs.fns[f.0 as usize].owner;
            (package(world.item(target).file) == package(caller.file)
                && !owner.is_some_and(|id| earlier(sigs, caller, id)))
            .then_some(node)
        })
        .min()
}

fn earlier(sigs: &Sigs, caller: &crate::FnSig, id: ImplId) -> bool {
    let Some(g) = &sigs.generated else {
        return false;
    };
    let Some(stage) = g.stages.get(&id) else {
        return false;
    };
    caller
        .owner
        .and_then(|owner| g.stages.get(&owner))
        .is_some_and(|current| stage < current)
}

fn unavailable(world: &World, sigs: &Sigs, caller: &crate::FnSig, id: ImplId) -> bool {
    let Some(receiver) = sigs
        .generated_impl(id)
        .and_then(|key| sigs.generated_source(&key))
    else {
        return false;
    };
    let package = |f| world.module(world.file(f).module).package;
    // Field and subject requirements are supplied at placement. A helper's own
    // use of the same implementation still needs an independent check.
    package(world.item(receiver.subject).file) == package(caller.file)
        && !earlier(sigs, caller, id)
        && !sigs.required_evidence(caller, id)
}

/// Calls through a bound use a trait's declaration as their callee.
/// Consult the concrete dictionaries too, including nested obligations.
/// The table belongs to this body and may include operator applications.
pub(crate) fn evidence_read(
    world: &World,
    sigs: &Sigs,
    caller: &crate::FnSig,
    implementations: &[crate::ImplId],
    dispatch: &Dispatch,
) -> Option<u32> {
    if !sigs.has_generated_traits() {
        return None;
    }
    implementations.iter().find_map(|&id| {
        unavailable(world,sigs,caller,id)
        .then(|| {
            // A concrete member has a precise source site. Nested evidence
            // can be shared across calls and may have only a body origin.
            dispatch
                .0
                .iter()
                .find_map(|edge| {
                    (sigs.fns[edge.member.0 as usize].trait_owner.is_some()
                        && matches!(edge.arguments.first(), Some(Binding::Concrete(imp, _)) if *imp == id))
                    .then_some(edge.site)
                })
                .unwrap_or(caller.node)
        })
    })
}

/// Walk a reachable function's references, then only the signatures
/// of named declarations. Called function bodies have their own jobs.
/// Report the actual use in its own file. All paths to the same
/// signature then agree on the offending token, even across modules.
fn early_name(resolved: &Resolved, file: FileId, node: u32) -> Option<(FileId, u32, String)> {
    let w = &resolved.world;
    let home = w.module(w.file(file).module).package;
    let mut seen = FastSet::default();
    let mut todo = vec![(file, node, true)];
    while let Some((source, at, root)) = todo.pop() {
        let decl = w.file(source).parsed.tree.node(at);
        let end = if root {
            decl.end_index()
        } else {
            decl.child(K::Block).map_or(decl.end_index(), |b| b.index())
        };
        for u in resolved.files[source.0 as usize].uses.within(at..end) {
            let id = match u.def {
                Def::Item(id) | Def::Variant(id, _) => id,
                _ => continue,
            };
            if !seen.insert(id) {
                continue;
            }
            let item = w.item(id);
            if w.module(item.module).package != home {
                continue;
            }
            if w.file(item.file)
                .expansion
                .as_ref()
                .is_some_and(|e| item.name_span.start >= e.written)
            {
                let owner = decl
                    .child(K::Ident)
                    .map(|name| name.text(&w.file(source).text))
                    .unwrap_or("this declaration");
                return Some((
                    source,
                    u.at,
                    format!("{owner} names {}, which a macro generates", item.name),
                ));
            }
            if matches!(
                item.kind,
                ItemKind::Fn | ItemKind::Struct | ItemKind::Enum | ItemKind::Union | ItemKind::Type
            ) {
                todo.push((item.file, item.node, false));
            }
        }
    }
    None
}

/// An ordinary helper may forward dictionaries. Use bound positions,
/// never type IDs from the caller's private inference store.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Binding {
    Concrete(ImplId, Box<[Binding]>),
    Forward(usize),
    // Scoped only during the walk. Never persisted in a call summary.
    Link(Slot),
    Unknown,
}

#[derive(Clone, PartialEq, Eq)]
struct Edge {
    site: u32,
    member: FnId,
    arguments: Box<[Binding]>,
}

/// A written callee and the evidence expressions supplied by its caller.
/// Forwarded positions refer to that caller, even inside a nested impl.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct Target {
    pub function: FnId,
    arguments: Box<[Binding]>,
}

impl Target {
    fn plain(function: FnId) -> Self {
        Self {
            function,
            arguments: Box::default(),
        }
    }

    pub(crate) fn canonicalize(roots: &mut Vec<Self>) {
        roots.sort_unstable_by(|a, b| {
            (a.function.0, &a.arguments).cmp(&(b.function.0, &b.arguments))
        });
        roots.dedup();
    }
}

fn bindings(
    sigs: &Sigs,
    bounds: &[crate::items::TraitApplication],
    args: &[crate::check::CallImpl],
) -> Box<[Binding]> {
    use crate::check::CallImpl;
    args.iter()
        .map(|arg| match arg {
            CallImpl::Impl { id, nested, .. } => {
                Binding::Concrete(*id, bindings(sigs, bounds, nested))
            }
            CallImpl::Bound(goal) => crate::queries::supplying_bound(sigs, bounds, goal)
                .map_or(Binding::Unknown, Binding::Forward),
            CallImpl::Builtin { .. } => Binding::Unknown,
        })
        .collect()
}

/// A helper can receive Child and request a member of Parent. Use
/// the same transitive witness as typed export. A parent's prerequisites
/// use positions in the child implementation, not in the calling helper.
fn project(
    flow: &mut Flow,
    request: Request,
    sigs: &Sigs,
    member: FnId,
    arg: &Binding,
) -> Option<Binding> {
    let Binding::Concrete(id, supplied) = arg else {
        return None;
    };
    let owner = sigs.fns[member.0 as usize].trait_owner?;
    let imp = &sigs.impls[id.0 as usize];
    if matches!(imp.interface, Some((Def::Item(key), _)) if key == owner) {
        return None;
    }
    let mut store = Types::new(&sigs.interner);
    let mut supers = crate::founded::super_evidence(sigs, &mut store, *id)
        .into_iter()
        .filter(|s| s.interface == owner);
    let evidence = supers.next()?.evidence?;
    if supers.next().is_some() {
        return None;
    }
    let mut projected = bindings(sigs, &imp.bounds, &[evidence]).into_vec().pop()?;
    let slot = |i| Slot::Projected(request, *id, i);
    projected.bind(&slot);
    for (i, arg) in supplied.iter().enumerate() {
        flow.supply(slot(i), arg);
    }
    Some(projected)
}

fn implementation(sigs: &Sigs, member: FnId, arg: &Binding) -> Option<Target> {
    let Binding::Concrete(id, nested) = arg else {
        return None;
    };
    let decl = &sigs.fns[member.0 as usize];
    let owner = decl.trait_owner?;
    let imp = &sigs.impls[id.0 as usize];
    if !matches!(imp.interface, Some((Def::Item(key), _)) if key == owner) {
        return None;
    }
    let &function = imp
        .methods
        .iter()
        .find(|f| sigs.fns[f.0 as usize].name == decl.name)?;
    Some(Target {
        function,
        arguments: nested.clone(),
    })
}

/// Imports and template users retain the declared callee. Only the
/// declaring closure follows selected bodies.
#[derive(Default, Clone, PartialEq, Eq)]
pub(crate) struct Dispatch(Box<[Edge]>);

impl Dispatch {
    pub(crate) fn collect<'a>(
        sigs: &Sigs,
        caller: &crate::FnSig,
        calls: impl Iterator<Item = (u32, FnId, Option<&'a [crate::check::CallImpl]>)>,
    ) -> Self {
        let mut selected = Vec::new();
        for (site, member, evidence) in calls {
            let Some(args) = evidence.filter(|a| !a.is_empty()) else {
                continue;
            };
            let arguments = bindings(sigs, &caller.bounds, args);
            selected.push(Edge {
                site,
                member,
                arguments,
            });
        }
        selected.sort_unstable_by_key(|e| (e.site, e.member.0));
        Self(selected.into_boxed_slice())
    }

    fn arguments(&self, site: u32, member: FnId) -> &[Binding] {
        let Ok(i) = self
            .0
            .binary_search_by_key(&(site, member.0), |e| (e.site, e.member.0))
        else {
            return &[];
        };
        &self.0[i].arguments
    }

    pub(crate) fn resolve(&self, sigs: &Sigs, site: u32, member: FnId) -> Target {
        let args = self.arguments(site, member);
        if let Some((receiver, rest)) = args.split_first()
            && let Some(mut target) = implementation(sigs, member, receiver)
        {
            // The override inherits the impl bounds in place of Self.
            if !rest.is_empty() {
                let mut all = target.arguments.into_vec();
                all.extend_from_slice(rest);
                target.arguments = all.into_boxed_slice();
            }
            return target;
        }
        Target {
            function: member,
            arguments: args.into(),
        }
    }
}

#[derive(Clone, Copy, Hash, PartialEq, Eq, PartialOrd, Ord)]
enum Slot {
    Function(usize, usize),
    Projected(Request, ImplId, usize),
}

#[derive(Clone, Copy, Hash, PartialEq, Eq, PartialOrd, Ord)]
struct Request {
    frame: usize,
    site: u32,
    member: u32,
}

impl Binding {
    fn bind(&mut self, slot: &impl Fn(usize) -> Slot) {
        match self {
            Self::Forward(i) => *self = Self::Link(slot(*i)),
            Self::Concrete(_, args) => {
                for arg in args {
                    arg.bind(slot);
                }
            }
            Self::Link(_) | Self::Unknown => {}
        }
    }

    fn linked(&self) -> bool {
        match self {
            Self::Link(_) => true,
            Self::Concrete(_, args) => args.iter().any(Self::linked),
            _ => false,
        }
    }
}

/// Propagate member requests backwards to the call sites supplying a
/// bound. A dictionary is only inspected if the helper uses its member.
/// Each slot sees a finite set of written evidence subtrees, even when
/// recursive calls wrap their input in a fresh implementation.
#[derive(Default)]
struct Flow {
    frames: Vec<(FnId, Option<usize>)>,
    contexts: FastSet<Target>,
    sources: FastMap<Slot, FastSet<Binding>>,
    requests: FastMap<Slot, FastSet<Request>>,
    projected_reads: FastMap<FnId, u32>,
    pending: Vec<(Binding, Request)>,
}

impl Flow {
    // Intern the whole tuple before publishing any of its positions.
    // A closed call can share a frame across unrelated callers. Links to
    // caller slots preserve context through forwarding and nested impls.
    fn enter(&mut self, parent: Option<usize>, mut target: Target) -> Option<usize> {
        // Only a closed frame has immutable suppliers. Canonicalize
        // a whole forwarded argument so diamonds rejoin. Never inline
        // inside an impl tree: recursive wrappers must stay symbolic.
        for arg in &mut target.arguments {
            if let Binding::Link(slot @ Slot::Function(frame, _)) = *arg
                && self.frames[frame].1.is_none()
                && let Some(value) = self.sources.get(&slot).and_then(|set| set.iter().next())
            {
                *arg = value.clone();
            }
        }
        if self.contexts.contains(&target) {
            return None;
        }
        let parent = parent.filter(|_| target.arguments.iter().any(Binding::linked));
        let mut ancestor = parent;
        while let Some(frame) = ancestor {
            let (function, up) = self.frames[frame];
            // Never add a second supplier to a closed frame.
            if up.is_some() && function == target.function {
                // Widen only a recursive back edge. Its new suppliers
                // wake existing demands without growing a call string.
                for (i, arg) in target.arguments.iter().enumerate() {
                    self.supply(Slot::Function(frame, i), arg);
                }
                return None;
            }
            ancestor = up;
        }
        let frame = self.frames.len();
        self.frames.push((target.function, parent));
        for (i, arg) in target.arguments.iter().enumerate() {
            self.supply(Slot::Function(frame, i), arg);
        }
        self.contexts.insert(target);
        Some(frame)
    }

    fn supply(&mut self, slot: Slot, arg: &Binding) {
        if self.sources.entry(slot).or_default().insert(arg.clone())
            && let Some(requests) = self.requests.get(&slot)
        {
            self.pending
                .extend(requests.iter().map(|&r| (arg.clone(), r)));
        }
    }

    fn request(&mut self, slot: Slot, request: Request) {
        if self.requests.entry(slot).or_default().insert(request)
            && let Some(sources) = self.sources.get(&slot)
        {
            self.pending
                .extend(sources.iter().map(|arg| (arg.clone(), request)));
        }
    }

    fn next(
        &mut self,
        world: &World,
        sigs: &Sigs,
        index: &Index,
    ) -> Option<(Option<usize>, Target)> {
        while let Some((arg, request)) = self.pending.pop() {
            let Request {
                frame,
                site,
                member,
            } = request;
            let caller = self.frames[frame].0;
            let member = FnId(member);
            let projected = project(self, request, sigs, member, &arg);
            if let Some(Binding::Concrete(id, _)) = &projected
                && unavailable(world, sigs, &sigs.fns[caller.0 as usize], *id)
            {
                self.projected_reads
                    .entry(caller)
                    .and_modify(|old| *old = (*old).min(site))
                    .or_insert(site);
                continue;
            }
            let arg = projected.unwrap_or(arg);
            if let Binding::Link(slot) = arg {
                self.request(slot, request);
                continue;
            }
            let mut target = implementation(sigs, member, &arg).unwrap_or_else(|| Target {
                function: member,
                arguments: Box::new([arg]),
            });
            // Receiver requirements already carry their original scope.
            // Only method arguments belong to the requesting frame.
            if let Some(dispatch) = index.dispatch.get(&caller)
                && let Some((_, rest)) = dispatch.arguments(site, member).split_first()
                && !rest.is_empty()
            {
                let mut all = target.arguments.into_vec();
                for mut arg in rest.iter().cloned() {
                    arg.bind(&|i| Slot::Function(frame, i));
                    all.push(arg);
                }
                target.arguments = all.into_boxed_slice();
            }
            return Some((Some(frame), target));
        }
        None
    }
}

#[derive(Default, Clone)]
pub(crate) struct Closure(Option<Arc<Index>>);

#[derive(Default, Clone)]
struct Index {
    reads: FastMap<FnId, u32>,
    dispatch: FastMap<FnId, Dispatch>,
    reached: FastSet<FnId>,
    // An edited helper can read a different struct without changing calls.
    names: bool,
}

impl Closure {
    pub(crate) fn record(&mut self, f: FnId, at: Option<u32>, dispatch: Dispatch) {
        if !dispatch.0.is_empty() {
            Arc::make_mut(self.0.get_or_insert_with(Default::default))
                .dispatch
                .insert(f, dispatch);
        }
        if let Some(node) = at {
            Arc::make_mut(self.0.get_or_insert_with(Default::default))
                .reads
                .insert(f, node);
        }
    }

    /// An unrelated body edit leaves both the index and closure alone.
    /// A changed callee list can make a previously legal reader reachable.
    pub(crate) fn revise(
        &mut self,
        f: FnId,
        at: Option<u32>,
        dispatch: Dispatch,
        old: &[(u32, FnId)],
        new: &[(u32, FnId)],
    ) -> bool {
        let Some(data) = &mut self.0 else {
            return false;
        };
        let changed = data.reads.get(&f).copied() != at
            || data
                .dispatch
                .get(&f)
                .map_or(!dispatch.0.is_empty(), |prior| *prior != dispatch);
        if changed {
            let state = Arc::make_mut(data);
            if dispatch.0.is_empty() {
                state.dispatch.remove(&f);
            } else {
                state.dispatch.insert(f, dispatch);
            }
            if let Some(node) = at {
                state.reads.insert(f, node);
            } else {
                state.reads.remove(&f);
            }
        }
        data.reached.contains(&f)
            && (data.names || changed || old.iter().map(|c| c.1).ne(new.iter().map(|c| c.1)))
    }

    pub(crate) fn check<'a>(
        &mut self,
        resolved: &Resolved,
        sigs: &Sigs,
        calls: impl Fn(usize) -> &'a [(u32, FnId)],
    ) -> Vec<(FnId, FileId, Diagnostic)> {
        if sigs.declaring_methods.is_empty() && sigs.declaring_helpers().is_empty() {
            return Vec::new();
        }
        let data = Arc::make_mut(self.0.get_or_insert_with(Default::default));
        data.reached.clear();
        let world = &resolved.world;
        data.names = world.files.iter().any(|f| f.expansion.is_some());
        let package = |file| world.module(world.file(file).module).package;
        let mut flow = Flow::default();
        let mut todo = sigs
            .declaring_methods
            .clone()
            .map(FnId)
            .map(Target::plain)
            .chain(sigs.declaring_helpers().iter().cloned())
            .map(|target| (None, target))
            .collect::<Vec<_>>();
        let mut bad = Vec::new();
        while let Some((source, target)) = todo.pop().or_else(|| flow.next(world, sigs, data)) {
            let f = target.function;
            let i = f.0 as usize;
            let file = sigs.fns[i].file;
            if let Some(parent) = source {
                let from = flow.frames[parent].0;
                if sigs.declaring_methods.contains(&f.0)
                    || world.beside_std(file)
                    || package(file) != package(sigs.fns[from.0 as usize].file)
                {
                    continue;
                }
            }
            let Some(frame) = flow.enter(source, target) else {
                continue;
            };
            if data.reached.insert(f)
                && data.names
                && let Some((file, at, reason)) = early_name(resolved, file, sigs.fns[i].node)
            {
                let span = world.file(file).parsed.tree.node(at).span();
                bad.push((
                    f,
                    file,
                    Diagnostic::new(
                        codes::MACRO_STAGE,
                        "a declaring macro depends on a generated name in this package",
                        span,
                        reason,
                    )
                    .help("use a written signature independent of generated declarations"),
                ));
            }
            let dispatch = data.dispatch.get(&f);
            for &(site, member) in calls(i) {
                let mut next = dispatch
                    .map_or_else(|| Target::plain(member), |d| d.resolve(sigs, site, member));
                for arg in &mut next.arguments {
                    arg.bind(&|i| Slot::Function(frame, i));
                }
                if next.function == member
                    && sigs.fns[member.0 as usize].trait_owner.is_some()
                    && let Some(Binding::Link(slot)) = next.arguments.first()
                {
                    flow.request(
                        *slot,
                        Request {
                            frame,
                            site,
                            member: member.0,
                        },
                    );
                } else {
                    todo.push((Some(frame), next));
                }
            }
        }
        for (&f, &site) in &data.reads {
            if data.reached.contains(&f) {
                flow.projected_reads.entry(f).or_insert(site);
            }
        }
        let mut reads: Vec<_> = flow.projected_reads.into_iter().collect();
        reads.sort_unstable_by_key(|(f, _)| f.0);
        for (f, at) in reads {
            let file = sigs.fns[f.0 as usize].file;
            let span = world.file(file).parsed.tree.node(at).span();
            bad.push((f, file, Diagnostic::new(codes::MACRO_STAGE,
                    "a declaring macro depends on a generated method in this package", span,
                    "this method is unavailable until generated declarations are merged")
                    .help("use a function written in this package or an implementation supplied by a dependency")));
        }
        bad
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn call(function: u32, arg: Binding) -> Target {
        Target {
            function: FnId(function),
            arguments: Box::new([arg]),
        }
    }

    #[test]
    fn forwarding_diamonds_share_the_same_evidence() {
        let mut flow = Flow::default();
        let mut frame = flow
            .enter(None, call(0, Binding::Concrete(ImplId(0), Box::default())))
            .unwrap();
        for n in 0..20 {
            let arg = Binding::Link(Slot::Function(frame, 0));
            let left = flow
                .enter(Some(frame), call(3 * n + 1, arg.clone()))
                .unwrap();
            let right = flow.enter(Some(frame), call(3 * n + 2, arg)).unwrap();
            let join = |via| call(3 * n + 3, Binding::Link(Slot::Function(via, 0)));
            frame = flow.enter(Some(left), join(left)).unwrap();
            assert!(flow.enter(Some(right), join(right)).is_none());
        }
        assert_eq!(flow.frames.len(), 61);
    }

    #[test]
    fn recursive_wrapping_preserves_the_closed_entry() {
        let mut flow = Flow::default();
        let closed = flow
            .enter(None, call(0, Binding::Concrete(ImplId(0), Box::default())))
            .unwrap();
        let wrap = |frame| {
            call(
                0,
                Binding::Concrete(
                    ImplId(1),
                    Box::new([Binding::Link(Slot::Function(frame, 0))]),
                ),
            )
        };
        let open = flow.enter(Some(closed), wrap(closed)).unwrap();
        assert!(flow.enter(Some(open), wrap(open)).is_none());
        assert_eq!(flow.sources[&Slot::Function(closed, 0)].len(), 1);
        assert_eq!(flow.sources[&Slot::Function(open, 0)].len(), 2);
    }
}
