//! Type checking of runtime code: what type each expression has, and
//! whether the program uses each value as its type allows.
//!
//! The input is what name resolution made. Signatures are read first, once,
//! and are then only read: no body's check depends on another's, so bodies
//! are checked in parallel. What this stage does and leaves to later
//! stages is written out in `TYPES.md`.

mod associated;
mod births;
mod check;
pub mod codes;
mod coherence;
mod constants;
mod count;
mod defaults;
mod exposure;
mod finite;
mod foreign;
mod founded;
mod growth;
pub mod identity;
mod image;
pub mod items;
pub mod keys;
pub mod logical_access;
mod members;
mod projection;
mod queries;
pub mod record;
mod recursive;
pub mod replay;
mod specs;
pub use specs::closure_restatement;
pub mod ty;
pub mod typed_out;

pub use check::{Body, BodyCall, BodyLocal, BodyOpened, BuiltinOp};
pub use image::LibrarySignatures;
pub use items::{
    AdtKind, AdtSig, AssociatedSig, FnId, FnSig, Generic, GenericKind, ImplId, ImplSig, Mode, Sigs,
};
pub use queries::ScopeEntry;
pub use queries::unsupported_supertrait;
pub use ty::{HIDDEN_COPY, HIDDEN_LINEAR, HIDDEN_LOGICAL, IntTy, Kind, List, Std, Ty, View};

use crate::ty::{FastMap, Store};
use items::Reader;
use proverb_resolve::{FileId, ItemId, Resolved};
use proverb_syntax::{Diagnostic, Kind as K, Span};
use replay::BodyKeys;

/// What type checking found in one file.
#[derive(Default)]
pub struct FileTypes {
    /// the file's type errors, in the order of the text
    pub diags: Vec<Diagnostic>,
    /// each local of a checked body, with where it is declared and its
    /// type as found; kept only by `check_with_locals`
    pub locals: Vec<(Span, String, String)>,
}

pub struct Checked {
    /// one per file of the resolved world
    pub files: Vec<FileTypes>,
    /// the signatures every body was checked against
    pub sigs: Sigs,
    /// one per function of `sigs`: the types found in its body, if they
    /// were kept and it has a body that was checked. Empty when the
    /// workers exported function trees directly.
    pub bodies: Vec<Option<Body>>,
    /// Client declaration trees already exported by the workers. Retain
    /// their order and defer reporting any export failure until after all
    /// type and declaration diagnostics.
    exported: Option<Vec<typed_out::SharedExport>>,
    exported_functions: usize,
    reused_exports: usize,
    /// Export workers drop their type maps. Keep the same call sites used
    /// for trait-import warnings for the later foreign declaration check.
    exported_calls: Option<Vec<Vec<(u32, FnId)>>>,
    /// one per function of `sigs`: for a function whose body is not checked
    /// as runtime code, the types found in its signature's logical code,
    /// if they were kept and it has any. Empty on direct export.
    pub logical: Vec<Option<Body>>,
    /// one per implementation of `sigs`, one per associated type of it:
    /// the types found in the logical code of its value, if they were kept
    /// and it has any (`type Bound<p: Prop> = @p;`)
    pub associated: Vec<Vec<Option<Body>>>,
    /// for each struct whose field types hold logical code, and each static
    /// whose type does, the types found in it (`small: @(n < 100)`), if they
    /// were kept
    pub written_types: FastMap<ItemId, Body>,
    /// for each implementation whose header holds logical code, the types
    /// found in it (`for Grant<T, a, {full()}>`), if they were kept
    pub impl_headers: FastMap<usize, Body>,
    /// Present for bodies checked with source artifact reuse.
    pub revisions: Vec<Option<replay::Revision>>,
    /// The identities stored results are filed under, when checked with
    /// source artifact reuse.
    pub identities: Option<std::sync::Arc<identity::Identities>>,
    /// What the stages after type checking key their results by, when
    /// checked with source artifact reuse (RFC 0056).
    pub incremental: Option<Incremental>,
}

/// The revisions of this build and, for each function, the keys its typed
/// body's stored entry recorded.
pub struct Incremental {
    revisions: replay::Revisions,
    layouts: replay::Revision,
    impl_equalities: bool,
    body_keys: Vec<Option<BodyKeys>>,
    /// each function's content hash, where its body was checked
    contents: Vec<Option<replay::Revision>>,
}

impl Checked {
    /// Function trees handed off by the checking workers for this revision.
    pub fn exported_functions(&self) -> usize {
        self.exported_functions
    }

    /// Subset of exported functions restored from this live session.
    pub fn reused_exports(&self) -> usize {
        self.reused_exports
    }

    /// The current revisions of recorded dependencies, for a later stage
    /// (RFC 0056); none without source artifact reuse.
    pub fn current<'a>(&'a self, resolved: &'a Resolved) -> Option<keys::Current<'a>> {
        let incremental = self.incremental.as_ref()?;
        Some(keys::Current::new(
            resolved,
            &incremental.revisions,
            &self.sigs,
            incremental.layouts,
            incremental.impl_equalities,
        ))
    }

    /// The content hash of function `id`'s text, if its body was checked
    /// with source artifact reuse.
    pub fn content(&self, id: FnId) -> Option<replay::Revision> {
        *self.incremental.as_ref()?.contents.get(id.0 as usize)?
    }

    /// The keys function `id`'s typed body was stored under, if it was.
    pub fn body_keys(&self, id: FnId) -> Option<&[keys::Key]> {
        self.incremental
            .as_ref()?
            .body_keys
            .get(id.0 as usize)?
            .as_ref()
            .map(BodyKeys::keys)
    }
}

/// Check the bodies of every function of the packages on `threads` threads
/// (0: as many as the machine has).
pub fn check(resolved: &Resolved, threads: usize) -> Checked {
    run(
        resolved,
        threads,
        false,
        proverb_target::Target::host(),
        None,
        Bodies::All,
        None,
    )
    .0
}

/// `check`, keeping the type found for each expression and local: for
/// `Checked::dump` and for elaboration.
pub fn check_with_locals(resolved: &Resolved, threads: usize) -> Checked {
    run(
        resolved,
        threads,
        true,
        proverb_target::Target::host(),
        None,
        Bodies::All,
        None,
    )
    .0
}

/// Check with explicit target assumptions; the result retains them for elaboration.
pub fn check_for_target(
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
) -> Checked {
    run(resolved, threads, locals, target, None, Bodies::All, None).0
}

/// `check_for_target`, leaving the bodies of the standard library's
/// functions, implementations and structs unchecked when it is loaded beside
/// other packages: their signatures are read as usual, and no body's check
/// depends on another's, so what is found in the other packages is the
/// same. For callers that read nothing of the standard library's bodies.
pub fn check_beside_checked_std(
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
) -> Checked {
    run(
        resolved,
        threads,
        locals,
        target,
        None,
        Bodies::Client,
        None,
    )
    .0
}

/// What type checking finds of the standard library alone, to start each
/// program from: its declarations' identities and merged signatures. The
/// library is loaded first, so they are a prefix of every program's.
pub struct TypesPrefix {
    end: DeclStart,
    identities: std::sync::Arc<identity::Identities>,
    merged: items::Merged,
    /// what the reporting passes over every declaration find of the
    /// library (`reports`)
    reports: Vec<(FileId, Diagnostic)>,
}

/// Both resolution and signature merging append to the library tables.
/// Skip those rows without visiting each library declaration to schedule
/// a client. The indices in each job still address the combined tables.
#[derive(Default, Clone, Copy)]
struct DeclStart {
    items: usize,
    impls: usize,
    fns: usize,
}

impl TypesPrefix {
    pub fn new(std: &proverb_resolve::StdPrefix, threads: usize) -> TypesPrefix {
        let resolved = std.resolved();
        let mut sigs = items::collect(resolved, threads);
        sigs.target = std.target();
        let identities = sigs.identities.clone();
        let reader = Reader::new(resolved);
        derive(&reader, &mut sigs);
        let foreign = foreign::Values::new(&sigs);
        let reports = reports(&reader, &sigs, &foreign);
        TypesPrefix {
            end: DeclStart {
                items: resolved.world.items.len(),
                impls: sigs.impls.len(),
                fns: sigs.fns.len(),
            },
            identities,
            merged: items::Merged::done(sigs, resolved),
            reports,
        }
    }
}

/// `check_beside_checked_std` for a program resolved after `std`'s prefix
/// (`proverb_resolve::resolve_beside`): the library's identities and
/// signatures are not found again.
pub fn check_beside_prefix(
    prefix: &TypesPrefix,
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
) -> Checked {
    run(
        resolved,
        threads,
        locals,
        target,
        None,
        Bodies::Client,
        Some(prefix),
    )
    .0
}

/// `check_for_target` for a program resolved after `std`'s prefix: the
/// library's bodies are checked too, for the stages that lower some of
/// them from source; its identities and signatures are not found again.
pub fn check_with_prefix(
    prefix: &TypesPrefix,
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
) -> Checked {
    run(
        resolved,
        threads,
        locals,
        target,
        None,
        Bodies::All,
        Some(prefix),
    )
    .0
}

/// Coordinates for handing off a worker product within one export only.
/// Jobs publish at most once. Reading occupied slots in order matches
/// successful tree export, even if some jobs produce no tree. Only `key`
/// is meaningful across revisions.
#[derive(Clone)]
pub struct ExportSlot<'a> {
    calls: &'a [(u32, FnId)],
    client_key: &'a (dyn Fn(FnId) -> Option<identity::Identity> + Sync),
    /// Available for resident bodies. Use only to schedule provisional work.
    pub inputs: Option<replay::BodyInputs>,
    /// Present only on a function tree. Valid for this export alone.
    pub signature: Option<typed_out::SignatureEnd>,
    pub key: identity::Identity,
    pub index: usize,
    pub capacity: usize,
}

impl ExportSlot<'_> {
    /// Direct client call sites recorded during typing, including repeats.
    /// Scheduling hints only. These do not describe all semantic dependencies.
    pub fn callees(&self) -> impl Iterator<Item = identity::Identity> + '_ {
        self.calls
            .iter()
            .filter_map(|&(_, id)| (self.client_key)(id))
    }
}

/// A subscriber to this revision's declaration trees. The callback runs on
/// the producing worker or on the dispatcher for a validated resident hit.
/// It may request another item, but must return without waiting for it.
/// All outputs are provisional until validation
/// of the complete target, including non-function jobs and Core checking.
#[derive(Clone, Copy)]
pub struct ExportRequests<'a> {
    /// Worker handoff is independent of scheduling. A live build with no
    /// launch roots keeps the ordinary pass and pays no queue cost.
    pub priorities: Option<&'a proverb_work::Requests>,
    /// Register interests after identities are known, before body dispatch.
    pub indexed: Option<&'a (dyn Fn(&identity::Identities) + Sync)>,
    pub ready: &'a (dyn Fn(ExportSlot<'_>, &proverb_typed::TypedDecl) + Sync),
}

/// Check and export client declarations, replaying validated resident hits.
/// An implementation owns its associated type values, but each method is a separate job.
/// The library supplies its own bodies.
/// Consume this result with [`typed_out::into_trees`].
pub fn check_for_export(
    prefix: &TypesPrefix,
    resolved: &Resolved,
    threads: usize,
    target: proverb_target::Target,
    cache: Option<(&dyn replay::SourceCache, bool)>,
) -> (Checked, SourceReuse) {
    run(
        resolved,
        threads,
        true,
        target,
        cache,
        Bodies::Export(None),
        Some(prefix),
    )
}

impl ExportRequests<'_> {
    /// Check with the same inputs and ordered result as `check_for_export`.
    /// Requests affect only the scheduling of the current revision.
    pub fn check(
        self,
        prefix: &TypesPrefix,
        resolved: &Resolved,
        threads: usize,
        target: proverb_target::Target,
        cache: Option<(&dyn replay::SourceCache, bool)>,
    ) -> (Checked, SourceReuse) {
        run(
            resolved,
            threads,
            true,
            target,
            cache,
            Bodies::Export(Some(self)),
            Some(prefix),
        )
    }
}

/// Reuse clean declaration shards and body checks. Diagnostics are always
/// computed for dirty items using their current source locations. With a
/// `prefix`, the program was resolved after it, and the library's
/// signatures are not collected again.
pub fn check_with_cache(
    resolved: &Resolved,
    threads: usize,
    target: proverb_target::Target,
    cache: &dyn replay::SourceCache,
    verify: bool,
    prefix: Option<&TypesPrefix>,
) -> (Checked, SourceReuse) {
    run(
        resolved,
        threads,
        true,
        target,
        Some((cache, verify)),
        Bodies::All,
        prefix,
    )
}

#[derive(Default)]
pub struct SourceReuse {
    pub resident: Option<replay::ResidentBodies>,
    pub signatures: replay::Reuse,
    pub bodies: replay::Reuse,
    /// With verification (`--verify-incremental`, RFC 0056): each function
    /// whose reused body differs from the one computed afresh.
    pub differs: Vec<FnId>,
    /// With verification: each file whose reused signatures differ from
    /// those collected afresh.
    pub signatures_differ: Vec<FileId>,
}

/// Recover a single body omitted by prefix checking for a provisional
/// source transformation. The expanded program still requires a full check.
pub fn provisional_body(resolved: &Resolved, checked: &Checked, id: FnId) -> Option<Body> {
    let foreign = foreign::Values::new(&checked.sigs);
    let cx = body_context(Reader::new(resolved), &checked.sigs, &foreign, true);
    check::check_fn(&cx, id).body
}

fn body_context<'r>(
    reader: Reader<'r>,
    sigs: &'r Sigs,
    foreign: &'r foreign::Values<'r>,
    locals: bool,
) -> check::Cx<'r> {
    let world = &reader.resolved().world;
    check::Cx {
        shared_reference: world.lang_item("ref"),
        mutable_reference: world.lang_item("ref_mut"),
        foreign,
        reader,
        sigs,
        locals,
        impl_equalities: sigs.impls.iter().any(|i| !i.equalities.is_empty()),
    }
}

#[derive(Clone, Copy)]
enum Bodies<'a> {
    All,
    Client,
    Export(Option<ExportRequests<'a>>),
}

fn run(
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
    cache: Option<(&dyn replay::SourceCache, bool)>,
    plan: Bodies<'_>,
    prefix: Option<&TypesPrefix>,
) -> (Checked, SourceReuse) {
    // whether a body is left unchecked: one of the standard library's,
    // when the caller reads none of them
    let stream = match plan {
        Bodies::Export(stream) => stream,
        _ => None,
    };
    let export = matches!(plan, Bodies::Export(_));
    let skipped = |file: FileId| !matches!(plan, Bodies::All) && resolved.world.beside_std(file);
    let verify = cache.is_some_and(|(_, verify)| verify);
    let cache = cache.map(|(cache, _)| cache);
    // every declaration's identity: what stored results are filed under
    // and what keeps the names of nested functions and implementations
    // apart (RFC 0056)
    let identities = std::sync::Arc::new(match prefix {
        Some(p) => {
            let mut identities = (*p.identities).clone();
            identities.extend(&resolved.world);
            identities
        }
        None => identity::Identities::new(&resolved.world),
    });
    if let Some(indexed) = stream.and_then(|s| s.indexed) {
        indexed(&identities);
    }
    let table = cache.map(|_| replay::Revisions::new(resolved, target, identities.clone()));
    let incremental = cache.zip(table.as_ref());
    let prior = cache.and_then(|c| c.resident());
    let mut resident = prior.map(|_| replay::ResidentBodies::default());
    let (mut sigs, signatures, signatures_differ) = items::collect_with_cache(
        resolved,
        identities.clone(),
        threads,
        incremental,
        verify,
        prefix.map(|p| &p.merged),
        resident.as_mut(),
    );
    sigs.target = target;
    let reader = Reader::new(resolved);
    derive(&reader, &mut sigs);
    let foreign = foreign::Values::new(&sigs);
    let cx = body_context(reader, &sigs, &foreign, locals);
    let layouts = keys::layouts(&identities, &resolved.world, &foreign);
    let current = incremental.map(|(_, revisions)| {
        keys::Current::new(resolved, revisions, &sigs, layouts, cx.impl_equalities)
    });
    // These all read the same sealed signatures. Do not start three
    // separate worker pools or dispatch bodies supplied by the prefix.
    // Export jobs are sorted by construction. The two remaining variants
    // only occur in batch mode, which never does a reverse lookup.
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    enum Job {
        Header(typed_out::Header),
        Function(usize),
        Associated(usize, usize),
        Types(ItemId),
        ImplHeader(usize),
    }
    let start = prefix
        .filter(|_| !matches!(plan, Bodies::All) && resolved.world.client_package().is_some())
        .map_or_else(DeclStart::default, |p| p.end);
    let mut jobs = Vec::new();
    if export {
        // Publication follows the same order as batch export, regardless
        // of which declaration a subscriber asks for first.
        jobs.extend(
            typed_out::headers(resolved, &sigs, start, |file| !skipped(file))
                .into_iter()
                .map(Job::Header),
        );
    }
    for (i, f) in sigs.fns.iter().enumerate().skip(start.fns) {
        if !skipped(f.file) {
            jobs.push(Job::Function(i));
        }
    }
    if !export {
        for (i, bound) in sigs.impls.iter().enumerate().skip(start.impls) {
            if !skipped(bound.file) {
                jobs.extend((0..bound.associated.len()).map(|k| Job::Associated(i, k)));
                jobs.push(Job::ImplHeader(i));
            }
        }
        let mut items: Vec<ItemId> = sigs
            .adts
            .iter()
            .map(|(&id, _)| id)
            .chain(sigs.values.iter().map(|(&id, _)| id))
            .filter(|&id| !skipped(resolved.world.item(id).file))
            .chain(
                sigs.props
                    .iter()
                    .filter(|&(&id, p)| p.arms.is_some() && !skipped(resolved.world.item(id).file))
                    .map(|(&id, _)| id),
            )
            .collect();
        items.sort_by_key(|id| id.0);
        jobs.extend(items.into_iter().map(Job::Types));
    }
    let route = |index: usize| {
        let (file, node) = match jobs[index] {
            Job::Function(i) => (sigs.fns[i].file, sigs.fns[i].node),
            Job::Header(h) => h.source(resolved, &sigs),
            Job::Associated(i, _) | Job::ImplHeader(i) => (sigs.impls[i].file, sigs.impls[i].node),
            Job::Types(id) => {
                return identities
                    .item_identity(id)
                    .unwrap_or_else(|| identities.file(resolved.world.item(id).file));
            }
        };
        identities
            .of(file, node)
            .unwrap_or_else(|| identities.file(file))
    };
    let client_key = |id: FnId| {
        let i = id.0 as usize;
        if i < start.fns {
            return None;
        }
        let f = &sigs.fns[i];
        if skipped(f.file) {
            return None;
        }
        identities.of(f.file, f.node)
    };
    let notify = |index,
                  tree: &Option<
        Result<std::sync::Arc<proverb_typed::TypedDecl>, typed_out::Unsupported>,
    >,
                  signature,
                  used: Option<&replay::BodyKeys>,
                  calls: &[(u32, FnId)]| {
        if let (Some(stream), Some(Ok(tree))) = (stream, tree) {
            (stream.ready)(
                ExportSlot {
                    calls,
                    client_key: &client_key,
                    inputs: used.and_then(replay::BodyInputs::of),
                    signature,
                    key: route(index),
                    index,
                    capacity: jobs.len(),
                },
                tree,
            );
        }
    };
    let mut files: Vec<FileTypes> = resolved
        .world
        .files
        .iter()
        .map(|_| FileTypes::default())
        .collect();
    for (file, d) in &sigs.diags {
        files[file.0 as usize].diags.push(d.clone());
    }
    // the prefix's, found once
    let found = prefix.map_or(&[][..], |p| &p.reports);
    for (file, d) in reports(&cx.reader, &sigs, &foreign)
        .into_iter()
        .chain(found.iter().cloned())
    {
        files[file.0 as usize].diags.push(d);
    }
    // Body checking recovers from invalid signatures for diagnostics.
    // Export relies on their invariants, so do not attempt it in that case.
    let has_errors =
        |files: &[FileTypes]| files.iter().flat_map(|f| &f.diags).any(|d| !d.is_warning());
    let emit = export && !has_errors(&files);
    let namespace = prior
        .filter(|_| emit)
        .and(table.as_ref())
        .map(|table| table.export_namespace(resolved, &sigs));
    let previous = prior.filter(|p| namespace.is_some() && p.namespace == namespace);
    // Only a fully validated live export avoids the worker. Portable
    // decoding, storage and differential checks stay off the dispatcher.
    let live_export = |i: usize| previous?.live_export(resolved, &sigs.fns[i], current.as_ref()?);
    let replay_export = |index: usize| {
        let Job::Function(i) = jobs[index] else {
            return None;
        };
        if verify {
            return None;
        }
        let old = live_export(i)?;
        let entry = &old.entry;
        let content = entry.content;
        let used = Some(BodyKeys::Resident(entry.clone(), true));
        let tree = Some(Ok(old.tree.clone()));
        let summary = old.summary();
        notify(index, &tree, Some(old.end), used.as_ref(), &summary.callees);
        Some((
            summary,
            Some((content, Outcome::Reused)),
            used,
            Some(content),
            tree,
            Some((old.clone(), true)),
        ))
    };
    let work = |index: usize| {
        let i = match jobs[index] {
            Job::Header(header) => {
                let mut result = check::FnResult::default();
                let mut associated = Vec::new();
                match header {
                    typed_out::Header::Adt(id)
                    | typed_out::Header::Static(id)
                    | typed_out::Header::Prop(id) => result = check::check_written_types(&cx, id),
                    typed_out::Header::Impl(i) => {
                        result = check::check_impl_header(&cx, ImplId(i as u32));
                        for k in 0..sigs.impls[i].associated.len() {
                            let r = check::check_associated(&cx, ImplId(i as u32), k);
                            result.diags.extend(r.diags);
                            associated.push(r.logical);
                        }
                    }
                    _ => {}
                }
                let tree = (emit && result.diags.iter().all(|(_, d)| d.is_warning())).then(|| {
                    header
                        .emit(resolved, &sigs, result.logical.as_ref(), &associated)
                        .map(std::sync::Arc::new)
                });
                result.logical = None;
                drop(associated);
                notify(index, &tree, None, None, &[]);
                return (result, None, None, None, tree, None);
            }
            Job::Function(i) => i,
            Job::Associated(i, k) => {
                return (
                    check::check_associated(&cx, ImplId(i as u32), k),
                    None,
                    None,
                    None,
                    None,
                    None,
                );
            }
            Job::Types(id) => {
                return (
                    check::check_written_types(&cx, id),
                    None,
                    None,
                    None,
                    None,
                    None,
                );
            }
            Job::ImplHeader(i) => {
                return (
                    check::check_impl_header(&cx, ImplId(i as u32)),
                    None,
                    None,
                    None,
                    None,
                    None,
                );
            }
        };
        // the keys of the stored entry this body was reused from or added
        // as, for the stages after it (RFC 0056)
        let retained = if verify { live_export(i) } else { None };
        let mut used = None;
        let mut text: Option<replay::Revision> = None;
        let mut body = || {
            let id = FnId(i as u32);
            let Some((cache, revisions)) = incremental else {
                return (check::check_fn(&cx, id), None);
            };
            let signature = &sigs.fns[i];
            let file = resolved.world.file(signature.file);
            let decl = file.parsed.tree.node(signature.node);
            let Some(block) = decl.child(proverb_syntax::Kind::Block) else {
                return (check::check_fn(&cx, id), None);
            };
            let content = revisions.content(resolved, signature.file, decl);
            text = Some(content);
            // the key of the stages still keyed by numbering
            // what the stages after this one find the body by
            let key = content;
            let archive = revisions.identities.file(signature.file);
            let slot = revisions.identities.of(signature.file, signature.node);
            let check_recorded = || {
                record::scoped(|| {
                    record::record(record::Dep::Std);
                    check::check_fn(&cx, id)
                })
            };
            let (Some(slot), Some(current)) = (slot, current.as_ref()) else {
                return (check::check_fn(&cx, id), None);
            };
            let decode = |wire: &[u8]| {
                let result = replay::decode_body(
                    &sigs,
                    &resolved.world,
                    &revisions.identities,
                    current,
                    signature.file,
                    decl,
                    wire,
                )?;
                // A body for the other role cannot supply this declaration.
                let logical = signature.logic || check::elided(block);
                (result.logical.is_some() == logical).then_some(result)
            };
            let record = |keys, revision, wire: std::borrow::Cow<'_, [u8]>| {
                if prior.is_some() {
                    BodyKeys::Resident(
                        std::sync::Arc::new(replay::Candidate {
                            archive,
                            slot,
                            content,
                            keys,
                            revision,
                            wire: wire.into_owned(),
                        }),
                        false,
                    )
                } else {
                    BodyKeys::Owned(keys)
                }
            };
            // Try the last validated read set before consulting the directory
            // of historical read sets. Only a matching live export can skip
            // remapping, under the complete numbered namespace.
            let mut lists: Vec<Vec<keys::Key>> = Vec::new();
            let hit = prior
                .and_then(|p| p.lookup(archive, slot, content, current))
                .and_then(|entry| {
                    let body = decode(&entry.wire)?;
                    Some((body, BodyKeys::Resident(entry.clone(), true)))
                })
                .or_else(|| {
                    lists = cache
                        .read("typed-body", archive, slot, replay::lists_at(content))
                        .and_then(|wire| postcard::from_bytes(&wire).ok())
                        .unwrap_or_default();
                    lists.iter().find_map(|list| {
                        let revision = current.list(list)?;
                        let wire = cache.read(
                            "typed-body",
                            archive,
                            slot,
                            replay::entry_at(content, revision),
                        )?;
                        let body = decode(&wire)?;
                        Some((
                            body,
                            record(list.clone(), revision, std::borrow::Cow::Owned(wire)),
                        ))
                    })
                });
            if let Some((body, list)) = hit {
                if verify {
                    // the same bytes as a fresh check, or a reported difference
                    let (fresh, deps) = check_recorded();
                    if current.keys(&deps, signature.file, decl).as_deref() != Some(list.keys()) {
                        return (fresh, Some((key, Outcome::Differs)));
                    }
                    let same = replay::encode_body(
                        &sigs,
                        &resolved.world,
                        &revisions.identities,
                        decl,
                        &fresh,
                    )
                    .is_some_and(|fresh| {
                        replay::encode_body(
                            &sigs,
                            &resolved.world,
                            &revisions.identities,
                            decl,
                            &body,
                        )
                        .is_some_and(|reused| reused == fresh)
                    });
                    if !same {
                        return (fresh, Some((key, Outcome::Differs)));
                    }
                }
                used = Some(list);
                return (body, Some((key, Outcome::Reused)));
            }
            // what the check consults, by identity, is stored with the result
            let (body, deps) = check_recorded();
            if deps.contains(&record::Dep::Whole) {
                WHOLE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
            let counted = body.body.is_some() || body.logical.is_some() || !body.diags.is_empty();
            if let Some(keys) = current.keys(&deps, signature.file, decl)
                && let Some(wire) =
                    replay::encode_body(&sigs, &resolved.world, &revisions.identities, decl, &body)
                && let Some(revision) = current.list(&keys)
            {
                // The current read set need not be the last one written.
                used = Some(record(
                    keys.clone(),
                    revision,
                    std::borrow::Cow::Borrowed(&wire),
                ));
                if !lists.contains(&keys) {
                    lists.push(keys);
                    if let Ok(bytes) = postcard::to_allocvec(&lists) {
                        cache.write(
                            "typed-body",
                            archive,
                            slot,
                            replay::lists_at(content),
                            bytes,
                        );
                    }
                }
                let at = replay::entry_at(content, revision);
                cache.write("typed-body", archive, slot, at, wire);
            }
            (body, counted.then_some((key, Outcome::Computed)))
        };
        let (mut result, mut status) = body();
        // Keep export outside the recorded read set of type checking.
        // A typed result can be reused across a change to its consumer.
        let mut signature = None;
        let tree = (emit
            && sigs.fns[i].restated_by.is_none()
            && result.diags.iter().all(|(_, d)| d.is_warning()))
        .then(|| {
            typed_out::function(
                resolved,
                &sigs,
                FnId(i as u32),
                result.body.as_ref().or(result.logical.as_ref()),
            )
            .map(|(tree, end)| {
                signature = Some(end);
                std::sync::Arc::new(tree)
            })
        });
        let output = if let Some(old) = retained {
            if text != Some(old.entry.content)
                || !old.agrees(&result)
                || signature != Some(old.end)
                || tree.as_ref().and_then(|r| r.as_ref().ok()) != Some(&old.tree)
            {
                status = text.map(|key| (key, Outcome::Differs));
            }
            Some((old.clone(), true))
        } else if let (Some(BodyKeys::Resident(entry, _)), Some(Ok(tree)), Some(end)) =
            (&used, &tree, signature)
            && (result.body.is_some() || result.logical.is_some())
            && result.diags.is_empty()
        {
            Some((
                std::sync::Arc::new(replay::Export::capture(
                    entry,
                    &sigs.fns[i],
                    &result,
                    tree,
                    end,
                )),
                false,
            ))
        } else {
            None
        };
        if export {
            // Keep the call summary and diagnostics. No expression table
            // needs to cross the worker boundary alongside the tree.
            result.body = None;
            result.logical = None;
        }
        notify(index, &tree, signature, used.as_ref(), &result.callees);
        (result, status, used, text, tree, output)
    };
    let count = sigs.fns.len();
    let slots = if export { 0 } else { count };
    let mut bodies: Vec<_> = (0..slots).map(|_| None).collect();
    let mut logical: Vec<_> = (0..slots).map(|_| None).collect();
    let mut exposures = exposure::Index::default();
    let mut callees = vec![vec![]; count];
    // the calls written in the propositions of types and implementations
    let mut header_calls: Vec<(FileId, Vec<(u32, FnId)>)> = Vec::new();
    let mut body_reuse = replay::Reuse::default();
    if let (Some(old), Some(next)) = (prior, resident.as_mut()) {
        next.entries.reserve(old.entries.len().min(count));
        next.namespace = namespace;
        next.exports.reserve(old.exports.len().min(count));
    }
    let mut revisions = if incremental.is_some() {
        vec![None; count]
    } else {
        vec![]
    };
    let mut differs = Vec::new();
    let mut body_keys: Vec<_> = (0..count).map(|_| None).collect();
    let mut contents = vec![None; count];
    let mut associated: Vec<Vec<_>> = if export {
        Vec::new()
    } else {
        sigs.impls
            .iter()
            .map(|imp| (0..imp.associated.len()).map(|_| None).collect())
            .collect()
    };
    let mut written_types = FastMap::default();
    let mut impl_headers = FastMap::default();
    let mut exported = export.then(|| Vec::with_capacity(jobs.len()));
    let mut exported_functions = 0;
    let mut reused_exports = 0;
    let schedule = proverb_work::Schedule {
        threads,
        requests: stream.and_then(|s| s.priorities),
    };
    // Reuse the declaration indices needed for replay. Binary search
    // handles holes left by the prefix and filtered declarations.
    let locate = |key: &identity::Identity, offset: usize| {
        // Each declaration exports exactly one typed job.
        if offset != 0 {
            return None;
        }
        let at = identities.locate(key)?;
        let lookup = current.as_ref()?;
        let job = if let Some(id) = lookup.function_at(at) {
            Job::Function(id.0 as usize)
        } else if let Some(id) = lookup.impl_at(at) {
            Job::Header(typed_out::Header::Impl(id.0 as usize))
        } else {
            let item = identities.item_at(at.0, at.1)?;
            Job::Header(typed_out::Header::item(resolved, &sigs, item)?)
        };
        jobs.binary_search(&job).ok()
    };
    schedule
        .ordered_with_replay(
            jobs.len(),
            route,
            if current.is_some() {
                Some(&locate)
            } else {
                None
            },
            replay_export,
            || || &work,
            |index, (r, status, used, text, tree, output)| {
                if let (Some(memo), Some(BodyKeys::Resident(entry, hit))) = (&mut resident, &used) {
                    memo.hits += usize::from(*hit);
                    memo.bytes += entry.wire.len();
                    memo.entries.insert(entry.slot, entry.clone());
                    if let Some((tree, reused)) = output {
                        memo.retain_export(resolved, prior, tree);
                        reused_exports += usize::from(reused);
                    }
                }
                for (file, d) in r.diags {
                    files[file.0 as usize].diags.push(d);
                }
                match jobs[index] {
                    Job::Header(h) => {
                        let (file, _) = h.source(resolved, &sigs);
                        header_calls.push((file, r.callees));
                        if let Some(tree) = tree {
                            exported.as_mut().unwrap().push((file.0, tree));
                        }
                    }
                    Job::Associated(i, k) => associated[i][k] = r.logical,
                    Job::Types(item) => {
                        header_calls.push((resolved.world.item(item).file, r.callees));
                        if let Some(body) = r.logical {
                            written_types.insert(item, body);
                        }
                    }
                    Job::ImplHeader(i) => {
                        header_calls.push((sigs.impls[i].file, r.callees));
                        if let Some(body) = r.logical {
                            impl_headers.insert(i, body);
                        }
                    }
                    Job::Function(i) => {
                        if let (Some(trees), Some(tree)) = (&mut exported, tree) {
                            trees.push((sigs.fns[i].file.0, tree));
                            exported_functions += 1;
                        }
                        body_keys[i] = used;
                        contents[i] = text;
                        match status {
                            Some((_, Outcome::Reused)) => body_reuse.record(true),
                            Some((_, Outcome::Computed)) => body_reuse.record(false),
                            Some((_, Outcome::Differs)) => {
                                body_reuse.record(true);
                                differs.push(FnId(i as u32));
                            }
                            _ => {}
                        }
                        if incremental.is_some() {
                            revisions[i] = status.map(|(key, _)| key);
                        }
                        files[sigs.fns[i].file.0 as usize].locals.extend(r.locals);
                        if !export {
                            bodies[i] = r.body;
                            logical[i] = r.logical;
                        }
                        exposures.record(FnId(i as u32), r.exposure);
                        callees[i] = r.callees;
                    }
                }
                Ok::<_, std::convert::Infallible>(())
            },
        )
        .unwrap();
    exposures.check(resolved, &sigs, &mut files);
    let calls = (sigs.fns.iter().map(|f| f.file).zip(&callees))
        .chain(header_calls.iter().map(|(file, calls)| (*file, calls)));
    for (file, d) in unused_trait_imports(resolved, &sigs, calls, skipped) {
        files[file.0 as usize].diags.push(d);
    }
    for f in &mut files {
        f.diags.sort_by_key(|d| d.primary.span.start);
        // a declaration's error is found at each use that expands it
        f.diags.dedup();
        f.locals.sort_by_key(|(s, _, _)| s.start);
    }
    // A provisional tree cannot admit a partial target. This includes
    // errors found only after exposure and import checking.
    if let Some(trees) = &mut exported
        && has_errors(&files)
    {
        trees.clear();
        exported_functions = 0;
        reused_exports = 0;
    }
    let impl_equalities = cx.impl_equalities;
    drop(current);
    drop(foreign);
    (
        Checked {
            files,
            sigs,
            bodies,
            exported,
            exported_functions,
            reused_exports,
            exported_calls: export.then_some(callees),
            logical,
            associated,
            written_types,
            impl_headers,
            revisions,
            identities: table.as_ref().map(|table| table.identities.clone()),
            incremental: table.map(|revisions| Incremental {
                revisions,
                layouts,
                impl_equalities,
                body_keys,
                contents,
            }),
        },
        SourceReuse {
            resident,
            signatures,
            bodies: body_reuse,
            differs,
            signatures_differ,
        },
    )
}

/// Bodies computed afresh whose check read a whole table (RFC 0056 step 2:
/// these are the reads still to narrow).
static WHOLE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// How many bodies computed so far read a whole table.
pub fn whole_reads() -> usize {
    if std::env::var_os("PROVERB_WIDE_READS").is_some() {
        for (at, n) in record::wide_reads().iter().take(40) {
            eprintln!("{n:8} {at}");
        }
    }
    WHOLE.load(std::sync::atomic::Ordering::Relaxed)
}

/// What became of a body under source artifact reuse.
#[derive(Clone, Copy)]
enum Outcome {
    Reused,
    Computed,
    /// reused, and found different from a fresh check, which is kept
    Differs,
}

/// The trait imports that neither a name nor a method call used (RFC 0050
/// U1): resolution left them here, since only the checked calls show
/// which methods went through which trait. Nothing is known of a `skipped`
/// file, whose own check reported it.
fn unused_trait_imports<'a>(
    resolved: &Resolved,
    sigs: &items::Sigs,
    callees: impl Iterator<Item = (FileId, &'a Vec<(u32, FnId)>)>,
    skipped: impl Fn(FileId) -> bool,
) -> Vec<(FileId, Diagnostic)> {
    if resolved.trait_imports.is_empty() {
        return Vec::new();
    }
    let world = &resolved.world;
    // each call of a trait's member, or of a member of its implementation:
    // the trait, and the call's file and place
    let mut through = Vec::new();
    for (file, calls) in callees {
        let tree = &world.file(file).parsed.tree;
        for &(node, function) in calls {
            let callee = &sigs.fns[function.0 as usize];
            let trait_id = callee.trait_owner.or_else(|| {
                let owner = &sigs.impls[callee.owner?.0 as usize];
                match owner.interface {
                    Some((proverb_resolve::Def::Item(id), _)) => Some(id),
                    _ => None,
                }
            });
            if let Some(trait_id) = trait_id {
                through.push((trait_id, file, tree.node(node).span()));
            }
        }
    }
    let module = |file: FileId| world.file(file).module;
    resolved
        .trait_imports
        .iter()
        .filter(|import| {
            !skipped(import.file)
                && !through.iter().any(|&(trait_id, file, at)| {
                    trait_id == import.trait_id
                        && match import.within {
                            Some(block) => {
                                file == import.file
                                    && block.start <= at.start
                                    && at.end <= block.end
                            }
                            None => module(file) == module(import.file),
                        }
                })
        })
        .map(|import| (import.file, import.warning.clone()))
        .collect()
}

impl Checked {
    /// Every error, as text, in the order of the files.
    pub fn render(&self, resolved: &Resolved) -> String {
        let mut out = String::new();
        for (types, file) in self.files.iter().zip(&resolved.world.files) {
            let source = file.source();
            for d in &types.diags {
                out.push_str(&proverb_syntax::render_text(&source, d));
                out.push('\n');
            }
        }
        out
    }

    /// The errors: diagnostics that reject the program.
    pub fn errors(&self) -> usize {
        self.files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .count()
    }

    /// The warnings, which reject nothing.
    pub fn warnings(&self) -> usize {
        self.files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| d.is_warning())
            .count()
    }

    /// Each local and its type, one to a line: for tests and for
    /// `proverb check --types`.
    pub fn dump(&self, resolved: &Resolved) -> String {
        let mut out = String::new();
        for (types, file) in self.files.iter().zip(&resolved.world.files) {
            if types.locals.is_empty() {
                continue;
            }
            let source = file.source();
            out.push_str(&format!("{}:\n", file.path));
            for (span, name, ty) in &types.locals {
                let (line, col) = source.line_col(source.shown(*span).start);
                out.push_str(&format!("  {line}:{col} {name}: {ty}\n"));
            }
        }
        out
    }
}

/// What a function's bounds fix through their traits: a bound `W: Words`
/// with `trait Words: Source<Item = u32>` fixes `<W as Source>::Item` in
/// the function too, through every supertrait in turn.
/// What the passes over every declaration derive into `sigs`, and what
/// they find wrong, of the declarations they have not been through
/// (`Sigs::done`).
fn derive(reader: &Reader<'_>, sigs: &mut Sigs) {
    // termination by form (RFC 0044): no other analysis runs
    let founded = founded::check(reader, sigs);
    sigs.diags.extend(founded.diags);
    sigs.invalid_associated_traits.extend(founded.rejected);
    sigs.self_requiring_traits = founded.self_requiring;
    let growing = growth::check(reader, sigs);
    sigs.diags.extend(growing);
    let (mut finite, inline) = finite::check(reader, sigs);
    let written: Vec<_> = sigs
        .interner
        .written
        .iter()
        .filter(|(_, file, _)| !sigs.done(*file))
        .copied()
        .collect();
    finite.extend(finite::trait_values(
        reader,
        &sigs.interner,
        &inline,
        &written,
    ));
    finite.retain(|(file, _)| !sigs.done(*file));
    sigs.diags.extend(finite);
    sigs.held_inline = inline;
    sigs.diags.extend(recursive::check(sigs));
    implied_equalities(sigs);
    defaults::lower(reader, sigs);
    specs::check(reader, sigs);
}

/// What the reporting passes over every declaration find of those they
/// have not been through (`Sigs::done`). What they find of a done file's
/// declarations reads only done files', and was found with them.
/// Check both clauses, including unnamed entries and bodyless methods.
/// Only the associated declaration check is independent of the caller's bounds.
fn contract_permissions(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut checked = FastMap::default();
    let mut out = Vec::new();
    for f in &sigs.fns {
        if f.contract_tys.is_empty() || sigs.done(f.file) {
            continue;
        }
        for entry in &f.contract_tys {
            if !matches!(
                sigs.interner.global_kind(entry.ty),
                Kind::Associated(..) | Kind::Unknown | Kind::Error | Kind::Proof
            ) && let Some(interface) = reader.unrecorded().world.lang_item("fungible")
            {
                let goal = items::TraitApplication {
                    interface,
                    receiver: entry.ty,
                    arguments: vec![],
                };
                // A failed import or derive can leave the implementation set
                // incomplete. Keep the earlier error instead of inferring absence.
                let file = &reader.unrecorded().files[f.file.0 as usize];
                if !file.diags.iter().any(|d| !d.is_warning())
                    && !founded::contract_requirement(reader, sigs, f, &goal)
                {
                    let ty = show_in(reader, &sigs.interner, &f.generics, entry.ty);
                    out.push((
                        f.file,
                        Diagnostic::new(
                            codes::NOT_FUNGIBLE,
                            format!("`{ty}` is not `Fungible`"),
                            reader.node(f.file, entry.node).span(),
                            "values of this type cannot be selected by type alone",
                        )
                        .help("pass the value as an ordinary parameter or result"),
                    ));
                }
                continue;
            }
            let Kind::Associated(owner, token, ..) = sigs.interner.global_kind(entry.ty) else {
                continue;
            };
            let Some(member) = sigs
                .traits
                .get(&owner)
                .and_then(|tr| tr.associated.iter().find(|a| a.token == token))
            else {
                continue;
            };
            if *checked
                .entry((owner, token))
                .or_insert_with(|| queries::fungible_projection(reader, sigs, owner, member))
            {
                continue;
            }
            let diagnostic = Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!("{} is not bounded by Fungible", member.name),
                reader.node(f.file, entry.node).span(),
                "this permission needs a Fungible bound",
            )
            .help("add a Fungible bound, or use an ordinary parameter or result");
            out.push((f.file, diagnostic));
        }
    }
    out
}

fn reports(
    reader: &Reader<'_>,
    sigs: &Sigs,
    foreign: &foreign::Values,
) -> Vec<(FileId, Diagnostic)> {
    classes(reader, sigs)
        .into_iter()
        .chain(own_clashes(reader, sigs))
        .chain(coherence::check(reader, sigs))
        .chain(drop_heads(reader, sigs))
        .chain(const_heads(reader, sigs))
        .chain(members::check(reader, sigs))
        .chain(founded::requirements(reader, sigs))
        .chain(defaults::check(reader, sigs))
        .chain(foreign::types(reader, foreign))
        .chain(foreign::trusted_roots(reader, sigs))
        .chain(births::check(reader, sigs))
        .chain(contract_permissions(reader, sigs))
        .filter(|(file, _)| !sigs.done(*file))
        .collect()
}

fn implied_equalities(sigs: &mut items::Sigs) {
    use ty::Store;
    // Only instantiate bounds that can contribute an associated equality.
    // Interning temporary receivers (e.g. ModelOf<T>: PartialEquiv) here
    // otherwise changes every later client type ID when std is reused.
    let mut pending: Vec<_> = sigs
        .traits
        .iter()
        .filter_map(|(&id, tr)| (!tr.equalities.is_empty()).then_some(id))
        .collect();
    if pending.is_empty() {
        return;
    }
    let mut users: FastMap<ItemId, Vec<ItemId>> = FastMap::default();
    for (&id, tr) in &sigs.traits {
        for bound in &tr.bounds {
            users.entry(bound.interface).or_default().push(id);
        }
    }
    let mut relevant = std::collections::HashSet::new();
    while let Some(id) = pending.pop() {
        if relevant.insert(id)
            && let Some(next) = users.get(&id)
        {
            pending.extend_from_slice(next);
        }
    }
    for f in 0..sigs.fns.len() {
        if sigs.done(sigs.fns[f].file) {
            continue;
        }
        let mut todo: Vec<_> = sigs.fns[f]
            .bounds
            .iter()
            .filter(|b| relevant.contains(&b.interface))
            .cloned()
            .collect();
        let mut seen: Vec<items::TraitApplication> = Vec::new();
        let mut found = Vec::new();
        while let Some(b) = todo.pop() {
            if seen.contains(&b) || seen.len() > 256 {
                continue;
            }
            seen.push(b.clone());
            let Some(tr) = sigs.traits.get(&b.interface) else {
                continue;
            };
            if tr.generics.len() != b.arguments.len() {
                continue;
            }
            let head: Vec<Ty> = std::iter::once(b.receiver)
                .chain(b.arguments.iter().copied())
                .collect();
            for e in &tr.equalities {
                found.push(items::Equality {
                    projection: sigs.interner.subst(e.projection, &head),
                    value: sigs.interner.subst(e.value, &head),
                    file: e.file,
                    node: e.node,
                });
            }
            for r in tr.bounds.iter().filter(|b| relevant.contains(&b.interface)) {
                let receiver = sigs.interner.subst(r.receiver, &head);
                let arguments = r
                    .arguments
                    .iter()
                    .map(|t| sigs.interner.subst(*t, &head))
                    .collect();
                todo.push(items::TraitApplication {
                    interface: r.interface,
                    receiver,
                    arguments,
                });
            }
        }
        let own = &mut sigs.fns[f].equalities;
        for e in found {
            if !own.iter().any(|o| o.projection == e.projection) {
                own.push(e);
            }
        }
    }
}

/// What `Snap<arg>` is when it is not a type of its own
/// (`types.logical.snapshot`): a logical type, `bool` and a snapshot are
/// their own snapshots, and a share's is the unit value
/// (`types.logical.snapshot.perm`). `None`: an opaque snapshot type (an
/// integer's bounded type, a run-time struct's or enum's, a parameter's
/// that is not `Logical`), or one not known yet.
pub(crate) fn snap_reduce<S: ty::Store>(
    store: &mut S,
    logical_adt: impl Fn(ItemId) -> bool,
    model_trait: Option<ItemId>,
    generics: &[items::Generic],
    arg: Ty,
) -> Option<Ty> {
    match store.kind(arg) {
        k if k.logical() => Some(arg),
        Kind::Bool | Kind::Unknown | Kind::Error => Some(arg),
        Kind::Adt(id, _) if logical_adt(id) => Some(arg),
        Kind::Param(i) if generics.get(i as usize).is_some_and(|g| g.logical) => Some(arg),
        // a model, `ModelOf<T>`, is logical (`types.logical.model`)
        Kind::Associated(tr, ..) if Some(tr) == model_trait => Some(arg),
        _ => None,
    }
}

/// Whether a logical field's type is a value that holds nothing at run
/// time and is copied freely: a logical number, proposition, function or
/// snapshot, a declared logical type, or a model (`types.logical.model`);
/// not a permission.
fn logical_value(sigs: &Sigs, t: Ty) -> bool {
    match sigs.interner.global_kind(t) {
        k if k.logical() => true,
        Kind::Associated(tr, ..) => Some(tr) == sigs.model_trait,
        Kind::Adt(id, _) => sigs.adts.get(&id).is_some_and(|a| a.logical),
        _ => false,
    }
}

/// `Snap<arg>`, reduced where it is not a type of its own.
pub(crate) fn snap_of<S: ty::Store>(
    store: &mut S,
    logical_adt: impl Fn(ItemId) -> bool,
    model_trait: Option<ItemId>,
    generics: &[items::Generic],
    arg: Ty,
) -> Ty {
    match snap_reduce(store, logical_adt, model_trait, generics, arg) {
        Some(t) => t,
        None => {
            let l = store.mk_list(&[arg]);
            store.mk(Kind::Std(Std::Snap, l))
        }
    }
}

/// Whether values of a type may be used by value any number of times.
/// `None`: not known here.
pub fn is_copy(i: View<'_>, sigs: &Sigs, generics: &[items::Generic], t: Ty) -> Option<bool> {
    match i.kind(t) {
        Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char => Some(true),
        Kind::Std(Std::Ptr, _) | Kind::FnPtr(..) => Some(true),
        Kind::Tuple(l) => i
            .list(l)
            .iter()
            .map(|t| is_copy(i, sigs, generics, *t))
            .try_fold(true, |all, c| c.map(|c| all && c)),
        Kind::Array(e, _) => is_copy(i, sigs, generics, e),
        Kind::Adt(id, _) => sigs.adts.get(&id).map(|a| a.copy),
        Kind::Param(p) => generics.get(p as usize).map(|g| g.copy),
        _ => None,
    }
}

/// Whether the values of a type can be written out in full
/// (`types.class.literal`). `None`: not known here, as for a type
/// parameter.
pub(crate) fn literal(store: &mut impl Store, sigs: &Sigs, t: Ty) -> Option<bool> {
    let all = |store: &mut _, ts: Vec<Ty>| {
        ts.into_iter()
            .map(|t| literal(store, sigs, t))
            .try_fold(true, |all, c| c.map(|c| all && c))
    };
    match store.kind(t) {
        Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char => Some(true),
        Kind::Tuple(l) => {
            let parts = (0..store.len(l)).map(|k| store.at(l, k)).collect();
            all(store, parts)
        }
        Kind::Array(e, _) => literal(store, sigs, e),
        Kind::Adt(id, args) => {
            let adt = sigs.adts.get(&id)?;
            if !adt.literal {
                return Some(false);
            }
            let args: Vec<Ty> = (0..store.len(args)).map(|k| store.at(args, k)).collect();
            let fields = adt.fields.iter().map(|f| f.ty);
            let parts = fields
                .chain(adt.variants.iter().flat_map(|v| v.payload.iter().copied()))
                .map(|t| store.subst(t, &args))
                .collect();
            all(store, parts)
        }
        Kind::Param(_) | Kind::Associated(..) => None,
        Kind::Unknown | Kind::Error | Kind::Var(_) => None,
        _ => Some(false),
    }
}

/// What `#[derive(Literal)]` requires of a declaration
/// (`types.class.literal`, P0260).
fn literal_parts(reader: &Reader<'_>, sigs: &Sigs, adt: &AdtSig) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    if !adt.literal {
        return out;
    }
    let mut refuse = |message: String, span: Span, label: String| {
        out.push((
            adt.file,
            Diagnostic::new(codes::LITERAL_FIELD, message, span, label)
                .also(adt.class_span, "declared `Literal` here")
                .note(
                    "the values of a `Literal` type are written out when the program is compiled",
                ),
        ));
    };
    let whole = if adt.logical {
        Some("is a logical type, which has no value in the compiled program")
    } else if adt.not_discard {
        Some("is also declared `!Discard`")
    } else if sigs.drop_impl(adt.item).is_some() {
        Some("also implements `Drop`, which would never run for a constant")
    } else {
        None
    };
    if let Some(why) = whole {
        refuse(
            format!("`{}` is declared `Literal`, and {why}", adt.name),
            reader.item(adt.item).name_span,
            "this type has no constants".into(),
        );
        return out;
    }
    let fields = adt
        .fields
        .iter()
        .map(|f| ("field", &f.name, f.span, f.ty, f.logical));
    let payloads = adt.variants.iter().flat_map(|v| {
        let part = move |t: &Ty| ("variant", &v.name, v.span, *t, false);
        v.payload.iter().map(part)
    });
    for (what, name, span, ty, logical) in fields.chain(payloads) {
        if logical || literal(&mut sigs.interner.clone(), sigs, ty) == Some(false) {
            let shown = show(reader, sigs, &adt.generics, ty);
            refuse(
                format!(
                    "`{}` is declared `Literal`, and its {what} `{name}` is `{shown}`, which is not",
                    adt.name
                ),
                span,
                format!("this {what} cannot be written out"),
            );
        }
    }
    out
}

/// Whether a type has no runtime representation (`types.class.phantom`):
/// `()`, a logical type, a proof, a snapshot, `!`, a tuple or array of
/// such types, a logical declaration or one that derives `Phantom`.
/// `None`: not known here.
pub fn phantom(sigs: &Sigs, generics: &[items::Generic], t: Ty) -> Option<bool> {
    let i = &sigs.interner;
    match i.global_kind(t) {
        k if k.logical() => Some(true),
        Kind::Never => Some(true),
        Kind::Tuple(l) => i
            .global_list(l)
            .iter()
            .map(|t| phantom(sigs, generics, *t))
            .try_fold(true, |all, c| c.map(|c| all && c)),
        Kind::Array(e, _) => phantom(sigs, generics, e),
        Kind::Associated(tr, ..) if Some(tr) == sigs.model_trait => Some(true),
        Kind::Adt(id, _) => sigs.adts.get(&id).map(|a| a.logical || a.phantom),
        Kind::Param(p) => generics
            .get(p as usize)
            .map(|g| g.logical || g.kind == items::GenericKind::Logical),
        Kind::Unknown | Kind::Error | Kind::Var(_) => None,
        _ => Some(false),
    }
}

/// `#[derive(Phantom)]` on a struct, enum or union whose parts are not all
/// `Phantom` (`types.class.phantom`, P0264). An enum of two or more
/// variants keeps its tag at run time, so it is not `Phantom` either.
fn phantom_parts(reader: &Reader<'_>, sigs: &Sigs, adt: &AdtSig) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    if !adt.phantom || adt.logical {
        return out;
    }
    let declared = |d: Diagnostic| {
        d.also(adt.class_span, "declared `Phantom` here").note(
            "a `Phantom` type has no runtime representation, so every part of it must have none",
        )
    };
    if adt.kind == AdtKind::Enum && adt.variants.len() > 1 {
        out.push((
            adt.file,
            declared(Diagnostic::new(
                codes::PHANTOM_FIELD,
                format!(
                    "`{}` is declared `Phantom`, but it has {} variants, so its values carry a tag at run time",
                    adt.name,
                    adt.variants.len()
                ),
                adt.variants[1].span,
                "a second variant",
            ))
            .help("give the type one variant, or do not derive `Phantom`"),
        ));
    }
    let parts = adt
        .fields
        .iter()
        .map(|f| (f.name.as_str(), f.span, f.ty, f.logical, "field"))
        .chain(adt.variants.iter().flat_map(|v| {
            v.payload
                .iter()
                .map(move |t| (v.name.as_str(), v.span, *t, false, "variant"))
        }));
    for (name, span, ty, logical, what) in parts {
        if logical || phantom(sigs, &adt.generics, ty) != Some(false) {
            continue;
        }
        let shown = show(reader, sigs, &adt.generics, ty);
        out.push((
            adt.file,
            declared(Diagnostic::new(
                codes::PHANTOM_FIELD,
                format!(
                    "`{}` is declared `Phantom`, and its {what} `{name}` has a runtime type, `{shown}`",
                    adt.name
                ),
                span,
                format!("`{name}` has a runtime type"),
            ))
            .help(format!(
                "keep runtime data out of `{}`, or do not derive `Phantom`",
                adt.name
            )),
        ));
    }
    out
}

/// Whether values of a type must be used exactly once
/// (`types.class.discard`). `None`: not known here.
fn linear(sigs: &Sigs, t: Ty) -> Option<bool> {
    let i = &sigs.interner;
    match i.global_kind(t) {
        Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char | Kind::Str => Some(false),
        Kind::Std(Std::Ptr, _) => Some(false),
        // a tuple or an array is linear when a part is
        Kind::Tuple(l) => {
            let mut any = Some(false);
            for t in i.global_list(l) {
                match linear(sigs, *t) {
                    Some(true) => return Some(true),
                    None => any = None,
                    Some(false) => {}
                }
            }
            any
        }
        Kind::Array(e, _) | Kind::Slice(e) => linear(sigs, e),
        // logical values are copied and dropped freely
        Kind::Nat | Kind::LogicInt | Kind::Prop | Kind::Proof | Kind::Arrow(..) => Some(false),
        // a function's address is `Copy` (`fn.pointer`)
        Kind::FnPtr(..) => Some(false),
        // linear when declared so, or when a `?Discard` parameter is given a
        // linear type (`types.class.discard.param`)
        Kind::Adt(id, l) => {
            let a = sigs.adts.get(&id)?;
            if a.not_discard {
                return Some(true);
            }
            let mut any = Some(false);
            for (g, t) in a.generics.iter().zip(i.global_list(l)) {
                if !g.maybe_linear {
                    continue;
                }
                match linear(sigs, *t) {
                    Some(true) => return Some(true),
                    None => any = None,
                    Some(false) => {}
                }
            }
            any
        }
        // a `?Discard` parameter does not count (`types.class.discard.param`)
        Kind::Param(_) => Some(false),
        _ => None,
    }
}

/// What the class a struct or enum declares requires of its fields
/// (`types.class.copy`, `types.class.discard.fields`).
/// A parameter bounded both `Copy` and `?Discard`: a `Copy` value is
/// always dropped freely (`types.class.copy`).
fn copy_parameters(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut seen = std::collections::BTreeSet::new();
    let lists = sigs
        .adts
        .values()
        .map(|a| (a.file, &a.generics))
        .chain(sigs.traits.values().map(|t| (t.file, &t.generics)))
        .chain(sigs.impls.iter().map(|i| (i.file, &i.generics)))
        .chain(sigs.fns.iter().map(|f| (f.file, &f.generics)));
    for (file, generics) in lists {
        for g in generics {
            if g.copy && g.maybe_linear && g.decl != u32::MAX {
                seen.insert((file.0, g.decl, g.name.clone()));
            }
        }
    }
    seen.into_iter()
        .map(|(file, decl, name)| {
            let file = FileId(file);
            let span = reader.node(file, decl).span();
            (
                file,
                Diagnostic::new(
                    codes::COPY_FIELD,
                    format!("`{name}` is bounded both `Copy` and `?Discard`"),
                    span,
                    "a `Copy` parameter is always discardable",
                )
                .note("a `Copy` value is copied and dropped freely, so it cannot be linear")
                .help("remove `Copy`, or remove `?Discard`"),
            )
        })
        .collect()
}

fn classes(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = copy_parameters(reader, sigs);
    let mut adts: Vec<&AdtSig> = sigs.adts.values().collect();
    adts.sort_by_key(|a| a.item.0);
    for adt in adts {
        out.extend(phantom_parts(reader, sigs, adt));
        out.extend(literal_parts(reader, sigs, adt));
        // The caller must be able to write the empty constructor and
        // discard the temporary. Even proof fields would need evidence.
        if adt.ambient
            && (adt.kind != AdtKind::Struct
                || adt.foreign
                || !matches!(reader.item(adt.item).vis, proverb_resolve::Vis::Public)
                || !adt.fields.is_empty()
                || !adt.indices.is_empty()
                || adt.logical
                || adt.not_discard
                || sigs.drop_impl(adt.item).is_some())
        {
            out.push((adt.file, Diagnostic::new(codes::INVALID_AMBIENT,
                format!("cannot derive `Ambient` for `{}`", adt.name), adt.class_span,
                "expected a public, fieldless runtime struct without indices, `!Discard` or `Drop`")
                .help("pass the permission through the caller's `needs` instead")));
        }
        if adt.logical || adt.kind == AdtKind::Union {
            continue;
        }
        let parts: Vec<(&str, Span, Ty, bool)> = adt
            .fields
            .iter()
            .map(|f| {
                let value = logical_value(sigs, f.ty);
                (
                    f.name.as_str(),
                    f.span,
                    f.ty,
                    f.logical && !f.proof && !value,
                )
            })
            .chain(adt.variants.iter().flat_map(|v| {
                v.payload
                    .iter()
                    .map(move |t| (v.name.as_str(), v.span, *t, false))
            }))
            .collect();
        let shown = |t: Ty| show(reader, sigs, &adt.generics, t);
        if adt.copy {
            for (name, span, ty, logical) in &parts {
                let bad = if *logical {
                    Some("holds a non-copyable logical value or permission".to_string())
                } else if is_copy(
                    View {
                        global: &sigs.interner,
                        local: &sigs.interner,
                    },
                    sigs,
                    &adt.generics,
                    *ty,
                ) == Some(false)
                {
                    Some(format!("is `{}`, which is not `Copy`", shown(*ty)))
                } else {
                    None
                };
                if let Some(why) = bad {
                    let what = if adt.kind == AdtKind::Enum {
                        "variant"
                    } else {
                        "field"
                    };
                    out.push((
                        adt.file,
                        Diagnostic::new(
                            codes::COPY_FIELD,
                            format!("`{}` is declared `Copy`, and its {what} `{name}` {why}", adt.name),
                            *span,
                            format!("this {what} is not `Copy`"),
                        )
                        .also(adt.class_span, "declared `Copy` here")
                        .note("a `Copy` type is used by value any number of times, so each of its parts must be"),
                    ));
                }
            }
        }
        let linear_parts: Vec<&(&str, Span, Ty, bool)> = parts
            .iter()
            .filter(|(_, _, ty, logical)| !logical && linear(sigs, *ty) == Some(true))
            .collect();
        let drops = sigs.drop_impl(adt.item);
        // a `Copy` value is duplicated and dropped freely, so it has no
        // `drop` to run and is never linear (`types.class.copy`)
        if adt.copy && (adt.not_discard || drops.is_some()) {
            let (other, conflict) = if adt.not_discard {
                ("`!Discard`", "declared `!Discard`")
            } else {
                ("`Drop`", "implements `Drop`")
            };
            let also = if adt.not_discard {
                "be declared"
            } else {
                "implement"
            };
            out.push((
                adt.file,
                Diagnostic::new(
                    codes::COPY_FIELD,
                    format!("`{}` is declared `Copy` and also {conflict}", adt.name),
                    adt.class_span,
                    "declared `Copy` here",
                )
                .note(format!(
                    "a `Copy` value is copied and dropped freely, so its type cannot also {also} {other}"
                ))
                .help(format!("remove `Copy`, or remove {other}")),
            ));
            continue;
        }
        match (linear_parts.first(), adt.not_discard, drops) {
            (Some((name, span, ty, _)), false, None) => {
                let what = if adt.kind == AdtKind::Enum {
                    "variant"
                } else {
                    "field"
                };
                let d = Diagnostic::new(
                    codes::LINEAR_FIELD,
                    if adt.kind == AdtKind::Enum {
                        format!(
                            "`{}` holds a linear value in its {what} `{name}`, and neither declares `!Discard` nor implements `Drop`",
                            adt.name
                        )
                    } else {
                        format!(
                            "`{}` has a linear {what} `{name}`, and neither declares `!Discard` nor implements `Drop`",
                            adt.name
                        )
                    },
                    *span,
                    format!("`{}` must be used exactly once", shown(*ty)),
                )
                .note("a value of a linear type cannot be dropped, so neither can one that holds it unless its `Drop` consumes it; linearity is not inferred from fields");
                let d = if adt.copy {
                    d.help(format!(
                        "remove `Copy` from `{}` first: a `Copy` type can be neither",
                        adt.name
                    ))
                } else {
                    let (at, written) = declare_discard(reader, adt);
                    d.fix(format!("declare `{}` linear too", adt.name), at, written)
                        .help(format!(
                            "or implement `Drop` for `{}` and consume `{name}` there",
                            adt.name
                        ))
                };
                out.push((adt.file, d));
            }
            (_, true, Some(imp)) => {
                let at = reader.node(imp.file, imp.node).span();
                let d = Diagnostic::new(
                    codes::LINEAR_FIELD,
                    format!(
                        "`{}` is declared `!Discard` and also implements `Drop`",
                        adt.name
                    ),
                    at,
                    "this `drop` would never run",
                )
                .note("a value declared `!Discard` never goes out of scope implicitly")
                .help("remove either the `Drop` implementation or the `!Discard` declaration");
                let d = if imp.file == adt.file {
                    d.also(adt.class_span, "declared `!Discard` here")
                } else {
                    let f = reader.resolved().world.file(adt.file);
                    d.related(&f.source(), adt.class_span, "declared `!Discard` here")
                };
                out.push((imp.file, d));
            }
            _ => {}
        }
    }
    out.extend(associated_classes(reader, sigs));
    out.extend(erased_signatures(reader, sigs));
    out
}

/// A function marked `#[attr(Erase)]` whose receiver, parameters or result
/// have a runtime type (`fn.erase`, P0265): its calls could not be removed.
/// A reference to a `Phantom` value erases with it (`erase.phantom`).
fn erased_signatures(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    for f in sigs.fns.iter().filter(|f| f.erase) {
        let runtime = |t: Ty| phantom(sigs, &f.generics, t) == Some(false);
        let mut parts: Vec<(String, Span, Ty)> = Vec::new();
        if let (Some(_), Some(t)) = (f.receiver, f.written_receiver.or(f.self_ty)) {
            parts.push(("self".to_owned(), f.name_span, t));
        }
        parts.extend(f.params.iter().map(|p| (p.name.clone(), p.span, p.ty)));
        for (name, span, ty) in parts {
            if !runtime(ty) {
                continue;
            }
            let shown = show(reader, sigs, &f.generics, ty);
            out.push((
                f.file,
                Diagnostic::new(
                    codes::NOT_ERASABLE,
                    format!(
                        "calls of `{}` are removed from the program, but `{name}` has a runtime type, `{shown}`",
                        f.name
                    ),
                    span,
                    format!("`{name}` has a runtime type"),
                )
                .note("a function whose calls are removed can take only values with no runtime representation")
                .help(format!("take `{name}` as a `Phantom` or logical value, or remove the attribute from `{}`", f.name)),
            ));
        }
        if runtime(f.ret) {
            let shown = show(reader, sigs, &f.generics, f.ret);
            out.push((
                f.file,
                Diagnostic::new(
                    codes::NOT_ERASABLE,
                    format!(
                        "calls of `{}` are removed from the program, but its result has a runtime type, `{shown}`",
                        f.name
                    ),
                    f.ret_span.unwrap_or(f.name_span),
                    "a runtime result",
                )
                .note("a function whose calls are removed can return only values with no runtime representation")
                .help(format!("return a `Phantom` or logical value, or remove the attribute from `{}`", f.name)),
            ));
        }
    }
    out
}

/// The bounds of a declaration's parameters that name no trait (classes
/// such as `Copy` and `?Discard`, and the types of logical parameters):
/// each with the parameter's position, what it names, and whether it is
/// written with `?`.
fn class_bounds(
    reader: &Reader<'_>,
    sigs: &Sigs,
    file: FileId,
    generics: &[Generic],
) -> Vec<(usize, Option<proverb_resolve::Def>, bool)> {
    let mut out = Vec::new();
    for (i, g) in generics.iter().enumerate() {
        for &b in &g.bound_nodes {
            let bound = reader.node(file, b);
            let Some(last) = bound.child(K::PathType).and_then(items::last_segment) else {
                continue;
            };
            let def = reader.def(file, last.index());
            if let Some(proverb_resolve::Def::Item(t)) = def
                && sigs.traits.get(&t).is_some()
            {
                continue;
            }
            out.push((i, def, bound.child(K::Question).is_some()));
        }
    }
    out
}

fn same_set<T: PartialEq>(a: &[T], b: &[T]) -> bool {
    a.iter().all(|x| b.contains(x)) && b.iter().all(|x| a.contains(x))
}

/// The const arguments a type gives to structs and enums.
fn const_arguments(store: &impl Store, sigs: &Sigs, ty: Ty, out: &mut Vec<Ty>) {
    let mut each = |l| {
        for i in 0..store.len(l) {
            const_arguments(store, sigs, store.at(l, i), out);
        }
    };
    match store.kind(ty) {
        Kind::Adt(id, l) => {
            let generics = sigs.adts.get(&id).map_or(&[][..], |a| &a.generics);
            for i in 0..store.len(l) {
                match generics.get(i) {
                    Some(g) if g.counts => out.push(store.at(l, i)),
                    _ => const_arguments(store, sigs, store.at(l, i), out),
                }
            }
        }
        Kind::Tuple(l) | Kind::Std(_, l) | Kind::Associated(_, _, l, _) => each(l),
        Kind::Array(e, _) | Kind::Slice(e) | Kind::Lent(e, _) => {
            const_arguments(store, sigs, e, out);
        }
        Kind::Arrow(a, b) => {
            const_arguments(store, sigs, a, out);
            const_arguments(store, sigs, b, out);
        }
        Kind::FnPtr(l, r, _) => {
            each(l);
            const_arguments(store, sigs, r, out);
        }
        _ => {}
    }
}

/// In the head of an implementation each const argument of a struct or
/// enum is a const parameter, written once (`gen.impl.const`): a type's
/// methods and implementations are the same whatever its numbers are.
fn const_heads(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    for imp in sigs.impls.iter().filter(|imp| !sigs.done(imp.file)) {
        let node = reader.node(imp.file, imp.node);
        let written: Vec<_> = node
            .children()
            .filter(|c| items::is_type_node(c.kind()))
            .collect();
        let mut seen = Vec::new();
        let arguments = imp.interface_args.as_deref().unwrap_or_default();
        let heads = [
            (written.last(), std::slice::from_ref(&imp.self_ty)),
            (written.first(), arguments),
        ];
        for (at, types) in heads {
            let Some(at) = at else { continue };
            let mut consts = Vec::new();
            for &ty in types {
                const_arguments(&sigs.interner, sigs, ty, &mut consts);
            }
            // the first wrong one of each type is reported
            for a in consts {
                let (message, label) = match sigs.interner.kind(a) {
                    Kind::Numeral(n) => (
                        "a const argument in the head of an implementation is a const parameter"
                            .to_string(),
                        format!("this names the number {n}"),
                    ),
                    Kind::Param(i) if seen.contains(&a) => {
                        let name = imp.generics.get(i as usize).map_or("_", |g| &g.name);
                        (
                            format!(
                                "the const parameter `{name}` is written twice in the head of an implementation"
                            ),
                            format!("`{name}` stands for two const arguments"),
                        )
                    }
                    Kind::Param(_) => {
                        seen.push(a);
                        continue;
                    }
                    _ => continue,
                };
                out.push((
                    imp.file,
                    Diagnostic::new(codes::CONST_ARGUMENT_IN_HEAD, message, at.span(), label)
                        .note("an implementation is for every value of a type's const parameters, so that which functions a type has never depends on a number")
                        .help("give the implementation one const parameter for each, as in `impl<const N: usize> Buf<N>`"),
                ));
                break;
            }
        }
    }
    out
}

/// A `Drop` implementation is for its type at the type's own parameters,
/// in order, each with exactly the bounds the type declares
/// (`core.check.drop-def`): every value of the type is dropped by the same
/// `drop`. Omitting a default selects a particular argument. Leave only
/// actual arity errors to the diagnostic at the type use.
fn drop_heads(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    for imp in sigs.impls.iter() {
        if sigs.done(imp.file) {
            continue;
        }
        let Some((def, _)) = &imp.interface else {
            continue;
        };
        if !matches!(def, proverb_resolve::Def::Item(id) if Some(*id) == sigs.drop_trait) {
            continue;
        }
        let node = reader.node(imp.file, imp.node);
        let Some(path) = node
            .children()
            .filter(|c| items::is_type_node(c.kind()))
            .nth(1)
        else {
            continue;
        };
        if path.kind() != K::PathType {
            continue;
        }
        let Some(proverb_resolve::Def::Item(item)) =
            items::last_segment(path).and_then(|last| reader.def(imp.file, last.index()))
        else {
            continue;
        };
        let Some(adt) = sigs.adts.get(&item) else {
            continue;
        };
        let written: Vec<_> = items::last_args(path)
            .into_iter()
            .flat_map(|a| a.children())
            .filter(|c| !c.is_token() && c.kind() != K::TypeBinding)
            .chain(
                path.child(K::ValueArgs)
                    .into_iter()
                    .flat_map(|a| a.children())
                    .filter(|c| !c.is_token()),
            )
            .collect();
        let Some(omitted) = adt.generics.get(written.len()..) else {
            continue;
        };
        if omitted.iter().any(|g| g.default.is_none()) {
            continue;
        }
        let own = omitted.is_empty()
            && imp.generics.len() == adt.generics.len()
            && imp
                .generics
                .iter()
                .zip(&adt.generics)
                .all(|(g, d)| g.kind == d.kind)
            && written
                .iter()
                .zip(&imp.generics)
                .all(|(arg, g)| items::index_binding(reader, imp.file, *arg) == Some(g.decl));
        // Locations identify different declarations even for the same binding.
        let bindings = |xs: &[items::Equality]| {
            xs.iter()
                .map(|e| (e.projection, e.value))
                .collect::<Vec<_>>()
        };
        let same = own
            && same_set(&imp.bounds, &adt.bounds)
            && same_set(&bindings(&imp.equalities), &bindings(&adt.equalities))
            && same_set(
                &class_bounds(reader, sigs, imp.file, &imp.generics),
                &class_bounds(reader, sigs, adt.file, &adt.generics),
            );
        if same {
            continue;
        }
        let shown = path.text(reader.text(imp.file));
        let (message, label) = if own {
            (
                format!(
                    "this `Drop` implementation's bounds differ from those `{}` declares",
                    adt.name
                ),
                format!("`{}` is declared with other bounds", adt.name),
            )
        } else {
            (
                format!(
                    "a `Drop` implementation is for `{}` at the type's own parameters",
                    adt.name
                ),
                format!("`{shown}` names other arguments"),
            )
        };
        out.push((
            imp.file,
            Diagnostic::new(codes::DROP_HEAD, message, path.span(), label)
                .note("every value of a type is dropped by the same `drop`, so it is written for the type's parameters, in order, each with exactly the bounds the type declares")
                .help(format!("write the implementation's parameters and bounds as `{}` declares them", adt.name)),
        ));
    }
    out
}

/// An implementation's associated value has the classes its trait declares
/// (`gen.assoc.discard`): it is `Copy` where the trait asks for `Copy`, and
/// discardable unless the trait declares it `?Discard`.
fn associated_classes(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = vec![];
    for imp in sigs.impls.iter().filter(|imp| !sigs.done(imp.file)) {
        let Some((proverb_resolve::Def::Item(interface), _)) = &imp.interface else {
            continue;
        };
        let Some(tr) = sigs.traits.get(interface) else {
            continue;
        };
        let written = imp
            .associated
            .iter()
            .filter_map(|a| Some((&a.name, a.value?, Some(a.node))));
        let inherited = imp
            .inherited
            .iter()
            .map(|(name, value)| (name, *value, None));
        for (name, value, node) in written.chain(inherited) {
            let Some(declared) = tr.associated.iter().find(|d| d.name == *name) else {
                continue;
            };
            let missing = queries::associated_value_classes(
                reader,
                sigs,
                &sigs.interner,
                (imp.file, &imp.generics, &imp.bounds),
                value,
                declared.copy,
                declared.discard,
            );
            // what the trait solver cannot represent is left to the core
            let failure = match missing {
                Ok(Some(queries::Class::Copy)) => {
                    Some(("is not `Copy`", format!("`{name}` is declared `Copy`")))
                }
                Ok(Some(queries::Class::Discard)) => {
                    Some(("is linear", format!("`{name}` is not declared `?Discard`")))
                }
                Ok(None) | Err(_) => None,
            };
            let Some((what, why)) = failure else { continue };
            let span = if let Some(node) = node {
                let member = reader.node(imp.file, node);
                member
                    .children()
                    .find(|c| items::is_type_node(c.kind()))
                    .map_or(member.span(), |t| t.span())
            } else {
                founded::header(reader, imp.file, imp.node)
            };
            let shown = show(reader, sigs, &imp.generics, value);
            let d = Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!("`{shown}` {what}, and {why}"),
                span,
                format!("`{shown}` {what}"),
            );
            let at = reader.node(tr.file, declared.node).span();
            let d = if tr.file == imp.file {
                d.also(at, "declared here")
            } else {
                let f = reader.resolved().world.file(tr.file);
                d.related(&f.source(), at, "declared here")
            };
            out.push((imp.file, d));
        }
    }
    out
}

pub(crate) use proverb_typed::SizeMember;

/// The declaration `name` that the compiler gives the type `adt`
/// (`types.logical.size`, `types.snapshot.size`): exactly the equations it
/// has, so unrelated prefixes stay usable. A run-time struct's equation is
/// of a value, and is `size_eq`.
fn size_member(adt: &AdtSig, name: &str) -> Option<SizeMember> {
    let stores = |g: &items::Generic| g.kind == items::GenericKind::Type;
    match name {
        "size_by" => Some(SizeMember::By),
        "size" => (!adt.generics.iter().any(stores)).then_some(SizeMember::Size),
        "size_eq" => {
            (adt.kind == AdtKind::Struct && !adt.logical).then_some(SizeMember::Equation(0))
        }
        _ => {
            let variant = name.strip_prefix("size_eq_")?;
            if adt.kind == AdtKind::Struct {
                return (adt.logical && variant == adt.name).then_some(SizeMember::Equation(0));
            }
            let i = adt.variants.iter().position(|v| v.name == variant)?;
            Some(SizeMember::Equation(i as u32))
        }
    }
}

/// Two own members of a type with one name: an error at the later
/// (`mod.method.clash`). A type's own members are the methods and constants
/// of its `impl` blocks in the module that declares it, traits' included.
fn own_clashes(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let world = &reader.resolved().world;
    let mut out = Vec::new();
    let mut adts: Vec<(&proverb_resolve::ItemId, &Vec<items::ImplId>)> =
        sigs.impls_of.iter().collect();
    adts.sort_by_key(|(id, _)| id.0);
    for (adt, impls) in adts {
        let module = world.item(*adt).module;
        // each member's kind, name, file and the span of its name
        let mut seen: Vec<(&str, &str, FileId, Span)> = Vec::new();
        for imp in impls {
            let imp = &sigs.impls[imp.0 as usize];
            if imp.interface.is_some()
                || (!world.organized_modules.contains_key(&module)
                    && world.file(imp.file).module != module)
            {
                continue;
            }
            let methods = imp.methods.iter().map(|f| {
                let f = &sigs.fns[f.0 as usize];
                ("method", f.name.as_str(), f.file, f.name_span)
            });
            let constants = imp.consts.iter().map(|c| {
                let decl = reader.node(imp.file, c.node);
                let span = decl.child(K::Ident).map_or(decl.span(), |n| n.span());
                ("constant", c.name.as_str(), imp.file, span)
            });
            for member @ (what, name, file, span) in methods.chain(constants) {
                // a run-time type's own declaration takes the place of the
                // compiler's
                let given = |a: &AdtSig| a.logical && size_member(a, name).is_some();
                if sigs.adts.get(adt).is_some_and(given) {
                    out.push((
                        file,
                        Diagnostic::new(
                            codes::METHOD_CLASH,
                            format!(
                                "`{}` already has a logical size declaration named `{name}`",
                                world.item(*adt).name
                            ),
                            span,
                            "this declaration is supplied by the compiler",
                        ),
                    ));
                    continue;
                }
                match seen.iter().find(|(_, other, ..)| *other == name) {
                    Some(&(first, _, first_file, first_span)) => {
                        let second = if first == what {
                            format!("a second {what} of this name")
                        } else {
                            format!("a {what} of the same name")
                        };
                        let mut d = Diagnostic::new(
                            codes::METHOD_CLASH,
                            format!(
                                "`{}` already has a {first} named `{name}`",
                                world.item(*adt).name
                            ),
                            span,
                            second,
                        );
                        d = if first_file == file {
                            d.also(first_span, "the first")
                        } else {
                            let other = world.file(first_file);
                            d.related(&other.source(), first_span, "the first")
                        };
                        d = d
                            .note("ordinary methods and constants in the type's own module must have distinct names; trait members retain their trait application identity")
                            .help("rename one of them");
                        out.push((file, d));
                    }
                    None => seen.push(member),
                }
            }
        }
    }
    out
}

/// The edit that adds `!Discard` to a declaration: first in its derive list,
/// or in a list of its own above it (`types.class.derive`).
fn declare_discard(reader: &Reader<'_>, adt: &AdtSig) -> (Span, String) {
    use proverb_syntax::Kind as K;
    let item = reader.resolved().world.item(adt.item);
    let decl = reader.node(item.file, item.node);
    let list = decl
        .child(K::Bounds)
        .filter(|b| b.child(K::Hash).is_some())
        .and_then(|b| b.child(K::LParen));
    if let Some(open) = list {
        return (Span::at(open.span().end), "!Discard, ".into());
    }
    let start = decl.span().start;
    let before = &reader.resolved().world.file(item.file).text[..start as usize];
    let line = &before[before.rfind('\n').map_or(0, |n| n + 1)..];
    let gap = if line.trim().is_empty() {
        format!("\n{line}")
    } else {
        " ".into()
    };
    (Span::at(start), format!("#[derive(!Discard)]{gap}"))
}

fn show(reader: &Reader<'_>, sigs: &Sigs, generics: &[items::Generic], t: Ty) -> String {
    show_in(reader, &sigs.interner, generics, t)
}

/// A type as it is written, read from `store`.
pub(crate) fn show_in(
    reader: &Reader<'_>,
    i: &impl ty::Store,
    generics: &[items::Generic],
    t: Ty,
) -> String {
    let list = |l| -> Vec<String> {
        (0..i.len(l))
            .map(|j| show_in(reader, i, generics, i.at(l, j)))
            .collect()
    };
    match i.kind(t) {
        Kind::Int(n) => n.name().to_string(),
        Kind::Float(w) => format!("f{w}"),
        Kind::Bool => "bool".to_string(),
        Kind::Char => "char".to_string(),
        Kind::Str => "str".to_string(),
        Kind::Tuple(l) => format!("({})", list(l).join(", ")),
        Kind::Array(e, n) => format!(
            "[{}; {}]",
            show_in(reader, i, generics, e),
            show_in(reader, i, generics, n)
        ),
        Kind::Slice(e) => format!("[{}]", show_in(reader, i, generics, e)),
        Kind::Adt(id, l) => {
            let name = &reader.resolved().world.item(id).name;
            let args = list(l);
            if args.is_empty() {
                name.clone()
            } else {
                format!("{name}<{}>", args.join(", "))
            }
        }
        Kind::Std(s, l) if list(l).is_empty() => s.name().to_string(),
        Kind::Std(s, l) => format!("{}<{}>", s.name(), list(l).join(", ")),
        Kind::Nat => "Nat".to_string(),
        Kind::LogicInt => "Int".to_string(),
        Kind::Prop => "Prop".to_string(),
        Kind::Proof => "@(..)".to_string(),
        Kind::Arrow(a, b) => format!(
            "{} -> {}",
            show_in(reader, i, generics, a),
            show_in(reader, i, generics, b)
        ),
        Kind::FnPtr(l, r, ext) => {
            let ret = match i.kind(r) {
                Kind::Tuple(u) if i.len(u) == 0 => String::new(),
                _ => format!(" -> {}", show_in(reader, i, generics, r)),
            };
            let ext = if ext { "extern " } else { "" };
            format!("{ext}fn({}){ret}", list(l).join(", "))
        }
        Kind::Lent(t, m) => {
            let amp = if m { "&mut " } else { "&" };
            format!("{amp}{}", show_in(reader, i, generics, t))
        }
        Kind::Param(p) => generics
            .get(p as usize)
            .map_or_else(|| "_".to_string(), |g| g.name.clone()),
        Kind::Numeral(n) => n.to_string(),
        Kind::Constant(id) => reader.item(id).name.clone(),
        // `<X as Tr<B..>>::N`
        Kind::Associated(tr, member, l, own) => {
            let parts = list(l);
            let world = &reader.resolved().world;
            let item = world.item(tr);
            let name = reader.node(item.file, member).text(reader.text(item.file));
            let Some((receiver, args)) = parts.split_first() else {
                return "_".to_string();
            };
            let tr = if args.is_empty() {
                item.name.clone()
            } else {
                format!("{}<{}>", item.name, args.join(", "))
            };
            let own = list(own);
            let own = if own.is_empty() {
                String::new()
            } else {
                format!("<{}>", own.join(", "))
            };
            format!("<{receiver} as {tr}>::{name}{own}")
        }
        _ => "_".to_string(),
    }
}
