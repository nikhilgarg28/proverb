//! Type checking of runtime code: what type each expression has, and
//! whether the program uses each value as its type allows.
//!
//! The input is what name resolution made. Signatures are read first, once,
//! and are then only read: no body's check depends on another's, so bodies
//! are checked in parallel. What this stage does and leaves to later
//! stages is written out in `TYPES.md`.

mod advance;
mod arithmetic;
mod associated;
mod births;
mod bytes;
mod check;
pub mod codes;
mod coherence;
mod constants;
mod count;
mod declaring_calls;
mod defaults;
mod dropping;
mod exposure;
mod finite;
mod foreign;
mod founded;
mod function_table;
mod growth;
pub mod identity;
mod image;
pub mod items;
pub mod keys;
mod live;
pub use dropping::Ending;
pub use live::{CallTable, MadeCalls, Through};
pub mod logical_access;
mod members;
mod objects;
mod projection;
mod queries;
pub mod readings;
pub mod record;
mod recursive;
pub mod replay;
mod revise;
mod select;
mod send;
mod specs;
mod statics;
pub use associated::implemented;
mod templates;
pub use foreign::{ResultStruct, ViewNames, c_text};
pub use specs::closure_restatement;
pub use templates::MacroWork;
pub mod ty;
pub mod typed_out;

pub use check::{Body, BodyCall, BodyConstruction, BodyLocal, BodyOpened, BuiltinOp, CallImpl};
pub use image::LibrarySignatures;
pub use items::{
    AdtKind, AdtSig, AssociatedSig, FnId, FnSig, Generic, GenericKind, ImplId, ImplSig, Mode, Sigs,
};
pub use queries::ScopeEntry;
pub use queries::unsupported_supertrait;
pub use select::{Selected, check_selected, provisional_body};
pub use ty::{
    HIDDEN_COPY, HIDDEN_LINEAR, HIDDEN_LOCAL, HIDDEN_LOGICAL, IntTy, Kind, List, Std, Ty, View,
};

use crate::ty::{FastMap, Store};
use items::Reader;
use live::Snapshot;
use proverb_layered::Pages;
use proverb_resolve::{BodyRevision, DeclarationEpoch, FileId, ItemId, Resolved};
use proverb_syntax::{Diagnostic, Kind as K, Span, hash::FastSet};
use replay::{BodyKeys, ResidentBodies};
use revise::{ReportReads, Row};
use std::{
    cell::{Cell, RefCell},
    collections::BTreeMap,
    rc::Rc,
    sync::Arc,
};

/// What type checking found in one file.
#[derive(Default)]
pub struct FileTypes {
    /// the file's type errors, in the order of the text
    pub diags: Vec<Diagnostic>,
    /// each local of a checked body, with where it is declared and its
    /// type as found; kept only by `check_with_locals`
    pub locals: Vec<(Span, String, String)>,
}

/// A type error in a generated test, such as a non-boolean result,
/// rejects the derive. A check outside the generated code keeps its code.
fn finish_diagnostics(resolved: &Resolved, files: &mut [FileTypes]) {
    for (file, types) in resolved.world.files.iter().zip(files) {
        // Once a class has been rejected at its bound, the missing
        // operations in that particular generated impl are consequences
        // of the rejection. Keep errors in other derives and in the
        // author's expressions, including field tests.
        if let Some(expansion) = &file.expansion {
            let rejected: Vec<_> = types
                .diags
                .iter()
                .filter(|d| d.code == codes::BYTE_DERIVE)
                .map(|d| d.primary.span)
                .collect();
            if !rejected.is_empty() {
                types.diags.retain(|d| {
                    !expansion
                        .origin(d.primary.span.start)
                        .is_some_and(|o| rejected.contains(&o.at))
                });
            }
        }
        // Both the runtime test and its logical condition receive all
        // preceding fields. Neither has to mention every parameter.
        types.diags.retain(|d| {
            let pos = d.primary.span.start;
            d.code != codes::UNUSED_PARAMETER
                || !(file.in_derive(pos) || file.field_test(pos).is_some())
        });
        for d in &mut types.diags {
            if !d.is_warning()
                && let Some((at, name)) = file.field_test(d.primary.span.start)
            {
                *d = Diagnostic::new(
                    codes::BYTE_DERIVE,
                    format!("the test for `{name}` is not a boolean expression over shared fields"),
                    at,
                    "invalid test for this proof field",
                )
                .note(d.message.clone())
                .help("return a bool using only earlier fields and no additional permissions");
            }
        }
        types.order();
    }
}

pub struct Checked {
    /// one per file of the resolved world
    pub files: Arc<Vec<FileTypes>>,
    export_revision: ExportRevision,
    /// the signatures every body was checked against
    pub sigs: std::sync::Arc<Sigs>,
    /// one per function of `sigs`: the types found in its body, if they
    /// were kept and it has a body that was checked. Empty when the
    /// workers exported function trees directly.
    pub bodies: Vec<Option<Body>>,
    /// Client declaration trees already exported by the workers. Retain
    /// their order and defer reporting any export failure until after all
    /// type and declaration diagnostics.
    exported: Option<Pages<typed_out::SharedExport>>,
    exported_functions: usize,
    reused_exports: usize,
    /// Export workers drop their type maps. Keep the same call sites used
    /// for trait-import warnings for the later foreign declaration check.
    exported_calls: Option<Pages<Vec<(u32, FnId)>>>,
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
    pub revisions: Pages<Option<replay::Revision>>,
    /// The identities stored results are filed under, when checked with
    /// source artifact reuse.
    pub identities: Option<std::sync::Arc<identity::Identities>>,
    /// What the stages after type checking key their results by, when
    /// checked with source artifact reuse (RFC 0056).
    pub incremental: Option<Incremental>,
}

/// The revisions of this build and, for each function, the keys its typed
/// body's stored entry recorded.
#[derive(Clone)]
pub struct Incremental {
    locations: Arc<keys::LocationIndex>,
    revisions: std::sync::Arc<replay::Revisions>,
    layouts: replay::Revision,
    impl_conditions: bool,
    body_keys: Pages<Option<BodyKeys>>,
    /// each function's content hash, where its body was checked
    contents: Pages<Option<replay::Revision>>,
}

/// Identifies the actual worker output, independently of source and
/// declaration generations. A consumer can be behind after a rejection.
#[derive(Clone, Default)]
pub struct ExportVersion {
    /// the complete export that every later revision edits
    base: Arc<()>,
    revision: u32,
}

impl ExportVersion {
    /// Whether this is `parent` or a later revision of the same export.
    fn edits(&self, parent: &Self) -> bool {
        Arc::ptr_eq(&self.base, &parent.base) && parent.revision <= self.revision
    }
}

/// An export that is new or another one than before.
#[derive(Clone)]
pub struct Replacement {
    site: (FileId, u32),
    /// what the export is filed under
    pub key: identity::Identity,
    pub tree: Arc<proverb_typed::TypedDecl>,
    /// of a function
    pub end: Option<typed_out::SignatureEnd>,
    /// of a function whose body was checked
    pub inputs: Option<replay::BodyInputs>,
}

/// What each revision changed of the complete export that they all edit, so
/// that a consumer can go on from any of them.
#[derive(Clone, Default)]
struct ExportRevision {
    version: ExportVersion,
    /// the last revision in which more than bodies of functions changed
    declared: u32,
    /// the declarations that changed, with none for one that is gone, and
    /// since which revision
    changes: FastMap<identity::Identity, (u32, Option<Replacement>)>,
}

/// What became of an export since a revision that a consumer knows.
pub struct Edits<'a> {
    /// whether more than bodies of functions changed
    pub declared: bool,
    /// those that are new or other ones, in the order of the source
    pub changed: Vec<&'a Replacement>,
    /// Those that are gone. One can be new since that revision too, so that
    /// the consumer never knew it.
    pub gone: Vec<identity::Identity>,
}

impl ExportRevision {
    /// The revision after this one.
    fn next(
        &self,
        declared: bool,
        changes: impl IntoIterator<Item = Replacement>,
        gone: impl IntoIterator<Item = identity::Identity>,
    ) -> Self {
        let mut next = self.clone();
        next.version.revision += 1;
        let revision = next.version.revision;
        if declared {
            next.declared = revision;
        }
        let gone = gone.into_iter().map(|key| (key, (revision, None)));
        next.changes.extend(gone);
        let changes = changes.into_iter().map(|c| (c.key, (revision, Some(c))));
        next.changes.extend(changes);
        next
    }
}

impl Checked {
    pub fn export_version(&self) -> ExportVersion {
        self.export_revision.version.clone()
    }

    /// Whether this edits the revision `parent`.
    fn edits(&self, parent: &ExportVersion) -> bool {
        self.export_revision.version.edits(parent)
    }

    /// Whether this edits only bodies of the revision `parent`.
    pub fn follows(&self, parent: &ExportVersion) -> bool {
        self.edits(parent) && self.export_revision.declared <= parent.revision
    }

    /// The declarations that are not those of the revision `parent`. None
    /// if any can differ.
    pub fn edits_since(&self, parent: &ExportVersion) -> Option<Edits<'_>> {
        if !self.edits(parent) {
            return None;
        }
        let since = parent.revision;
        let mut edits = Edits {
            declared: self.export_revision.declared > since,
            changed: Vec::new(),
            gone: Vec::new(),
        };
        for (&key, (revision, change)) in &self.export_revision.changes {
            match change {
                _ if *revision <= since => {}
                Some(change) => edits.changed.push(change),
                None => edits.gone.push(key),
            }
        }
        edits
            .changed
            .sort_unstable_by_key(|c| (c.site.0.0, c.site.1));
        edits.gone.sort_unstable();
        Some(edits)
    }

    /// The numbers of the functions among [`Self::edits_since`]. None if any
    /// function can differ.
    fn edited_functions(&self, resolved: &Resolved, parent: &ExportVersion) -> Option<Vec<usize>> {
        let locations = &self.incremental.as_ref()?.locations;
        let mut functions = Vec::new();
        for change in self.edits_since(parent)?.changed {
            let (file, node) = change.site;
            let node = resolved.world.file(file).parsed.tree.node(node);
            if node.kind() == proverb_syntax::Kind::FnItem {
                functions.push(locations.function_at(&self.sigs, change.site)?.0 as usize);
            }
        }
        Some(functions)
    }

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
            incremental.impl_conditions,
            incremental.locations.clone(),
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
        Bodies::All(None),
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
        Bodies::All(None),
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
    run(
        resolved,
        threads,
        locals,
        target,
        None,
        Bodies::All(None),
        None,
    )
    .0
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
        Bodies::Client(None),
        None,
    )
    .0
}

/// What type checking finds of the standard library alone, to start each
/// program from: its declarations' identities and merged signatures. The
/// library is loaded first, so they are a prefix of every program's.
pub struct TypesPrefix {
    // Never serialized or inherited by another library.
    prepared: templates::LibrarySlot,
    sources: replay::LibrarySources,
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
        let (mut sigs, producers) = items::collect_library(resolved, threads, std.target());
        sigs.target = std.target();
        std::sync::Arc::make_mut(&mut sigs.identities).freeze();
        let identities = sigs.identities.clone();
        let reader = Reader::new(resolved);
        derive(&reader, &mut sigs);
        let foreign = foreign::Values::new(reader, &sigs);
        let reports = reports(&reader, &sigs, &foreign, threads);
        templates::freeze_producers(resolved, &mut sigs, producers);
        // As in image::decode, library templates are already checked.
        // Only a client declaration should disable ordinary revision.
        sigs.declaring_templates = false;
        let _ = collect_hidden(resolved, &mut sigs, threads, 0, false, |_| true);
        sigs.hidden_reads.clear();
        TypesPrefix {
            prepared: Default::default(),
            sources: replay::LibrarySources::new(resolved),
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
    check_beside_prefix_using(prefix, resolved, threads, locals, target, None)
}

/// Keep client bodies for source-based consumers, including those which
/// need computed declarations before ordinary method lookup.
pub fn check_beside_prefix_using(
    prefix: &TypesPrefix,
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
    evaluator: Option<typed_out::macro_code::Prepare>,
) -> Checked {
    run(
        resolved,
        threads,
        locals,
        target,
        None,
        Bodies::Client(evaluator),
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
    check_with_prefix_using(prefix, resolved, threads, locals, target, None)
}

/// Check all source bodies independently of worker exports. Declaration
/// computations need an evaluator before callers can look up their methods.
pub fn check_with_prefix_using(
    prefix: &TypesPrefix,
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
    evaluator: Option<typed_out::macro_code::Prepare>,
) -> Checked {
    run(
        resolved,
        threads,
        locals,
        target,
        None,
        Bodies::All(evaluator),
        Some(prefix),
    )
    .0
}

/// The declared propositions with arms in the files that `within` admits.
fn declared_props(
    resolved: &Resolved,
    sigs: &Sigs,
    within: impl Fn(FileId) -> bool,
) -> impl Iterator<Item = ItemId> {
    let props = sigs.props.iter().filter(|(_, p)| p.arms.is_some());
    props
        .map(|(&id, _)| id)
        .filter(move |&id| within(resolved.world.item(id).file))
}

/// Coordinates for handing off a worker product within one export only.
/// Jobs publish at most once. Reading occupied slots in order matches
/// successful tree export, even if some jobs produce no tree. Only `key`
/// is meaningful across revisions.
#[derive(Clone)]
pub struct ExportSlot {
    /// Available for resident bodies. Use only for provisional work.
    pub inputs: Option<replay::BodyInputs>,
    /// Present only on a function tree. Valid for this export alone.
    pub signature: Option<typed_out::SignatureEnd>,
    pub key: identity::Identity,
    pub index: usize,
    pub capacity: usize,
}

/// A subscriber to this revision's declaration trees. It runs on the
/// producing worker, or on the dispatcher for a validated resident hit, and
/// must not wait for another tree. All outputs are provisional until
/// validation of the complete target, including non-function jobs and Core
/// checking.
pub type Ready<'a> = dyn Fn(ExportSlot, &proverb_typed::TypedDecl) + Sync + 'a;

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
    check_for_export_using(prefix, resolved, threads, target, cache, None)
}

/// Supply the evaluator for computed templates on the export path.
pub fn check_for_export_using(
    prefix: &TypesPrefix,
    resolved: &Resolved,
    threads: usize,
    target: proverb_target::Target,
    cache: Option<(&dyn replay::SourceCache, bool)>,
    evaluator: Option<typed_out::macro_code::Prepare>,
) -> (Checked, SourceReuse) {
    run(
        resolved,
        threads,
        true,
        target,
        cache,
        Bodies::Export(None, evaluator),
        Some(prefix),
    )
}

/// An evaluator whose successful library preparation depends only on
/// the frozen program and target. Each backend uses its own static
/// descriptor. Per-invocation state must remain private to each call.
pub struct MacroBackend(pub typed_out::macro_code::Prepare);

impl MacroBackend {
    /// A one-shot export can reuse the checked library without
    /// subscribing to per-declaration results or keeping a session.
    pub fn check_for_export(
        &'static self,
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
            Bodies::Backend(None, self),
            Some(prefix),
        )
    }
}

/// As [`check_for_export`], and hand each tree to `ready` as soon as it is
/// there.
pub fn check_and_stream(
    prefix: &TypesPrefix,
    resolved: &Resolved,
    threads: usize,
    target: proverb_target::Target,
    cache: Option<(&dyn replay::SourceCache, bool)>,
    ready: &Ready<'_>,
) -> (Checked, SourceReuse) {
    run(
        resolved,
        threads,
        true,
        target,
        cache,
        Bodies::Export(Some(ready), None),
        Some(prefix),
    )
}

impl MacroBackend {
    pub fn check_and_stream(
        &'static self,
        prefix: &TypesPrefix,
        resolved: &Resolved,
        threads: usize,
        target: proverb_target::Target,
        cache: Option<(&dyn replay::SourceCache, bool)>,
        ready: &Ready<'_>,
    ) -> (Checked, SourceReuse) {
        run(
            resolved,
            threads,
            true,
            target,
            cache,
            Bodies::Backend(Some(ready), self),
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
        Bodies::All(None),
        prefix,
    )
}

#[derive(Default)]
pub struct SourceReuse {
    pub macros: MacroWork,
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

/// Export workers can lower a caller before its callee is checked.
/// Find the representation of opaque results first. These types are
/// used only for emission and never to resolve a caller's methods.
// A provider whose body reads no other local opaque result is already
// checked after discovery. Take it once, even when two jobs race to read
// the same memo. Rechecking is always safe.
type Providers = FastMap<FnId, std::sync::Mutex<Option<check::FnResult>>>;

fn collect_hidden(
    resolved: &Resolved,
    sigs: &mut Sigs,
    threads: usize,
    first: usize,
    locals: bool,
    needed: impl Fn(FileId) -> bool,
) -> Providers {
    let functions = sigs
        .fns
        .indexed_from(first)
        .filter(|(_, f)| !f.opaques.is_empty() && needed(f.file))
        .map(|(i, _)| FnId(i as u32))
        .collect::<Vec<_>>();
    refresh_hidden(resolved, sigs, threads, &functions, locals)
}

fn refresh_hidden(
    resolved: &Resolved,
    sigs: &mut Sigs,
    threads: usize,
    functions: &[FnId],
    locals: bool,
) -> Providers {
    let mut providers = Providers::default();
    if functions.is_empty() {
        return providers;
    }
    for id in functions {
        sigs.hidden.remove(id);
        sigs.hidden_reads.remove(id);
    }
    let foreign = foreign::Values::new(Reader::new(resolved), sigs);
    let cx = body_context(Reader::new(resolved), sigs, &foreign, locals);
    let results = proverb_resolve::in_parallel(functions.len(), threads, |k| {
        let id = functions[k];
        let f = &sigs.fns[id.0 as usize];
        record::scoped(|| {
            let decl = cx.reader.node(f.file, f.node);
            if let Some(body) = decl.child(proverb_syntax::Kind::Block) {
                record::record(record::Dep::At(f.file, body.index()));
            }
            check::check_fn(&cx, id)
        })
    });
    let mut found = Vec::new();
    let mut reads = FastMap::default();
    for (&id, (mut result, deps)) in functions.iter().zip(results) {
        if let Some(hidden) = result.hidden.take() {
            found.push((id, hidden));
            // Evidence for an opaque receiver must be selected with
            // its provider installed. Keep only independent checks.
            if locals
                && !result
                    .callees
                    .iter()
                    .any(|&(_, f)| !sigs.fns[f.0 as usize].opaques.is_empty())
                && !deps.iter().any(|dep| match *dep {
                    record::Dep::Fn(f) => f != id && !sigs.fns[f.0 as usize].opaques.is_empty(),
                    record::Dep::Whole => true,
                    _ => false,
                })
            {
                providers.insert(id, std::sync::Mutex::new(Some(result)));
            }
        }
        reads.insert(id, deps);
    }
    install_hidden(sigs, found);
    // Re-hiding another function's result depends on its representation
    // even when both visible signatures stay identical.
    let references = check::opaque_refs(sigs);
    for &f in reads.keys() {
        let mut pending = vec![f];
        let mut seen = std::collections::HashSet::new();
        let mut deps = Vec::new();
        while let Some(g) = pending.pop() {
            if seen.insert(g)
                && let Some(inputs) = reads.get(&g).or_else(|| sigs.hidden_reads.get(&g))
            {
                deps.extend_from_slice(inputs);
                pending.extend(references.get(&g).into_iter().flatten().copied());
            }
        }
        deps.sort_unstable();
        deps.dedup();
        sigs.hidden_reads.insert(f, deps);
    }
    for (id, _, _) in check::own_results(sigs) {
        sigs.hidden.remove(&id);
        providers.remove(&id);
    }
    providers
}

fn install_hidden(sigs: &mut Sigs, hidden: Vec<(FnId, check::HiddenTypes)>) {
    for (f, h) in hidden {
        let mut memo = FastMap::default();
        let types = h
            .types
            .iter()
            .map(|&t| ty::import_type(&mut sigs.interner, h.view(), t, &mut memo))
            .collect();
        sigs.hidden.insert(f, types);
    }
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
        module_template: false,
        capture_only: false,
        impl_conditions: sigs
            .impls
            .iter()
            .any(|i| !i.equalities.is_empty() || i.generics.iter().any(|g| g.closed)),
    }
}

#[derive(Clone, Copy)]
enum Bodies<'a> {
    Backend(Option<&'a Ready<'a>>, &'static MacroBackend),
    All(Option<typed_out::macro_code::Prepare>),
    Client(Option<typed_out::macro_code::Prepare>),
    Selected(&'a (dyn Fn(&Sigs) -> Vec<FnId> + Sync)),
    Export(
        Option<&'a Ready<'a>>,
        Option<typed_out::macro_code::Prepare>,
    ),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Job {
    Header(typed_out::Header),
    Function(usize),
    Associated(usize, usize),
    Types(ItemId),
    ImplHeader(usize),
}

/// What a job finds.
#[derive(Default)]
struct Found {
    result: check::FnResult,
    status: Option<(replay::Revision, Outcome)>,
    used: Option<BodyKeys>,
    text: Option<replay::Revision>,
    tree: Option<typed_out::SharedTree>,
    /// the export of a function's body, and whether it was there before
    output: Option<(Arc<replay::Export>, bool)>,
    /// where the signature of an exported function ends
    signature: Option<typed_out::SignatureEnd>,
    /// in a session, what the job read where no such export tells
    reads: Option<Arc<[keys::Key]>>,
}

impl Found {
    fn of(result: check::FnResult) -> Self {
        Self {
            result,
            ..Self::default()
        }
    }
}

/// Every signature of a revision.
struct Collected {
    sigs: Arc<Sigs>,
    /// Every declaration's identity: what stored results are filed under
    /// and what keeps the names of nested functions and implementations
    /// apart (RFC 0056).
    identities: Arc<identity::Identities>,
    /// With a cache, or for a live session.
    revisions: Option<Arc<replay::Revisions>>,
    signatures: replay::Reuse,
    /// Those of these files that are not what the cache said.
    differ: Vec<FileId>,
}

impl Collected {
    /// `kept` is what a live session keeps of this revision.
    fn of(
        resolved: &Resolved,
        threads: usize,
        target: proverb_target::Target,
        cache: Option<(&dyn replay::SourceCache, bool)>,
        prefix: Option<&TypesPrefix>,
        kept: Option<&mut ResidentBodies>,
        macros: Option<(templates::Evaluation<'_>, &mut Option<templates::Early>)>,
    ) -> Self {
        let identities = Arc::new(match prefix {
            Some(p) => {
                let mut identities = (*p.identities).clone();
                identities.extend(&resolved.world, threads);
                identities
            }
            None => identity::Identities::new(&resolved.world, threads),
        });
        let live = kept.is_some();
        let revisions = (cache.is_some() || live).then(|| {
            let library = prefix.map(|p| &p.sources);
            let ids = identities.clone();
            let revisions = replay::Revisions::new(resolved, target, ids, library, threads);
            Arc::new(revisions)
        });
        let (mut sigs, signatures, differ, producers) = items::collect_with_cache(
            resolved,
            identities.clone(),
            threads,
            target,
            cache
                .zip(revisions.as_deref())
                .map(|((cache, verify), revisions)| (cache, revisions, verify)),
            prefix.map(|p| &p.merged),
            kept,
        );
        if live {
            sigs.report_reads = ReportReads::kept();
        }
        if let Some((evaluation, early)) = macros {
            *early = templates::before_lookup(resolved, &mut sigs, evaluation, producers);
        }
        sigs.check_record_demands(&Reader::new(resolved));
        derive(&Reader::new(resolved), &mut sigs);
        Self {
            sigs: Arc::new(sigs),
            identities,
            revisions,
            signatures,
            differ,
        }
    }

    /// These for the next revisions of a session.
    fn keep(
        &self,
        prefix: &TypesPrefix,
        resolved: &Resolved,
        source: &BodyRevision,
        epoch: &DeclarationEpoch,
        backend: Option<&'static MacroBackend>,
    ) -> Option<replay::Declarations> {
        let (fns, impls) = (prefix.end.fns, prefix.end.impls);
        let positions = revise::PositionIndex::new(&self.sigs, fns, impls, resolved);
        Some(replay::Declarations {
            backend,
            positions: Arc::new(positions),
            source: source.clone(),
            epoch: epoch.clone(),
            prefix: prefix.identities.clone(),
            sigs: self.sigs.clone(),
            revisions: self.revisions.clone()?,
            files: self.signatures.reused + self.signatures.recomputed,
        })
    }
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
    run_attempt(
        resolved,
        threads,
        locals,
        target,
        cache,
        (plan, false),
        prefix,
    )
}

fn run_attempt(
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
    cache: Option<(&dyn replay::SourceCache, bool)>,
    (plan, recollect): (Bodies<'_>, bool),
    prefix: Option<&TypesPrefix>,
) -> (Checked, SourceReuse) {
    // whether a body is left unchecked: one of the standard library's,
    // when the caller reads none of them
    let (stream, evaluator) = match plan {
        Bodies::Backend(stream, backend) => (stream, Some(backend.0)),
        Bodies::Export(stream, evaluator) => (stream, evaluator),
        Bodies::All(evaluator) | Bodies::Client(evaluator) => (None, evaluator),
        _ => (None, None),
    };
    let export = matches!(plan, Bodies::Export(..) | Bodies::Backend(..));
    let backend = match plan {
        Bodies::Backend(_, backend) => Some(backend),
        _ => None,
    };
    let skipped = |file: FileId| !matches!(plan, Bodies::All(_)) && resolved.world.beside_std(file);
    let verify = cache.is_some_and(|(_, verify)| verify);
    let cache = cache.map(|(cache, _)| cache);
    let prior = cache.and_then(|c| c.resident());
    let mut resident = prior.map(|_| replay::ResidentBodies::default());
    let scope = resolved
        .declaration_epoch()
        .zip(prefix)
        .zip(resolved.body_revision())
        .filter(|_| export && prior.is_some());
    let saved = scope
        .filter(|_| !recollect)
        .and_then(|((epoch, prefix), _)| {
            let saved = prior?.declarations.as_ref()?;
            // A scalar edit preserves the epoch. A failed or skipped advance
            // leaves no current producer snapshot to justify reusing its output.
            if !saved.sigs.member_requests().is_empty()
                && !resolved
                    .body_revision()?
                    .same(&prior?.snapshot.as_ref()?.source)
            {
                return None;
            }
            (!verify
                && match (backend, saved.backend) {
                    (Some(a), Some(b)) => std::ptr::eq(a, b),
                    (None, None) => true,
                    _ => false,
                }
                && epoch.same(&saved.epoch)
                && target == saved.sigs.target
                && std::sync::Arc::ptr_eq(&prefix.identities, &saved.prefix))
            .then_some(saved)
        });
    let macro_counts = prior
        .and_then(|r| r.member_work.as_deref())
        .map(templates::Counts::take_preflight)
        .unwrap_or_default();
    let evaluation = templates::Evaluation {
        check: evaluator,
        counts: &macro_counts,
        // One-shot exports can use the library image but have no next
        // revision to consume a newly serialized local executable.
        reuse_local: stream.is_some(),
        reuse: backend
            .zip(prefix)
            .filter(|_| !verify)
            .map(|(b, p)| (b, &p.prepared)),
    };
    let mut early = None;
    let mut providers = Providers::default();
    let found = if let Some(saved) = saved {
        let next = resident.as_mut().unwrap();
        next.signatures = prior.unwrap().signatures.clone();
        next.signature_hits = saved.files;
        next.declarations_reused = true;
        Collected {
            sigs: saved.sigs.clone(),
            identities: saved.revisions.identities.clone(),
            revisions: Some(saved.revisions.clone()),
            signatures: replay::Reuse {
                reused: saved.files,
                recomputed: 0,
            },
            differ: Vec::new(),
        }
    } else {
        let cache = cache.map(|cache| (cache, verify));
        let mut found = Collected::of(
            resolved,
            threads,
            target,
            cache,
            prefix,
            resident.as_mut(),
            Some((evaluation, &mut early)),
        );
        if locals || export || (prefix.is_none() && !matches!(plan, Bodies::All(_))) {
            providers = collect_hidden(
                resolved,
                std::sync::Arc::make_mut(&mut found.sigs),
                threads,
                prefix.map_or(0, |p| p.end.fns),
                locals,
                |file| locals || export || skipped(file),
            );
        }
        found
    };
    if let (Some(((epoch, prefix), source)), Some(next)) = (scope, &mut resident) {
        next.declarations = match saved {
            Some(saved) => Some(saved.clone()),
            None => found.keep(prefix, resolved, source, epoch, backend),
        };
    }
    let Collected {
        sigs,
        identities,
        revisions: table,
        signatures,
        differ: signatures_differ,
    } = found;
    let incremental = cache.zip(table.as_deref());
    let reader = Reader::new(resolved);
    let foreign = foreign::Values::new(reader, &sigs);
    let mut cx = body_context(reader, &sigs, &foreign, locals);
    // Callback expansion only infers signatures. The subsequent full check
    // must validate every reader against the published implementations.
    cx.capture_only = matches!(plan, Bodies::Selected(_));
    let layouts = keys::layouts(&identities, &resolved.world, &foreign);
    // Only a retained signature table certifies identical numbering.
    // Fresh collections (even relocatable ones) need a fresh directory.
    let parent = saved.and_then(|_| prior?.snapshot.as_ref());
    let locations = parent
        .map(|p| p.incremental.locations.clone())
        .unwrap_or_default();
    let current = incremental.map(|(_, revisions)| {
        keys::Current::new(
            resolved,
            revisions,
            &sigs,
            layouts,
            cx.impl_conditions,
            locations.clone(),
        )
    });
    // These all read the same sealed signatures. Do not start three
    // separate worker pools or dispatch bodies supplied by the prefix.
    // Export jobs are in the order of the source, also where a session has
    // numbered the declarations otherwise. The other variants only occur in
    // batch mode, which never does a reverse lookup.
    let start = prefix
        .filter(|_| !matches!(plan, Bodies::All(_)) && resolved.world.client_package().is_some())
        .map_or_else(DeclStart::default, |p| p.end);
    let jobs = parent.map_or_else(
        || {
            if let Bodies::Selected(wanted) = plan {
                let wanted = wanted(&sigs)
                    .into_iter()
                    .filter(|id| !sigs.rejected_method(sigs.fns[id.0 as usize].owner));
                return Arc::new(wanted.map(|id| Job::Function(id.0 as usize)).collect());
            }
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
            for (i, f) in sigs.fns.indexed_from(start.fns) {
                if !sigs.library_template(i)
                    && !sigs.rejected_method(f.owner)
                    && !skipped(sigs.publication_file(&resolved.world, f.owner, f.file))
                {
                    jobs.push(Job::Function(i));
                }
            }
            if !export {
                for (i, bound) in sigs.impls.iter().enumerate().skip(start.impls) {
                    if !skipped(sigs.publication_file(
                        &resolved.world,
                        Some(ImplId(i as u32)),
                        bound.file,
                    )) {
                        jobs.extend((0..bound.associated.len()).map(|k| Job::Associated(i, k)));
                        jobs.push(Job::ImplHeader(i));
                    }
                }
                let mut items: Vec<ItemId> = (sigs.adts.iter().map(|(&id, _)| id))
                    .chain(sigs.values.iter().map(|(&id, _)| id))
                    .filter(|&id| !skipped(resolved.world.item(id).file))
                    .chain(declared_props(resolved, &sigs, |file| !skipped(file)))
                    .collect();
                items.sort_by_key(|id| id.0);
                jobs.extend(items.into_iter().map(Job::Types));
            }
            if saved.is_some() {
                let kind = |job: &Job| match job {
                    Job::Header(header) => Some(std::mem::discriminant(header)),
                    _ => None,
                };
                for alike in jobs.chunk_by_mut(|a, b| kind(a) == kind(b)) {
                    alike.sort_by_cached_key(|job| match *job {
                        Job::Header(header) => header.source(resolved, &sigs),
                        Job::Function(i) => (sigs.fns[i].file, sigs.fns[i].node),
                        _ => unreachable!("a job of an export"),
                    });
                }
            }
            if export {
                // Those that are not exported come last, so that the others
                // have the numbers of their trees.
                jobs.sort_by_key(|job| match *job {
                    Job::Function(i) => sigs.fns[i].restated_by.is_some(),
                    _ => false,
                });
            }
            Arc::new(jobs)
        },
        |p| p.jobs.clone(),
    );
    let route = |index: usize| {
        let generated = match jobs[index] {
            Job::Function(i) => sigs.generated_fn(FnId(i as u32)),
            Job::Header(typed_out::Header::Impl(i)) | Job::ImplHeader(i) => {
                sigs.generated_impl(ImplId(i as u32))
            }
            _ => None,
        };
        if let Some(identity) = generated {
            return identity;
        }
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
    let notify = |index,
                  tree: &Option<typed_out::SharedTree>,
                  signature,
                  used: Option<&replay::BodyKeys>| {
        if let (Some(stream), Some(Ok(tree))) = (stream, tree) {
            if !sigs.macro_fns.is_empty()
                && (matches!(jobs[index], Job::Function(i) if sigs.is_template(i))
                    || templates::guest_header(resolved, FileId(tree.file), tree.node.0))
            {
                return;
            }
            stream(
                ExportSlot {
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
    let report_signatures = parent.is_none() && !matches!(plan, Bodies::Selected(_));
    if report_signatures {
        for (file, d) in &sigs.diags {
            files[file.0 as usize].diags.push(d.clone());
        }
        // the prefix's, found once
        let found = prefix.map_or(&[][..], |p| &p.reports);
        for (file, d) in reports(&cx.reader, &sigs, &foreign, threads)
            .into_iter()
            .chain(found.iter().cloned())
        {
            files[file.0 as usize].diags.push(d);
        }
    }
    // Body checking recovers from invalid signatures for diagnostics.
    // Export relies on their invariants, so do not attempt it in that case.
    let has_errors =
        |files: &[FileTypes]| files.iter().flat_map(|f| &f.diags).any(|d| !d.is_warning());
    let emit = export && !has_errors(&files);
    // After projection only the direct, checked parent can supply exports.
    // Do not compute a file-wide portable key just to run the sparse path.
    let namespace = prior
        .filter(|_| emit)
        .and(table.as_ref())
        .and_then(|table| {
            if saved.is_some() {
                prior?.namespace
            } else {
                Some(table.export_namespace(resolved, &sigs, threads))
            }
        });
    let previous = prior.filter(|p| !recollect && namespace.is_some() && p.namespace == namespace);
    // Only a fully validated live export avoids the worker. Portable
    // decoding, storage and differential checks stay off the dispatcher.
    let live_export = |i: usize| {
        let old = previous?.live_export(resolved, i, &sigs.fns[i], current.as_ref()?)?;
        // Re-emit placed bodies when declaration inputs may have changed.
        // The type-check result still follows its ordinary replay keys.
        if !sigs.macro_fns.is_empty() && old.calls_template(&sigs) {
            return None;
        }
        Some(old)
    };
    let unchecked = parent.and_then(|_| prior?.unchecked.as_ref());
    let revalidate = unchecked.is_some_and(|u| u.revalidate);
    let replay_body = |index: usize| {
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
        notify(index, &tree, Some(old.end), used.as_ref());
        Some(Found {
            result: summary,
            status: Some((content, Outcome::Reused)),
            used,
            text: Some(content),
            tree,
            output: Some((old.clone(), true)),
            signature: Some(old.end),
            reads: None,
        })
    };
    // The functions whose bodies a job read besides its own, for a session
    // to know which edits reach further. None once a read has no identity.
    let read = std::sync::Mutex::new(prior.map(|_| FastSet::default()));
    let note_read = |bodies: Option<Vec<(FileId, u32)>>| {
        if bodies.as_ref().is_none_or(|bodies| !bodies.is_empty()) {
            let mut read = read.lock().unwrap();
            match bodies {
                Some(bodies) => read.iter_mut().for_each(|r| r.extend(&bodies)),
                None => *read = None,
            }
        }
    };
    let noted = |(file, node): (FileId, u32), check: &mut dyn FnMut()| {
        let Some(current) = current.as_ref().filter(|_| prior.is_some()) else {
            check();
            return None;
        };
        let ((), deps) = record::scoped(check);
        note_read(current.bodies_at(&deps));
        let decl = resolved.world.file(file).parsed.tree.node(node);
        // a read that has no name can be of anything
        let keys = current.keys(&deps, file, decl);
        Some(keys.unwrap_or_else(|| vec![keys::Key::Whole]))
    };
    let check_function = |id| {
        if emit
            && !verify
            && cx.locals
            && let Some(result) = sigs.placed_function(&cx.reader, id)
        {
            macro_counts
                .placed_functions
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return result;
        }
        check::check_fn(&cx, id)
    };
    let compute = |index: usize,
                   publish: bool,
                   mut batch: Option<replay::Prefetched>,
                   templates: Option<&templates::Templates>| {
        // Private bodies take the same typed-body route. They must keep
        // their expression table until Program::add and must never be
        // sent to runtime emission or the ordinary live export table.
        let i = match jobs[index] {
            Job::Header(header) => {
                let mut result = check::FnResult::default();
                let mut associated = Vec::new();
                let mut tree = None;
                let reads = noted(header.source(resolved, &sigs), &mut || {
                    match header {
                        typed_out::Header::Adt(id)
                        | typed_out::Header::Static(id)
                        | typed_out::Header::Prop(id) => {
                            result = check::check_written_types(&cx, id);
                        }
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
                    let checked = result.diags.iter().all(|(_, d)| d.is_warning());
                    tree = (emit && checked).then(|| {
                        header
                            .emit(resolved, &sigs, result.logical.as_ref(), &associated)
                            .map(std::sync::Arc::new)
                    });
                });
                result.logical = None;
                drop(associated);
                if publish {
                    notify(index, &tree, None, None);
                }
                return Found {
                    result,
                    tree,
                    reads: reads.map(Arc::from),
                    ..Found::default()
                };
            }
            Job::Function(i) => i,
            Job::Associated(i, k) => {
                return Found::of(check::check_associated(&cx, ImplId(i as u32), k));
            }
            Job::Types(id) => {
                return Found::of(check::check_written_types(&cx, id));
            }
            Job::ImplHeader(i) => {
                return Found::of(check::check_impl_header(&cx, ImplId(i as u32)));
            }
        };
        // the keys of the stored entry this body was reused from or added
        // as, for the stages after it (RFC 0056)
        let retained = if verify { live_export(i) } else { None };
        let mut used = None;
        let mut text: Option<replay::Revision> = None;
        // what the check of a function without a body read
        let mut bodyless = None;
        let mut body = || {
            let id = FnId(i as u32);
            let check_body = || {
                providers
                    .get(&id)
                    .and_then(|slot| slot.lock().unwrap().take())
                    .unwrap_or_else(|| check_function(id))
            };
            let Some((cache, revisions)) = incremental else {
                return (check_body(), None);
            };
            let signature = &sigs.fns[i];
            let file = resolved.world.file(signature.file);
            let decl = file.parsed.tree.node(signature.node);
            let Some(block) = decl.child(proverb_syntax::Kind::Block) else {
                let mut result = check::FnResult::default();
                let at = (signature.file, signature.node);
                bodyless = noted(at, &mut || result = check_function(id));
                return (result, None);
            };
            let content = batch.as_ref().map_or_else(
                || revisions.content(resolved, signature.file, decl),
                |r| match r {
                    replay::Prefetched::Restart(e) => e.content,
                    replay::Prefetched::History(r) => r.content,
                },
            );
            text = Some(content);
            // the key of the stages still keyed by numbering
            // what the stages after this one find the body by
            let key = content;
            let archive = revisions.identities.file(signature.file);
            let slot = sigs
                .generated_fn(id)
                .or_else(|| revisions.identities.of(signature.file, signature.node));
            let check_recorded = || {
                record::scoped(|| {
                    record::record(record::Dep::Std);
                    // hidden_type(id, ..) below replays the provider's
                    // full dependency list if discovery did the check.
                    let body = check_body();
                    if !sigs.hidden_reads.is_empty() {
                        // A retained export can skip emission altogether.
                        // Its validity includes each opaque return type.
                        for &(_, callee) in &body.callees {
                            sigs.hidden_type(callee, 0);
                        }
                        sigs.hidden_type(id, 0);
                    }
                    body
                })
            };
            let (Some(slot), Some(current)) = (slot, current.as_ref()) else {
                return (check_function(id), None);
            };
            let decode = |wire: replay::CheckedBody| {
                let result = replay::decode_body(
                    &sigs,
                    &resolved.world,
                    &revisions.identities,
                    current,
                    signature,
                    decl,
                    wire,
                )?;
                // A body for the other role cannot supply this declaration.
                let logical = signature.logic || check::elided(block);
                if templates.is_none() && !check::private_stage(&cx, id) {
                    return None;
                }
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
                            wire: std::sync::Arc::new(replay::Payload::new(
                                wire.into_owned(),
                                false,
                            )),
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
                .and_then(|p| p.lookup(i, parent.is_some(), archive, slot, content, current))
                .and_then(|entry| {
                    let body = decode(entry.wire.read()?)?;
                    Some((body, BodyKeys::Resident(entry.clone(), true)))
                })
                .or_else(|| {
                    // A restart page has already validated this read set.
                    // Decode once in the worker. An unusable wire goes
                    // through the historical directory, just like a miss.
                    if let Some(replay::Prefetched::Restart(entry)) = &batch
                        && let Some(body) = entry.wire.read().and_then(decode)
                    {
                        return Some((body, BodyKeys::Resident(entry.clone(), false)));
                    }
                    let mut first = None;
                    if let Some(replay::Prefetched::History(row)) = batch.take() {
                        lists = row.lists;
                        first = row.first;
                    } else {
                        lists = cache
                            .read("typed-body", archive, slot, replay::lists_at(content))
                            .and_then(|wire| postcard::from_bytes(&wire).ok())
                            .unwrap_or_default();
                    }
                    lists.iter().find_map(|list| {
                        let revision = current.list(list)?;
                        let wire = match first.take() {
                            Some((expected, wire)) if expected == revision => wire,
                            _ => cache.read(
                                "typed-body",
                                archive,
                                slot,
                                replay::entry_at(content, revision),
                            ),
                        }?;
                        let body = decode(postcard::from_bytes(&wire).ok()?)?;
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
        let Some(templates) = templates else {
            debug_assert!(!publish);
            // A private function has no runtime export to own its
            // dependencies. Index them as unconditional job reads.
            let reads = used.as_ref().and_then(|keys| match keys {
                BodyKeys::Resident(entry, _) => Some(Arc::from(entry.keys.as_slice())),
                BodyKeys::Owned(_) => None,
            });
            return Found {
                result,
                status,
                used,
                reads,
                text,
                ..Found::default()
            };
        };
        // A live export consumer needs the typed expressions, but never
        // the display-only local summaries for --types. Their absolute spans
        // would tie every retained export to an unrelated edit earlier in
        // the file. Portable replay above still records the full result.
        if scope.is_some() {
            result.locals.clear();
        }
        // Keep export outside the recorded read set of type checking.
        // A typed result can be reused across a change to its consumer.
        let mut signature = None;
        let mut reads = Vec::new();
        let tree = (emit
            && sigs.fns[i].restated_by.is_none()
            && result.diags.iter().all(|(_, d)| d.is_warning()))
        .then(|| {
            let export = || {
                typed_out::function_using(
                    resolved,
                    &sigs,
                    FnId(i as u32),
                    result.body.as_ref().or(result.logical.as_ref()),
                    (templates, &macro_counts),
                )
                .and_then(|(mut tree, end)| {
                    templates.place(resolved, &mut tree, &macro_counts)?;
                    Ok((tree, end))
                })
            };
            let exported = match current.as_ref().filter(|_| scope.is_some()) {
                None => export(),
                Some(current) => {
                    let (exported, deps) = record::scoped(export);
                    let f = &sigs.fns[i];
                    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
                    let keys = current.keys(&deps, f.file, decl);
                    // a read that has no name can be of anything
                    reads = keys.unwrap_or_else(|| vec![keys::Key::Whole]);
                    exported
                }
            };
            exported.map(|(tree, end)| {
                signature = Some(end);
                std::sync::Arc::new(tree)
            })
        });
        let mut exported_reads = Vec::new();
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
        {
            Some((
                std::sync::Arc::new(replay::Export::capture(
                    entry,
                    &sigs.fns[i],
                    &result,
                    tree,
                    end,
                    reads,
                )),
                false,
            ))
        } else {
            exported_reads = reads;
            None
        };
        if export {
            // Keep the call summary and diagnostics. No expression table
            // needs to cross the worker boundary alongside the tree.
            result.body = None;
            result.logical = None;
        }
        if publish {
            notify(index, &tree, signature, used.as_ref());
        }
        let reads = bodyless.map(|mut own| {
            own.extend(exported_reads);
            own.sort_unstable();
            own.dedup();
            own.into()
        });
        Found {
            result,
            status,
            used,
            text,
            tree,
            output,
            signature,
            reads,
        }
    };
    // On a body edit keep unaffected entries and their results. A new
    // guest needs the helpers used by its own private program only.
    let private_bodies = std::cell::Cell::new(0usize);
    let early = std::cell::RefCell::new(early);
    // Removing a job fills its slot with the last one. Only freshly
    // collected jobs are ordered by function number.
    let job_index = |job: Job| {
        let Some(base) = parent else {
            return jobs.binary_search(&job).ok();
        };
        let at = match job {
            Job::Function(i) => {
                let f = sigs.fns.original(i)?;
                (f.file, f.node)
            }
            Job::Header(header) => header.source(resolved, &sigs),
            Job::Associated(..) | Job::Types(_) | Job::ImplHeader(_) => return None,
        };
        let index = *base.positions.get(&at)?;
        if base.jobs.get(index) == Some(&job) {
            return Some(index);
        }
        let index = *base.generated_positions.as_ref()?.get(&job)?;
        (base.jobs.get(index) == Some(&job)).then_some(index)
    };
    let function_job = |i| job_index(Job::Function(i));
    let prepare_templates = |patch: Option<(&[usize], &templates::Templates)>| {
        let mut prepared = FastMap::default();
        let mut templates = templates::Templates::default();
        // Serial checking retains bodies and preparation diagnostics too.
        // Only export translates the remaining private templates here.
        if (emit || !export)
            && patch.is_none()
            && let Some(ready) = early.borrow_mut().take()
        {
            templates = ready.templates;
            private_bodies.set(ready.bodies.len());
            for (i, result) in ready.bodies {
                if let Some(job) = function_job(i) {
                    prepared.insert(job, std::sync::Mutex::new(Some(result)));
                }
            }
        }
        if emit && !sigs.macro_fns.is_empty() {
            let computing = |i: usize| {
                let f = &sigs.fns[i];
                sigs.computation(f, resolved.world.file(f.file).parsed.tree.node(f.node))
                    .is_some()
            };
            let local = patch.and_then(|(edits, prior)| {
                let changed = templates::Templates::changed(
                    resolved,
                    &sigs,
                    &jobs,
                    edits,
                    computing,
                    function_job,
                )?;
                Some((changed, Some(prior)))
            });
            let (indices, retain) = local.unwrap_or_else(|| {
                let all = sigs
                    .macro_fns
                    .iter()
                    .filter_map(|&i| function_job(i).map(|k| (k, i)))
                    .collect();
                (all, None)
            });
            let mut indices = indices;
            if !prepared.is_empty() {
                // A helper can belong to both tiers. Include it in the
                // second program, reusing its already checked body.
                let late = indices
                    .iter()
                    .filter_map(|&(job, _)| (!prepared.contains_key(&job)).then_some(job))
                    .collect::<Vec<_>>();
                indices = templates::Templates::changed(
                    resolved,
                    &sigs,
                    &jobs,
                    &late,
                    computing,
                    function_job,
                )
                .unwrap_or(indices);
            }
            let mut found = proverb_resolve::in_parallel(indices.len(), threads, |k| {
                let (index, i) = indices[k];
                if let Some(checked) = prepared.get(&index) {
                    return checked.lock().unwrap().take().unwrap();
                }
                if computing(i) {
                    return compute(index, false, None, None);
                }
                // Do not notify a subscriber during speculative preparation.
                if !revalidate && let Some(hit) = replay_body(index) {
                    return hit;
                }
                compute(index, false, None, Some(&templates))
            });
            let code: Vec<_> = indices
                .iter()
                .enumerate()
                .filter_map(|(k, &(_, i))| computing(i).then_some((k, i)))
                .collect();
            private_bodies.set(
                private_bodies.get()
                    + code
                        .iter()
                        .filter(|&&(k, _)| {
                            !prepared.contains_key(&indices[k].0)
                                && !matches!(found[k].status, Some((_, Outcome::Reused)))
                        })
                        .count(),
            );
            let expand = if code.is_empty() {
                None
            } else {
                // A runtime function can supply a scalar computation to
                // the guest. Its normal export serves both stages, and
                // the runtime consumer must still see it exactly once.
                let mut diagnosed = false;
                let shared = templates::ordinary::Ordinary::collect(
                    resolved,
                    &sigs,
                    code.iter()
                        .map(|&(k, i)| (i, found[k].result.body.as_ref())),
                )
                .and_then(|graph| {
                    templates.ordinary = templates.ordinary.replacing(&indices, graph.clone());
                    graph
                        .functions()
                        .map(|i| {
                            let job = function_job(i)
                                .ok_or_else(|| format!("missing body for {}", sigs.fns[i].name))?;
                            let result = if patch.is_none() {
                                replay_body(job)
                                    .unwrap_or_else(|| compute(job, true, None, Some(&templates)))
                            } else {
                                compute(job, false, None, Some(&templates))
                            };
                            let tree = result
                                .tree
                                .as_ref()
                                .and_then(|tree| tree.as_ref().ok())
                                .map(|t| {
                                    typed_out::shared_tree(
                                        resolved,
                                        &sigs,
                                        FnId(i as u32),
                                        result.result.body.as_ref(),
                                        || Ok((**t).clone()),
                                    )
                                })
                                .transpose()
                                .map_err(|err| err.what.to_owned())?;
                            diagnosed |= result.result.diags.iter().any(|(_, d)| !d.is_warning());
                            let calls = result.result.callees.iter().map(|&(_, id)| id).collect();
                            prepared.insert(job, std::sync::Mutex::new(Some(result)));
                            tree.map(|tree| typed_out::macro_code::Shared {
                                index: i,
                                tree,
                                calls,
                            })
                            .ok_or_else(|| {
                                format!("could not export shared function {}", sigs.fns[i].name)
                                    .into()
                            })
                        })
                        .collect()
                });
                // Report a broken shared body on its own declaration.
                // A second export error on the first private entry would
                // depend on which unrelated roots were reused.
                if diagnosed {
                    None
                } else {
                    templates::prepare(
                        resolved,
                        &sigs,
                        shared,
                        &code,
                        &mut found,
                        evaluation,
                        // The debug differential check compares every job,
                        // including the private slots retained in a session.
                        resident.is_some() || cfg!(debug_assertions),
                    )
                }
            };
            // The private trees above must not be placed using the old
            // snapshot. Retain the unaffected definitions only now.
            if let Some(prior) = retain {
                let graph = prior.ordinary.replacing(&indices, templates.ordinary);
                templates = prior.clone();
                templates.ordinary = graph;
            }
            for ((index, i), mut result) in indices.into_iter().zip(found) {
                let entry = expand.as_ref().filter(|_| computing(i));
                if !computing(i)
                    && let Some(Ok(tree)) = &result.tree
                    && let Err(reason) = proverb_typed::place::template_signature(tree)
                {
                    let f = &sigs.fns[i];
                    result.result.diags.push((
                        f.file,
                        proverb_syntax::Diagnostic::new(
                            crate::codes::MACRO_UNSUPPORTED,
                            reason,
                            f.name_span,
                            "this template cannot be placed",
                        ),
                    ));
                    result.tree = None;
                }
                templates.insert(resolved, &sigs, i, result.tree.as_ref(), entry);
                prepared.insert(index, std::sync::Mutex::new(Some(result)));
            }
        }
        (prepared, templates)
    };
    // What was left to check is usable only with the declarations of this
    // revision. If anything else is needed, run ordinary reduction before
    // publishing anything.
    let patch = || {
        let source = resolved.body_revision()?;
        let current = current.as_ref()?;
        let (old, base, unchecked) = (prior?, parent?, unchecked?);
        if !source.same(&base.source) {
            return None;
        }
        let readers = unchecked.readers.iter();
        let readers = readers.filter(|reader| !old.holds(current, reader));
        let left = (unchecked.written.iter().copied()).chain(readers.map(|reader| reader.job));
        let mut edits: Vec<usize> = left.map(job_index).collect::<Option<_>>()?;
        let mut next = base.clone();
        let mut prepared = FastMap::default();
        if !sigs.macro_fns.is_empty() {
            // The written set includes affected templates. Follow calls by
            // function number, resolving each job in this revision.
            base.templates
                .ordinary
                .include(&jobs, &mut edits, function_job)?;
            if edits
                .iter()
                .any(|&k| matches!(jobs[k], Job::Function(i) if sigs.is_template(i)))
            {
                // Only body edits, with the previous declaration identities.
                // Compute the affected callers before replacing any edges.
                base.template_users
                    .include(&jobs, &mut edits, function_job)?;
                edits.sort_unstable();
                edits.dedup();
                (prepared, next.templates) = prepare_templates(Some((&edits, &base.templates)));
                if prepared.is_empty() {
                    return None;
                }
                // Include disconnected jobs when we had to rebuild
                // the complete evaluator program.
                edits.extend(prepared.keys().copied());
                edits.sort_unstable();
                edits.dedup();
            }
        }
        if revalidate {
            if prepared.is_empty() {
                return None;
            }
            let rebuilt = prepared.keys().filter_map(|&job| match jobs[job] {
                Job::Function(i) => Some(i),
                _ => None,
            });
            for method in next.templates.revalidate(
                &base.templates,
                resolved,
                &sigs,
                &macro_counts,
                rebuilt,
            )? {
                edits.push(function_job(method.0 as usize)?);
            }
            edits.sort_unstable();
            edits.dedup();
        }
        // The jobs find what they do on their own, so that an edit of what
        // many functions use has every core.
        let found = proverb_resolve::in_parallel(edits.len(), threads, |k| {
            let at = edits[k];
            if let Some(slot) = prepared.get(&at) {
                return slot.lock().unwrap().take();
            }
            Some(compute(at, false, None, Some(&next.templates)))
        });
        let mut found: Vec<Found> = found.into_iter().collect::<Option<_>>()?;
        next.incremental.revisions = table.as_ref()?.clone();
        let mut memo = old.fork();
        memo.namespace = namespace;
        let mut reused = 0;
        let mut functions = 0;
        let mut failed = false;
        let mut calls = Vec::new();
        // A declaration edit can make even an unchanged helper depend
        // on a generated name through a signature several calls away.
        let mut closure_changed = unchecked.declared && !sigs.declaring_helpers().is_empty();
        let mut changes = Vec::new();
        for (&index, found) in edits.iter().zip(&mut found) {
            next.reports.jobs.remove(&index);
            let given = std::mem::take(&mut found.result.diags);
            failed |= given.iter().any(|(_, d)| !d.is_warning());
            if !given.is_empty() {
                next.reports.jobs.insert(index, given);
            }
            if let Job::Header(_) = jobs[index] {
                let made = std::mem::take(&mut found.result.callees);
                next.reports.header_calls(index, base.sites[index].0, made);
            }
            if let Job::Function(i) = jobs[index] {
                let at = (sigs.fns[i].file, sigs.fns[i].node);
                calls.push((at, i));
                next.template_users
                    .revise(&sigs, i, &base.calls[i], &found.result.callees);
                closure_changed |= next.declaring.revise(
                    FnId(i as u32),
                    found.result.generated_read,
                    std::mem::take(&mut found.result.dispatch),
                    &base.calls[i],
                    &found.result.callees,
                );
                next.calls[i] = std::mem::take(&mut found.result.callees);
                let exposure = std::mem::take(&mut found.result.exposure);
                next.expose(FnId(i as u32), exposure);
            }
        }
        let gone = unchecked.gone.iter();
        let edited: Vec<_> = (calls.iter())
            .map(|&(at, i)| (at, &base.calls[i][..], &next.calls[i][..]))
            .chain(gone.map(|(at, calls)| (*at, &calls[..], &[][..])))
            .collect();
        let imports = &base.reports.imports;
        let headers = &next.reports.header_calls;
        next.reports.imports = if *headers == base.reports.header_calls {
            imports.revise(resolved, &sigs, &edited, &next.calls, headers)
        } else {
            live::TraitImports::new(resolved, &sigs, next.calls.iter(), headers)
        };
        let changed: Vec<_> = calls.iter().map(|&(_, i)| FnId(i as u32)).collect();
        failed |= !next.exposures.allows(resolved, &sigs, &changed);
        let violations = if closure_changed {
            next.declaring.check(resolved, &sigs, |i| &next.calls[i])
        } else {
            Vec::new()
        };
        failed |= !violations.is_empty();
        if failed {
            // The next revision goes on from the last one without errors,
            // with all of this still to check.
            let mut files = next.reports.files(resolved);
            next.exposures.check(resolved, &sigs, &mut files);
            for (_, file, diag) in violations {
                files[file.0 as usize].diags.push(diag);
            }
            finish_diagnostics(resolved, &mut files);
            memo.visited = edits.len();
            memo.sparse = true;
            memo.snapshot = Some(base.clone());
            memo.unchecked = Some(unchecked.clone());
            memo.readers = old.readers.lock().unwrap().take().into();
            let checked = Checked {
                files: Arc::new(files),
                export_revision: ExportRevision::default(),
                sigs: sigs.clone(),
                bodies: vec![],
                exported: Some(Pages::default()),
                exported_functions: 0,
                reused_exports: 0,
                exported_calls: Some(next.calls),
                logical: vec![],
                associated: vec![],
                written_types: FastMap::default(),
                impl_headers: FastMap::default(),
                revisions: next.revisions,
                identities: Some(identities.clone()),
                incremental: Some(next.incremental),
            };
            return Some((checked, memo, replay::Reuse::default()));
        }
        for (&index, found) in edits.iter().zip(found) {
            let tree = found.tree?;
            if tree.is_err() {
                return None;
            }
            // One can read what is another now, and say the same.
            let mut replace = |site, tree: &typed_out::SharedTree, end, inputs| {
                let old = next.trees[index].1.as_ref().ok();
                let new = tree.as_ref().ok().filter(|_| old != tree.as_ref().ok());
                changes.extend(new.map(|tree| Replacement {
                    site,
                    key: route(index),
                    tree: tree.clone(),
                    end,
                    inputs,
                }));
            };
            let Job::Function(i) = jobs[index] else {
                replace(base.sites[index], &tree, None, None);
                next.trees[index].1 = tree;
                next.reads[index] = found.reads;
                continue;
            };
            functions += 1;
            let at = (sigs.fns[i].file, sigs.fns[i].node);
            if base.read.contains(&at) && !sigs.hidden_reads.contains_key(&FnId(i as u32)) {
                return None;
            }
            if let Some(entry) = &old.entries[i] {
                memo.bytes -= entry.wire.bytes.len();
            }
            let Some((export, _)) = found.output else {
                if let Some((key, outcome)) = found.status {
                    // The evaluator already consumed the checked body.
                    // Keep its portable record for the next edit, and its
                    // tree for verification. It has no runtime replacement.
                    if !prepared.contains_key(&index) || !sigs.is_template(i) {
                        return None;
                    }
                    let Some(BodyKeys::Resident(entry, _)) = &found.used else {
                        return None;
                    };
                    let bodies = current.bodies(&entry.keys)?;
                    if !bodies.is_empty() {
                        Arc::make_mut(&mut next.read).extend(bodies);
                    }
                    reused += usize::from(matches!(outcome, Outcome::Reused));
                    memo.bytes += entry.wire.bytes.len();
                    memo.entries[i] = Some(entry.clone());
                    memo.exports[i] = None;
                    next.trees[index].1 = tree;
                    next.reads[index] = Some(found.reads?);
                    next.revisions[i] = Some(key);
                    next.incremental.body_keys[i] = found.used;
                    next.incremental.contents[i] = found.text;
                    continue;
                }
                // It has no body, so that what follows reads its header.
                if !sigs.is_template(i) {
                    replace(at, &tree, found.signature, None);
                }
                next.trees[index].1 = tree;
                memo.entries[i] = None;
                memo.exports[i] = None;
                next.reads[index] = found.reads;
                next.revisions[i] = None;
                next.incremental.body_keys[i] = None;
                next.incremental.contents[i] = None;
                continue;
            };
            let (key, outcome) = found.status?;
            let bodies = current.bodies(&export.entry.keys)?;
            if !bodies.is_empty() {
                Arc::make_mut(&mut next.read).extend(bodies);
            }
            reused += usize::from(matches!(outcome, Outcome::Reused));
            memo.bytes += export.entry.wire.bytes.len();
            memo.entries[i] = Some(export.entry.clone());
            // The tree can be the same as before, and yet name a function
            // that declares something else now.
            if !sigs.is_template(i) {
                changes.push(Replacement {
                    site: at,
                    key: route(index),
                    tree: export.tree.clone(),
                    end: Some(export.end),
                    inputs: Some(replay::BodyInputs::of(found.used.as_ref()?)?),
                });
            }
            next.trees[index].1 = tree;
            memo.exports[i] = Some(export);
            memo.update_source(resolved, at.0);
            next.reads[index] = None;
            next.revisions[i] = Some(key);
            next.incremental.body_keys[i] = found.used;
            next.incremental.contents[i] = found.text;
        }
        let gone = unchecked.gone_keys.iter().copied();
        next.revision = (base.revision).next(unchecked.declared, changes, gone);
        // The next revision asks who reads what. Nothing below fails.
        let mut readers = old.readers.lock().unwrap().take();
        if let Some(readers) = &mut readers {
            for (index, job) in edits.iter().map(|&index| (index, jobs[index])) {
                if let Some(reads) = &base.reads[index] {
                    readers.remove(&identities, job, advance::header_reads(reads));
                }
                if let Some(reads) = &next.reads[index] {
                    readers.add(&identities, job, advance::header_reads(reads));
                }
                let Job::Function(i) = job else { continue };
                if let Some(prior) = &old.exports[i] {
                    readers.remove(&identities, job, prior.read());
                }
                if let Some(export) = &memo.exports[i] {
                    readers.add(&identities, job, export.read());
                }
            }
        }
        memo.readers = readers.into();
        let reported = base.files.iter().any(|file| !file.diags.is_empty());
        if reported || !next.reports.is_empty() {
            next.files = Arc::new(next.reports.files(resolved));
        }
        let hits = next.functions - functions;
        let recomputed = functions - reused;
        let functions = next.functions;
        memo.hits = hits + reused;
        memo.visited = edits.len();
        memo.relocated_exports = if unchecked.moved { hits } else { 0 };
        memo.sparse = true;
        memo.snapshot = Some(next.clone());
        Some((
            Checked {
                files: next.files,
                export_revision: next.revision,
                sigs: sigs.clone(),
                bodies: vec![],
                exported: Some(next.trees),
                exported_functions: functions,
                reused_exports: hits,
                exported_calls: Some(next.calls),
                logical: vec![],
                associated: vec![],
                written_types: FastMap::default(),
                impl_headers: FastMap::default(),
                revisions: next.revisions,
                identities: Some(identities.clone()),
                incremental: Some(next.incremental),
            },
            memo,
            replay::Reuse {
                reused: hits + reused,
                recomputed,
            },
        ))
    };
    if let Some((checked, mut memo, bodies)) = patch() {
        let beyond = |left: &advance::Unchecked| left.declared || checked.errors() != 0;
        if cfg!(debug_assertions) && unchecked.is_some_and(beyond) {
            let plan = Bodies::Export(None, evaluator);
            let (fresh, _) = run(resolved, threads, locals, target, None, plan, prefix);
            checked.assert_same(&fresh);
        }
        let initial = resident.take().unwrap();
        memo.declarations = initial.declarations;
        memo.signatures = initial.signatures;
        memo.signature_hits = initial.signature_hits;
        memo.declarations_reused = initial.declarations_reused;
        return (
            checked,
            SourceReuse {
                macros: macro_counts.report(private_bodies.get()),
                resident: Some(memo),
                signatures,
                bodies,
                differs: vec![],
                signatures_differ,
            },
        );
    }
    if revalidate {
        // No exports have been submitted. A failed comparison invalidates
        // the declarations themselves, not just the ordinary body cache.
        let (checked, mut reuse) = run_attempt(
            resolved,
            threads,
            locals,
            target,
            cache.map(|c| (c, verify)),
            (plan, true),
            prefix,
        );
        let work = macro_counts.report(private_bodies.get());
        reuse.macros.private_bodies += work.private_bodies;
        reuse.macros.local_executable_hits += work.local_executable_hits;
        reuse.macros.evaluations += work.evaluations;
        reuse.macros.placements += work.placements;
        reuse.macros.placed_functions += work.placed_functions;
        return (checked, reuse);
    }
    // Ask for the results of many functions at a time, unless the session has
    // most of them: then nearly every group would be asked for in vain.
    const WIDTH: usize = 128;
    let batches = incremental.and_then(|(cache, revisions)| {
        let known = prior.map_or(0, |p| p.entries.iter().flatten().count());
        if jobs.len() < 2 || known * 2 > jobs.len() {
            return None;
        }
        cache.body_reader()?;
        let groups = jobs
            .chunks(WIDTH)
            .map(|_| std::sync::OnceLock::new())
            .collect::<Vec<_>>();
        Some((cache, revisions, current.as_ref()?, groups))
    });
    // Keep the job slots and the single reduction for diagnostics and
    // replay accounting. Definitions are typed once before callers and
    // never passed to an elaboration subscriber.
    let (prepared, templates) = prepare_templates(None);
    let replay_export = |index| {
        if !prepared.is_empty() && prepared.contains_key(&index) {
            return None;
        }
        replay_body(index)
    };
    let work = |index: usize| {
        if !prepared.is_empty()
            && let Some(entry) = prepared.get(&index)
        {
            return entry
                .lock()
                .unwrap()
                .take()
                .expect("each definition reduced once");
        }
        let row = batches
            .as_ref()
            .and_then(|(cache, revisions, current, groups)| {
                let Job::Function(i) = jobs[index] else {
                    return None;
                };
                let member = |i: usize| {
                    let f = &sigs.fns[i];
                    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
                    decl.child(proverb_syntax::Kind::Block)?;
                    Some((
                        revisions.identities.file(f.file),
                        sigs.generated_fn(FnId(i as u32))
                            .or_else(|| revisions.identities.of(f.file, f.node))?,
                    ))
                };
                let content = |i: usize| {
                    let f = &sigs.fns[i];
                    revisions.content(
                        resolved,
                        f.file,
                        resolved.world.file(f.file).parsed.tree.node(f.node),
                    )
                };
                let group = groups[index / WIDTH].get_or_init(|| {
                    let start = index / WIDTH * WIDTH;
                    let jobs = &jobs[start..jobs.len().min(start + WIDTH)];
                    let members = jobs
                        .iter()
                        .map(|job| match *job {
                            Job::Function(i) => member(i),
                            _ => None,
                        })
                        .collect::<Vec<_>>();
                    replay::page::Page::open(*cache, current, &members, |at| {
                        let Job::Function(i) = jobs[at] else {
                            unreachable!()
                        };
                        content(i)
                    })
                });
                group.take(index % WIDTH, current, || {
                    let (a, s) = member(i)?;
                    Some((a, s, content(i)))
                })
            });
        compute(index, true, row, Some(&templates))
    };
    let count = sigs.fns.len();
    let slots = if export { 0 } else { count };
    let mut bodies: Vec<_> = (0..slots).map(|_| None).collect();
    let mut logical: Vec<_> = (0..slots).map(|_| None).collect();
    let mut exposures = exposure::Index::default();
    let mut callees = vec![vec![]; count];
    let mut declaring = declaring_calls::Closure::default();
    let mut template_users = templates::Users::default();
    let mut body_reuse = replay::Reuse::default();
    if let Some(next) = resident.as_mut() {
        next.entries = vec![None; count].into();
        next.namespace = namespace.or_else(|| {
            emit.then(|| (table.as_ref().unwrap()).export_namespace(resolved, &sigs, threads))
        });
        next.exports = vec![None; count].into();
    }
    let mut revisions = if incremental.is_some() {
        vec![None; count]
    } else {
        vec![]
    };
    let mut differs = Vec::new();
    let mut hidden = Vec::new();
    let mut job_reads = if resident.is_some() {
        vec![None; jobs.len()]
    } else {
        vec![]
    };
    let mut reports = live::Reports::default();
    let mut failed = Vec::new();
    let site = |job: Job| match job {
        Job::Header(header) => header.source(resolved, &sigs),
        Job::Function(i) => (sigs.fns[i].file, sigs.fns[i].node),
        Job::Associated(..) | Job::Types(_) | Job::ImplHeader(_) => {
            unreachable!("a job of an export")
        }
    };
    let only_jobs_report = files.iter().all(|f| f.diags.is_empty());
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
    proverb_work::ordered_with_replay(
        jobs.len(),
        threads,
        replay_export,
        work,
        |index, found: Found| {
            let Found {
                result: r,
                status,
                used,
                text,
                tree,
                output,
                signature: _,
                reads,
            } = found;
            if let Some(slot) = job_reads.get_mut(index) {
                *slot = reads;
            }
            let mut tree = tree;
            let mut refused = false;
            if resident.is_some() && !r.diags.is_empty() {
                reports.jobs.insert(index, r.diags.clone());
                refused = r.diags.iter().any(|(_, d)| !d.is_warning());
            }
            if export && refused {
                // A session keeps the rest, and checks this again.
                failed.push(jobs[index]);
                let (_, node) = site(jobs[index]);
                tree = Some(Err(typed_out::Unsupported::new(
                    node,
                    "a declaration with an error",
                )));
            }
            for (file, d) in r.diags {
                files[file.0 as usize].diags.push(d);
            }
            match jobs[index] {
                Job::Header(h) => {
                    let (file, _) = h.source(resolved, &sigs);
                    reports.header_calls(index, file, r.callees);
                    if let Some(tree) = tree {
                        exported.as_mut().unwrap().push((file.0, tree));
                    }
                }
                Job::Associated(i, k) => associated[i][k] = r.logical,
                Job::Types(item) => {
                    reports.header_calls(index, resolved.world.item(item).file, r.callees);
                    if let Some(body) = r.logical {
                        written_types.insert(item, body);
                    }
                }
                Job::ImplHeader(i) => {
                    reports.header_calls(index, sigs.impls[i].file, r.callees);
                    if let Some(body) = r.logical {
                        impl_headers.insert(i, body);
                    }
                }
                Job::Function(i) => {
                    if let (Some(memo), Some(BodyKeys::Resident(entry, hit))) =
                        (&mut resident, &used)
                    {
                        memo.hits += usize::from(*hit);
                        memo.bytes += entry.wire.bytes.len();
                        memo.entries[i] = Some(entry.clone());
                        if let Some((tree, reused)) = output {
                            memo.retain_export(resolved, i, tree);
                            reused_exports += usize::from(reused);
                        }
                    }
                    if let (Some(trees), Some(tree)) = (&mut exported, tree) {
                        trees.push((sigs.fns[i].file.0, tree));
                        exported_functions += 1;
                    }
                    if let (Some(_), Some(current), false) = (&resident, &current, refused) {
                        match &used {
                            Some(used) => note_read(current.bodies(used.keys())),
                            // its reads were noted when it was checked
                            None if text.is_none() => {}
                            None => note_read(None),
                        }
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
                    if let Some(h) = r.hidden
                        && !sigs.hidden.contains_key(&FnId(i as u32))
                    {
                        hidden.push((FnId(i as u32), h));
                    }
                    if scope.is_some() && !sigs.macro_fns.is_empty() {
                        template_users.revise(&sigs, i, &[], &r.callees);
                    }
                    declaring.record(FnId(i as u32), r.generated_read, r.dispatch);
                    exposures.record(FnId(i as u32), r.exposure);
                    callees[i] = r.callees;
                }
            }
            Ok::<_, std::convert::Infallible>(())
        },
    )
    .unwrap();
    if let (Some((cache, _, _, groups)), Some(memo)) = (batches, resident.as_mut()) {
        let written = proverb_resolve::in_parallel(groups.len(), threads, |at| {
            let start = at * WIDTH;
            let jobs = &jobs[start..jobs.len().min(start + WIDTH)];
            let entries = jobs.iter().map(|job| match *job {
                Job::Function(i) => memo.entries[i].as_deref(),
                _ => None,
            });
            (groups[at].get()).is_some_and(|page| page.publish(cache, entries))
        });
        memo.restart_writes += written.into_iter().filter(|written| *written).count();
        for page in groups.iter().filter_map(|group| group.get()) {
            memo.restart_pages += 1;
            memo.restart_matches += page.matches();
            let (available, loaded) = page.recipe_counts();
            memo.restart_recipes += available;
            memo.restart_loaded += loaded;
        }
    }
    for (id, file, diag) in declaring.check(resolved, &sigs, |i| &callees[i]) {
        failed.push(Job::Function(id.0 as usize));
        files[file.0 as usize].diags.push(diag);
    }
    let exposing = exposures.check(resolved, &sigs, &mut files);
    failed.extend(exposing.into_iter().map(|id| Job::Function(id.0 as usize)));
    reports.imports =
        live::TraitImports::new(resolved, &sigs, callees.iter(), &reports.header_calls);
    for (file, d) in reports.imports.unused(resolved, skipped) {
        files[file.0 as usize].diags.push(d);
    }
    if report_signatures
        && !sigs.macro_fns.is_empty()
        && sigs.diags.iter().any(|(_, d)| d.code == codes::MACRO_STAGE)
    {
        templates::explain_options(resolved, &sigs, &mut files);
    }
    finish_diagnostics(resolved, &mut files);
    if report_signatures
        && sigs.declaring_templates
        && sigs.diags.iter().any(|(_, d)| !d.is_warning())
    {
        sigs.remove_repeated_template_errors(resolved, &mut files);
    }
    // A provisional tree cannot admit a partial target. This includes
    // errors found only after exposure and import checking.
    let functions = exported_functions;
    let mut partial = None;
    if let Some(trees) = &mut exported
        && has_errors(&files)
    {
        partial = Some(Pages::from(std::mem::take(trees)));
        exported_functions = 0;
        reused_exports = 0;
    }
    let sites: Vec<_> = match &resident {
        Some(_) if export => jobs.iter().map(|job| site(*job)).collect(),
        _ => Vec::new(),
    };
    let impl_conditions = cx.impl_conditions;
    let read = read.into_inner().unwrap();
    drop(current);
    drop(foreign);
    // the hidden types of `Some` results, in the declarations' types, and
    // the results that hold their own (`gen.some.result`)
    let mut sigs = sigs;
    if !hidden.is_empty() {
        let sigs = Arc::make_mut(&mut sigs);
        install_hidden(sigs, hidden);
        // such a result's type has no end, so later stages do not see it
        for (f, file, d) in check::own_results(sigs) {
            // Discovery deliberately removes cyclic representations.
            // Never advance a partial set of providers past that error.
            resident = None;
            sigs.hidden.remove(&f);
            let diags = &mut files[file.0 as usize].diags;
            diags.push(d);
            diags.sort_by_key(|d| d.primary.span.start);
        }
    }
    let checked = Checked {
        files: Arc::new(files),
        export_revision: Default::default(),
        sigs,
        bodies,
        exported: exported.map(Pages::from),
        exported_functions,
        reused_exports,
        exported_calls: export.then(|| callees.into()),
        logical,
        associated,
        written_types,
        impl_headers,
        revisions: revisions.into(),
        identities: table.as_ref().map(|table| table.identities.clone()),
        incremental: table.map(|revisions| Incremental {
            locations,
            revisions,
            layouts,
            impl_conditions,
            body_keys: body_keys.into(),
            contents: contents.into(),
        }),
    };
    if cfg!(debug_assertions) && saved.is_some() && checked.errors() == 0 {
        let plan = Bodies::Export(None, evaluator);
        let (fresh, _) = run(resolved, threads, locals, target, None, plan, prefix);
        checked.assert_same(&fresh);
    }
    if let Some(memo) = &mut resident {
        memo.visited = jobs.len();
        failed.sort_unstable();
        failed.dedup();
        let trees = partial.as_ref().or(checked.exported.as_ref());
        // The session keeps a row for each tree. A specification's copy of a
        // function has none: an edit that reaches it is not followed.
        let restated = |job: &Job| match *job {
            Job::Function(i) => checked.sigs.fns[i].restated_by.is_some(),
            _ => false,
        };
        let rows = jobs.partition_point(|job| !restated(job));
        let known = trees.filter(|trees| {
            let stands = |(job, (_, tree)): (&Job, &typed_out::SharedExport)| {
                tree.is_ok() || failed.binary_search(job).is_ok()
            };
            trees.len() == rows
                && reports.jobs.keys().all(|&index| index < rows)
                && jobs.iter().zip(trees.iter()).all(stands)
        });
        let known = known.filter(|_| only_jobs_report && memo.declarations.is_some());
        if let (Some(trees), Some(source), Some(calls), Some(inputs), Some(read)) = (
            known,
            resolved.body_revision(),
            &checked.exported_calls,
            &checked.incremental,
            read,
        ) {
            memo.unchecked = (!failed.is_empty()).then(|| advance::Unchecked {
                written: failed,
                ..Default::default()
            });
            let (mut jobs, mut sites) = (jobs, sites);
            if rows < jobs.len() {
                Arc::make_mut(&mut jobs).truncate(rows);
                sites.truncate(rows);
                job_reads.truncate(rows);
            }
            memo.snapshot = Some(Snapshot {
                source: source.clone(),
                revision: checked.export_revision.clone(),
                files: checked.files.clone(),
                positions: Arc::new(sites.iter().copied().zip(0..).collect()),
                generated_positions: checked.sigs.generated.as_ref().map(|_| {
                    Arc::new(
                        jobs.iter()
                            .enumerate()
                            .filter_map(|(index, &job)| {
                                match job {
                                    Job::Function(i) => checked.sigs.generated_fn(FnId(i as u32)),
                                    Job::Header(typed_out::Header::Impl(i)) => {
                                        checked.sigs.generated_impl(ImplId(i as u32))
                                    }
                                    _ => None,
                                }
                                .map(|_| (job, index))
                            })
                            .collect(),
                    )
                }),
                sites: Arc::new(sites),
                jobs,
                reads: job_reads.into(),
                read: Arc::new(read),
                reports,
                exposures: Arc::new(exposures),
                trees: trees.clone(),
                templates,
                template_users,
                calls: calls.clone(),
                declaring,
                revisions: checked.revisions.clone(),
                incremental: inputs.clone(),
                functions,
            });
        }
    }
    (
        checked,
        SourceReuse {
            macros: macro_counts.report(private_bodies.get()),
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

impl Checked {
    /// Panic unless this says of a program without errors what a check of
    /// it that knows nothing of earlier revisions does. The two may number
    /// the functions and order the exports differently.
    fn assert_same(&self, fresh: &Self) {
        let exports = |checked: &Self| {
            let trees = checked.exported.iter().flat_map(|trees| trees.iter());
            let tree = |(_, tree): &typed_out::SharedExport| {
                // What the compiler does not support yet has no tree.
                let tree = tree.as_ref().ok()?.clone();
                Some((
                    (tree.file, tree.node.0, tree.path_of(tree.path).to_owned()),
                    tree,
                ))
            };
            trees.filter_map(tree).collect::<BTreeMap<_, _>>()
        };
        let (kept, new) = (exports(self), exports(fresh));
        assert!(kept.keys().eq(new.keys()));
        for (kept, new) in kept.values().zip(new.values()) {
            assert_eq!(kept, new);
        }
        for (kept, new) in self.files.iter().zip(fresh.files.iter()) {
            assert_eq!(kept.diags, new.diags);
        }
        let calls = |checked: &Self| {
            let calls = checked.exported_calls.iter().flat_map(|calls| calls.iter());
            let place = |f: usize| {
                let key = checked.sigs.generated_fn(FnId(f as u32));
                let f = &checked.sigs.fns[f];
                (f.file.0, f.node, key)
            };
            let made = |(i, calls): (usize, &Vec<(u32, FnId)>)| {
                let mut calls: Vec<_> = (calls.iter())
                    .map(|&(at, f)| (at, place(f.0 as usize)))
                    .collect();
                calls.sort_unstable();
                (!calls.is_empty()).then(|| (place(i), calls))
            };
            calls
                .enumerate()
                .filter_map(made)
                .collect::<BTreeMap<_, _>>()
        };
        assert_eq!(calls(self), calls(fresh));
    }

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

/// What the passes over every declaration derive into `sigs`, and what
/// they find wrong, of the declarations they have not been through
/// (`Sigs::done`).
fn derive(reader: &Reader<'_>, sigs: &mut Sigs) {
    // termination by form (RFC 0044): no other analysis runs
    let founded = founded::check(reader, sigs);
    sigs.diags.extend(founded.diags);
    sigs.invalid_associated_traits.extend(founded.rejected);
    sigs.self_requiring_traits = founded.self_requiring;
    // these are part of what every query's declarations are checked for
    sigs.solver = Default::default();
    finite::hold_inline(sigs);
    send::reach_all(sigs);
    let mut finite = finite::check(reader, sigs);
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
        &sigs.held_inline,
        &written,
    ));
    finite.retain(|(file, _)| !sigs.done(*file));
    sigs.diags.extend(finite);
    sigs.diags.extend(recursive::check(sigs));
    implied_bindings(sigs);
    implied_equalities(sigs);
    defaults::lower(reader, sigs);
    specs::check(reader, sigs);
}

/// Check both clauses, including unnamed entries and bodyless methods.
/// Only the associated declaration check is independent of the caller's bounds.
fn contract_permissions(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut checked = FastMap::default();
    let mut out = Vec::new();
    for i in sigs.pending_ids() {
        let f = &sigs.fns[i];
        if f.contract_tys.is_empty() {
            continue;
        }
        let _row = sigs.report_reads.note(Row::Function(i));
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
                        not_fungible(&ty, reader.node(f.file, entry.node).span())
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

/// What the reporting passes over every declaration find of those they
/// have not been through (`Sigs::done`). What they find of a done file's
/// declarations reads only done files', and was found with them.
fn reports(
    reader: &Reader<'_>,
    sigs: &Sigs,
    foreign: &foreign::Values,
    threads: usize,
) -> Vec<(FileId, Diagnostic)> {
    let mut found = declaration_reports(reader, sigs, threads);
    found.extend(foreign::types(reader, foreign));
    found.retain(|(file, _)| !sigs.done(*file));
    found
}

/// Those of [`reports`] that take each declaration on its own terms.
fn declaration_reports(
    reader: &Reader<'_>,
    sigs: &Sigs,
    threads: usize,
) -> Vec<(FileId, Diagnostic)> {
    type Pass = fn(&Reader<'_>, &Sigs) -> Vec<(FileId, Diagnostic)>;
    const PASSES: [Pass; 19] = [
        function_marks,
        growth::check,
        own_clashes,
        coherence::check,
        drop_heads,
        const_heads,
        members::check,
        members::open_marks,
        founded::requirements,
        defaults::check,
        foreign::trusted_roots,
        foreign::exclusive_results,
        foreign::imported_parameters,
        foreign::thread_bound,
        objects::check,
        births::check,
        births::current,
        contract_permissions,
        send::check,
    ];
    // One pass asks the trait solver about every implementation.
    let impls = sigs.pending_impls();
    let runs: Vec<_> = impls.chunks(64).collect();
    let jobs = 1 + runs.len() + PASSES.len();
    let found = proverb_resolve::in_parallel(jobs, threads, |i| match i.checked_sub(1) {
        None => classes(reader, sigs),
        Some(i) => match runs.get(i) {
            Some(run) => associated_classes(reader, sigs, run),
            None => PASSES[i - runs.len()](reader, sigs),
        },
    });
    found.concat()
}

/// What a bound says of the associated types of its trait: with
/// `trait Whole { type Item; type Part: Source<Item = Self::Item>; }` a bound
/// `W: Whole` also brings `W::Part: Source<Item = W::Item>`, as if it were
/// written in a `where` clause. A member of a trait or of its implementation
/// has this for its own type parameters alone, since an implementation's bound
/// can't fix something to an associated type (`core.check.impl.founded`). No
/// trait is followed inside itself, since
/// `type Child: Node<Item = Self::Item>` in `Node` has no end. A bound on an
/// associated type that is fixed to another type isn't brought, since it would
/// fix something of one type under two names.
fn implied_bindings(sigs: &mut items::Sigs) {
    use ty::Store;
    if (sigs.traits.values()).all(|tr| tr.associated_equalities.is_empty()) {
        return;
    }
    type Implied = (Vec<items::TraitApplication>, Vec<items::Equality>);
    let implied = |sigs: &mut items::Sigs,
                   bounds: &[items::TraitApplication],
                   known: &[items::Equality]|
     -> Implied {
        let (mut found, mut fixed): Implied = Default::default();
        let mut todo: Vec<_> = bounds.iter().map(|b| (b.clone(), vec![])).collect();
        while let Some((b, mut path)) = todo.pop() {
            let Some(tr) = sigs.traits.get(&b.interface) else {
                continue;
            };
            if path.contains(&b.interface) || tr.generics.len() != b.arguments.len() {
                continue;
            }
            path.push(b.interface);
            let head: Vec<Ty> = std::iter::once(b.receiver)
                .chain(b.arguments.iter().copied())
                .collect();
            let at =
                |sigs: &mut ty::Interner, b: &items::TraitApplication| items::TraitApplication {
                    interface: b.interface,
                    receiver: sigs.subst(b.receiver, &head),
                    arguments: (b.arguments.iter())
                        .map(|t| sigs.subst(*t, &head))
                        .collect(),
                };
            todo.extend(
                tr.bounds
                    .iter()
                    .map(|b| (at(&mut sigs.interner, b), path.clone())),
            );
            for b in tr.associated.iter().flat_map(|a| &a.bounds) {
                let whole = at(&mut sigs.interner, b);
                let same = |e: &items::Equality| e.projection == whole.receiver;
                if fixed.iter().chain(known).any(same) {
                    continue;
                }
                let fixes = |e: &&items::Equality| match sigs.interner.kind(e.projection) {
                    Kind::Associated(of, _, l, _) => {
                        let parts = (0..sigs.interner.len(l)).map(|i| sigs.interner.at(l, i));
                        of == b.interface
                            && parts.eq(std::iter::once(b.receiver).chain(b.arguments.clone()))
                    }
                    _ => false,
                };
                let of: Vec<_> = tr.associated_equalities.iter().filter(fixes).collect();
                if !of.is_empty() && !bounds.contains(&whole) && !found.contains(&whole) {
                    found.push(whole.clone());
                }
                for e in of {
                    let projection = sigs.interner.subst(e.projection, &head);
                    if !fixed
                        .iter()
                        .any(|e: &items::Equality| e.projection == projection)
                    {
                        let value = sigs.interner.subst(e.value, &head);
                        fixed.push(items::Equality {
                            projection,
                            value,
                            ..*e
                        });
                    }
                }
                todo.push((whole, path.clone()));
            }
        }
        (found, fixed)
    };
    for i in sigs.pending_impls() {
        let imp = &sigs.impls.unrecorded()[i];
        if imp.interface.is_some() {
            continue;
        }
        let (written, methods) = (imp.bounds.clone(), imp.methods.clone());
        let known = imp.equalities.clone();
        let (found, fixed) = implied(sigs, &written, &known);
        if fixed.is_empty() {
            continue;
        }
        let imp = &mut sigs.impls[i];
        imp.bounds.extend(found.iter().cloned());
        add_equalities(&mut imp.equalities, &fixed);
        // a member has those of its implementation first in its own
        for m in methods {
            if let Some(f) = sigs.fns.original_mut(m.0 as usize) {
                let at = written.len();
                f.bounds.splice(at..at, found.iter().cloned());
                add_equalities(&mut f.equalities, &fixed);
            }
        }
    }
    for i in sigs.pending_ids() {
        let f = &sigs.fns[i];
        if f.logic {
            continue;
        }
        let implements = |i: items::ImplId| sigs.impls[i.0 as usize].interface.is_some();
        let of_trait = match f.trait_owner.is_some() || f.owner.is_some_and(implements) {
            true => f.inherited_generics,
            false => 0,
        };
        let own = |t: Ty| match sigs.interner.kind(t) {
            Kind::Param(p) => p as usize >= of_trait,
            _ => true,
        };
        let bounds: Vec<_> = (f.bounds.iter().filter(|b| own(b.receiver)))
            .cloned()
            .collect();
        let known = f.equalities.clone();
        let (found, fixed) = implied(sigs, &bounds, &known);
        if let Some(f) = sigs.fns.original_mut(i) {
            f.bounds.extend(found);
            add_equalities(&mut f.equalities, &fixed);
        }
    }
}

/// Add those whose associated type nothing in `to` fixes yet.
fn add_equalities(to: &mut Vec<items::Equality>, found: &[items::Equality]) {
    for e in found {
        if !to.iter().any(|o| o.projection == e.projection) {
            to.push(*e);
        }
    }
}

/// What a function's bounds fix through their traits: a bound `W: Words`
/// with `trait Words: Source<Item = u32>` fixes `<W as Source>::Item` in
/// the function too, through every supertrait in turn.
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
    for f in sigs.pending_ids() {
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
        let own = &mut sigs
            .fns
            .original_mut(f)
            .expect("a client's function")
            .equalities;
        add_equalities(own, &found);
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
        // the address of a handle is no part of its snapshot, which is that
        // of the value it leads to (`types.static`)
        Kind::Std(Std::Static, l) => {
            let target = store.at(l, 0);
            Some(snap_of(store, logical_adt, model_trait, generics, target))
        }
        _ => None,
    }
}

/// An argument contributes one bit to this query: a type has storage,
/// or a const length is nonzero. Keying by those bits distinguishes
/// `Un<()>` from `Un<u32>` without expanding recursive declarations.
type StoredFields = FastMap<(ItemId, Vec<bool>), bool>;

/// At the declaration site an open field counts even at length zero.
/// Logical and phantom fields are exempt (`layout.repr`).
fn repr_bytes(sigs: &Sigs, t: Ty, seen: &mut StoredFields) -> bool {
    if logical_value(sigs, t)
        || matches!(sigs.interner.global_kind(t), Kind::Adt(id, _) if sigs.adts.get(&id).is_some_and(|a| a.phantom))
    {
        return false;
    }
    sigs.interner.mentions_parameter(t) || stored_bytes(sigs, t, &[], seen)
}

fn stored_bytes(sigs: &Sigs, t: Ty, args: &[bool], seen: &mut StoredFields) -> bool {
    let types = &sigs.interner;
    match types.global_kind(t) {
        Kind::Param(i) => args.get(i as usize).copied().unwrap_or(true),
        Kind::Numeral(n) => n != 0,
        Kind::Tuple(parts) => types
            .global_list(parts)
            .iter()
            .any(|&t| stored_bytes(sigs, t, args, seen)),
        Kind::Array(elem, n) => {
            stored_bytes(sigs, n, args, seen) && stored_bytes(sigs, elem, args, seen)
        }
        Kind::Adt(id, actual) => {
            let Some(adt) = sigs.adts.get(&id) else {
                return true;
            };
            if adt.logical || adt.phantom {
                return false;
            }
            let bits: Vec<_> = types
                .global_list(actual)
                .iter()
                .map(|&t| stored_bytes(sigs, t, args, seen))
                .collect();
            let key = (id, bits);
            if let Some(&bytes) = seen.get(&key) {
                return bytes;
            }
            // Treat unfinished entries conservatively until the finite
            // type check rejects a recursive declaration.
            seen.insert(key.clone(), true);
            let bytes = match adt.kind {
                AdtKind::Enum => true,
                AdtKind::Struct => adt
                    .fields
                    .iter()
                    .any(|f| !f.logical && stored_bytes(sigs, f.ty, &key.1, seen)),
                AdtKind::Union => adt
                    .variants
                    .iter()
                    .flat_map(|v| &v.payload)
                    .any(|&t| stored_bytes(sigs, t, &key.1, seen)),
            };
            seen.insert(key, bytes);
            bytes
        }
        Kind::Never => false,
        _ => !logical_value(sigs, t),
    }
}

/// A transparent wrapper around text or a slice is itself unsized.
/// The tail must be declared that way, independently of type arguments.
fn unsized_kind(sigs: &Sigs, k: Kind) -> bool {
    match k {
        Kind::Str | Kind::Slice(_) => true,
        Kind::Adt(id, _) => sigs.adts.get(&id).is_some_and(|a| {
            matches!(a.fixed_repr, Some((_, _, true)))
                && a.fields.last().is_some_and(|f| {
                    matches!(sigs.interner.global_kind(f.ty), Kind::Str | Kind::Slice(_))
                })
        }),
        _ => false,
    }
}

fn unsized_value(name: &str, at: Span) -> Diagnostic {
    Diagnostic::new(
        codes::UNSIZED,
        format!("`{name}` is unsized"),
        at,
        "the size of this value is known only through a borrow",
    )
    .help(format!("use `&{name}` or `&mut {name}` to borrow it"))
}

fn unsized_signatures(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    for i in sigs.pending_ids() {
        let f = &sigs.fns[i];
        let _row = sigs.report_reads.note(Row::Function(i));
        let mut check = |ty, at| {
            if unsized_kind(sigs, sigs.interner.global_kind(ty)) {
                let name = show(reader, sigs, &f.generics, ty);
                out.push((f.file, unsized_value(&name, at)));
            }
        };
        if let (Some((Mode::Val, _)), Some(ty)) = (f.receiver, f.written_receiver.or(f.self_ty)) {
            check(ty, f.name_span);
        }
        for (index, p) in f.params.iter().enumerate() {
            if p.mode == Mode::Val {
                // A Name is passed by value to the guest. Its caller-side
                // type is str so the call accepts a literal spelling.
                let ty = match sigs.macro_code.get(&(f.file.0, f.node)) {
                    Some(templates::Code::Entry {
                        params, constants, ..
                    }) if constants.contains(&index) => params[index],
                    _ => p.ty,
                };
                check(ty, p.span);
            }
        }
        if f.ret_mode == Mode::Val
            && let Some(at) = f.ret_span
        {
            check(f.ret, at);
        }
    }
    out
}

fn check_representation(sigs: &Sigs, adt: &AdtSig) -> Option<(FileId, Diagnostic)> {
    for (i, field) in adt.fields.iter().enumerate() {
        let k = sigs.interner.global_kind(field.ty);
        // Plain records can carry a borrowed slice descriptor. The
        // existing return-place check decides whether that borrow may
        // escape. Only a fixed layout promises storage for the fields.
        if adt.fixed_repr.is_none() && matches!(k, Kind::Str | Kind::Slice(_)) {
            continue;
        }
        if unsized_kind(sigs, k)
            && !(matches!(k, Kind::Str | Kind::Slice(_))
                && matches!(adt.fixed_repr, Some((_, _, true)))
                && i + 1 == adt.fields.len())
        {
            return Some((adt.file, Diagnostic::new(
                codes::UNSIZED,
                format!("the field `{}` is unsized", field.name),
                field.span,
                "this field cannot be stored by value",
            ).help("only the last field of a `#[repr(transparent)]` struct can be `str` or a slice")));
        }
    }
    let (file, at, transparent) = adt.fixed_repr?;
    let (message, reason, help) = if adt.foreign && adt.kind == AdtKind::Struct {
        (
            format!("`{}` is an `extern struct` with C's layout", adt.name),
            "the layout is already fixed",
            "remove the attribute",
        )
    } else if adt.logical {
        (
            format!("`{}` is logical", adt.name),
            "a logical type has no run-time layout",
            "remove the attribute",
        )
    } else if let Some(tag) = adt.tag {
        if adt.variants.is_empty() || adt.phantom {
            (
                format!("`{}` has no stored variant", adt.name),
                "an integer tag needs at least one variant and a runtime representation",
                "remove the attribute",
            )
        } else if !adt.c_payload
            && let Some(v) = adt.variants.iter().find(|v| {
                v.payload
                    .iter()
                    .any(|&t| repr_bytes(sigs, t, &mut FastMap::default()))
            })
        {
            return Some((
                file,
                Diagnostic::new(
                    codes::REPR,
                    format!("`{}` has a payload with bytes", v.name),
                    at,
                    "an integer alone only stores the tag",
                )
                .help(format!(
                    "use `#[repr(C, {})]` to store both tag and payload",
                    tag.name()
                )),
            ));
        } else {
            return None;
        }
    } else if transparent {
        let mut seen = FastMap::default();
        let mut fields = adt
            .fields
            .iter()
            .filter(|f| !f.logical && repr_bytes(sigs, f.ty, &mut seen));
        let first = fields.next()?;
        let second = fields.next()?;
        let msg = if adt.generics.is_empty() {
            format!("`{}` has two fields with bytes", adt.name)
        } else {
            format!("`{}` and `{}` may both have bytes", first.name, second.name)
        };
        let mut d = Diagnostic::new(
            codes::REPR,
            msg,
            at,
            "a transparent struct has at most one field with bytes",
        );
        if adt.file == file {
            d = d
                .also(first.span, "the first field")
                .also(second.span, "another field");
        }
        return Some((
            file,
            d.help("use `#[repr(C)]` to keep both fields in declaration order"),
        ));
    } else {
        return None;
    };
    Some((
        file,
        Diagnostic::new(codes::REPR, message, at, reason).help(help),
    ))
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

/// Whether a parameter has the anonymous type of a closure parameter. The
/// two parameters after it take the places that the closure borrows
/// (`proverb_syntax::expansion::closure_parameter`).
pub fn takes_closure(sigs: &Sigs, f: &FnSig, position: usize) -> bool {
    let Some(param) = f.params.get(position) else {
        return false;
    };
    let Kind::Param(i) = sigs.interner.global_kind(param.ty) else {
        return false;
    };
    (f.generics.get(i as usize))
        .is_some_and(|g| proverb_syntax::expansion::is_closure_generic(&g.name))
}

/// The parameters of `f` that a call with these arguments, without the
/// receiver, leaves out: the places that a closure borrows, while the call
/// still has to be expanded.
pub fn implied_places(
    sigs: &Sigs,
    f: &FnSig,
    args: &[proverb_syntax::Node<'_>],
    text: &proverb_syntax::SourceText,
) -> Vec<usize> {
    let mut implied = Vec::new();
    let mut position = 0;
    for (i, &arg) in args.iter().enumerate() {
        let closure = takes_closure(sigs, f, position);
        position += 1;
        if closure
            && !args
                .get(i + 1)
                .is_some_and(|&next| is_added(text, arg, next))
        {
            implied.extend([position, position + 1]);
            position += 2;
        }
    }
    implied
}

/// Whether expansion has added an argument, such as the places that a
/// closure borrows. It has no place of its own in the program: it stands
/// inside the argument before it.
pub(crate) fn is_added(
    text: &proverb_syntax::SourceText,
    before: proverb_syntax::Node<'_>,
    arg: proverb_syntax::Node<'_>,
) -> bool {
    text.map()
        .is_some_and(|map| map.shown(arg.span()).start < map.shown(before.span()).end)
}

/// What a trait says of a closure that stands for it (`fn.closure.move.trait`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosureInterface {
    /// the method that the closure's body is
    pub method: FnId,
    /// the open function of the logic that says what the method answers
    /// (`fn.closure.function`)
    pub answer: Option<FnId>,
}

/// The members of `interface` as those of a closure's trait: one method, and
/// with it at most one open `logic fn` that gives a proposition about the
/// closure and the method's arguments.
pub fn closure_interface(sigs: &Sigs, interface: ItemId) -> Option<ClosureInterface> {
    let members = sigs.traits.get(&interface)?.methods.as_slice();
    if let &[method] = members {
        let answer = None;
        return Some(ClosureInterface { method, answer });
    }
    let &[a, b] = members else { return None };
    let sig = |id: FnId| &sigs.fns[id.0 as usize];
    let (answer, method) = if sig(a).logic { (a, b) } else { (b, a) };
    let (f, m) = (sig(answer), sig(method));
    let agree = f.logic
        && f.open
        && f.receiver.is_none()
        && matches!(sigs.interner.kind(f.ret), Kind::Prop)
        && f.params.len() == m.params.len() + 1
        && !m.logic
        && !m.erase
        && matches!(m.receiver, Some((Mode::Shr, _)))
        && m.params.iter().all(|p| p.mode != Mode::Mut)
        && matches!(sigs.interner.kind(m.ret), Kind::Bool);
    agree.then_some(ClosureInterface {
        method,
        answer: Some(answer),
    })
}

/// What a callback passed at `position` of `f` is called with by `method`,
/// the one method of its interface, without the places that it borrows.
pub fn closure_inputs<'a>(
    sigs: &Sigs,
    f: &FnSig,
    position: usize,
    method: &'a FnSig,
) -> &'a [items::ParamSig] {
    let places = if takes_closure(sigs, f, position) {
        2
    } else {
        0
    };
    method.params.get(places..).unwrap_or_default()
}

/// What a declaration says of the classes of the types it names.
#[derive(Clone, Copy)]
pub struct Scope<'a> {
    /// Local opaque parameters and the Copy promises at their binding sites.
    pub let_hidden: &'a [(u32, Ty, bool, bool)],
    pub generics: &'a [items::Generic],
    /// the associated types its `where` declares `Copy`
    pub projected: &'a [Ty],
    /// those its bounds fix (`T: Tr<N = U>`)
    pub equalities: &'a [items::Equality],
}

impl<'a> Scope<'a> {
    pub fn of(f: &'a FnSig) -> Self {
        Scope {
            let_hidden: &[],
            generics: &f.generics,
            projected: &f.projected_copy,
            equalities: &f.equalities,
        }
    }
}

/// Whether a use of a value of this type copies it, in this declaration.
pub fn is_copy(i: View<'_>, sigs: &Sigs, scope: Scope<'_>, t: Ty) -> bool {
    let copy = |t| is_copy(i, sigs, scope, t);
    let class = || Copies::new(i, sigs).at(&Open::Scope(scope), t);
    match i.kind(t) {
        Kind::Never | Kind::Nat | Kind::LogicInt | Kind::Prop => true,
        Kind::Tuple(l) => i.list(l).iter().all(|t| copy(*t)),
        Kind::Array(e, _) => copy(e),
        // a part that is not known here is taken as `Copy`
        Kind::Adt(..) => class() != Some(false),
        _ => class() == Some(true),
    }
}

/// What the parameters in a type stand for while its class is found.
enum Open<'a> {
    /// themselves
    Scope(Scope<'a>),
    /// Types that are all `Copy`, noting which are asked for. A type may be
    /// declared `Copy` if it is for some arguments (`types.class.copy.param`).
    Best(&'a RefCell<Vec<Need>>),
    /// the arguments of an instance, which stand for `Open` themselves
    Args(&'a [Ty], &'a Open<'a>),
    /// `Open`, under the binders of a trait value type
    Any(List, &'a Open<'a>),
}

/// A part of a generic type that must be `Copy` for the type to be.
#[derive(Clone, PartialEq)]
enum Need {
    Param(u32),
    /// the associated type of a trait, at its parameters
    Projection(ItemId, u32, Vec<Ty>),
}

struct Copies<'a> {
    i: View<'a>,
    sigs: &'a Sigs,
    /// What each generic type asks of its parameters, found once: types that
    /// hold each other twice would be walked twice at every level.
    needs: RefCell<FastMap<ItemId, Rc<Vec<Need>>>>,
    /// How many more bindings are followed. One may lead back to itself.
    fuel: Cell<u32>,
}

fn note(found: &RefCell<Vec<Need>>, n: Need) -> Option<bool> {
    let mut found = found.borrow_mut();
    if !found.contains(&n) {
        found.push(n);
    }
    Some(true)
}

impl<'a> Copies<'a> {
    fn new(i: View<'a>, sigs: &'a Sigs) -> Self {
        Copies {
            i,
            sigs,
            needs: RefCell::default(),
            fuel: Cell::new(64),
        }
    }

    fn at(&self, open: &Open, t: Ty) -> Option<bool> {
        // goes on past a part that is not known, to note what the rest needs
        let every = |ts: &[Ty]| {
            let mut all = Some(true);
            for t in ts {
                match self.at(open, *t) {
                    Some(true) => {}
                    Some(false) => return Some(false),
                    None => all = None,
                }
            }
            all
        };
        match self.i.kind(t) {
            Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char => Some(true),
            Kind::Std(Std::Ptr | Std::Static, _) | Kind::FnPtr(..) => Some(true),
            Kind::Tuple(l) => every(self.i.list(l)),
            Kind::Array(e, _) => self.at(open, e),
            Kind::Adt(id, l) => {
                let a = self.sigs.adts.get(&id)?;
                // Without parameters its declaration says it all, and that of
                // a logical type always does.
                if !a.copy || a.logical || a.generics.is_empty() {
                    return Some(a.copy);
                }
                let args = Open::Args(self.i.list(l), open);
                let met = |n: &Need| match n {
                    Need::Param(p) => self.param(&args, *p),
                    Need::Projection(tr, member, parts) => {
                        self.projection(&args, *tr, *member, parts.clone())
                    }
                };
                // every one is asked for, so that `open` notes them all
                let unmet = |n: &&Need| met(n) == Some(false);
                Some(self.needs(id, a).iter().filter(unmet).count() == 0)
            }
            // An opaque result exposes only the declared promise.
            Kind::Opaque(f, k, _) => Some(self.sigs.fns[f.0 as usize].opaques[k as usize].copy),
            Kind::Param(p) => self.param(open, p),
            Kind::Associated(tr, member, l, _) => {
                let declared = self.sigs.traits.get(&tr).is_some_and(|t| {
                    let mut own = t.associated.iter();
                    own.any(|a| a.token == member && (a.copy || a.logical))
                });
                if declared || Some(tr) == self.sigs.model_trait {
                    return Some(true);
                }
                self.projection(open, tr, member, self.i.list(l).to_vec())
            }
            Kind::Any(binders, body) => self.at(&Open::Any(binders, open), body),
            Kind::BoundVar(out, at) => {
                let mut open = open;
                let mut out = out;
                loop {
                    open = match open {
                        Open::Any(binders, _) if out == 0 => {
                            let binder = *self.i.list(*binders).get(at as usize)?;
                            return match self.i.kind(binder) {
                                Kind::Hidden(_, class) => Some(class & ty::HIDDEN_COPY != 0),
                                _ => None,
                            };
                        }
                        Open::Any(_, outer) => {
                            out -= 1;
                            outer
                        }
                        Open::Args(_, outer) => outer,
                        Open::Scope(_) | Open::Best(_) => return None,
                    }
                }
            }
            _ => None,
        }
    }

    /// The parts of `a` that must be `Copy` for `a`, declared `Copy`, to be.
    fn needs(&self, id: ItemId, a: &AdtSig) -> Rc<Vec<Need>> {
        if let Some(known) = self.needs.borrow().get(&id) {
            return known.clone();
        }
        // A type that contains itself has no size, which is reported
        // elsewhere. Here it asks for nothing more.
        self.needs.borrow_mut().insert(id, Rc::default());
        let found = RefCell::default();
        let fields = a.fields.iter().filter(|f| !f.logical).map(|f| f.ty);
        let payloads = a.variants.iter().flat_map(|v| v.payload.iter().copied());
        for t in fields.chain(payloads) {
            self.at(&Open::Best(&found), t);
        }
        let found = Rc::new(found.into_inner());
        self.needs.borrow_mut().insert(id, found.clone());
        found
    }

    fn param(&self, open: &Open, p: u32) -> Option<bool> {
        match open {
            Open::Scope(scope) => scope.generics.get(p as usize).map(|g| g.copy).or_else(|| {
                scope
                    .let_hidden
                    .iter()
                    .find(|(id, _, _, _)| *id == p)
                    .map(|x| x.2)
            }),
            Open::Best(found) => note(found, Need::Param(p)),
            Open::Args(args, outer) => self.at(outer, *args.get(p as usize)?),
            Open::Any(_, outer) => self.param(outer, p),
        }
    }

    /// The class of an associated type that its trait does not declare
    /// `Copy`. That of a type whose implementation gives it is not known
    /// here (`issues/classes-of-projected-types.md`).
    fn projection(
        &self,
        open: &Open,
        tr: proverb_resolve::ItemId,
        member: u32,
        parts: Vec<Ty>,
    ) -> Option<bool> {
        match open {
            Open::Best(found) => note(found, Need::Projection(tr, member, parts)),
            Open::Any(_, outer) => self.projection(outer, tr, member, parts),
            Open::Args(args, outer) => {
                let given = parts.into_iter().map(|t| match self.i.kind(t) {
                    Kind::Param(p) => args.get(p as usize).copied(),
                    _ => None,
                });
                self.projection(outer, tr, member, given.collect::<Option<_>>()?)
            }
            Open::Scope(scope) => {
                let same = |t: Ty| {
                    matches!(self.i.kind(t), Kind::Associated(i, m, l, _)
                        if (i, m) == (tr, member) && self.i.list(l) == parts)
                };
                if scope.projected.iter().any(|t| same(*t)) {
                    return Some(true);
                }
                if let Some(e) = scope.equalities.iter().find(|e| same(e.projection)) {
                    self.fuel.set(self.fuel.get().checked_sub(1)?);
                    return self.at(open, e.value);
                }
                match self.i.kind(*parts.first()?) {
                    Kind::Param(_) | Kind::Opaque(..) | Kind::Associated(..) => Some(false),
                    _ => None,
                }
            }
        }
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
        Kind::Std(Std::Static, _) => Some(true),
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
    } else if !adt.derives_drop && sigs.drop_impl(adt.item).is_some() {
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

/// Whether only some code, or none, may let a value of a type go
/// (`values.drop.discard`). `None`: not known here.
fn not_discard(sigs: &Sigs, t: Ty) -> Option<bool> {
    let mut store = ty::Types::new(&sigs.interner);
    dropping::ending(&mut store, sigs, &[], t).map(|e| e != dropping::Ending::Free)
}

/// How a struct with fields of these types, types of a body of `f`, ends
/// (`values.drop.discard`).
pub fn ending(view: View<'_>, sigs: &Sigs, f: &FnSig, tys: &[Ty]) -> Ending {
    let mut store = ty::Types::with_local(view.global, view.local.clone());
    (tys.iter())
        .filter_map(|&t| dropping::ending(&mut store, sigs, &f.bounds, t))
        .max()
        .unwrap_or(Ending::Free)
}

/// What the class a struct or enum declares requires of its fields
/// (`types.class.copy`, `types.class.discard.fields`).
/// A parameter bounded both `Copy` and `?Discard`: a `Copy` value is
/// always dropped freely (`types.class.copy`).
fn copy_parameters<'s>(
    reader: &Reader<'_>,
    lists: impl Iterator<Item = (FileId, &'s Vec<items::Generic>)>,
) -> Vec<(FileId, Diagnostic)> {
    let mut seen = std::collections::BTreeSet::new();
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
    let (adts, traits, impls) = (
        sigs.pending_adts(),
        sigs.pending_traits(),
        sigs.pending_impls(),
    );
    let adts: Vec<&AdtSig> = adts.iter().map(|id| &sigs.adts[id]).collect();
    let traits = traits.iter().map(|id| &sigs.traits[id]);
    let impls = impls.iter().map(|&i| &sigs.impls[i]);
    let lists = (adts.iter().map(|a| (a.file, &a.generics)))
        .chain(traits.map(|t| (t.file, &t.generics)))
        .chain(impls.map(|i| (i.file, &i.generics)))
        .chain(sigs.pending_functions().map(|f| (f.file, &f.generics)));
    let mut out = copy_parameters(reader, lists);
    out.extend(unsized_signatures(reader, sigs));
    for adt in adts {
        let _row = sigs.report_reads.note(Row::Adt(adt.item));
        out.extend(check_representation(sigs, adt));
        bytes::check(reader, sigs, adt, &mut out);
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
        if adt.logical {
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
            let i = View {
                global: &sigs.interner,
                local: &sigs.interner,
            };
            let copies = Copies::new(i, sigs);
            for (name, span, ty, logical) in &parts {
                let bad = if *logical {
                    Some("holds a non-copyable logical value or permission".to_string())
                } else if copies.at(&Open::Best(&RefCell::default()), *ty) == Some(false) {
                    Some(format!("is `{}`, which is not `Copy`", shown(*ty)))
                } else {
                    None
                };
                if let Some(why) = bad {
                    let what = if adt.kind != AdtKind::Struct {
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
            .filter(|(_, _, ty, logical)| !logical && not_discard(sigs, *ty) == Some(true))
            .collect();
        let drops = sigs.drop_impl(adt.item);
        // a `Copy` value is duplicated and dropped freely, so it has no
        // `drop` of its own to run and is never linear (`types.class.copy`).
        // A derived one is for the arguments at which it is not `Copy`.
        if adt.copy && (adt.not_discard || drops.is_some() && !adt.derives_drop) {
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
        if adt.kind == AdtKind::Union {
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
    out
}

/// Check which declarations may promise constant evaluation (const.fn).
/// Also reject a function marked `#[attr(Erase)]` whose receiver, parameters or result
/// have a runtime type (`fn.erase`, P0265): its calls could not be removed.
/// A reference to a `Phantom` value erases with it (`erase.phantom`).
fn function_marks(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    for i in sigs.pending_ids() {
        let f = &sigs.fns[i];
        if f.const_fn {
            let _row = sigs.report_reads.note(Row::Function(i));
            let n = reader.node(f.file, f.node);
            let world = &reader.unrecorded().world;
            let reason = if f.trait_owner.is_some()
                || f.owner
                    .is_some_and(|id| sigs.impls[id.0 as usize].interface.is_some())
            {
                Some("a trait method cannot be a `const fn`")
            } else if crate::objects::imported(n) {
                Some("an imported function cannot be a `const fn`")
            } else if n.child(K::Block).is_none()
                && !world.is_spec_block(f.file)
                && !world.in_std(world.file(f.file).module)
            {
                Some("a `const fn` outside std or a specification needs a body")
            } else {
                None
            };
            if let Some(why) = reason {
                out.push((
                    f.file,
                    Diagnostic::new(
                        codes::CONST_FN,
                        why,
                        n.child(K::Const).unwrap().span(),
                        "marked here",
                    )
                    .help("remove `const` or define a separate function with a body"),
                ));
            }
        }
        if !f.erase {
            continue;
        }
        let _row = sigs.report_reads.note(Row::Function(i));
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
        Kind::Array(e, count) => {
            const_arguments(store, sigs, e, out);
            out.push(count);
        }
        Kind::Slice(e) | Kind::Lent(e, _) | Kind::Entry(e, _) | Kind::HiddenValue(e) => {
            const_arguments(store, sigs, e, out);
        }
        Kind::Hidden(l, _) | Kind::Trait(_, l) => each(l),
        Kind::Equal(_, value) => const_arguments(store, sigs, value, out),
        Kind::Arrow(a, b) => {
            const_arguments(store, sigs, a, out);
            const_arguments(store, sigs, b, out);
        }
        Kind::FnPtr(l, r, _) | Kind::Any(l, r) => {
            each(l);
            const_arguments(store, sigs, r, out);
        }
        _ => {}
    }
}

/// In an implementation head every array length and every const argument of
/// a struct or enum is a const parameter, written once (`gen.impl.const`): a type's
/// methods and implementations are the same whatever its numbers are.
fn const_heads(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = Vec::new();
    for imp in sigs.pending_impls().into_iter().map(|i| &sigs.impls[i]) {
        let node = reader.node(imp.file, imp.node);
        let written: Vec<_> = node
            .children()
            .filter(|c| items::is_type_node(c.kind()))
            .collect();
        let mut seen = Vec::new();
        let mut receiver = Vec::new();
        const_arguments(&sigs.interner, sigs, imp.self_ty, &mut receiver);
        let mut arguments = Vec::new();
        if imp.const_trait_arguments.is_empty() {
            for &ty in imp.interface_args.iter().flatten() {
                const_arguments(&sigs.interner, sigs, ty, &mut arguments);
            }
        }
        for &(kind, ty) in &imp.const_trait_arguments {
            match kind {
                GenericKind::Const => arguments.push(ty),
                GenericKind::Type => const_arguments(&sigs.interner, sigs, ty, &mut arguments),
                GenericKind::Logical => {}
            }
        }
        for (at, consts) in [(written.last(), receiver), (written.first(), arguments)] {
            let Some(at) = at else { continue };
            // the first wrong one of each type is reported
            for a in consts {
                let (message, label) = match sigs.interner.kind(a) {
                    Kind::Numeral(n) => (
                        "an implementation cannot be for one value of a const parameter"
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
    for i in sigs.pending_impls() {
        let imp = &sigs.impls[i];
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
        // what a derived `drop` borrows has a type of its own, which a value
        // of the struct cannot be named in (`values.drop.derive`)
        if adt.derives_drop {
            let view = ty::View {
                global: &sigs.interner,
                local: &sigs.interner,
            };
            let field = ["Needs", "NeedsMut"].into_iter().find_map(|name| {
                let field = typed_out::mentioned_field(&view, imp.associated_value(name)?)?;
                Some((name, &adt.fields.get(field as usize)?.name))
            });
            if let Some((name, field)) = field {
                out.push((
                    imp.file,
                    Diagnostic::new(
                        codes::DROP_HEAD,
                        format!(
                            "`Drop` cannot be derived for `{}`: its `{name}` mentions the field `{field}`",
                            adt.name
                        ),
                        path.span(),
                        "what this `drop` borrows depends on a value of the struct",
                    )
                    .help(format!(
                        "make `{field}` a logical parameter of `{}`, or declare the struct `!Discard`",
                        adt.name
                    )),
                ));
                continue;
            }
        }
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
        // `T: ?Discard + Drop<Gives = ()>` says which instances it is for
        // (`values.drop.param`)
        let on_drop = |b: &items::TraitApplication| {
            Some(b.interface) == sigs.drop_trait
                && matches!(sigs.interner.global_kind(b.receiver),
                    Kind::Param(i) if imp.generics.get(i as usize).is_some_and(|g| g.maybe_linear))
        };
        let other: Vec<_> = imp.bounds.iter().filter(|b| !on_drop(b)).cloned().collect();
        let gives_nothing = |e: &items::Equality| {
            let Kind::Associated(tr, token, ..) = sigs.interner.global_kind(e.projection) else {
                return false;
            };
            Some(tr) == sigs.drop_trait
                && sigs.traits.get(&tr).is_some_and(|tr| {
                    (tr.associated.iter()).any(|a| a.token == token && a.name == "Gives")
                })
                && matches!(sigs.interner.global_kind(e.value), Kind::Tuple(l) if sigs.interner.global_list(l).is_empty())
        };
        let written: Vec<_> = (imp.equalities.iter())
            .filter(|e| !gives_nothing(e))
            .cloned()
            .collect();
        let equalities = bindings(&written);
        let same = own
            && same_set(&other, &adt.bounds)
            && same_set(&equalities, &bindings(&adt.equalities))
            && same_set(
                &class_bounds(reader, sigs, imp.file, &imp.generics),
                &class_bounds(reader, sigs, adt.file, &adt.generics),
            );
        if same {
            continue;
        }
        let shown = path.text(reader.text(imp.file));
        // a bound written here that the type does not declare
        let added = (other.iter())
            .find(|b| !adt.bounds.contains(b))
            .map(|b| format!("adds the bound `{}`", reader.item(b.interface).name));
        // and what a `Drop` bound may not say
        let constrained = || {
            written.iter().find_map(|e| {
                let Kind::Associated(tr, token, ..) = sigs.interner.global_kind(e.projection)
                else {
                    return None;
                };
                let tr = sigs
                    .traits
                    .get(&tr)
                    .filter(|_| Some(tr) == sigs.drop_trait)?;
                let a = tr.associated.iter().find(|a| a.token == token)?;
                Some(format!(
                    "may constrain only `Gives` to `()`, not `{}`",
                    a.name
                ))
            })
        };
        let (message, label) = if own {
            (
                match constrained().or(added) {
                    Some(what) => format!("this `Drop` implementation {what}"),
                    None => format!(
                        "this `Drop` implementation's bounds differ from those `{}` declares",
                        adt.name
                    ),
                },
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
                .note("every value of a type is dropped by the same `drop`, so it is written for the type's parameters, in order, each with the bounds the type declares; only a parameter marked `?Discard` may have the bound `Drop` or `Drop<Gives = ()>` besides")
                .help(format!("write the implementation's parameters and bounds as `{}` declares them", adt.name)),
        ));
    }
    out
}

/// An implementation's associated value has the classes its trait declares
/// (`gen.assoc.discard`): it is `Copy` where the trait asks for `Copy`, and
/// discardable unless the trait declares it `?Discard`.
fn associated_classes(
    reader: &Reader<'_>,
    sigs: &Sigs,
    impls: &[usize],
) -> Vec<(FileId, Diagnostic)> {
    let mut out = vec![];
    for &i in impls {
        let _row = sigs.report_reads.note(Row::Impl(i));
        let imp = &sigs.impls[i];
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
                queries::Asked {
                    copy: declared.copy,
                    discard: declared.discard,
                    send: declared.send,
                    literal: false,
                },
            );
            // what the trait solver cannot represent is left to the core
            let failure = match missing {
                Ok(Some(queries::Class::Copy)) => {
                    Some(("is not `Copy`", format!("`{name}` is declared `Copy`")))
                }
                Ok(Some(queries::Class::Discard)) => {
                    Some(("is linear", format!("`{name}` is not declared `?Discard`")))
                }
                Ok(Some(queries::Class::Send)) => Some((
                    "has to stay on one thread",
                    format!("`{name}` is not declared `?Send`"),
                )),
                Ok(None | Some(queries::Class::Literal)) | Err(_) => None,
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
            let lacks = matches!(missing, Ok(Some(queries::Class::Send)))
                .then(|| send::why_declared(reader, sigs, &imp.generics, value))
                .flatten();
            let d = d.noted(lacks);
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

/// Two own members of a type with one name: an error at the later
/// (`mod.method.clash`). A type's own members are the methods and constants
/// of its `impl` blocks in the module that declares it, traits' included.
fn own_clashes(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let world = &reader.resolved().world;
    let mut out = Vec::new();
    // Earlier methods still matter when a client adds another one.
    let own = sigs.pending_impls().into_iter().filter_map(|i| {
        let receiver = sigs.impls[i].self_ty;
        match sigs.interner.global_kind(receiver) {
            Kind::Adt(id, _) => Some(id),
            _ => None,
        }
    });
    let mut adts: Vec<_> = own.chain(sigs.pending_adts()).collect();
    adts.sort_unstable_by_key(|id| id.0);
    adts.dedup();
    for adt in &adts {
        let Some(impls) = sigs.impls_of.get(adt) else {
            continue;
        };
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
                // a variant is named as the constant is, `Level::Low`
                if what == "constant"
                    && let Some(a) = sigs.adts.get(adt)
                    && a.kind == AdtKind::Enum
                    && let Some(variant) = a.variants.iter().find(|v| v.name == name)
                {
                    let item = world.item(*adt);
                    let d = Diagnostic::new(
                        codes::METHOD_CLASH,
                        format!("`{}` already has a variant `{name}`", item.name),
                        span,
                        "a constant of the same name",
                    );
                    let d = if item.file == file {
                        d.also(variant.span, "the variant")
                    } else {
                        d.related(&world.file(item.file).source(), variant.span, "the variant")
                    };
                    out.push((file, d.help("rename the constant")));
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
                            format!("`{}` already has a {first} `{name}`", world.item(*adt).name),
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
    let before = &reader.resolved().world.file(item.file).text[0..start as usize];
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

/// A trait with its arguments. One that stands for a closure type, declared
/// by std or by the expansion of closures, is shown as that type.
pub(crate) fn show_bound(reader: &Reader<'_>, interface: ItemId, args: &[String]) -> String {
    let item = reader.item(interface);
    let closure = (reader.std())
        .in_std(item.module)
        .then(|| proverb_syntax::expansion::closure_type(&item.name, args))
        .flatten();
    if let Some(ty) = closure {
        ty
    } else if args.is_empty() || proverb_syntax::diag::Invented::spelled(&item.name) {
        item.name.clone()
    } else {
        format!("{}<{}>", item.name, args.join(", "))
    }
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
                _ => show_in(reader, i, generics, r),
            };
            let ext = if ext { "extern " } else { "" };
            ty::pointer_text(ext, i, l, &list(l), r, &ret)
        }
        Kind::Lent(t, m) => {
            let amp = if m { "&mut " } else { "&" };
            format!("{amp}{}", show_in(reader, i, generics, t))
        }
        Kind::Entry(t, _) => show_in(reader, i, generics, t),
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

/// A value can be found by its type only where that says which it is.
fn not_fungible(ty: &str, at: Span) -> Diagnostic {
    Diagnostic::new(
        codes::NOT_FUNGIBLE,
        format!("`{ty}` is not `Fungible`"),
        at,
        "values of this type cannot be selected by type alone",
    )
}
