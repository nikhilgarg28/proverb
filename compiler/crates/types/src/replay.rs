//! Revisions for local source artifacts. Resolution runs against the current
//! selected graph before replay, so changed and newly missing bindings are
//! observable even when the function's text is identical.

use crate::check::{Body, BodyCall, BodyConstruction, BodyLocal, FnResult};
use crate::identity::{Identities, Identity};
use crate::queries::ScopeEntry;
use crate::ty::{FastMap, Interner, Ty, Types, View, import_type};
use crate::{FnId, ImplId, Sigs};
use proverb_resolve::{Def, File, FileId, ItemId, ItemKind, ModuleId, Resolved, Use, World};
use proverb_syntax::{Kind, Node, Span, hash::FastSet};
use serde::{Deserialize, Serialize};

#[path = "replay_page.rs"]
pub(crate) mod page;

pub type Revision = [u8; 32];

/// Storage belongs to the build driver. A missing or invalid entry is a miss.
/// Entries are filed by identities (RFC 0056): the archive by its file's
/// identity, the slot by its item's, never by a number.
pub trait SourceCache: Sync {
    fn body_reader(&self) -> Option<&dyn BodyReader> {
        None
    }

    /// Last revision in this compiler and target namespace, if resident.
    fn resident(&self) -> Option<&ResidentBodies> {
        None
    }

    fn read(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Revision,
    ) -> Option<Vec<u8>>;
    fn write(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Revision,
        bytes: Vec<u8>,
    );
}

/// Optional ordered reads for cold typed-body jobs. No snapshot is
/// required. None requests ordinary point reads for this group.
pub trait BodyReader: Sync {
    fn read_bodies(&self, rows: &[(Identity, Identity, Revision)]) -> Option<Vec<Option<Vec<u8>>>>;
}

pub(crate) enum Prefetched {
    Restart(std::sync::Arc<Candidate>),
    History(History),
}

pub(crate) struct History {
    pub content: Revision,
    pub lists: Vec<Vec<crate::keys::Key>>,
    pub first: Option<(Revision, Option<Vec<u8>>)>,
}

/// Fetch directories together, then just the first resolvable candidate
/// per job. Historical alternatives stay lazy. Each worker still decodes
/// and validates its own result against the current declaration.
pub(crate) fn prefetch(
    reader: &dyn BodyReader,
    current: &crate::keys::Current<'_>,
    jobs: &[Option<(Identity, Identity, Revision)>],
) -> Option<Vec<Option<History>>> {
    let directories = jobs
        .iter()
        .flatten()
        .map(|&(a, s, c)| (a, s, lists_at(c)))
        .collect::<Vec<_>>();
    let mut wires = reader.read_bodies(&directories)?.into_iter();
    if wires.len() != directories.len() {
        return None;
    }
    let mut bodies = Vec::new();
    let mut rows = Vec::with_capacity(jobs.len());
    for job in jobs {
        let Some(&(a, s, content)) = job.as_ref() else {
            rows.push(None);
            continue;
        };
        let lists: Vec<Vec<crate::keys::Key>> = wires
            .next()?
            .and_then(|w| postcard::from_bytes(&w).ok())
            .unwrap_or_default();
        let first = lists
            .iter()
            .find_map(|keys| current.list(keys))
            .map(|revision| {
                bodies.push((a, s, entry_at(content, revision)));
                (revision, None)
            });
        rows.push(Some(History {
            content,
            lists,
            first,
        }));
    }
    let mut values = reader.read_bodies(&bodies)?.into_iter();
    if values.len() != bodies.len() {
        return None;
    }
    for (_, wire) in rows.iter_mut().flatten().filter_map(|r| r.first.as_mut()) {
        *wire = values.next()?;
    }
    Some(rows)
}

/// One validated candidate per declaration. Decoded signature shards and
/// live exports have separate guards for revision-local numbering.
#[derive(Default)]
pub struct ResidentBodies {
    /// Work performed before the next export while validating the
    /// output of a declaring macro against a reordered subject.
    pub(crate) member_work: Option<Box<crate::templates::Counts>>,
    pub(crate) snapshot: Option<crate::Snapshot>,
    /// What the snapshot still lacks of the next revision.
    pub(crate) unchecked: Option<crate::advance::Unchecked>,
    /// The functions by what their checks and exports read, once a revision
    /// has asked for them.
    pub(crate) readers: std::sync::Mutex<Option<crate::advance::Readers>>,
    pub visited: usize,
    pub restart_matches: usize,
    pub restart_recipes: usize,
    pub restart_loaded: usize,
    pub restart_writes: usize,
    pub restart_pages: usize,
    pub relocated_exports: usize,
    pub sparse: bool,
    pub(crate) declarations: Option<Declarations>,
    pub declarations_reused: bool,
    // FnId is only a hint for a portable candidate. On renumbering build
    // the identity index once, off the unchanged dispatch path.
    pub(crate) entries: proverb_layered::Pages<Option<std::sync::Arc<Candidate>>>,
    relocated: std::sync::OnceLock<FastMap<Identity, usize>>,
    // Separate from the portable entries. These use current node and call
    // numbers and can only be consumed after validating the entire index.
    pub(crate) namespace: Option<Revision>,
    pub(crate) exports: proverb_layered::Pages<Option<std::sync::Arc<Export>>>,
    // One snapshot per exporting file in this revision. Never attach a
    // whole file to an export: survivors could pin every prior revision.
    sources: FastMap<FileId, proverb_syntax::SourceText>,
    pub(crate) signatures: FastMap<FileId, std::sync::Arc<DecodedShard>>,
    pub signature_hits: usize,
    pub hits: usize,
    pub bytes: usize,
}

/// The numbered inputs shared by resolution, checking and export. Body
/// contents and dependency answers are deliberately outside this record.
#[derive(Clone)]
pub(crate) struct Declarations {
    pub backend: Option<&'static crate::MacroBackend>,
    pub positions: std::sync::Arc<crate::revise::PositionIndex>,
    pub source: proverb_resolve::BodyRevision,
    pub epoch: proverb_resolve::DeclarationEpoch,
    pub prefix: std::sync::Arc<Identities>,
    pub sigs: std::sync::Arc<crate::items::Sigs>,
    pub revisions: std::sync::Arc<Revisions>,
    pub files: usize,
}

/// An exported function and the observations that still have to
/// participate in target-wide diagnostics.
pub(crate) struct Export {
    pub entry: std::sync::Arc<Candidate>,
    at: (FileId, u32),
    pub tree: std::sync::Arc<proverb_typed::TypedDecl>,
    pub end: crate::typed_out::SignatureEnd,
    locals: Vec<(Span, String, String)>,
    callees: Vec<(u32, FnId)>,
    generated_read: Option<u32>,
    dispatch: crate::declaring_calls::Dispatch,
    pub exposure: Vec<crate::exposure::Use>,
    /// What the export read, beside what the check did.
    pub reads: Vec<crate::keys::Key>,
    /// the warnings, where they stood when this was captured
    diags: Vec<(FileId, proverb_syntax::Diagnostic)>,
}

impl Export {
    pub fn capture(
        entry: &std::sync::Arc<Candidate>,
        signature: &crate::items::FnSig,
        result: &FnResult,
        tree: &std::sync::Arc<proverb_typed::TypedDecl>,
        end: crate::typed_out::SignatureEnd,
        mut reads: Vec<crate::keys::Key>,
    ) -> Self {
        reads.retain(|key| entry.keys.binary_search(key).is_err());
        reads.shrink_to_fit();
        Self {
            reads,
            entry: entry.clone(),
            at: (signature.file, signature.node),
            tree: tree.clone(),
            end,
            locals: result.locals.clone(),
            callees: result.callees.clone(),
            generated_read: result.generated_read,
            dispatch: result.dispatch.clone(),
            exposure: result.exposure.clone(),
            diags: result.diags.clone(),
        }
    }

    /// Everything that this read, and whether its check did.
    pub fn read(&self) -> impl Iterator<Item = (&crate::keys::Key, bool)> {
        let checked = self.entry.keys.iter().map(|key| (key, true));
        checked.chain(self.reads.iter().map(|key| (key, false)))
    }

    pub(crate) fn calls_template(&self, sigs: &crate::Sigs) -> bool {
        self.callees
            .iter()
            .any(|(_, id)| sigs.is_template(id.0 as usize))
    }

    pub fn summary(&self) -> FnResult {
        FnResult {
            hidden: None,
            locals: self.locals.clone(),
            callees: self.callees.clone(),
            generated_read: self.generated_read,
            dispatch: self.dispatch.clone(),
            exposure: self.exposure.clone(),
            diags: self.diags.clone(),
            logical: None,
            body: None,
        }
    }

    pub fn agrees(&self, fresh: &FnResult) -> bool {
        self.locals == fresh.locals
            && self.exposure == fresh.exposure
            && self.diags == fresh.diags
            && self.generated_read == fresh.generated_read
            && self.dispatch == fresh.dispatch
            && same_calls(&self.callees, &fresh.callees)
    }
}

// Checking traverses the syntax, while portable replay iterates a map.
// Neither the import check nor foreign-call diagnostics observe this
// order. Preserve site, target and multiplicity when comparing them.
fn same_calls(a: &[(u32, FnId)], b: &[(u32, FnId)]) -> bool {
    if a == b {
        return true;
    }
    if a.len() != b.len() {
        return false;
    }
    let ordered = |calls: &[(u32, FnId)]| {
        let mut calls = calls.to_vec();
        calls.sort_unstable_by_key(|&(site, f)| (site, f.0));
        calls
    };
    ordered(a) == ordered(b)
}

#[test]
fn export_validation_checks_call_sites_independently_of_map_order() {
    let a = (1, FnId(2));
    let b = (3, FnId(2));
    assert!(same_calls(&[a, b], &[b, a]));
    assert!(!same_calls(&[a, b], &[a, a]));
    assert!(!same_calls(&[a, b], &[a, (3, FnId(4))]));
    assert!(!same_calls(&[a, b], &[a]));
}

/// Downstream queries and the next revision share the same read set.
#[derive(Clone)]
pub(crate) enum BodyKeys {
    Owned(Vec<crate::keys::Key>),
    Resident(std::sync::Arc<Candidate>, bool),
}

impl BodyKeys {
    pub(crate) fn keys(&self) -> &[crate::keys::Key] {
        match self {
            Self::Owned(keys) => keys,
            Self::Resident(entry, _) => &entry.keys,
        }
    }
}

/// A hint to the consumer of a typed body that it may be the one of the
/// revision before, so that lowering it early would be wasted. This excludes
/// the body's own text and says nothing about elaboration-only reads.
/// A dropped revision must not keep its serialized trees alive.
#[derive(Clone)]
pub struct BodyInputs(std::sync::Weak<Candidate>);

impl BodyInputs {
    pub(crate) fn of(keys: &BodyKeys) -> Option<Self> {
        match keys {
            BodyKeys::Resident(entry, _) => Some(Self(std::sync::Arc::downgrade(entry))),
            BodyKeys::Owned(_) => None,
        }
    }

    pub fn matches(&self, other: &Self) -> bool {
        let (Some(a), Some(b)) = (self.0.upgrade(), other.0.upgrade()) else {
            return false;
        };
        a.slot == b.slot && a.archive == b.archive && a.revision == b.revision && a.keys == b.keys
    }
}

pub(crate) struct Candidate {
    pub archive: Identity,
    pub slot: Identity,
    pub content: Revision,
    pub keys: Vec<crate::keys::Key>,
    pub revision: Revision,
    pub wire: std::sync::Arc<Payload>,
}

/// Only the unnumbered body is shared. Every user supplies its own
/// read set, target-specific remapping and declaration-relative origin.
pub(crate) struct Payload {
    pub bytes: Vec<u8>,
    template: Option<Box<std::sync::OnceLock<Option<CheckedBody>>>>,
}

impl Payload {
    pub fn new(bytes: Vec<u8>, shared: bool) -> Self {
        Self {
            bytes,
            template: shared.then(Box::default),
        }
    }
    pub fn read(&self) -> Option<CheckedBody> {
        let parse = || postcard::from_bytes(&self.bytes).ok();
        match &self.template {
            Some(cell) => cell.get_or_init(parse).clone(),
            None => parse(),
        }
    }
}

impl Candidate {
    fn valid(&self, archive: Identity, current: &crate::keys::Current<'_>) -> bool {
        self.archive == archive && current.list(&self.keys) == Some(self.revision)
    }
}

impl ResidentBodies {
    /// Seed a different configuration with portable candidate bytes only.
    /// Lookup rechecks source and dependencies and remaps every accepted
    /// body. A sibling cannot inherit numbered exports or a live snapshot.
    pub fn portable_candidates(&self) -> Self {
        Self {
            entries: self.entries.clone(),
            ..Default::default()
        }
    }

    pub(crate) fn fork(&self) -> Self {
        Self {
            entries: self.entries.clone(),
            exports: self.exports.clone(),
            namespace: self.namespace,
            sources: self.sources.clone(),
            bytes: self.bytes,
            ..Default::default()
        }
    }
    pub(crate) fn update_source(&mut self, resolved: &Resolved, id: FileId) {
        self.sources
            .insert(id, resolved.world.file(id).text.clone());
    }

    /// Selected source bytes held alongside portable records in this revision.
    pub fn source_bytes(&self) -> usize {
        self.sources.values().map(|source| source.len()).sum()
    }

    pub(crate) fn retain_export(
        &mut self,
        resolved: &Resolved,
        index: usize,
        export: std::sync::Arc<Export>,
    ) {
        let id = export.at.0;
        let file = resolved.world.file(id);
        // export_namespace hashes selected trees only for client files.
        if self.namespace.is_none() || resolved.world.in_std(file.module) {
            return;
        }
        self.sources.entry(id).or_insert_with(|| file.text.clone());
        self.exports[index] = Some(export);
    }

    /// The caller established export_namespace equality. Its file-wide
    /// signature_content covers the shape, positions, bindings and trait
    /// imports hashed by finish_content for each subrange. Only the exact
    /// declaration text and answers to the recorded reads remain to check.
    pub(crate) fn live_export(
        &self,
        resolved: &Resolved,
        index: usize,
        signature: &crate::items::FnSig,
        current: &crate::keys::Current<'_>,
    ) -> Option<&std::sync::Arc<Export>> {
        let at = (signature.file, signature.node);
        let ids = current.identities();
        let old = self.exports.get(index)?.as_ref()?;
        let slot = current.function_identity(FnId(index as u32), at)?;
        if old.at != at || old.entry.slot != slot {
            return None;
        }
        let file = resolved.world.file(at.0);
        let decl = file.parsed.tree.node(at.1);
        let span = decl.span();
        let text = self
            .sources
            .get(&at.0)?
            .slice(span.start as usize..span.end as usize)?;
        if text != decl.text(&file.text) || old.entry.archive != ids.file(at.0) {
            return None;
        }
        let unchanged = self
            .declarations
            .as_ref()
            .is_some_and(|tables| current.unchanged(tables, &old.entry.keys));
        (unchanged || current.list(&old.entry.keys) == Some(old.entry.revision)).then_some(old)
    }

    /// What was kept of a function. With other numbers than before
    /// (`numbered` is false) it can stand under another one.
    pub(crate) fn lookup(
        &self,
        index: usize,
        numbered: bool,
        archive: Identity,
        slot: Identity,
        content: Revision,
        current: &crate::keys::Current<'_>,
    ) -> Option<&std::sync::Arc<Candidate>> {
        let entry = match self.entries.get(index).and_then(Option::as_ref) {
            Some(entry) if entry.slot == slot => entry,
            _ if numbered => return None,
            _ => {
                let locations = self.relocated.get_or_init(|| {
                    self.entries
                        .iter()
                        .enumerate()
                        .filter_map(|(i, e)| Some((e.as_ref()?.slot, i)))
                        .collect()
                });
                self.entries[*locations.get(&slot)?].as_ref()?
            }
        };
        (entry.content == content && entry.valid(archive, current)).then_some(entry)
    }
}

#[derive(Default)]
pub struct Reuse {
    pub reused: usize,
    pub recomputed: usize,
}

impl Reuse {
    pub(crate) fn record(&mut self, hit: bool) {
        self.reused += usize::from(hit);
        self.recomputed += usize::from(!hit);
    }
}

#[derive(Clone, Default)]
pub struct Revisions {
    signature_files: Vec<std::sync::OnceLock<Revision>>,
    bodies: Revision,
    standard: Vec<bool>,
    pub(crate) identities: std::sync::Arc<Identities>,
    pub(crate) units: std::sync::Arc<Units>,
    /// the standard library's texts by path (`Dep::Std`)
    pub(crate) std: Revision,
    /// each module's own trait imports, by identity
    module_traits: Vec<std::sync::OnceLock<Revision>>,
}

/// A blake3 hasher fed in large blocks: revisions hash many small
/// pieces, and blake3 is fastest given a block at a time. The digest is
/// the same as feeding each piece directly.
pub(crate) struct Hasher {
    buffer: Vec<u8>,
    // Most keys fit in one block. Allocate the streaming state only
    // when a key actually needs a second block.
    inner: Option<Box<blake3::Hasher>>,
}

impl Hasher {
    const BLOCK: usize = 16 * 1024;

    pub(crate) fn new() -> Self {
        Self {
            buffer: Vec::with_capacity(256),
            inner: None,
        }
    }

    #[inline]
    pub(crate) fn update(&mut self, data: &[u8]) -> &mut Self {
        if data.len() <= Self::BLOCK - self.buffer.len() {
            self.buffer.extend_from_slice(data);
        } else {
            self.flush_and_append(data);
        }
        self
    }

    #[cold]
    fn flush_and_append(&mut self, data: &[u8]) {
        let inner = self
            .inner
            .get_or_insert_with(|| Box::new(blake3::Hasher::new()));
        inner.update(&self.buffer);
        self.buffer.clear();
        if data.len() > Self::BLOCK {
            inner.update(data);
        } else {
            self.buffer.extend_from_slice(data);
        }
    }

    pub(crate) fn finalize(self) -> blake3::Hash {
        match self.inner {
            None => blake3::hash(&self.buffer),
            Some(mut inner) => inner.update(&self.buffer).finalize(),
        }
    }
}

fn write(hash: &mut Hasher, value: &impl Serialize) {
    postcard::serialize_with_flavor(value, HashBytes(hash))
        .expect("source revision data is serializable");
}

struct HashBytes<'a>(&'a mut Hasher);

impl postcard::ser_flavors::Flavor for HashBytes<'_> {
    type Output = ();

    fn try_extend(&mut self, bytes: &[u8]) -> postcard::Result<()> {
        self.0.update(bytes);
        Ok(())
    }

    fn try_push(&mut self, byte: u8) -> postcard::Result<()> {
        self.try_extend(&[byte])
    }

    fn finalize(self) -> postcard::Result<()> {
        Ok(())
    }
}

fn finish(hash: Hasher) -> Revision {
    *hash.finalize().as_bytes()
}

fn bytes(hash: &mut Hasher, data: &[u8]) {
    hash.update(&(data.len() as u64).to_le_bytes());
    hash.update(data);
}

fn uses_in(uses: &[Use], start: u32, end: u32) -> &[Use] {
    let from = uses.partition_point(|name| name.at < start);
    let to = uses.partition_point(|name| name.at < end);
    &uses[from..to]
}

/// Projection visits tokens in syntax order. Consume each binding once,
/// skipping bindings in omitted function bodies. Multiple resolutions can
/// share a token. Independent projections still use random access.
struct HeaderUses<'a>(&'a [Use]);

impl<'a> HeaderUses<'a> {
    fn take(&mut self, start: u32, end: u32) -> &'a [Use] {
        while self.0.first().is_some_and(|u| u.at < start) {
            self.0 = &self.0[1..];
        }
        let rest = self.0;
        while self.0.first().is_some_and(|u| u.at < end) {
            self.0 = &self.0[1..];
        }
        &rest[..rest.len() - self.0.len()]
    }
}

/// How a revision names what a name resolves to: by number, for the
/// stages still keyed by numbering, or by identity (RFC 0056), for what
/// is compared across builds.
#[derive(Clone, Copy)]
enum Names<'a> {
    Numbers,
    Identities(&'a Identities, &'a World),
}

fn binding(hash: &mut Hasher, name: &Use, anchor: u32, names: Names<'_>) {
    write(hash, &(name.at as i64 - anchor as i64));
    match (name.def, names) {
        (Def::Local(local), _) => {
            // Local declarations use a relative index in a body revision.
            // Keep this alternate encoding apart from ordinary Def variants.
            hash.update(&[255]);
            write(
                hash,
                &(
                    local.decl as i64 - anchor as i64,
                    local.kind,
                    local.type_namespace,
                ),
            );
        }
        (def, Names::Numbers) => write(hash, &def),
        (def, Names::Identities(identities, world)) => {
            by_identity(hash, def, identities, world);
        }
    }
}

/// A resolved name by what it names, never by a number.
fn by_identity(hash: &mut Hasher, def: Def, identities: &Identities, world: &World) {
    let item = |hash: &mut Hasher, id: ItemId| match identities.item(world, id) {
        Some(identity) => {
            hash.update(&[1]);
            hash.update(&identity);
        }
        // every declaration has an identity; a number is still sound
        None => write(hash, &(0u8, id.0)),
    };
    match def {
        Def::Item(id) => {
            hash.update(&[250]);
            item(hash, id);
        }
        Def::Variant(id, k) => {
            hash.update(&[251]);
            item(hash, id);
            write(hash, &k);
        }
        Def::Module(m) => {
            let module = world.module(m);
            hash.update(&[252]);
            write(
                hash,
                &(
                    &world.packages[module.package.0 as usize].name,
                    &module.path,
                ),
            );
        }
        other => write(hash, &other),
    }
}

/// Visit only the declarations of a selected tree. A function's body is
/// independent, and any nested function declarations are indexed separately
/// by resolution. A signature shard uses the original anchors because it
/// retains syntax references for later diagnostics and declaration queries.
/// The semantic hash names declarations by identity; each function body
/// left out is listed in `skipped`.
#[allow(clippy::too_many_arguments)]
fn project(
    node: Node<'_>,
    text: &str,
    uses: &mut HeaderUses<'_>,
    anchor: u32,
    semantic: &mut Hasher,
    dependencies: &mut Vec<ItemId>,
    skipped: &mut Vec<(u32, u32, u32)>,
    names: Names<'_>,
    template: bool,
) {
    let anchor = if !template && node.kind() == Kind::FnItem {
        node.index()
    } else {
        anchor
    };
    semantic.update(&[0]);
    semantic.update(&node.kind().tag());
    if node.is_token() {
        bytes(semantic, node.text(text).as_bytes());
        let uses = uses.take(node.index(), node.end_index());
        let count = (uses.len() as u64).to_le_bytes();
        semantic.update(&count);
        for name in uses {
            binding(semantic, name, anchor, names);
            if let Def::Item(item) | Def::Variant(item, _) = name.def {
                dependencies.push(item);
            }
        }
    } else {
        for child in node.children() {
            // A quoted function has no independent job until placed.
            // Keep its body and helper reads in the template revision.
            if !template && node.kind() == Kind::FnItem && child.kind() == Kind::Block {
                skipped.push((child.index(), child.end_index(), node.index()));
                continue;
            }
            project(
                child,
                text,
                uses,
                anchor,
                semantic,
                dependencies,
                skipped,
                names,
                template,
            );
        }
        semantic.update(&[1]);
    }
}

/// The declarations at the root of each file, each a unit of revision
/// (RFC 0056): a function, type, trait or implementation with its
/// members, without function bodies. A unit's revision covers its own
/// header and, transitively, the headers of the declarations it names,
/// since lowering a header reads their defaults and definitions.
#[derive(Clone, Default)]
pub(crate) struct Units {
    /// each file's units, `(first node, end node, unit)`, by first node
    at: Vec<Vec<(u32, u32, u32)>>,
    /// each unit's function bodies left out, `(first node, end node,
    /// function)`: a declaration inside one belongs to that function's text
    bodies: Vec<Vec<(u32, u32, u32)>>,
    pub(crate) file: Vec<FileId>,
    /// the unit's declaration node
    pub(crate) root: Vec<u32>,
    pub(crate) identity: Vec<Option<Identity>>,
    /// the unit's own header, by identity
    pub(crate) own: Vec<Revision>,
    /// the unit's header with those it names, transitively
    pub(crate) revision: Vec<Revision>,
    /// what kind of declaration the unit is: none for one that is gone,
    /// whose number no other unit is given
    kind: Vec<Option<Kind>>,
    /// the units that each unit's header names, in order
    edges: Vec<Vec<usize>>,
    /// the units whose headers name each unit
    users: Vec<Vec<usize>>,
}

/// One declaration at the root of a file, without function bodies.
struct Header {
    key: Revision,
    /// the items that it names
    named: Vec<ItemId>,
    bodies: Vec<(u32, u32, u32)>,
}

/// The ordinary portable key includes the entire quote. For a live
/// body edit only, compare the signatures and bindings of the template,
/// retaining the positions of all placed methods. Compute this once per
/// used template, independent of its number of receivers.
pub(crate) fn trait_template_header(r: &Resolved, entry: ItemId) -> Revision {
    let item = r.world.item(entry);
    let file = r.world.file(item.file);
    let decl = file.parsed.tree.node(item.node);
    let uses = &r.files[item.file.0 as usize].uses;
    let mut uses = HeaderUses(uses_in(uses, item.node, decl.end_index()));
    let mut hash = Hasher::new();
    let mut skipped = Vec::new();
    project(
        decl,
        &file.text,
        &mut uses,
        item.node,
        &mut hash,
        &mut Vec::new(),
        &mut skipped,
        Names::Numbers,
        false,
    );
    for (start, _, method) in skipped {
        write(&mut hash, &(start, method));
    }
    finish(hash)
}

impl Header {
    fn of(
        world: &World,
        id: FileId,
        decl: Node<'_>,
        uses: &mut HeaderUses<'_>,
        names: Names<'_>,
    ) -> Self {
        let file = world.file(id);
        let mut hash = Hasher::new();
        // A constant read records the declaration header, not a function
        // body. Its origin affects macro admission even if the spelled
        // initializer is unchanged, including through written aliases.
        if decl.kind() == Kind::ConstItem && world.module_output(id, decl.span()) {
            hash.update(b"module-output-constant-v1");
        }
        let (mut named, mut bodies) = (Vec::new(), Vec::new());
        project(
            decl,
            &file.text,
            uses,
            decl.index(),
            &mut hash,
            &mut named,
            &mut bodies,
            names,
            decl.kind() == Kind::MacroItem,
        );
        limit_bodies(file, &mut bodies);
        Self {
            key: finish(hash),
            named,
            bodies,
        }
    }
}

/// End each function body where the addresses of its function end.
fn limit_bodies(file: &File, bodies: &mut [(u32, u32, u32)]) {
    let tree = &file.parsed.tree;
    for (block, end, owner) in bodies {
        let (function, body) = (tree.node(*owner), tree.node(*block).end_index());
        let last = *block < body && body == function.end_index();
        *end = if last {
            function.declaration_limit()
        } else {
            body
        };
    }
}

/// Where a declaration's revision comes from.
pub(crate) enum Place {
    /// a unit's header
    Unit(u32),
    /// inside a function body: the text of that function, in this file
    Body(FileId, u32),
    /// in the standard library
    Std,
}

impl Units {
    /// The unit of a declaration at `node` of `file`.
    pub(crate) fn place(&self, standard: &[bool], file: FileId, node: u32) -> Option<Place> {
        if standard[file.0 as usize] {
            return Some(Place::Std);
        }
        let units = self.at.get(file.0 as usize)?;
        let k = units.partition_point(|&(start, _, _)| start <= node);
        let &(_, end, unit) = units.get(k.checked_sub(1)?)?;
        if node >= end {
            return None;
        }
        // the innermost body that holds the node
        let inside = self.bodies[unit as usize]
            .iter()
            .filter(|&&(start, end, _)| start <= node && node < end)
            .max_by_key(|&&(start, _, _)| start);
        Some(match inside {
            Some(&(_, _, function)) => Place::Body(file, function),
            None => Place::Unit(unit),
        })
    }

    fn push(
        &mut self,
        file: FileId,
        decl: Node<'_>,
        identity: Option<Identity>,
        own: Revision,
        bodies: Vec<(u32, u32, u32)>,
    ) {
        self.file.push(file);
        self.root.push(decl.index());
        self.kind.push(Some(decl.kind()));
        self.identity.push(identity);
        self.own.push(own);
        self.bodies.push(bodies);
    }

    /// The units that declare some items.
    fn named(&self, standard: &[bool], world: &World, items: &[ItemId]) -> Vec<usize> {
        let unit = |id: &ItemId| {
            let item = world.items.get(id.0 as usize)?;
            match self.place(standard, item.file, item.node)? {
                Place::Unit(unit) => Some(unit as usize),
                _ => None,
            }
        };
        let mut units: Vec<_> = items.iter().filter_map(unit).collect();
        units.sort_unstable();
        units.dedup();
        units
    }

    /// Work out every unit's revision, given the units that each one names.
    fn close(&mut self, edges: Vec<Vec<usize>>) {
        self.revision = vec![[0; 32]; self.own.len()];
        self.users = vec![Vec::new(); self.own.len()];
        for (unit, named) in edges.iter().enumerate() {
            for &named in named {
                self.users[named].push(unit);
            }
        }
        let units: Vec<_> = (0..self.own.len()).collect();
        self.close_over(&units, &edges, &edges);
        self.edges = edges;
    }

    pub(crate) fn kind(&self, unit: usize) -> Option<Kind> {
        self.kind[unit]
    }

    /// Say which units the header of `unit` names now.
    fn name(&mut self, unit: usize, named: Vec<usize>) {
        for old in std::mem::replace(&mut self.edges[unit], named) {
            self.users[old].retain(|user| *user != unit);
        }
        for &named in &self.edges[unit] {
            self.users[named].push(unit);
        }
    }

    /// Take away the unit of a declaration that is gone. Its number stays
    /// empty.
    fn remove(&mut self, unit: usize) {
        self.name(unit, Vec::new());
        self.kind[unit] = None;
        self.identity[unit] = None;
        self.own[unit] = [0; 32];
        self.revision[unit] = [0; 32];
        self.bodies[unit].clear();
    }

    /// How many units there are, and were.
    pub(crate) fn len(&self) -> usize {
        self.own.len()
    }

    /// These units and all whose headers name them, directly or not.
    fn dependents(&self, units: &[usize]) -> Vec<usize> {
        let mut seen: FastSet<usize> = units.iter().copied().collect();
        let mut found = units.to_vec();
        let mut next = 0;
        while let Some(&unit) = found.get(next) {
            next += 1;
            for &user in &self.users[unit] {
                if seen.insert(user) {
                    found.push(user);
                }
            }
        }
        found
    }

    /// Work out again the revisions of some units, which hold every unit
    /// that names one of them.
    fn close_again(&mut self, units: &[usize]) {
        let at: FastMap<usize, usize> = units.iter().copied().zip(0..).collect();
        let inside = |unit: &usize| {
            let named = self.edges[*unit].iter();
            named.filter_map(|named| at.get(named).copied()).collect()
        };
        let inner: Vec<Vec<usize>> = units.iter().map(inside).collect();
        let edges = std::mem::take(&mut self.edges);
        self.close_over(units, &edges, &inner);
        self.edges = edges;
    }

    /// Each unit's revision: its own header, the revisions of the units it
    /// names, and for a cycle of units, every header on it. `inner` has the
    /// edges between `units`, by their places in it.
    fn close_over(&mut self, units: &[usize], edges: &[Vec<usize>], inner: &[Vec<usize>]) {
        let mut todo = vec![false; self.own.len()];
        units.iter().for_each(|&unit| todo[unit] = true);
        let mut own = Vec::new();
        let mut named = Vec::new();
        proverb_work::graph::components(inner, |members| {
            own.clear();
            named.clear();
            for m in members.iter().map(|&m| units[m]) {
                own.push((self.identity[m], self.own[m]));
                // Every external successor has already been published.
                // Internal edges do not contribute a second hash.
                for &t in &edges[m] {
                    if !todo[t] {
                        named.push(self.revision[t]);
                    }
                }
            }
            own.sort_unstable();
            named.sort_unstable();
            named.dedup();
            let mut hash = Hasher::new();
            for (identity, own) in &own {
                hash.update(identity.as_ref().unwrap_or(&[0; 32]));
                hash.update(own);
            }
            hash.update(&[1]);
            for dependency in &named {
                hash.update(dependency);
            }
            let key = finish(hash);
            for m in members.iter().map(|&m| units[m]) {
                self.revision[m] = key;
                todo[m] = false;
            }
        });
    }
}

#[test]
fn recursive_headers_share_one_ordered_key_and_count_dependencies_once() {
    let mut units = Units {
        own: vec![[1; 32], [2; 32], [3; 32]],
        identity: vec![Some([7; 32]), Some([6; 32]), None],
        ..Default::default()
    };
    units.close(vec![vec![1, 2], vec![0, 2], vec![2]]);
    let leaf = *blake3::hash(&[&[0u8; 32][..], &[3; 32], &[1]].concat()).as_bytes();
    let both = *blake3::hash(&[&[6u8; 32][..], &[2; 32], &[7; 32], &[1; 32], &[1], &leaf].concat())
        .as_bytes();
    assert_eq!(units.revision, [both, both, leaf]);

    // Every unit names the last one, so all are worked out again.
    units.own[2] = [4; 32];
    let mut dependents = units.dependents(&[2]);
    dependents.sort_unstable();
    assert_eq!(dependents, [0, 1, 2]);
    units.close_again(&dependents);
    let again = std::mem::take(&mut units.revision);
    units.close(vec![vec![1, 2], vec![0, 2], vec![2]]);
    assert_eq!(units.revision, again);
    assert_ne!(again[0], both);
}

/// Whether every function of a declaration at the root of a file, or of its
/// members, has a body that declares nothing.
fn stands_alone(decl: Node<'_>) -> bool {
    if decl.kind() == Kind::MacroItem {
        // A quoted declaration has no separate check or entry in the
        // caller's namespace. Its complete text is in the template key.
        return decl.declarations().all(|nested| {
            std::iter::successors(nested.parent(), |n| n.parent())
                .take_while(|n| n.index() != decl.index())
                .any(|n| n.kind() == Kind::TemplateExpr)
        });
    }
    let empty = |of: Node<'_>| of.declarations().next().is_none();
    match decl.members() {
        Some(members) => members.declarations().all(empty),
        None => empty(decl),
    }
}

/// File numbers only select candidates. A different revision, including
/// a different generated suffix, must hash its own exact bytes.
pub(crate) struct LibrarySources(Vec<(proverb_syntax::SourceText, std::sync::OnceLock<Revision>)>);

impl LibrarySources {
    pub(crate) fn new(resolved: &Resolved) -> Self {
        Self(
            resolved
                .world
                .files
                .iter()
                .map(|f| (f.text.clone(), Default::default()))
                .collect(),
        )
    }

    fn digest(&self, i: usize, text: &proverb_syntax::SourceText) -> Option<Revision> {
        let (original, digest) = self.0.get(i)?;
        original
            .same(text)
            .then(|| *digest.get_or_init(|| *blake3::hash(text.as_bytes()).as_bytes()))
    }
}

impl Revisions {
    pub(crate) fn new(
        resolved: &Resolved,
        target: proverb_target::Target,
        identities: std::sync::Arc<Identities>,
        sources: Option<&LibrarySources>,
        threads: usize,
    ) -> Self {
        let world = &resolved.world;
        let by_identity = Names::Identities(&identities, world);
        let headers = proverb_resolve::in_parallel(world.files.len(), threads, |index| {
            let file = &world.files[index];
            if world.in_std(file.module) {
                return vec![];
            }
            let mut uses = HeaderUses(&resolved.files[index].uses);
            (file.parsed.tree.root().children())
                .map(|decl| Header::of(world, FileId(index as u32), decl, &mut uses, by_identity))
                .collect()
        });
        let mut layout = Hasher::new();
        write(&mut layout, &target);
        for module in &world.modules {
            write(&mut layout, &(module.package, &module.path, &module.files));
        }
        let mut function_headers = vec![None; world.items.len()];
        for (_, item) in world.items.iter() {
            write(
                &mut layout,
                &(&item.name, item.kind, item.vis, item.module, item.file),
            );
        }
        let mut shared_headers = Vec::new();
        let mut standard = Vec::with_capacity(world.files.len());
        let mut std = Hasher::new();
        for (index, file) in world.files.iter().enumerate() {
            write(&mut layout, &(&file.path, file.module));
            let in_std = world.in_std(file.module);
            if in_std {
                let digest = sources
                    .and_then(|s| s.digest(index, &file.text))
                    .unwrap_or_else(|| *blake3::hash(file.text.as_bytes()).as_bytes());
                layout.update(&digest);
                write(&mut std, &(&world.module(file.module).path, &file.path));
                std.update(&digest);
            }
            standard.push(in_std);
        }
        let layout = finish(layout);
        let mut environment = Hasher::new();
        environment.update(&layout);
        let mut units = Units::default();
        let mut named: Vec<Vec<ItemId>> = Vec::new();
        for ((index, file), headers) in world.files.iter().enumerate().zip(headers) {
            let mut at = Vec::new();
            if standard[index] {
                // Embedded std is fixed by the compiler and target cache
                // context. Its numeric declaration identities are in layout.
                units.at.push(at);
                continue;
            }
            let names = &resolved.files[index];
            for (decl, header) in file.parsed.tree.root().children().zip(headers) {
                if decl.kind() == Kind::TraitItem
                    && let Some(members) = decl.child(Kind::ItemList)
                {
                    // Interned associated types identify the member by this
                    // token. Unlike other declaration anchors, that token
                    // can occur inside an artifact owned by a different module.
                    for member in members
                        .children()
                        .filter(|member| member.kind() == Kind::TypeItem)
                    {
                        write(
                            &mut environment,
                            &member.child(Kind::Ident).map(|name| name.index()),
                        );
                    }
                }
                let key = header.key;
                if decl.kind() == Kind::FnItem
                    && decl.child(Kind::Logic).is_none()
                    && let Some(id) = identities.item_at(FileId(index as u32), decl.index())
                    && world.item(id).kind == ItemKind::Fn
                {
                    function_headers[id.0 as usize] = Some(key);
                } else if decl.kind() != Kind::UseItem {
                    environment.update(&key);
                    shared_headers.extend(header.named.iter().copied());
                }
                let unit = units.own.len() as u32;
                at.push((decl.index(), decl.declaration_limit(), unit));
                let id = FileId(index as u32);
                units.push(
                    id,
                    decl,
                    identities.of(id, decl.index()),
                    key,
                    header.bodies,
                );
                named.push(header.named);
            }
            // the header of a function or a constant in a block is part of its
            // enclosing function's text (`Place::Body`); these keep the older
            // keys sound
            for &index in names.local_functions.iter().chain(&names.local_constants) {
                let decl = file.parsed.tree.node(index);
                let mut header = Hasher::new();
                project(
                    decl,
                    &file.text,
                    &mut HeaderUses(uses_in(&names.uses, index, decl.end_index())),
                    index,
                    &mut header,
                    &mut shared_headers,
                    &mut Vec::new(),
                    Names::Numbers,
                    false,
                );
                let key = finish(header);
                environment.update(&key);
            }
            units.at.push(at);
        }
        // the units each unit's header names
        let edges: Vec<Vec<usize>> = (named.iter())
            .map(|named| units.named(&standard, world, named))
            .collect();
        // A spec's open declaration and the implementation's copy that
        // completes it are one declaration (`mod.spec`): each one's
        // revision holds the other's, and a declaration gaining or losing
        // its counterpart is a change to it.
        let mut edges = edges;
        let mut completions: Vec<_> = world.completions.iter().collect();
        completions.sort_unstable();
        for (&(file, node), &(spec_file, spec_node)) in completions {
            let unit = |file: FileId, node: u32| match units.place(&standard, file, node)? {
                Place::Unit(unit) => Some(unit as usize),
                _ => None,
            };
            if let (Some(copy), Some(spec)) = (unit(file, node), unit(spec_file, spec_node))
                && copy != spec
            {
                for (from, to) in [(copy, spec), (spec, copy)] {
                    let list = &mut edges[from];
                    if let Err(at) = list.binary_search(&to) {
                        list.insert(at, to);
                    }
                }
            }
        }
        units.close(edges);
        // Alias expansion, layout and method selection can consult these
        // shared declarations indirectly. Include their referenced headers.
        for id in shared_headers {
            if let Some(header) = function_headers[id.0 as usize] {
                environment.update(&header);
            }
        }
        Self {
            signature_files: world.files.iter().map(|_| Default::default()).collect(),
            bodies: finish(environment),
            standard,
            identities,
            units: units.into(),
            std: finish(std),
            module_traits: world.modules.iter().map(|_| Default::default()).collect(),
        }
    }

    /// Go on to a revision that changed declarations of `files`: `written`
    /// has those at the roots that are still there and read differently.
    /// Tells the units with another revision, new ones included. None if a
    /// body declares anything, or a name of what is gone is still written.
    pub(crate) fn revise(
        &mut self,
        resolved: &Resolved,
        identities: std::sync::Arc<Identities>,
        files: &[FileId],
        written: &FastSet<(FileId, u32)>,
        threads: usize,
    ) -> Option<Vec<usize>> {
        let world = &resolved.world;
        let names = Names::Identities(&identities, world);
        let known = &self.units.at;
        let headers = proverb_resolve::in_parallel(files.len(), threads, |i| {
            let (id, file) = (files[i], world.file(files[i]));
            let known = &known[id.0 as usize];
            let stays = |start| known.binary_search_by_key(&start, |at| at.0).is_ok();
            let roots = file.parsed.tree.root().children();
            let read = roots.filter(|decl| {
                let start = decl.index();
                written.contains(&(id, start)) || !stays(start)
            });
            let uses = &resolved.files[id.0 as usize].uses;
            let headers = read.map(|decl| {
                let uses = uses_in(uses, decl.index(), decl.declaration_limit());
                stands_alone(decl)
                    .then(|| Header::of(world, id, decl, &mut HeaderUses(uses), names))
            });
            headers.collect::<Option<Vec<_>>>()
        });
        let headers: Vec<_> = headers.into_iter().collect::<Option<_>>()?;
        let units = std::sync::Arc::make_mut(&mut self.units);
        let mut history = Hasher::new();
        history.update(b"edited");
        history.update(&self.bodies);
        let mut note = |file, identity: Option<Identity>, own: Option<Revision>| {
            history.update(&identities.file(file));
            write(&mut history, &(identity, own));
        };
        let mut named = Vec::new();
        let mut removed = Vec::new();
        for (&id, headers) in files.iter().zip(headers) {
            let mut headers = headers.into_iter();
            let file = world.file(id);
            let before = std::mem::take(&mut units.at[id.0 as usize]);
            let mut before = before.into_iter().peekable();
            let mut at = Vec::with_capacity(before.len());
            for decl in file.parsed.tree.root().children() {
                let start = decl.index();
                while let Some((_, _, gone)) = before.next_if(|&(old, _, _)| old < start) {
                    note(id, units.identity[gone as usize], None);
                    removed.push(gone as usize);
                }
                let limit = decl.declaration_limit();
                let stays = before.next_if(|&(old, _, _)| old == start);
                if let Some((_, _, unit)) = stays
                    && !written.contains(&(id, start))
                {
                    limit_bodies(file, &mut units.bodies[unit as usize]);
                    at.push((start, limit, unit));
                    continue;
                }
                let header = headers.next().expect("one of each that was read");
                let identity = identities.of(id, start);
                note(id, identity, Some(header.key));
                let unit = match stays {
                    Some((_, _, unit)) if units.kind[unit as usize] == Some(decl.kind()) => {
                        let unit = unit as usize;
                        units.own[unit] = header.key;
                        units.bodies[unit] = header.bodies;
                        unit
                    }
                    Some(_) => return None,
                    None => {
                        units.push(id, decl, identity, header.key, header.bodies);
                        units.revision.push([0; 32]);
                        units.edges.push(Vec::new());
                        units.users.push(Vec::new());
                        units.own.len() - 1
                    }
                };
                at.push((start, limit, unit as u32));
                named.push((unit, header.named));
            }
            for (_, _, gone) in before {
                note(id, units.identity[gone as usize], None);
                removed.push(gone as usize);
            }
            units.at[id.0 as usize] = at;
        }
        self.bodies = finish(history);
        let changed: Vec<_> = named.iter().map(|(unit, _)| *unit).collect();
        for (unit, named) in named {
            let named = units.named(&self.standard, world, &named);
            units.name(unit, named);
        }
        for &unit in &removed {
            units.remove(unit);
        }
        // Every name was resolved again, so a declaration that named one of
        // these is another one now.
        if removed.iter().any(|&unit| !units.users[unit].is_empty()) {
            return None;
        }
        let dependents = units.dependents(&changed);
        units.close_again(&dependents);
        self.identities = identities;
        Some(dependents)
    }

    /// The traits that the imports of a module bring into scope, by
    /// identity.
    fn traits(&self, world: &World, traits: &FastSet<ItemId>) -> Revision {
        let mut all: Vec<_> = traits
            .iter()
            .map(|&id| self.identities.item(world, id))
            .collect();
        all.sort_unstable();
        let mut hash = Hasher::new();
        write(&mut hash, &all);
        finish(hash)
    }

    /// Whether the imports of a module bring the same traits into scope as
    /// when its functions were checked.
    pub(crate) fn same_module_traits(&self, resolved: &Resolved, module: ModuleId) -> bool {
        let none = FastSet::default();
        let traits = |traits| self.traits(&resolved.world, traits);
        // A module without imports has no set, and then nothing is known.
        let known = self.module_traits[module.0 as usize].get().copied();
        let now = resolved.module_traits(module).unwrap_or(&none);
        known.unwrap_or_else(|| traits(&none)) == traits(now)
    }

    /// Whether the body of a function held another declaration.
    pub(crate) fn body_declares(&self, (file, function): (FileId, u32)) -> bool {
        let Some(units) = self.units.at.get(file.0 as usize) else {
            return false;
        };
        let k = units.partition_point(|&(start, _, _)| start <= function);
        let unit = k.checked_sub(1).map(|k| units[k].2 as usize);
        let bodies = unit.map_or(&[][..], |unit| &self.units.bodies[unit]);
        (bodies.iter())
            .filter(|(_, _, owner)| *owner == function)
            .any(|&(start, end, _)| self.identities.any_within(file, start..end))
    }

    /// Forget what was worked out from the text and layout of a file.
    pub(crate) fn forget_signatures(&mut self, file: FileId) {
        self.signature_files[file.0 as usize].take();
    }

    /// Where the revision of the declaration at `node` of `file` comes from.
    pub(crate) fn place(&self, file: FileId, node: u32) -> Option<Place> {
        self.units.place(&self.standard, file, node)
    }

    pub(crate) fn is_std(&self, file: FileId) -> bool {
        self.standard[file.0 as usize]
    }

    /// The units declared at the root of a file.
    pub(crate) fn units_of(&self, file: FileId) -> impl Iterator<Item = usize> + '_ {
        self.units.at[file.0 as usize]
            .iter()
            .map(|&(_, _, unit)| unit as usize)
    }

    /// The whole program as the older keys see it.
    pub(crate) fn environment(&self) -> Revision {
        self.bodies
    }

    /// What a declaration is on its own (RFC 0056): its text, its tree's
    /// shape and what each name in it resolves to, by identity, with
    /// nothing that depends on numbering or on where it is in its file.
    pub(crate) fn content(&self, resolved: &Resolved, file_id: FileId, decl: Node<'_>) -> Revision {
        let mut hash = Hasher::new();
        bytes(
            &mut hash,
            decl.text(&resolved.world.file(file_id).text).as_bytes(),
        );
        self.finish_content(resolved, file_id, decl, hash)
    }

    /// The exporter can read more than the body checker. Preserve all
    /// numbered signatures, syntax positions, resolutions and module layout
    /// across the target. Body spelling is separately validated per hit.
    pub(crate) fn export_namespace(
        &self,
        resolved: &Resolved,
        sigs: &Sigs,
        threads: usize,
    ) -> Revision {
        // Those that no earlier revision has read.
        let files = (0..resolved.world.files.len()).map(|i| FileId(i as u32));
        let unread = |id: &FileId| self.signature_files[id.0 as usize].get().is_none();
        let files: Vec<_> = files.filter(|id| !self.is_std(*id) && unread(id)).collect();
        proverb_resolve::in_parallel(files.len(), threads, |i| {
            self.signature_content(resolved, files[i]);
        });
        let mut hash = Hasher::new();
        hash.update(&self.environment());
        for (i, file) in resolved.world.files.iter().enumerate() {
            let id = FileId(i as u32);
            hash.update(&self.identities.file(id));
            if !self.is_std(id) {
                hash.update(&self.signature_content(resolved, id));
                write(&mut hash, &file.expanded_derives);
            }
        }
        for (_, item) in resolved.world.items.iter() {
            hash.update(&item.node.to_le_bytes());
        }
        for (id, (file, node)) in sigs.fns.locations() {
            hash.update(&file.0.to_le_bytes());
            hash.update(&node.to_le_bytes());
            if let Some(key) = sigs.generated_fn(id) {
                hash.update(&key);
            }
        }
        hash.update(&(sigs.fns.len() as u64).to_le_bytes());
        for d in sigs.impls.iter() {
            hash.update(&d.file.0.to_le_bytes());
            hash.update(&d.node.to_le_bytes());
        }
        finish(hash)
    }

    /// File signatures store absolute positions and syntax indices. Keep
    /// those, the entire selected tree shape and all name resolutions.
    /// Only the spelling inside ordinary top-level blocks is irrelevant to
    /// collect_file. A local function contributes its own signature there.
    pub(crate) fn signature_content(&self, resolved: &Resolved, file_id: FileId) -> Revision {
        *self.signature_files[file_id.0 as usize]
            .get_or_init(|| self.hash_signatures(resolved, file_id))
    }

    fn hash_signatures(&self, resolved: &Resolved, file_id: FileId) -> Revision {
        let file = resolved.world.file(file_id);
        let root = file.parsed.tree.root();
        let full = || self.content(resolved, file_id, root);
        let names = &resolved.files[file_id.0 as usize];
        if !names.local_functions.is_empty() || !names.local_constants.is_empty() {
            return full();
        }
        let mut hash = Hasher::new();
        hash.update(b"file signatures v1");
        let mut start = 0;
        for unit in self.units_of(file_id) {
            let [(block, _, owner)] = self.units.bodies[unit].as_slice() else {
                continue;
            };
            if *owner != self.units.root[unit] {
                continue;
            }
            let span = file.parsed.tree.node(*block).span();
            // Synthetic or overlapping ranges need the complete text.
            let Some(chunk) = file.text.get(start..span.start as usize) else {
                return full();
            };
            hash.update(&[1]);
            bytes(&mut hash, chunk.as_bytes());
            hash.update(&span.end.to_le_bytes());
            start = span.end as usize;
        }
        let Some(rest) = file.text.get(start..) else {
            return full();
        };
        hash.update(&[0]);
        bytes(&mut hash, rest.as_bytes());
        self.finish_content(resolved, file_id, root, hash)
    }

    fn finish_content(
        &self,
        resolved: &Resolved,
        file_id: FileId,
        decl: Node<'_>,
        mut hash: Hasher,
    ) -> Revision {
        let world = &resolved.world;
        let names = Names::Identities(&self.identities, world);
        let file = world.file(file_id);
        let root = decl.span().start;
        // The tree may contain synthesized/selected cfg forms. Hash relative
        // shape and spans as used by cached node references.
        hash.update(&(u64::from(decl.end_index() - decl.index()) * 14).to_le_bytes());
        if decl.index() == 0 && file.parsed.tree.addressed() {
            hash.update(b"addressed-functions-v1");
        }
        // A generated function can have the exact spelling and resolutions
        // of a written one, but its implicit contracts require exact facts.
        if decl.kind() == Kind::FnItem && world.module_output(file_id, decl.span()) {
            hash.update(b"module-output-contract-v1");
        }
        for node in decl.subtree() {
            let index = node.index();
            if decl.index() == 0 && file.parsed.tree.addressed() {
                hash.update(&index.to_le_bytes());
            }
            let mut entry = [0u8; 14];
            entry[..2].copy_from_slice(&node.kind().tag());
            entry[2..6].copy_from_slice(&(node.end_index() - index).to_le_bytes());
            entry[6..10].copy_from_slice(&node.span().start.wrapping_sub(root).to_le_bytes());
            entry[10..].copy_from_slice(&node.span().end.wrapping_sub(root).to_le_bytes());
            hash.update(&entry);
        }
        let used = &resolved.files[file_id.0 as usize].uses;
        let used = uses_in(used, decl.index(), decl.end_index());
        hash.update(&(used.len() as u64).to_le_bytes());
        for name in used {
            binding(&mut hash, name, decl.index(), names);
        }
        // Named bindings already come from fresh resolution. Method lookup
        // additionally observes traits brought into range by glob, anonymous
        // and block imports, including imports with no written method name.
        resolved.trait_imports(file_id, decl.span(), |scope, traits| {
            let relative = scope.map(|span| {
                (
                    span.start as i64 - root as i64,
                    span.end as i64 - root as i64,
                )
            });
            // a module's own trait imports are the same for all its bodies
            let traits = match relative {
                None => *self.module_traits[file.module.0 as usize]
                    .get_or_init(|| self.traits(world, traits)),
                Some(_) => self.traits(world, traits),
            };
            write(&mut hash, &(relative, traits));
        });
        finish(hash)
    }
}

/// Where the dependency lists stored for a text are (RFC 0056).
pub(crate) fn lists_at(content: Revision) -> Revision {
    let mut hash = Hasher::new();
    hash.update(b"dependency lists");
    hash.update(&content);
    finish(hash)
}

/// Where the result for a text is, computed when its dependencies had
/// these revisions.
pub(crate) fn entry_at(content: Revision, dependencies: Revision) -> Revision {
    let mut hash = Hasher::new();
    // Cached bodies now include trait value witnesses and their evidence.
    hash.update(b"typed entry v4");
    hash.update(&content);
    hash.update(&dependencies);
    finish(hash)
}

/// A call: its node, the function, its type arguments and what meets
/// each bound.
type EncodedCall = (
    u32,
    FnId,
    Vec<Ty>,
    Option<Vec<crate::check::CallImpl>>,
    Vec<Ty>,
    Vec<(usize, u32)>,
    Vec<(u32, u32, u32)>,
);

/// The declarations a stored result names, by identity (RFC 0056). In the
/// stored result, an `ItemId`, `FnId` or `ImplId` is a position in this
/// table, and an associated type's member token is counted from its
/// trait's declaration.
#[derive(Default)]
struct Naming {
    table: Vec<Identity>,
    at: FastMap<Identity, u32>,
}

impl Naming {
    fn name(&mut self, identity: Option<Identity>) -> Option<u32> {
        let identity = identity?;
        Some(*self.at.entry(identity).or_insert_with(|| {
            self.table.push(identity);
            self.table.len() as u32 - 1
        }))
    }
}

#[derive(Clone, Serialize, Deserialize)]
pub(crate) struct CheckedBody {
    exposure: Vec<crate::exposure::Use>,
    /// the declarations named, by identity
    names: Vec<Identity>,
    arena: Interner,
    exprs: Vec<(u32, Ty)>,
    source_projections: Vec<(u32, Ty)>,
    pats: Vec<(u32, Ty)>,
    scopes: Vec<(u32, ScopeEntry)>,
    locals: Vec<(u32, BodyLocal)>,
    /// The steps of a chain stand in order, at one node.
    calls: Vec<EncodedCall>,
    /// The types between the steps of each chain.
    chains: Vec<(u32, Vec<Ty>)>,
    implementations: Vec<crate::ImplId>,
    call_input_indices: Vec<(u32, Vec<usize>)>,
    passed_names: Vec<crate::check::PassedName>,
    builtins: Vec<(u32, (crate::BuiltinOp, u32))>,
    /// each name of a `names!`, by position among the names
    strategy_names: Vec<(u32, FnId)>,
    props: Vec<u32>,
    to_nat: Vec<u32>,
    models: Vec<u32>,
    to_int: Vec<u32>,
    handles: Vec<u32>,
    prop_types: Vec<(u32, Vec<Ty>)>,
    unwritten: Vec<u32>,
    opened: Vec<crate::check::BodyOpened>,
    /// the hidden types of a `Some` result
    hidden: Option<Vec<Ty>>,
    let_hidden: Vec<(u32, Ty, bool, bool)>,
    summaries: Vec<(Span, String, String)>,
    /// warnings about the body (RFC 0050 W1: stored with the result),
    /// with spans from the declaration's start
    warnings: Vec<proverb_syntax::Diagnostic>,
    /// The declaration was checked as logical code. This carries types,
    /// never proof terms or an admission verdict.
    logical: bool,
    constructions: Vec<BodyConstruction>,
}

impl BodyConstruction {
    fn relocate_types(
        &self,
        node: impl Fn(u32) -> Option<u32>,
        ty: &mut impl FnMut(Ty) -> Option<Ty>,
    ) -> Option<Self> {
        Some(Self {
            node: node(self.node)?,
            witnesses: self
                .witnesses
                .iter()
                .copied()
                .map(&mut *ty)
                .collect::<Option<_>>()?,
            impls: self
                .impls
                .iter()
                .map(|c| c.map_types(ty))
                .collect::<Option<_>>()?,
        })
    }

    fn relocate_names(
        &mut self,
        mut item: impl FnMut(ItemId) -> Option<ItemId>,
        mut implementation: impl FnMut(ImplId) -> Option<ImplId>,
    ) -> Option<()> {
        for evidence in &mut self.impls {
            *evidence = evidence.map_names(&mut item, &mut implementation)?;
        }
        Some(())
    }
}

/// Move every span of a diagnostic by `by` bytes; none if one would leave
/// the file's range of offsets.
fn shift(d: &proverb_syntax::Diagnostic, by: i64) -> Option<proverb_syntax::Diagnostic> {
    let at = |span: Span| {
        let start = u32::try_from(i64::from(span.start) + by).ok()?;
        let end = u32::try_from(i64::from(span.end) + by).ok()?;
        Some(Span::new(start, end))
    };
    d.moved(at)
}

/// A table's entries in the order of their nodes, so that the same
/// result always encodes to the same bytes (`--verify-incremental`).
fn sorted<V>(table: &FastMap<u32, V>) -> Vec<(&u32, &V)> {
    let mut entries: Vec<_> = table.iter().collect();
    entries.sort_unstable_by_key(|(node, _)| **node);
    entries
}

pub(crate) fn encode_body(
    sigs: &Sigs,
    world: &World,
    identities: &Identities,
    decl: Node<'_>,
    checked: &FnResult,
) -> Option<Vec<u8>> {
    if checked.diags.iter().any(|(_, d)| !d.is_warning()) {
        return None;
    }
    let (body, logical) = match (&checked.body, &checked.logical) {
        (Some(body), _) => (body, false),
        (None, Some(body)) => (body, true),
        (None, None) => return None,
    };
    let from = View {
        global: &sigs.interner,
        local: &body.local,
    };
    let mut arena = Interner::default();
    let mut memo = FastMap::default();
    let node = |index: u32| {
        (decl.index()..decl.end_index())
            .contains(&index)
            .then(|| index - decl.index())
    };
    let mut ty = |ty| import_type(&mut arena, from, ty, &mut memo);
    let exprs = sorted(&body.exprs)
        .into_iter()
        .map(|(&index, &value)| Some((node(index)?, ty(value))))
        .collect::<Option<_>>()?;
    let source_projections = sorted(&body.source_projections)
        .into_iter()
        .map(|(&index, &value)| Some((node(index)?, ty(value))))
        .collect::<Option<_>>()?;
    let pats = sorted(&body.pats)
        .into_iter()
        .map(|(&index, &value)| Some((node(index)?, ty(value))))
        .collect::<Option<_>>()?;
    let scopes: Vec<(u32, ScopeEntry)> = sorted(&body.scopes)
        .into_iter()
        .map(|(&index, entry)| {
            let mut entry = entry.map_types(&mut |t| Some(ty(t)))?;
            entry.at = node(entry.at)?;
            Some((node(index)?, entry))
        })
        .collect::<Option<_>>()?;
    let props = body
        .props
        .iter()
        .map(|&index| node(index))
        .collect::<Option<Vec<_>>>()?;
    let unwritten = body
        .unwritten
        .iter()
        .map(|&index| node(index))
        .collect::<Option<Vec<_>>>()?;
    let mut constructions = body
        .constructions
        .iter()
        .map(|c| c.relocate_types(node, &mut |t| Some(ty(t))))
        .collect::<Option<Vec<_>>>()?;
    let opened = body
        .opened
        .iter()
        .map(|o| {
            Some(crate::check::BodyOpened {
                pattern: node(o.pattern)?,
                any: ty(o.any),
                ..o.clone()
            })
        })
        .collect::<Option<Vec<_>>>()?;
    let to_nat = body
        .to_nat
        .iter()
        .map(|&index| node(index))
        .collect::<Option<Vec<_>>>()?;
    let models = body
        .models
        .iter()
        .map(|&index| node(index))
        .collect::<Option<Vec<_>>>()?;
    let to_int = body
        .to_int
        .iter()
        .map(|&index| node(index))
        .collect::<Option<Vec<_>>>()?;
    let handles = body
        .handles
        .iter()
        .map(|&index| node(index))
        .collect::<Option<Vec<_>>>()?;
    let hidden = checked.hidden.as_ref().map(|h| {
        let mut memo = FastMap::default();
        h.types
            .iter()
            .map(|&t| import_type(&mut arena, h.view(), t, &mut memo))
            .collect()
    });
    let mut ty = |ty| import_type(&mut arena, from, ty, &mut memo);
    let let_hidden = body
        .let_hidden
        .iter()
        .map(|&(p, t, copy, linear)| (p, ty(t), copy, linear))
        .collect();
    let prop_types = sorted(&body.prop_types)
        .into_iter()
        .map(|(&index, types)| Some((node(index)?, types.iter().copied().map(&mut ty).collect())))
        .collect::<Option<_>>()?;
    let locals = sorted(&body.locals)
        .into_iter()
        .map(|(&index, value)| {
            Some((
                node(index)?,
                BodyLocal {
                    ty: ty(value.ty),
                    ..*value
                },
            ))
        })
        .collect::<Option<_>>()?;
    let chains = sorted(&body.chains)
        .into_iter()
        .map(|(&index, steps)| Some((node(index)?, steps.iter().map(|&(_, t)| ty(t)).collect())))
        .collect::<Option<_>>()?;
    let calls: Vec<EncodedCall> = sorted(&body.calls)
        .into_iter()
        .flat_map(|(index, last)| {
            let earlier = body.chains.get(index).into_iter().flatten();
            (earlier.map(|(call, _)| call))
                .chain([last])
                .map(move |call| (index, call))
        })
        .map(|(&index, call)| {
            if !call.callback_inputs.is_empty() {
                return None;
            }
            let impls = match &call.impls {
                Some(impls) => Some(
                    impls
                        .iter()
                        .map(|c| c.map_types(&mut |t| Some(ty(t))))
                        .collect::<Option<Vec<_>>>()?,
                ),
                None => None,
            };
            Some((
                node(index)?,
                call.function,
                call.arguments.iter().copied().map(&mut ty).collect(),
                impls,
                call.contract.iter().copied().map(&mut ty).collect(),
                call.output_names
                    .iter()
                    .map(|&(i, n)| Some((i, node(n)?)))
                    .collect::<Option<_>>()?,
                call.agreements
                    .iter()
                    .map(|&(j, i, n)| Some((j, i, node(n)?)))
                    .collect::<Option<_>>()?,
            ))
        })
        .collect::<Option<_>>()?;
    let start = decl.span().start;
    let call_input_indices = sorted(&body.call_input_indices)
        .into_iter()
        .map(|(&index, inputs)| Some((node(index)?, inputs.clone())))
        .collect::<Option<_>>()?;
    let passed_names = body
        .passed_names
        .iter()
        .map(|p| {
            Some(crate::check::PassedName {
                form: node(p.form)?,
                call: node(p.call)?,
                position: p.position,
                token: node(p.token)?,
            })
        })
        .collect::<Option<_>>()?;
    let builtins = sorted(&body.builtins)
        .into_iter()
        .map(|(&call, &(op, arg))| Some((node(call)?, (op, node(arg)?))))
        .collect::<Option<_>>()?;
    let summaries = checked
        .locals
        .iter()
        .map(|(span, name, ty)| {
            Some((
                Span::new(span.start.checked_sub(start)?, span.end.checked_sub(start)?),
                name.clone(),
                ty.clone(),
            ))
        })
        .collect::<Option<_>>()?;
    let naming = std::cell::RefCell::new(Naming::default());
    let item = |id: ItemId| {
        naming
            .borrow_mut()
            .name(identities.item(world, id))
            .map(ItemId)
    };
    let mut fn_name = |id: FnId| {
        let f = sigs.fns.get(id.0 as usize)?;
        naming
            .borrow_mut()
            .name(
                sigs.generated_fn(id)
                    .or_else(|| identities.of(f.file, f.node)),
            )
            .map(FnId)
    };
    let impl_name = |id: ImplId| {
        let d = sigs.impls.get(id.0 as usize)?;
        naming
            .borrow_mut()
            .name(
                sigs.generated_impl(id)
                    .or_else(|| identities.of(d.file, d.node)),
            )
            .map(ImplId)
    };
    arena.map_items(
        node,
        &mut |id, token| {
            if let Some(token) = token {
                *token = token.checked_sub(world.items.get(id.0 as usize)?.node)?;
            }
            item(id)
        },
        &mut fn_name,
    )?;
    for c in &mut constructions {
        c.relocate_names(item, impl_name)?;
    }
    let calls: Vec<EncodedCall> = calls
        .into_iter()
        .map(
            |(node, function, arguments, impls, contract, output_names, agreements)| {
                let impls = match impls {
                    Some(impls) => Some(
                        impls
                            .iter()
                            .map(|c| c.map_names(&mut |id| item(id), &mut |id| impl_name(id)))
                            .collect::<Option<Vec<_>>>()?,
                    ),
                    None => None,
                };
                Some((
                    node,
                    fn_name(function)?,
                    arguments,
                    impls,
                    contract,
                    output_names,
                    agreements,
                ))
            },
        )
        .collect::<Option<_>>()?;
    let strategy_names = sorted(&body.names)
        .into_iter()
        .map(|(&index, &f)| Some((node(index)?, fn_name(f)?)))
        .collect::<Option<_>>()?;
    let scopes: Vec<(u32, ScopeEntry)> = scopes
        .into_iter()
        .map(|(node, mut entry)| {
            for found in [&mut entry.evidence, &mut entry.period] {
                if let Some(e) = found.take() {
                    *found = Some(e.map_names(&mut |id| item(id), &mut |id| impl_name(id))?);
                }
            }
            Some((node, entry))
        })
        .collect::<Option<_>>()?;
    let implementations = body
        .implementations
        .iter()
        .map(|&id| impl_name(id))
        .collect::<Option<_>>()?;
    let exposure = checked
        .exposure
        .iter()
        .map(|u| u.relocate(item, fn_name, node))
        .collect::<Option<_>>()?;
    postcard::to_allocvec(&CheckedBody {
        exposure,
        names: naming.into_inner().table,
        arena,
        exprs,
        source_projections,
        pats,
        scopes,
        locals,
        calls,
        chains,
        implementations,
        call_input_indices,
        passed_names,
        builtins,
        strategy_names,
        props,
        to_nat,
        models,
        to_int,
        handles,
        prop_types,
        unwritten,
        opened,
        hidden,
        let_hidden,
        constructions,
        summaries,
        warnings: checked
            .diags
            .iter()
            .map(|(_, d)| shift(d, -i64::from(start)))
            .collect::<Option<_>>()?,
        logical,
    })
    .ok()
}

pub(crate) fn decode_body(
    sigs: &Sigs,
    world: &World,
    identities: &Identities,
    current: &crate::keys::Current<'_>,
    signature: &crate::FnSig,
    decl: Node<'_>,
    portable: CheckedBody,
) -> Option<FnResult> {
    let file = signature.file;
    let CheckedBody {
        exposure,
        names,
        mut arena,
        exprs,
        source_projections,
        pats,
        scopes,
        locals,
        calls,
        chains,
        call_input_indices,
        passed_names,
        builtins,
        strategy_names,
        props,
        to_nat,
        models,
        to_int,
        handles,
        prop_types,
        unwritten,
        opened,
        hidden,
        let_hidden,
        constructions,
        summaries,
        implementations,
        warnings,
        logical,
    } = portable;
    if !arena.standalone() {
        return None;
    }
    // every name must still be declared, as the same kind of declaration
    let place = |k: u32| identities.locate(names.get(k as usize)?);
    let item = |id: ItemId| identities.item_of(names.get(id.0 as usize)?);
    let mut fn_of = |id: FnId| {
        sigs.generated_function_at(names.get(id.0 as usize)?)
            .or_else(|| current.function_at(place(id.0)?))
    };
    let impl_of = |id: ImplId| {
        sigs.generated_impl_at(names.get(id.0 as usize)?)
            .or_else(|| current.impl_at(place(id.0)?))
    };
    let node = |relative| {
        decl.index()
            .checked_add(relative)
            .filter(|&index| index < decl.end_index())
    };
    arena.map_items(
        node,
        &mut |id, token| {
            let current = item(id)?;
            if let Some(token) = token {
                *token = token.checked_add(world.items[current.0 as usize].node)?;
            }
            Some(current)
        },
        &mut fn_of,
    )?;
    let implementations = implementations
        .into_iter()
        .map(impl_of)
        .collect::<Option<Vec<_>>>()?;
    let from = View {
        global: &arena,
        local: &arena,
    };
    let mut into = Types::new(&sigs.interner);
    let mut memo = FastMap::default();
    let mut ty = |value| {
        arena
            .contains(value)
            .then(|| import_type(&mut into, from, value, &mut memo))
    };
    let exprs = exprs
        .into_iter()
        .map(|(index, value)| Some((node(index)?, ty(value)?)))
        .collect::<Option<_>>()?;
    let source_projections = source_projections
        .into_iter()
        .map(|(index, value)| Some((node(index)?, ty(value)?)))
        .collect::<Option<_>>()?;
    let props = props.into_iter().map(node).collect::<Option<Vec<_>>>()?;
    let to_nat = to_nat.into_iter().map(node).collect::<Option<Vec<_>>>()?;
    let models = models.into_iter().map(node).collect::<Option<Vec<_>>>()?;
    let to_int = to_int.into_iter().map(node).collect::<Option<Vec<_>>>()?;
    let handles = handles.into_iter().map(node).collect::<Option<Vec<_>>>()?;
    let unwritten = unwritten
        .into_iter()
        .map(node)
        .collect::<Option<Vec<_>>>()?;
    let constructions = constructions
        .into_iter()
        .map(|mut c| {
            c.relocate_names(item, impl_of)?;
            c.relocate_types(node, &mut ty)
        })
        .collect::<Option<Vec<_>>>()?;
    let opened = opened
        .into_iter()
        .map(|o| {
            Some(crate::check::BodyOpened {
                pattern: node(o.pattern)?,
                any: ty(o.any)?,
                ..o
            })
        })
        .collect::<Option<Vec<_>>>()?;
    let prop_types = prop_types
        .into_iter()
        .map(|(index, types)| {
            Some((
                node(index)?,
                types.into_iter().map(&mut ty).collect::<Option<_>>()?,
            ))
        })
        .collect::<Option<_>>()?;
    let let_hidden = let_hidden
        .into_iter()
        .map(|(p, t, copy, linear)| Some((p, ty(t)?, copy, linear)))
        .collect::<Option<Vec<_>>>()?;
    let pats = pats
        .into_iter()
        .map(|(index, value)| Some((node(index)?, ty(value)?)))
        .collect::<Option<_>>()?;
    let scopes = scopes
        .into_iter()
        .map(|(index, entry)| {
            let mut entry: ScopeEntry = entry;
            for found in [&mut entry.evidence, &mut entry.period] {
                if let Some(e) = found.take() {
                    *found = Some(e.map_names(&mut |id| item(id), &mut |id| impl_of(id))?);
                }
            }
            entry.at = node(entry.at)?;
            Some((node(index)?, entry.map_types(&mut ty)?))
        })
        .collect::<Option<_>>()?;
    let locals = locals
        .into_iter()
        .map(|(index, value)| {
            Some((
                node(index)?,
                BodyLocal {
                    ty: ty(value.ty)?,
                    ..value
                },
            ))
        })
        .collect::<Option<_>>()?;
    let calls: Vec<(u32, BodyCall)> = calls
        .into_iter()
        .map(
            |(index, function, arguments, impls, contract, output_names, agreements)| {
                let function = fn_of(function)?;
                let impls = match impls {
                    Some(impls) => Some(
                        impls
                            .iter()
                            .map(|c| c.map_names(&mut |id| item(id), &mut |id| impl_of(id)))
                            .collect::<Option<Vec<_>>>()?,
                    ),
                    None => None,
                };
                let arguments = arguments.into_iter().map(&mut ty).collect::<Option<_>>()?;
                let impls = match impls {
                    Some(impls) => Some(
                        impls
                            .iter()
                            .map(|c| c.map_types(&mut ty))
                            .collect::<Option<Vec<_>>>()?,
                    ),
                    None => None,
                };
                Some((
                    node(index)?,
                    BodyCall {
                        // Only unexpanded literals have provisional context.
                        callback_inputs: vec![],
                        function,
                        arguments,
                        contract: contract.into_iter().map(&mut ty).collect::<Option<_>>()?,
                        output_names: output_names
                            .into_iter()
                            .map(|(i, n)| Some((i, node(n)?)))
                            .collect::<Option<_>>()?,
                        impls,
                        agreements: agreements
                            .into_iter()
                            .map(|(j, i, n)| Some((j, i, node(n)?)))
                            .collect::<Option<_>>()?,
                    },
                ))
            },
        )
        .collect::<Option<_>>()?;
    let start = decl.span().start;
    let call_input_indices = call_input_indices
        .into_iter()
        .map(|(index, inputs)| Some((node(index)?, inputs)))
        .collect::<Option<_>>()?;
    let passed_names = passed_names
        .into_iter()
        .map(|p| {
            Some(crate::check::PassedName {
                form: node(p.form)?,
                call: node(p.call)?,
                position: p.position,
                token: node(p.token)?,
            })
        })
        .collect::<Option<_>>()?;
    let builtins = builtins
        .into_iter()
        .map(|(call, (op, arg))| Some((node(call)?, (op, node(arg)?))))
        .collect::<Option<_>>()?;
    let strategy_names = strategy_names
        .into_iter()
        .map(|(index, f)| Some((node(index)?, fn_of(f)?)))
        .collect::<Option<_>>()?;
    let summaries = summaries
        .into_iter()
        .map(|(span, name, ty)| {
            let span = Span::new(start.checked_add(span.start)?, start.checked_add(span.end)?);
            (span.end <= decl.span().end).then_some((span, name, ty))
        })
        .collect::<Option<_>>()?;
    let dispatch = if !sigs.declaring_methods.is_empty() || !sigs.declaring_helpers().is_empty() {
        crate::declaring_calls::Dispatch::collect(
            sigs,
            signature,
            calls
                .iter()
                .map(|(n, c)| (*n, c.function, c.impls.as_deref())),
        )
    } else {
        Default::default()
    };
    let between = chains
        .into_iter()
        .map(|(index, types)| {
            let types = types.into_iter().map(&mut ty).collect::<Option<_>>()?;
            Some((node(index)?, types))
        })
        .collect::<Option<_>>()?;
    let generated_read = crate::declaring_calls::first_read(
        world,
        sigs,
        signature,
        &into,
        calls
            .iter()
            .map(|(node, c)| (*node, c.function, c.arguments.first().copied())),
    )
    .or_else(|| {
        crate::declaring_calls::evidence_read(world, sigs, signature, &implementations, &dispatch)
    });
    let producer = decl
        .child(proverb_syntax::Kind::Block)
        .and_then(|block| sigs.method_dependency(signature, block));
    let callees = calls
        .iter()
        .map(|(node, c)| (*node, c.function))
        .chain(producer)
        .collect();
    let (calls, chains) = crate::check::separate_chains(calls, between);
    let body = Some(Body {
        local: into.into_local(),
        exprs,
        source_projections,
        pats,
        scopes,
        locals,
        calls,
        chains,
        implementations,
        call_input_indices,
        passed_names,
        builtins,
        names: strategy_names,
        props,
        to_nat,
        models,
        to_int,
        handles,
        prop_types,
        unwritten,
        let_hidden,
        opened,
        constructions,
    });
    let (body, logical) = if logical { (None, body) } else { (body, None) };
    let exposure = exposure
        .iter()
        .map(|u| u.relocate(item, fn_of, node))
        .collect::<Option<_>>()?;
    let hidden = hidden.map(|types| crate::check::HiddenTypes::new(from, &types));
    Some(FnResult {
        exposure,
        callees,
        generated_read,
        dispatch,
        hidden,
        body,
        locals: summaries,
        diags: warnings
            .iter()
            .map(|d| Some((file, shift(d, i64::from(start))?)))
            .collect::<Option<_>>()?,
        logical,
    })
}

/// The portable payload, retained at collection or decoded on a disk hit,
/// before class checks and before merging.
/// Keep only the mappings used by this file, never a past world's index.
pub(crate) struct DecodedShard {
    archive: Identity,
    content: Revision,
    keys: Vec<crate::keys::Key>,
    revision: Revision,
    numbers: Vec<(bool, Identity, u32)>,
    sigs: Sigs,
}

fn number(ids: &Identities, file: bool, identity: &Identity) -> Option<u32> {
    if file {
        ids.file_of(identity).map(|id| id.0)
    } else {
        ids.item_of(identity).map(|id| id.0)
    }
}

impl DecodedShard {
    fn valid(&self, shard: &Shard<'_>) -> bool {
        self.archive == shard.archive
            && self.content == shard.content
            && shard.current.list(&self.keys) == Some(self.revision)
            && self.numbers.iter().all(|&(file, identity, old)| {
                number(&shard.identities, file, &identity) == Some(old)
            })
    }
}

/// The signatures of one file, filed by its text and the keys of what
/// collecting them read (RFC 0056). Items and files in the stored
/// signatures are written by identity.
pub(crate) struct Shard<'a> {
    current: &'a crate::keys::Current<'a>,
    identities: std::sync::Arc<Identities>,
    file: FileId,
    content: Revision,
    archive: Identity,
}

const STAGE: &str = "module-signatures";

impl<'a> Shard<'a> {
    pub(crate) fn new(current: &'a crate::keys::Current<'a>, file: FileId) -> Self {
        let identities = current.shared_identities();
        Self {
            current,
            archive: identities.file(file),
            identities,
            file,
            content: current.signature_content(file),
        }
    }

    pub(crate) fn lookup(
        &self,
        cache: &dyn SourceCache,
    ) -> Option<(Sigs, Option<std::sync::Arc<DecodedShard>>)> {
        let resident = cache.resident();
        if let Some(old) = resident.and_then(|r| r.signatures.get(&self.file))
            && old.valid(self)
        {
            return Some((old.sigs.clone(), Some(old.clone())));
        }
        let lists = cache
            .read(STAGE, self.archive, self.archive, lists_at(self.content))
            .and_then(|wire| crate::keys::decode_lists(&wire))?;
        lists.iter().find_map(|list| {
            let revision = self.current.list(list)?;
            let wire = cache.read(
                STAGE,
                self.archive,
                self.archive,
                entry_at(self.content, revision),
            )?;
            let (sigs, table) = self.decode(&wire)?;
            let saved = resident.and_then(|_| {
                let numbers = table
                    .into_iter()
                    .map(|(file, key)| Some((file, key, number(&self.identities, file, &key)?)))
                    .collect::<Option<Vec<_>>>()?;
                Some(std::sync::Arc::new(DecodedShard {
                    archive: self.archive,
                    content: self.content,
                    keys: list.clone(),
                    revision,
                    numbers,
                    sigs: sigs.clone(),
                }))
            });
            Some((sigs, saved))
        })
    }

    pub(crate) fn store(
        &self,
        cache: &dyn SourceCache,
        sigs: &Sigs,
        deps: &[crate::record::Dep],
    ) -> Option<std::sync::Arc<DecodedShard>> {
        let keys = self.current.file_keys(deps, self.file)?;
        let revision = self.current.list(&keys)?;
        let (wire, writer) = self.encode_with_ids(sigs)?;
        // Only live targets retain a local copy. Use the exact file and
        // item numbers observed by serialization, before any remapping.
        let saved = cache.resident().map(|_| {
            let numbers = writer
                .index
                .into_iter()
                .map(|((file, key), (_, id))| (file, key, id))
                .collect();
            std::sync::Arc::new(DecodedShard {
                archive: self.archive,
                content: self.content,
                keys: keys.clone(),
                revision,
                numbers,
                sigs: sigs.for_replay(),
            })
        });
        let mut lists = cache
            .read(STAGE, self.archive, self.archive, lists_at(self.content))
            .and_then(|wire| crate::keys::decode_lists(&wire))
            .unwrap_or_default();
        if !lists.contains(&keys) {
            lists.push(keys);
            if let Some(bytes) = crate::keys::encode_lists(&lists) {
                cache.write(
                    STAGE,
                    self.archive,
                    self.archive,
                    lists_at(self.content),
                    bytes,
                );
            }
        }
        cache.write(
            STAGE,
            self.archive,
            self.archive,
            entry_at(self.content, revision),
            wire,
        );
        saved
    }

    pub(crate) fn encode(&self, sigs: &Sigs) -> Option<Vec<u8>> {
        Some(self.encode_with_ids(sigs)?.0)
    }

    fn encode_with_ids(&self, sigs: &Sigs) -> Option<(Vec<u8>, IdWriter)> {
        let writer = IdWriter {
            identities: self.identities.clone(),
            table: Vec::new(),
            index: FastMap::default(),
        };
        let (payload, writer) =
            proverb_resolve::package::codec::with(writer, || postcard::to_allocvec(sigs).ok());
        let wire = postcard::to_allocvec(&(&writer.table, payload?)).ok()?;
        Some((wire, writer))
    }

    fn decode(&self, wire: &[u8]) -> Option<(Sigs, Vec<(bool, Identity)>)> {
        // Postcard encodes a byte slice and a Vec<u8> identically. Borrow
        // the inner message while remapping its file and item identities.
        let (table, payload): (Vec<(bool, Identity)>, &[u8]) = postcard::from_bytes(wire).ok()?;
        let reader = IdReader {
            identities: self.identities.clone(),
            table,
        };
        let (sigs, reader) =
            proverb_resolve::package::codec::with(reader, || postcard::from_bytes(payload).ok());
        Some((sigs?, reader.table))
    }
}

/// Writes each file and item as an index into a table of identities.
struct IdWriter {
    identities: std::sync::Arc<Identities>,
    table: Vec<(bool, Identity)>,
    // Portable slot and the number used in this revision.
    index: FastMap<(bool, Identity), (u32, u32)>,
}

impl IdWriter {
    fn add(&mut self, entry: (bool, Identity), id: u32) -> Option<u32> {
        let next = self.table.len() as u32;
        let (slot, first) = *self.index.entry(entry).or_insert_with(|| {
            self.table.push(entry);
            (next, id)
        });
        // An ambiguous mapping cannot be replayed by identity.
        (first == id).then_some(slot)
    }
}

impl proverb_resolve::package::codec::Codec for IdWriter {
    fn into_any(self: Box<Self>) -> Box<dyn std::any::Any> {
        self
    }
    fn write_file(&mut self, file: FileId) -> Option<u32> {
        let identity = self.identities.file(file);
        self.add((true, identity), file.0)
    }
    fn write_item(&mut self, item: ItemId) -> Option<u32> {
        let identity = self.identities.item_identity(item)?;
        self.add((false, identity), item.0)
    }
    fn read_file(&mut self, _: u32) -> Option<FileId> {
        None
    }
    fn read_item(&mut self, _: u32) -> Option<ItemId> {
        None
    }
}

/// Reads each file and item from its identity in the stored table.
struct IdReader {
    identities: std::sync::Arc<Identities>,
    table: Vec<(bool, Identity)>,
}

impl proverb_resolve::package::codec::Codec for IdReader {
    fn into_any(self: Box<Self>) -> Box<dyn std::any::Any> {
        self
    }
    fn write_file(&mut self, _: FileId) -> Option<u32> {
        None
    }
    fn write_item(&mut self, _: ItemId) -> Option<u32> {
        None
    }
    fn read_file(&mut self, index: u32) -> Option<FileId> {
        match self.table.get(index as usize)? {
            (true, identity) => self.identities.file_of(identity),
            _ => None,
        }
    }
    fn read_item(&mut self, index: u32) -> Option<ItemId> {
        match self.table.get(index as usize)? {
            (false, identity) => self.identities.item_of(identity),
            _ => None,
        }
    }
}

#[test]
fn revision_hash_matches_blake3_across_block_boundaries() {
    let block = Hasher::BLOCK;
    let input: Vec<_> = (0..5 * block).map(|i| (i % 251) as u8).collect();
    for len in [0, 1, 256, 1024, block - 1, block, block + 1, input.len()] {
        let bytes = &input[..len];
        let expected = blake3::hash(bytes);
        for width in [1, 13, block - 1, block, block + 1, input.len()] {
            let mut hash = Hasher::new();
            for part in bytes.chunks(width) {
                hash.update(part);
            }
            assert_eq!(hash.finalize(), expected, "len={len}, width={width}");
        }
    }
}

#[test]
fn ordered_header_bindings_match_independent_ranges() {
    let uses = [0, 3, 3, 4, 7, 8, 12, 12, 18].map(|at| Use {
        at,
        def: Def::Member,
    });
    let mut outer = HeaderUses(&uses);
    // Omit a block with local functions, then resume at the next header.
    for (start, end) in [(0, 1), (1, 2), (3, 4), (12, 13), (14, 15), (18, 19)] {
        let actual = outer.take(start, end);
        let expected = uses_in(&uses, start, end);
        assert_eq!(actual.len(), expected.len());
        assert_eq!(actual.as_ptr(), expected.as_ptr());
    }
    let mut local = HeaderUses(uses_in(&uses, 4, 12));
    assert_eq!(local.take(7, 8)[0].at, 7);
    assert_eq!(local.take(8, 9)[0].at, 8);
    assert!(local.take(12, 13).is_empty());
}

#[test]
fn portable_slots_require_unambiguous_numbers_within_each_namespace() {
    let mut writer = IdWriter {
        identities: Default::default(),
        table: Vec::new(),
        index: FastMap::default(),
    };
    let key = [7; 32];
    assert_eq!(writer.add((true, key), 5), Some(0));
    assert_eq!(writer.add((true, key), 5), Some(0));
    assert_eq!(writer.add((false, key), 12), Some(1));
    assert_eq!(writer.add((true, key), 8), None);
    assert_eq!(writer.add((false, key), 13), None);
    assert_eq!(writer.table, [(true, key), (false, key)]);
}

#[test]
fn signature_payload_borrows_the_existing_postcard_encoding() {
    let table = vec![(true, [1u8; 32]), (false, [2u8; 32])];
    let payload = (0..=255u8).collect::<Vec<_>>();
    let wire = postcard::to_allocvec(&(&table, &payload)).unwrap();
    let (names, decoded): (Vec<(bool, Identity)>, &[u8]) = postcard::from_bytes(&wire).unwrap();
    assert_eq!(names, table);
    assert_eq!(decoded, payload);
    assert!(wire.as_ptr_range().contains(&decoded.as_ptr()));
}

#[test]
fn hints_match_questions_and_answers_only_while_resident() {
    use std::sync::Arc;
    let candidate = |content, key, answer| {
        Arc::new(Candidate {
            archive: [1; 32],
            slot: [2; 32],
            content: [content; 32],
            keys: vec![crate::keys::Key::ImplsOfTrait([key; 32])],
            revision: [answer; 32],
            wire: Arc::new(Payload::new(vec![], false)),
        })
    };
    let hint = |c: &Arc<Candidate>| BodyInputs(Arc::downgrade(c));
    let original = candidate(1, 3, 4);
    let edited = candidate(2, 3, 4);
    let old = hint(&original);
    assert!(old.matches(&hint(&edited)));
    assert!(!old.matches(&hint(&candidate(2, 5, 4))));
    assert!(!old.matches(&hint(&candidate(2, 3, 5))));
    drop(original);
    assert!(!old.matches(&hint(&edited)));
}

#[test]
fn library_hash_requires_the_exact_source_revision() {
    use proverb_syntax::SourceText;
    let original = SourceText::from("fn f() {}");
    let cache = LibrarySources(vec![(original.clone(), Default::default())]);
    let mut generated = original.clone();
    generated.append_generated("fn generated() {}");
    let replacement = SourceText::from("fn g() {}");
    for _ in 0..2 {
        assert_eq!(cache.digest(0, &generated), None);
        assert_eq!(cache.digest(0, &replacement), None);
        assert_eq!(cache.digest(1, &original), None);
        assert_eq!(
            cache.digest(0, &original.clone()),
            Some(*blake3::hash(original.as_bytes()).as_bytes())
        );
    }
}
