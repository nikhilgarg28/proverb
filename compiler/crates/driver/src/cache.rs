//! Local, versioned build artifacts. Failed computations leave no receipt.
use crate::build::Scratch;
use crate::build_options::Options;
use crate::manifest::{Resolution, Selected};
use crate::timings::Timings;
use proverb_core::check_memo::CheckMemo;
use proverb_resolve::CrateEdges;
use proverb_syntax::{Parsed, configuration::Atom, parse_module};
use proverb_types::replay::{SourceCache, SourceKey};
use serde::{Serialize, de::DeserializeOwned};
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

type Digest = [u8; 32];
const CORE_RECEIPT_SCHEMA: u8 = 1;
type ArchiveCell = Arc<OnceLock<Mutex<SourceArchive>>>;
type ArchiveKey = (&'static str, ArchiveModule);

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
pub enum ArchiveModule {
    Stable(Digest),
    Local(usize),
}

pub struct TargetCache {
    directory: PathBuf,
    context: Digest,
    graph_context: Digest,
    checker_context: Digest,
    checker_directory: PathBuf,
    frontend_context: Digest,
    frontend_directory: PathBuf,
    typed_directory: PathBuf,
    lowered_directory: PathBuf,
    native_directory: PathBuf,
    native_context: Digest,
    linker_directory: PathBuf,
    module_ids: Vec<Digest>,
    source: Mutex<BTreeMap<ArchiveKey, ArchiveCell>>,
}

fn compiler() -> Option<Digest> {
    proverb_build_identity::current().map(|hash| *hash.as_bytes())
}

pub fn encode(hash: &mut blake3::Hasher, data: &impl Serialize) {
    serde_json::to_writer(hash, data).expect("cache input can be serialized");
}

fn selected_unit(hash: &mut blake3::Hasher, unit: &Selected) {
    // Use encoded path bytes to preserve all supported local path names.
    encode(
        hash,
        &(
            unit.manifest.as_os_str().as_encoded_bytes(),
            unit.root.as_os_str().as_encoded_bytes(),
            &unit.name,
            unit.library,
            unit.test_build,
        ),
    );
    for atoms in [&unit.configuration.declared, &unit.configuration.enabled] {
        encode(hash, &atoms.len());
        for atom in atoms {
            match atom {
                Atom::Flag(flag) => encode(hash, &(flag,)),
                Atom::Value(key, value) => encode(hash, &(key, value)),
            }
        }
    }
}

pub fn parse(root: &Path, source: &str) -> (Parsed, bool) {
    let stage = proverb_syntax::CACHE_REVISION
        .and_then(|hex| blake3::Hash::from_hex(hex).ok())
        .map(|hash| *hash.as_bytes())
        .or_else(compiler);
    let Some(stage) = stage else {
        return (parse_module(source), false);
    };
    // Parsing has no path, target or cfg input. The selected configuration
    // and diagnostic paths are attached after decoding this source tree.
    let mut hash = blake3::Hasher::new_keyed(&stage);
    hash.update(source.as_bytes());
    let digest = hash.finalize();
    let path = root.join("parsed-v2").join(digest.to_hex().as_str());
    if let Some(stored) = read(&path)
        && let Some((key, tree)) = stored.split_at_checked(32)
        && key == digest.as_bytes()
        && let Some(parsed) = Parsed::decode_clean(source, tree)
    {
        return (parsed, true);
    }
    let parsed = parse_module(source);
    if let Some(tree) = parsed.encode_clean() {
        let mut bytes = Vec::with_capacity(32 + tree.len());
        bytes.extend_from_slice(digest.as_bytes());
        bytes.extend(tree);
        write(&path, &bytes);
    }
    (parsed, false)
}

impl TargetCache {
    pub fn linked_modules(&self) -> &Path {
        &self.linker_directory
    }

    /// The standalone linker publishes the audited generation before returning.
    /// Test runner receipts reference that image. A missing or evicted image
    /// is a cache miss even when the driver's receipt is still present.
    pub fn linked_generation(&self, digest: &blake3::Hash) -> PathBuf {
        self.linked_modules().join(format!("generation-{digest}"))
    }

    pub fn check_memo(&self, stage: &str, revision: Option<Digest>) -> CheckMemo {
        let load = |key| {
            let blob = self.read_keyed_bytes(stage, key)?;
            let (&version, payload) = blob.split_first()?;
            if version != CORE_RECEIPT_SCHEMA {
                return None;
            }
            let (receipts, trailing) = postcard::take_from_bytes(payload).ok()?;
            trailing.is_empty().then_some(receipts)
        };
        let prior = revision.and_then(load).or_else(|| {
            let key = read(&self.checker_directory.join(stage))?.try_into().ok()?;
            if Some(key) == revision {
                return None;
            }
            load(key)
        });
        CheckMemo::new(self.checker_context, prior.unwrap_or_default())
    }

    pub fn save_check_memo(&self, stage: &str, revision: Option<Digest>, memo: CheckMemo) {
        if memo.checked != 0 {
            let receipts = memo.receipts();
            if let Ok(bytes) = postcard::to_allocvec(&(CORE_RECEIPT_SCHEMA, receipts)) {
                let key = revision.unwrap_or_else(|| *blake3::hash(&bytes).as_bytes());
                self.write_keyed_bytes(stage, key, &bytes);
                write(&self.checker_directory.join(stage), &key);
            }
        }
    }

    pub fn new(
        resolution: &Resolution,
        units: &[&Selected],
        edges: &[CrateEdges],
        options: &Options,
    ) -> Option<Self> {
        let mut hash = blake3::Hasher::new();
        let tool = compiler()?;
        encode(
            &mut hash,
            &(options.target, options.test_build, options.needs_entry()),
        );
        let mut archives = hash.clone();
        selected_unit(&mut archives, units.first()?);
        encode(&mut hash, &units.len());
        for (unit, edges) in units.iter().zip(edges) {
            selected_unit(&mut hash, unit);
            encode(&mut hash, &(edges.library, edges.aliases.len()));
            for (alias, (id, public)) in &edges.aliases {
                encode(&mut hash, &(alias, id.0, public));
            }
        }
        let graph_context = *hash.finalize().as_bytes();
        let mut checker = hash.clone();
        let namespace = |kind: &str, revision: Option<&str>, context: &blake3::Hasher| {
            let mut stage = context.clone();
            stage.update(revision.map(str::as_bytes).unwrap_or(&tool));
            let context = stage.finalize();
            let directory = resolution
                .cache_root
                .join(kind)
                .join(context.to_hex().as_str());
            (directory, *context.as_bytes())
        };
        let (frontend_directory, frontend_context) = namespace(
            "frontend-v1",
            option_env!("PROVERB_FRONTEND_REVISION"),
            &hash,
        );
        let (typed_directory, _) =
            namespace("typed-v1", option_env!("PROVERB_TYPED_REVISION"), &archives);
        let (lowered_directory, _) = namespace(
            "lowered-v1",
            option_env!("PROVERB_LOWERED_REVISION"),
            &archives,
        );
        let (native_directory, native_context) =
            namespace("native-v1", option_env!("PROVERB_NATIVE_REVISION"), &hash);
        // The linker validates the object digests and its own revision. Keep
        // predecessor images available across driver and dependency changes.
        let linker_directory = resolution
            .cache_root
            .join("linked-v1")
            .join(archives.finalize().to_hex().as_str());
        hash.update(&tool);
        if let Some(revision) = proverb_core::check_memo::CACHE_REVISION {
            checker.update(revision.as_bytes());
            // Include the driver's receipt codec and replay boundary.
            checker.update(include_bytes!("cache.rs"));
        } else {
            checker.update(&tool);
        }
        let checker_context = *checker.finalize().as_bytes();
        let checker_directory = resolution
            .cache_root
            .join("checked-v1")
            .join(blake3::Hash::from(checker_context).to_hex().as_str());
        let context = *hash.finalize().as_bytes();
        let directory = resolution
            .cache_root
            .join("v1")
            .join(blake3::Hash::from(context).to_hex().as_str());
        Some(Self {
            directory,
            context,
            graph_context,
            checker_directory,
            checker_context,
            frontend_directory,
            typed_directory,
            lowered_directory,
            native_directory,
            native_context,
            linker_directory,
            frontend_context,
            module_ids: Vec::new(),
            source: Mutex::default(),
        })
    }

    pub fn checked<'a>(
        &self,
        program: &'a proverb_core::Program,
        revision: Option<Digest>,
        threads: usize,
        timings: &mut Timings,
    ) -> Result<proverb_erase::Checked<'a>, proverb_erase::Error> {
        let mut memo = timings.measure("core-receipt-read", || {
            self.check_memo("core-check", revision)
        });
        let result = timings.measure("core-admission", || {
            proverb_erase::Checked::with_memo(program, threads, &mut memo)
        });
        timings.reuse("core-check", memo.reused, memo.checked);
        if result.is_ok() {
            timings.measure("core-receipt-write", || {
                self.save_check_memo("core-check", revision, memo)
            });
        }
        result
    }

    fn state_store(&self, stage: &str) -> (&Path, &Digest) {
        match stage {
            "frontend-msgpack-v1" | "test-discovery" => {
                (&self.frontend_directory, &self.frontend_context)
            }
            "core-check" | "source-core-check" => (&self.checker_directory, &self.checker_context),
            "dev-executable-objects-v1" => (&self.native_directory, &self.native_context),
            _ => (&self.directory, &self.context),
        }
    }

    fn state_key(&self, stage: &str, input: Digest) -> Digest {
        let mut hash = blake3::Hasher::new_keyed(self.state_store(stage).1);
        hash.update(&input);
        hash.update(stage.as_bytes());
        *hash.finalize().as_bytes()
    }

    fn input_record(&self, stage: &str, key: Digest) -> PathBuf {
        self.state_store(stage)
            .0
            .join("states")
            .join(stage)
            .join(blake3::Hash::from(key).to_hex().as_str())
    }

    fn blob(&self, stage: &str, digest: &blake3::Hash) -> PathBuf {
        self.state_store(stage)
            .0
            .join("blobs")
            .join(digest.to_hex().as_str())
    }

    pub fn read_frontend<T: DeserializeOwned>(&self, key: Digest) -> Option<T> {
        let bytes = self.read_keyed_bytes("frontend-msgpack-v1", key)?;
        let cursor = std::io::Cursor::new(&bytes);
        let mut decoder = rmp_serde::Deserializer::new(cursor);
        let value = serde::Deserialize::deserialize(&mut decoder).ok()?;
        (decoder.position() == bytes.len() as u64).then_some(value)
    }

    pub fn write_frontend(&self, key: Digest, value: &impl Serialize) {
        if let Ok(bytes) = rmp_serde::to_vec_named(value) {
            self.write_keyed_bytes("frontend-msgpack-v1", key, &bytes);
        }
    }

    pub fn read_keyed<T: DeserializeOwned>(&self, stage: &str, key: Digest) -> Option<T> {
        serde_json::from_slice(&self.read_keyed_bytes(stage, key)?).ok()
    }

    fn read_keyed_bytes(&self, stage: &str, key: Digest) -> Option<Vec<u8>> {
        let key = self.state_key(stage, key);
        let digest = read_mapping(&self.input_record(stage, key), &key)?;
        let bytes = fs::read(self.blob(stage, &digest)).ok()?;
        if blake3::hash(&bytes) != digest {
            return None;
        }
        Some(bytes)
    }

    pub fn write_keyed(&self, stage: &str, key: Digest, value: &impl Serialize) {
        if let Ok(bytes) = serde_json::to_vec(value) {
            self.write_keyed_bytes(stage, key, &bytes);
        }
    }

    fn write_keyed_bytes(&self, stage: &str, key: Digest, bytes: &[u8]) {
        let digest = blake3::hash(bytes);
        let path = self.blob(stage, &digest);
        if publish_blob(&path, bytes) {
            let key = self.state_key(stage, key);
            write_mapping(&self.input_record(stage, key), &key, &digest);
        }
    }

    pub fn object(&self, key: blake3::Hash) -> PathBuf {
        self.native_directory.join(format!("{}.o", key.to_hex()))
    }

    /// Module objects are consumed by external linkers. Their content-addressed
    /// files contain just object bytes, while a checked receipt maps the build key.
    fn raw_module(&self, digest: &blake3::Hash) -> PathBuf {
        self.native_directory
            .join("module-objects")
            .join(format!("{}.o", digest.to_hex()))
    }

    /// Only this store's verified or freshly emitted objects carry an
    /// object-content identity. Scratch outputs do not.
    pub fn is_module_blob(&self, path: &Path) -> bool {
        self.module_digest(path).is_some()
    }

    fn module_digest(&self, path: &Path) -> Option<blake3::Hash> {
        let digest = blake3::Hash::from_hex(path.file_stem()?.to_str()?).ok()?;
        (path == self.raw_module(&digest)).then_some(digest)
    }

    /// The native namespace covers backend revisions. The key also binds the
    /// producing frontend revision and actual code-generator settings.
    pub fn executable_objects_key(&self, frontend: Digest, isa: &str) -> Digest {
        let mut hash = blake3::Hasher::new_keyed(&self.frontend_context);
        encode(&mut hash, &(frontend, isa));
        *hash.finalize().as_bytes()
    }

    /// Reuse the plan only if every current module mapping and blob agrees.
    pub fn executable_objects(&self, key: Digest) -> Option<Vec<PathBuf>> {
        let ordered = self.read_keyed_bytes("dev-executable-objects-v1", key)?;
        let (records, trailing) = ordered.as_chunks::<64>();
        if records.is_empty() || !trailing.is_empty() {
            return None;
        }
        records
            .iter()
            .map(|record| {
                let (input, expected) = record.split_at(32);
                let actual = self.module_receipt(Digest::try_from(input).ok()?.into())?;
                if actual.as_bytes() != expected {
                    return None;
                }
                self.verified_module(&actual)
            })
            .collect()
    }

    pub fn remember_executable_objects(
        &self,
        key: Digest,
        inputs: &[blake3::Hash],
        objects: &[PathBuf],
    ) {
        if inputs.len() != objects.len() {
            return;
        }
        let mut ordered = Vec::with_capacity(objects.len() * 64);
        for (object, input) in objects.iter().zip(inputs) {
            let Some(digest) = self.module_digest(object) else {
                return;
            };
            ordered.extend_from_slice(input.as_bytes());
            ordered.extend_from_slice(digest.as_bytes());
        }
        self.write_keyed_bytes("dev-executable-objects-v1", key, &ordered);
    }

    pub fn read_module(&self, key: blake3::Hash) -> Option<PathBuf> {
        self.verified_module(&self.module_receipt(key)?)
    }

    fn module_receipt(&self, key: blake3::Hash) -> Option<blake3::Hash> {
        let receipt = self
            .native_directory
            .join("module-keys")
            .join(key.to_hex().as_str());
        read_mapping(&receipt, key.as_bytes())
    }

    fn verified_module(&self, digest: &blake3::Hash) -> Option<PathBuf> {
        let path = self.raw_module(digest);
        let actual = blake3::Hasher::new()
            .update_reader(File::open(&path).ok()?)
            .ok()?
            .finalize();
        (actual == *digest).then_some(path)
    }

    pub fn store_module(&self, key: blake3::Hash, bytes: &[u8]) -> Option<PathBuf> {
        let (path, digest) = self.store_link_object(bytes)?;
        write_mapping(
            &self
                .native_directory
                .join("module-keys")
                .join(key.to_hex().as_str()),
            key.as_bytes(),
            &digest,
        );
        Some(path)
    }

    /// Directly constructed link inputs have no separate compiler receipt.
    pub fn store_link_object(&self, bytes: &[u8]) -> Option<(PathBuf, blake3::Hash)> {
        let digest = blake3::hash(bytes);
        let path = self.raw_module(&digest);
        publish_blob(&path, bytes).then_some((path, digest))
    }

    pub fn test_artifact(&self, key: blake3::Hash) -> PathBuf {
        self.directory
            .join("test-artifacts")
            .join(key.to_hex().as_str())
    }

    fn archive_directory(&self, stage: &str) -> &Path {
        match stage {
            "native-functions" => &self.native_directory,
            "module-signatures" | "typed-body" => &self.typed_directory,
            _ => &self.lowered_directory,
        }
    }

    pub fn set_module_ids(&mut self, ids: &[Digest]) {
        self.module_ids = ids.to_vec();
    }

    fn module_slot(&self, index: usize) -> ArchiveModule {
        self.module_ids
            .get(index)
            .map_or(ArchiveModule::Local(index), |id| ArchiveModule::Stable(*id))
    }

    fn source_revision(&self, module: ArchiveModule, revision: SourceKey) -> Digest {
        match revision {
            SourceKey::Scalar(key) if matches!(module, ArchiveModule::Stable(_)) => key,
            SourceKey::Graph(key) | SourceKey::Scalar(key) => {
                *blake3::keyed_hash(&self.graph_context, &key).as_bytes()
            }
        }
    }

    fn source_archive(&self, stage: &str, module: ArchiveModule) -> PathBuf {
        let name = match module {
            ArchiveModule::Stable(id) => format!("m-{}", blake3::Hash::from(id)),
            ArchiveModule::Local(index) => index.to_string(),
        };
        self.archive_directory(stage).join(stage).join(name)
    }

    fn with_archive<T>(
        &self,
        stage: &'static str,
        module: ArchiveModule,
        f: impl FnOnce(&mut SourceArchive) -> T,
    ) -> T {
        let cell = self
            .source
            .lock()
            .unwrap()
            .entry((stage, module))
            .or_default()
            .clone();
        // Open each archive once, outside the global directory lock. Independent
        // modules can read and decode their receipts at the same time.
        let archive = cell.get_or_init(|| {
            Mutex::new(
                read(&self.source_archive(stage, module))
                    .and_then(SourceArchive::decode)
                    .unwrap_or_default(),
            )
        });
        f(&mut archive.lock().unwrap())
    }

    pub fn publish_source_artifacts(&self) {
        let groups = std::mem::take(&mut *self.source.lock().unwrap());
        for directory in [
            &self.typed_directory,
            &self.lowered_directory,
            &self.native_directory,
        ] {
            self.publish_archives(directory, &groups);
        }
    }

    fn publish_archives(&self, directory: &Path, groups: &BTreeMap<ArchiveKey, ArchiveCell>) {
        let mut publication = None;
        for (&(stage, module), cell) in groups {
            if self.archive_directory(stage) != directory {
                continue;
            }
            let Some(archive) = cell.get() else { continue };
            let archive = archive.lock().unwrap();
            if archive.pending.is_empty() {
                continue;
            }
            if publication.is_none() {
                if fs::create_dir_all(directory).is_err() {
                    return;
                }
                // This inode is permanent. Locking the replaceable archive
                // itself would allow another writer to lock its successor.
                let Ok(guard) = File::options()
                    .read(true)
                    .write(true)
                    .create(true)
                    .truncate(false)
                    .open(directory.join("source-publication.guard"))
                else {
                    return;
                };
                if guard.lock().is_err() {
                    return;
                }
                let Ok(scratch) = Scratch::new(&directory.join("source-archives")) else {
                    return;
                };
                publication = Some((guard, scratch));
            }
            let (_, scratch) = publication.as_ref().unwrap();
            let temporary = scratch.path.join("archive");
            let path = self.source_archive(stage, module);
            // Merge against the last published archive. The snapshot used for
            // lookup may precede an independent compiler's successful writes.
            let latest = read(&path)
                .and_then(SourceArchive::decode)
                .unwrap_or_default();
            let mut entries = Vec::new();
            for (slot, versions) in &latest.entries {
                let pending = archive.pending.get(slot);
                let retained = versions
                    .iter()
                    .filter(|(key, _)| pending.is_none_or(|(new_key, _)| new_key != key));
                let capacity = SOURCE_HISTORY - usize::from(pending.is_some());
                let skip = retained.clone().count().saturating_sub(capacity);
                for (key, range) in retained.skip(skip) {
                    entries.push((*slot, *key, &latest.bytes[range.clone()]));
                }
            }
            entries.extend(
                archive
                    .pending
                    .iter()
                    .map(|(slot, (key, bytes))| (*slot, *key, bytes.as_slice())),
            );
            let size = entries.iter().map(|(_, _, bytes)| 48 + bytes.len()).sum();
            let mut wire = Vec::with_capacity(size);
            for (slot, key, bytes) in entries {
                wire.extend_from_slice(&(slot as u64).to_le_bytes());
                wire.extend_from_slice(&key);
                wire.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
                wire.extend_from_slice(bytes);
            }
            if fs::create_dir_all(directory.join(stage)).is_ok()
                && write_checked_file(&temporary, &wire).is_ok()
            {
                let _ = fs::rename(&temporary, path);
            }
        }
        if let Some((_guard, scratch)) = publication {
            let _ = fs::remove_dir_all(scratch.path);
        }
    }
}

pub struct NativeStencils<'a> {
    pub cache: &'a TargetCache,
    pub module: ArchiveModule,
}

impl proverb_backend_cranelift::FunctionCache for NativeStencils<'_> {
    fn read(&self, slot: usize, key: &[u8]) -> Option<Vec<u8>> {
        self.cache.read_archive(
            "native-functions",
            self.module,
            slot,
            *blake3::hash(key).as_bytes(),
        )
    }

    fn write(&self, slot: usize, key: &[u8], bytes: &[u8]) {
        self.cache.write_archive(
            "native-functions",
            self.module,
            slot,
            *blake3::hash(key).as_bytes(),
            bytes.to_vec(),
        );
    }
}

impl TargetCache {
    fn read_archive(
        &self,
        stage: &'static str,
        module: ArchiveModule,
        slot: usize,
        revision: Digest,
    ) -> Option<Vec<u8>> {
        self.with_archive(stage, module, |archive| {
            let (_, range) = archive
                .entries
                .get(&slot)?
                .iter()
                .find(|(key, _)| *key == revision)?;
            Some(archive.bytes[range.clone()].to_vec())
        })
    }

    fn write_archive(
        &self,
        stage: &'static str,
        module: ArchiveModule,
        slot: usize,
        revision: Digest,
        bytes: Vec<u8>,
    ) {
        self.with_archive(stage, module, |archive| {
            archive.pending.insert(slot, (revision, bytes));
        });
    }
}

impl SourceCache for TargetCache {
    fn read(
        &self,
        stage: &'static str,
        module: usize,
        slot: usize,
        revision: SourceKey,
    ) -> Option<Vec<u8>> {
        let module = self.module_slot(module);
        self.read_archive(stage, module, slot, self.source_revision(module, revision))
    }

    fn write(
        &self,
        stage: &'static str,
        module: usize,
        slot: usize,
        revision: SourceKey,
        bytes: Vec<u8>,
    ) {
        let module = self.module_slot(module);
        self.write_archive(
            stage,
            module,
            slot,
            self.source_revision(module, revision),
            bytes,
        );
    }
}

/// Recompute every requested source item. Compare new encodings against
/// matching receipts without publishing over evidence of a disagreement.
pub struct VerifySource<'a> {
    cache: &'a TargetCache,
    mismatch: Mutex<Option<(&'static str, usize, usize)>>,
}

impl<'a> VerifySource<'a> {
    pub fn new(cache: &'a TargetCache) -> Self {
        Self {
            cache,
            mismatch: Mutex::default(),
        }
    }

    pub fn mismatch(&self) -> Option<(&'static str, usize, usize)> {
        *self.mismatch.lock().unwrap()
    }
}

impl SourceCache for VerifySource<'_> {
    fn read(&self, _: &'static str, _: usize, _: usize, _: SourceKey) -> Option<Vec<u8>> {
        None
    }
    fn write(
        &self,
        stage: &'static str,
        module: usize,
        slot: usize,
        revision: SourceKey,
        bytes: Vec<u8>,
    ) {
        if SourceCache::read(self.cache, stage, module, slot, revision).is_some_and(|stored| {
            stored != bytes
                && (stage != "lowered-body"
                    || !proverb_elab::lowered_replay_agrees(&stored, &bytes))
        }) {
            let mut first = self.mismatch.lock().unwrap();
            let item = (stage, module, slot);
            if first.is_none_or(|old| item < old) {
                *first = Some(item);
            }
        }
    }
}

const SOURCE_HISTORY: usize = 4;
type SlotVersions = Vec<(Digest, Range<usize>)>;

/// One atomic archive per module and stage. Payloads are decoded by their
/// owning stage, and unrelated entries stay in their original wire form.
#[derive(Default)]
struct SourceArchive {
    bytes: Vec<u8>,
    entries: BTreeMap<usize, SlotVersions>,
    pending: BTreeMap<usize, (Digest, Vec<u8>)>,
}

impl SourceArchive {
    fn decode(bytes: Vec<u8>) -> Option<Self> {
        let mut entries = BTreeMap::new();
        let mut offset = 0;
        while offset < bytes.len() {
            let header = bytes.get(offset..offset + 48)?;
            let slot = usize::try_from(u64::from_le_bytes(header[..8].try_into().ok()?)).ok()?;
            let revision = header[8..40].try_into().ok()?;
            let length = usize::try_from(u64::from_le_bytes(header[40..].try_into().ok()?)).ok()?;
            let start = offset + 48;
            let end = start
                .checked_add(length)
                .filter(|end| *end <= bytes.len())?;
            let versions: &mut SlotVersions = entries.entry(slot).or_default();
            if versions.len() >= SOURCE_HISTORY || versions.iter().any(|(key, _)| *key == revision)
            {
                return None;
            }
            versions.push((revision, start..end));
            offset = end;
        }
        Some(Self {
            bytes,
            entries,
            pending: BTreeMap::new(),
        })
    }
}

// Bind each persisted input-to-content mapping to both sides. A complete,
// checksummed record copied from a sibling path must still be a miss.
fn read_mapping(path: &Path, key: &Digest) -> Option<blake3::Hash> {
    let record = read(path)?;
    let (input, content) = record.split_at_checked(32)?;
    if input != key {
        return None;
    }
    Some(blake3::Hash::from_bytes(content.try_into().ok()?))
}

fn write_mapping(path: &Path, key: &Digest, digest: &blake3::Hash) {
    let mut record = [0; 64];
    record[..32].copy_from_slice(key);
    record[32..].copy_from_slice(digest.as_bytes());
    write(path, &record);
}

// Publish complete bytes before their input receipt. Concurrent publishers of
// the same content may race; every successful rename installs identical bytes.
fn publish_blob(path: &Path, bytes: &[u8]) -> bool {
    if fs::read(path).is_ok_and(|old| old == bytes) {
        return true;
    }
    let Ok(scratch) = Scratch::new(path) else {
        return false;
    };
    let published = scratch
        .write("blob", bytes)
        .ok()
        .and_then(|tmp| fs::rename(tmp, path).ok())
        .is_some();
    let _ = fs::remove_dir_all(scratch.path);
    published
}

/// The checksum also rejects partial writes and corrupt artifacts on disk.
pub fn read(path: &Path) -> Option<Vec<u8>> {
    verify(fs::read(path).ok()?)
}

fn verify(mut file: Vec<u8>) -> Option<Vec<u8>> {
    let offset = file.len().checked_sub(32)?;
    let (bytes, checksum) = file.split_at(offset);
    if blake3::hash(bytes).as_bytes() != checksum {
        return None;
    }
    file.truncate(offset);
    Some(file)
}

pub fn write(path: &Path, bytes: &[u8]) {
    let Ok(scratch) = Scratch::new(path) else {
        return;
    };
    let pending = scratch.path.join("data");
    if write_checked_file(&pending, bytes).is_ok() {
        let _ = fs::rename(&pending, path);
    }
    let _ = fs::remove_dir_all(scratch.path);
}

fn write_checked_file(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    let mut stream = File::create(path)?;
    stream.write_all(bytes)?;
    stream.write_all(blake3::hash(bytes).as_bytes())
}

#[cfg(test)]
mod source_archive_tests {
    use super::*;

    fn target(root: &Path, lowered: &str) -> TargetCache {
        TargetCache {
            directory: root.to_owned(),
            context: [0; 32],
            graph_context: [3; 32],
            checker_context: [1; 32],
            checker_directory: root.join("checked"),
            frontend_context: [2; 32],
            frontend_directory: root.join("frontend"),
            typed_directory: root.join("typed"),
            lowered_directory: root.join(lowered),
            native_directory: root.join("native"),
            native_context: [4; 32],
            linker_directory: root.join("linked"),
            module_ids: Vec::new(),
            source: Mutex::default(),
        }
    }

    #[test]
    fn independent_publishers_merge_and_bound_each_slots_history() {
        let scratch = Scratch::new(&std::env::temp_dir().join("archive-history"))
            .ok()
            .unwrap();
        let cache = || target(&scratch.path, "lowered");
        let save = |cache: &TargetCache, slot, revision| {
            cache.write(
                "typed-body",
                0,
                slot,
                SourceKey::Graph([revision; 32]),
                vec![revision],
            );
        };
        let load =
            |slot, revision| cache().read("typed-body", 0, slot, SourceKey::Graph([revision; 32]));
        let slow = cache();
        save(&slow, 1, 42);
        let fast = cache();
        save(&fast, 0, 1);
        fast.publish_source_artifacts();
        slow.publish_source_artifacts();
        assert_eq!(load(0, 1), Some(vec![1]));
        for revision in 2..=5 {
            let cache = cache();
            save(&cache, 0, revision);
            cache.publish_source_artifacts();
        }
        assert_eq!(load(1, 42), Some(vec![42]));
        assert_eq!(load(0, 1), None);
        for revision in 2..=5 {
            assert_eq!(load(0, revision), Some(vec![revision]));
        }
        let replacement = cache();
        replacement.write("typed-body", 0, 0, SourceKey::Graph([3; 32]), vec![9]);
        replacement.publish_source_artifacts();
        assert_eq!(load(0, 3), Some(vec![9]));
        assert_eq!(load(0, 2), Some(vec![2]));
        fs::remove_dir_all(scratch.path).unwrap();
    }

    #[test]
    fn lowering_revision_change_preserves_typed_archive() {
        let scratch = Scratch::new(&std::env::temp_dir().join("archive-revisions"))
            .ok()
            .unwrap();
        let before = target(&scratch.path, "lowered-before");
        for stage in ["typed-body", "lowered-body", "logical-certificate"] {
            before.write(stage, 0, 0, SourceKey::Graph([7; 32]), vec![42]);
        }
        before.publish_source_artifacts();

        let after = target(&scratch.path, "lowered-after");
        let get = |cache: &TargetCache, stage| cache.read(stage, 0, 0, SourceKey::Graph([7; 32]));
        assert_eq!(get(&after, "typed-body"), Some(vec![42]));
        for stage in ["lowered-body", "logical-certificate"] {
            assert_eq!(get(&before, stage), Some(vec![42]));
            assert_eq!(get(&after, stage), None);
        }
        fs::remove_dir_all(scratch.path).unwrap();
    }

    #[test]
    fn graph_change_only_reuses_scalar_records_with_stable_module_ids() {
        let scratch = Scratch::new(&std::env::temp_dir().join("archive-graph"))
            .ok()
            .unwrap();
        let mut before = target(&scratch.path, "lowered");
        before.set_module_ids(&[[10; 32]]);
        let scalar = SourceKey::Scalar([1; 32]);
        let exact = SourceKey::Graph([2; 32]);
        before.write("typed-body", 0, 0, scalar, vec![1]);
        before.write("typed-body", 0, 1, exact, vec![2]);
        before.write("typed-body", 1, 0, scalar, vec![3]);
        before.publish_source_artifacts();

        let mut after = target(&scratch.path, "lowered");
        after.set_module_ids(&[[10; 32]]);
        after.graph_context = [4; 32];
        assert_eq!(after.read("typed-body", 0, 0, scalar), Some(vec![1]));
        assert_eq!(after.read("typed-body", 0, 1, exact), None);
        assert_eq!(after.read("typed-body", 1, 0, scalar), None);
        fs::remove_dir_all(scratch.path).unwrap();
    }
}
