//! Local, versioned build artifacts. Failed computations leave no receipt.
use crate::build::Scratch;
use crate::build_options::Options;
use crate::manifest::{Resolution, Selected};
use proverb_resolve::CrateEdges;
use proverb_syntax::{Parsed, parse_module};
use serde::{Serialize, de::DeserializeOwned};
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

type Digest = [u8; 32];
use proverb_types::identity::Identity;

#[derive(Default)]
pub(crate) struct SessionBodies {
    #[cfg(feature = "kv")]
    context: Digest,
    bodies: proverb_types::replay::ResidentBodies,
}

#[cfg(feature = "kv")]
impl SessionBodies {
    pub(super) fn portable_candidates(&self) -> Self {
        Self {
            context: self.context,
            bodies: self.bodies.portable_candidates(),
        }
    }
}

pub struct TargetCache {
    pub(crate) project_library: bool,
    pub(crate) component_builder: Option<crate::restart::Plan>,
    pub(crate) pending_components: Option<(Digest, Digest, Vec<u8>)>,
    prior: Option<proverb_types::replay::ResidentBodies>,
    #[cfg(feature = "kv")]
    db: Option<&'static crate::kv::Database>,
    #[cfg(feature = "kv")]
    item_context: Digest,
    #[cfg(feature = "kv")]
    configuration_context: Digest,
    directory: PathBuf,
    /// What every build with this compiler and target shares: the stages
    /// keyed by identity and recorded dependencies (RFC 0056), whatever
    /// the packages, their layout or the configuration.
    items: PathBuf,
    source: Mutex<BTreeMap<(&'static str, Identity), SourceArchive>>,
    /// The entries of `items` this build read or wrote (RFC 0056, R4).
    usage: Mutex<Usage>,
}

pub(crate) fn proof_search(_cache: Option<&TargetCache>) -> proverb_elab::from_typed::ProofSearch {
    #[cfg(feature = "kv")]
    if let Some(cache) = _cache
        && let Some(db) = cache.db
    {
        return proverb_elab::from_typed::ProofSearch::with_plans(crate::kv::LinearPlans {
            db,
            context: cache.item_context,
        });
    }
    proverb_elab::from_typed::FactSearch
}

// A rebuild can replace the path while this revision is running.
// /proc/self/exe pins the running executable on Linux. A private scoped
// pool lets BLAKE3 split the exact same stream across available CPUs.
// Its workers have exited before Jitter can fork a test process.
#[cfg(target_os = "linux")]
fn parallel_image(path: &Path, workers: usize) -> Option<Digest> {
    if workers < 2 {
        return None;
    }
    rayon_core::ThreadPoolBuilder::new()
        .num_threads(workers.min(4))
        .build_scoped(
            |worker| worker.run(),
            |pool| {
                pool.install(|| {
                    let mut hash = blake3::Hasher::new();
                    hash.update_mmap_rayon(path).ok()?;
                    Some(*hash.finalize().as_bytes())
                })
            },
        )
        .ok()?
}

pub(crate) fn compiler() -> Option<Digest> {
    compiler_identity(0)
}

/// Two Core decoders run alongside the identity calculation during
/// session startup. Leave them room on small machines without changing
/// the digest or limiting ordinary, non-overlapping callers.
pub(crate) fn session_identity() -> Option<Digest> {
    compiler_identity(2)
}

#[cfg(target_os = "linux")]
fn image_workers(available: usize, reserved: usize) -> usize {
    available
        .saturating_sub(reserved)
        .max(available.min(2))
        .min(4)
}

fn compiler_identity(_reserved: usize) -> Option<Digest> {
    static EXECUTABLE_DIGEST: OnceLock<Option<Digest>> = OnceLock::new();
    *EXECUTABLE_DIGEST.get_or_init(|| {
        #[cfg(target_os = "linux")]
        let path = Path::new("/proc/self/exe");
        #[cfg(target_os = "linux")]
        if let Some(digest) = parallel_image(
            path,
            image_workers(
                std::thread::available_parallelism().map_or(1, usize::from),
                _reserved,
            ),
        ) {
            return Some(digest);
        }
        #[cfg(not(target_os = "linux"))]
        let path = std::env::current_exe().ok()?;
        let mut hash = blake3::Hasher::new();
        hash.update_reader(File::open(path).ok()?).ok()?;
        Some(*hash.finalize().as_bytes())
    })
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn parallel_identity_matches_reader_and_detects_replacement() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("image");
    let mut data = vec![42u8; 3 * 1024 * 1024 + 123];
    fs::write(&path, &data).unwrap();
    assert_eq!(
        [1, 2, 3, 4, 5, 6, 8].map(|n| image_workers(n, 2)),
        [1, 2, 2, 2, 3, 4, 4]
    );
    assert_eq!(
        [1, 2, 3, 4, 5].map(|n| image_workers(n, 0)),
        [1, 2, 3, 4, 4]
    );
    let first = parallel_image(&path, 4).unwrap();
    assert_eq!(parallel_image(&path, 2), Some(first));
    assert_eq!(first, *blake3::hash(&data).as_bytes());
    assert_eq!(parallel_image(&path, 1), None);
    data[12345] ^= 1;
    fs::write(&path, &data).unwrap();
    let second = parallel_image(&path, 2).unwrap();
    assert_ne!(first, second);
    assert_eq!(second, *blake3::hash(&data).as_bytes());
}

pub fn encode(hash: &mut blake3::Hasher, data: &impl Serialize) {
    serde_json::to_writer(hash, data).expect("cache input can be serialized");
}

pub fn parse(root: &Path, file: &Path, source: &str) -> (Parsed, bool) {
    let Some(compiler) = compiler() else {
        return (parse_module(source), false);
    };
    let mut key = blake3::Hasher::new();
    key.update(&compiler);
    key.update(file.as_os_str().as_encoded_bytes());
    let path = root
        .join("parsed-v1")
        .join(key.finalize().to_hex().as_str());
    let digest = blake3::hash(source.as_bytes());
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
    pub(crate) fn component_key(&self, options: &Options, consumer: &str) -> Option<Digest> {
        #[cfg(feature = "kv")]
        {
            self.db?.gravel()?;
            let mut hash = blake3::Hasher::new();
            hash.update(b"checked-components-v8");
            hash.update(&self.configuration_context);
            encode(
                &mut hash,
                &(consumer, options.release, options.backend.name()),
            );
            Some(*hash.finalize().as_bytes())
        }
        #[cfg(not(feature = "kv"))]
        {
            let _ = (options, consumer);
            None
        }
    }

    pub(crate) fn components(
        &self,
        key: Digest,
        expected: Option<&str>,
        sibling: Option<&std::sync::Arc<crate::restart::archive::Archive>>,
    ) -> Option<std::sync::Arc<crate::restart::archive::Archive>> {
        #[cfg(feature = "kv")]
        {
            let db = self.db?;
            crate::restart::archive::Archive::open(
                key,
                &db.read_pinned(key)?,
                expected,
                sibling,
                move |id| db.read_pinned(id),
            )
        }
        #[cfg(not(feature = "kv"))]
        {
            let _ = (key, expected, sibling);
            None
        }
    }

    pub(crate) fn publish_components(&self, _closed_library: bool) -> Option<String> {
        #[cfg(feature = "kv")]
        if let (Some((key, id, payload)), Some(db)) = (&self.pending_components, self.db) {
            let puts = crate::restart::archive::pack(*key, payload, *id, _closed_library)
                .into_iter()
                .map(|(id, bytes)| (id, bytes.into()))
                .collect();
            return db
                .try_publish(puts)
                .then(|| blake3::Hash::from_bytes(*id).to_hex().to_string());
        }
        None
    }

    // Archive-backed builds track every read for eviction. Only bypass
    // storage in the KV namespace, and never across a target change.
    pub(crate) fn begin_session(
        &mut self,
        _state: &mut SessionBodies,
        _resolved: &proverb_resolve::Resolved,
    ) {
        #[cfg(feature = "kv")]
        if self.db.is_some() {
            let state = _state;
            self.prior = Some(if state.context == self.item_context {
                state.bodies.project_positions(_resolved);
                std::mem::take(&mut state.bodies)
            } else {
                *state = SessionBodies {
                    context: self.item_context,
                    ..Default::default()
                };
                Default::default()
            });
        }
    }

    pub(crate) fn end_session(
        &mut self,
        state: &mut SessionBodies,
        next: proverb_types::replay::ResidentBodies,
    ) {
        self.prior = None;
        state.bodies = next;
    }

    pub fn new(
        resolution: &Resolution,
        units: &[&Selected],
        edges: &[CrateEdges],
        options: &Options,
    ) -> Option<Self> {
        let mut hash = blake3::Hasher::new();
        hash.update(&compiler()?);
        encode(&mut hash, &options.target);
        let items = {
            let mut hash = hash.clone();
            hash.update(b"items");
            *hash.finalize().as_bytes()
        };
        encode(&mut hash, &units.len());
        // The configuration of each unit, and whether this is a test build
        // or one with an entry, kept apart from everything else: the shared
        // stages' keys cover what each item selects and consults, so a test
        // build reads the same shared store (RFC 0056).
        let mut configuration = blake3::Hasher::new();
        encode(
            &mut configuration,
            &(options.test_build, options.needs_entry()),
        );
        for (unit, edges) in units.iter().zip(edges) {
            // Use encoded path bytes to preserve all supported local path names.
            encode(
                &mut hash,
                &(
                    unit.manifest.as_os_str().as_encoded_bytes(),
                    unit.root.as_os_str().as_encoded_bytes(),
                    &unit.name,
                    unit.library,
                ),
            );
            encode(&mut configuration, &unit.test_build);
            for atoms in [&unit.configuration.declared, &unit.configuration.enabled] {
                encode(&mut configuration, &atoms.len());
                for atom in atoms {
                    use proverb_syntax::configuration::Atom;
                    match atom {
                        Atom::Flag(flag) => encode(&mut configuration, &(flag,)),
                        Atom::Value(key, value) => encode(&mut configuration, &(key, value)),
                    }
                }
            }
            encode(&mut hash, &(edges.library, edges.aliases.len()));
            for (alias, (id, public)) in &edges.aliases {
                encode(&mut hash, &(alias, id.0, public));
            }
        }
        let shared_context = *hash.finalize().as_bytes();
        let mut hash = blake3::Hasher::new();
        hash.update(&shared_context);
        hash.update(configuration.finalize().as_bytes());
        let context = *hash.finalize().as_bytes();
        let at = |digest: Digest| {
            resolution
                .cache_root
                .join("v1")
                .join(blake3::Hash::from(digest).to_hex().as_str())
        };
        Some(Self {
            prior: None,
            pending_components: None,
            project_library: false,
            component_builder: None,
            #[cfg(feature = "kv")]
            db: crate::kv::database(),
            #[cfg(feature = "kv")]
            item_context: items,
            #[cfg(feature = "kv")]
            configuration_context: context,
            directory: at(context),
            items: at(items),
            source: Mutex::default(),
            usage: Mutex::default(),
        })
    }

    pub fn read<T: DeserializeOwned>(&self, name: &str) -> Option<T> {
        serde_json::from_slice(&read(&self.directory.join(name))?).ok()
    }

    pub fn write(&self, name: &str, value: &impl Serialize) {
        if let Ok(bytes) = serde_json::to_vec(value) {
            write(&self.directory.join(name), &bytes);
        }
    }

    pub fn object(&self, key: blake3::Hash) -> PathBuf {
        self.directory.join(format!("{}.o", key.to_hex()))
    }

    pub fn test_artifact(&self, key: blake3::Hash) -> PathBuf {
        self.directory
            .join("test-artifacts")
            .join(key.to_hex().as_str())
    }

    /// The stages whose entries are filed by what they recorded (RFC
    /// 0056): one identity keeps an entry for each text and each set of
    /// revisions its dependencies had.
    const SEVERAL_STAGES: [&str; 3] = ["module-signatures", "typed-body", "lowered-body"];

    /// Archives are addressed by their file's identity (RFC 0056), so a
    /// module added elsewhere never moves another module's archive.
    fn source_archive(&self, stage: &str, archive: &Identity) -> PathBuf {
        let directory = if Self::SEVERAL_STAGES.contains(&stage) {
            &self.items
        } else {
            &self.directory
        };
        directory
            .join(stage)
            .join(blake3::Hash::from(*archive).to_hex().as_str())
    }

    pub fn publish_source_artifacts(&self) {
        let mut groups = self.source.lock().unwrap();
        if groups.values().all(|archive| archive.pending.is_empty()) {
            groups.clear();
            return;
        }
        #[cfg(feature = "kv")]
        if let Some(db) = self.db {
            let work = std::mem::take(&mut *groups);
            drop(groups);
            let mut puts = Vec::new();
            let mut size = 0;
            for ((stage, module), archive) in work {
                let context = if Self::SEVERAL_STAGES.contains(&stage) {
                    &self.item_context
                } else {
                    &self.configuration_context
                };
                for ((slot, rev), payload) in archive.pending {
                    size += payload.len();
                    puts.push((
                        crate::kv::key(context, stage, &module, &slot, &rev),
                        payload.into(),
                    ));
                    if size >= 4 * 1024 * 1024 || puts.len() >= 512 {
                        db.publish(std::mem::take(&mut puts));
                        size = 0;
                    }
                }
            }
            db.publish(puts);
            return;
        }
        let Ok(scratch) = Scratch::new(&self.directory.join("source-archives")) else {
            return;
        };
        let temporary = scratch.path.join("archive");
        for (&(stage, ref module), archive) in groups.iter_mut() {
            if archive.pending.is_empty() {
                continue;
            }
            // A stage keyed by recorded dependencies keeps every entry of a
            // slot (RFC 0056); any other stage keeps the slot's latest.
            let several = Self::SEVERAL_STAGES.contains(&stage);
            let mut entries = Vec::new();
            for (&(slot, revision), range) in &archive.entries {
                let replaced = if several {
                    archive.pending.contains_key(&(slot, revision))
                } else {
                    archive
                        .pending
                        .range((slot, [0; 32])..=(slot, [u8::MAX; 32]))
                        .next()
                        .is_some()
                };
                if !replaced {
                    entries.push((slot, revision, &archive.bytes[range.clone()]));
                }
            }
            entries.extend(
                archive
                    .pending
                    .iter()
                    .map(|(&(slot, key), bytes)| (slot, key, bytes.as_slice())),
            );
            let wire = archive_wire(entries);
            let path = self.source_archive(stage, module);
            if path
                .parent()
                .is_some_and(|parent| fs::create_dir_all(parent).is_ok())
                && write_checked_file(&temporary, &wire).is_ok()
            {
                let _ = fs::rename(&temporary, path);
            }
        }
        let _ = fs::remove_dir_all(scratch.path);
        groups.clear();
        drop(groups);
        self.settle_usage(budget());
    }

    /// Stamps the entries this build used with the store's generation and,
    /// when the store ends over its budget, removes the least recently used
    /// entries (RFC 0056, R4). The generation advances once per build that
    /// adds an entry, so a build that only reuses entries rewrites the
    /// stamps once and then nothing.
    fn settle_usage(&self, budget: u64) {
        let mut usage = self.usage.lock().unwrap();
        if usage.touched.is_empty() {
            return;
        }
        let path = self.items.join("usage");
        let mut stamps = read(&path).and_then(Stamps::decode).unwrap_or_default();
        let generation = match usage.generation {
            Some(generation) => generation,
            None if usage.wrote => {
                let next = stamps.generation + 1;
                usage.generation = Some(next);
                next
            }
            None => stamps.generation,
        };
        stamps.generation = stamps.generation.max(generation);
        let mut changed = false;
        for (key, size) in std::mem::take(&mut usage.touched) {
            let stamp = (generation, size);
            if stamps.entries.insert(key, stamp) != Some(stamp) {
                changed = true;
            }
        }
        usage.wrote = false;
        let total: u64 = stamps
            .entries
            .values()
            .map(|&(_, size)| u64::from(size))
            .sum();
        if total > budget {
            self.evict(&mut stamps, generation, budget - budget / 4);
            changed = true;
        }
        if changed {
            write(&path, &stamps.encode());
        }
    }

    /// Removes entries, oldest generation first, until the store holds at
    /// most `target` bytes; an entry this build used is never removed. An
    /// entry the stamps do not know counts as the oldest.
    fn evict(&self, stamps: &mut Stamps, current: u64, target: u64) {
        let mut found = Vec::new();
        let mut held = std::collections::HashSet::new();
        for stage in Self::SEVERAL_STAGES {
            let Ok(archives) = fs::read_dir(self.items.join(stage)) else {
                continue;
            };
            for archive in archives.flatten() {
                let path = archive.path();
                let Some(decoded) = read(&path).and_then(SourceArchive::decode) else {
                    let _ = fs::remove_file(&path);
                    continue;
                };
                let Some(identity) = path
                    .file_name()
                    .and_then(|name| name.to_str())
                    .and_then(|name| blake3::Hash::from_hex(name).ok())
                else {
                    continue;
                };
                for (&(slot, revision), range) in &decoded.entries {
                    let key = usage_key(stage, identity.as_bytes(), &slot, &revision);
                    let size = entry_size(range.len());
                    let generation = match stamps.entries.get(&key) {
                        Some(&(generation, _)) => generation,
                        None => {
                            stamps.entries.insert(key, (0, size));
                            0
                        }
                    };
                    held.insert(key);
                    found.push((generation, key, path.clone(), slot, revision));
                }
            }
        }
        // stamps of entries no archive holds any more
        stamps.entries.retain(|key, _| held.contains(key));
        found.sort_by_key(|(generation, ..)| *generation);
        let mut total: u64 = stamps
            .entries
            .values()
            .map(|&(_, size)| u64::from(size))
            .sum();
        let mut removed: BTreeMap<PathBuf, Vec<(Identity, Digest)>> = BTreeMap::new();
        for (generation, key, path, slot, revision) in found {
            if total <= target || generation >= current {
                break;
            }
            if let Some((_, size)) = stamps.entries.remove(&key) {
                total -= u64::from(size);
            }
            removed.entry(path).or_default().push((slot, revision));
        }
        for (path, gone) in removed {
            let Some(archive) = read(&path).and_then(SourceArchive::decode) else {
                continue;
            };
            let kept: Vec<_> = archive
                .entries
                .iter()
                .filter(|(entry, _)| !gone.contains(entry))
                .map(|(&(slot, revision), range)| (slot, revision, &archive.bytes[range.clone()]))
                .collect();
            if kept.is_empty() {
                let _ = fs::remove_file(&path);
            } else {
                write(&path, &archive_wire(kept));
            }
        }
    }
}

/// The default size budget of the item store, in bytes.
const DEFAULT_BUDGET: u64 = 2 << 30;

/// The item store's size budget: `PROVERB_CACHE_BUDGET` (bytes, or with a
/// K, M or G suffix) when set, else [`DEFAULT_BUDGET`].
fn budget() -> u64 {
    std::env::var("PROVERB_CACHE_BUDGET")
        .ok()
        .and_then(|text| parse_size(text.trim()))
        .unwrap_or(DEFAULT_BUDGET)
}

fn parse_size(text: &str) -> Option<u64> {
    let (digits, shift) = match text.as_bytes().last()? {
        b'K' | b'k' => (&text[..text.len() - 1], 10),
        b'M' | b'm' => (&text[..text.len() - 1], 20),
        b'G' | b'g' => (&text[..text.len() - 1], 30),
        _ => (text, 0),
    };
    digits.parse::<u64>().ok()?.checked_mul(1 << shift)
}

/// What one entry costs on disk: its header and its bytes.
fn entry_size(bytes: usize) -> u32 {
    u32::try_from(72 + bytes).unwrap_or(u32::MAX)
}

/// An entry of the item store, by stage, archive, slot and revision.
fn usage_key(stage: &str, archive: &Identity, slot: &Identity, revision: &Digest) -> [u8; 16] {
    let mut hash = blake3::Hasher::new();
    hash.update(stage.as_bytes());
    hash.update(&[0]);
    hash.update(archive);
    hash.update(slot);
    hash.update(revision);
    let mut key = [0; 16];
    key.copy_from_slice(&hash.finalize().as_bytes()[..16]);
    key
}

fn archive_wire<'a>(entries: impl IntoIterator<Item = (Identity, Digest, &'a [u8])>) -> Vec<u8> {
    let mut wire = Vec::new();
    for (slot, key, bytes) in entries {
        wire.extend_from_slice(&slot);
        wire.extend_from_slice(&key);
        wire.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        wire.extend_from_slice(bytes);
    }
    wire
}

/// The item store entries one build used.
#[derive(Default)]
struct Usage {
    touched: std::collections::HashMap<[u8; 16], u32>,
    /// whether the build added an entry since it last settled
    wrote: bool,
    /// the generation this build stamps with, once it has added an entry
    generation: Option<u64>,
}

/// The item store's `usage` file: its generation and each entry's last
/// generation of use and size.
#[derive(Default)]
struct Stamps {
    generation: u64,
    entries: std::collections::HashMap<[u8; 16], (u64, u32)>,
}

impl Stamps {
    fn decode(bytes: Vec<u8>) -> Option<Self> {
        let generation = u64::from_le_bytes(bytes.get(..8)?.try_into().ok()?);
        let (records, rest) = bytes.get(8..)?.as_chunks::<28>();
        if !rest.is_empty() {
            return None;
        }
        let entries = records
            .iter()
            .map(|record| {
                let key: [u8; 16] = record[..16].try_into().unwrap();
                let generation = u64::from_le_bytes(record[16..24].try_into().unwrap());
                let size = u32::from_le_bytes(record[24..].try_into().unwrap());
                (key, (generation, size))
            })
            .collect();
        Some(Self {
            generation,
            entries,
        })
    }

    fn encode(&self) -> Vec<u8> {
        let mut records: Vec<_> = self.entries.iter().collect();
        records.sort_unstable_by_key(|(key, _)| **key);
        let mut wire = Vec::with_capacity(8 + 28 * records.len());
        wire.extend_from_slice(&self.generation.to_le_bytes());
        for (key, (generation, size)) in records {
            wire.extend_from_slice(key);
            wire.extend_from_slice(&generation.to_le_bytes());
            wire.extend_from_slice(&size.to_le_bytes());
        }
        wire
    }
}

pub struct NativeStencils<'a> {
    pub cache: &'a TargetCache,
    pub module: usize,
}

/// Machine code stays with its configuration's directory and is filed by
/// number there; only its key decides reuse.
fn numbered(what: &str, n: usize) -> Identity {
    let mut hash = blake3::Hasher::new();
    hash.update(what.as_bytes());
    hash.update(&(n as u64).to_le_bytes());
    *hash.finalize().as_bytes()
}

impl proverb_backend_cranelift::FunctionCache for NativeStencils<'_> {
    fn read(&self, slot: usize, key: &[u8]) -> Option<Vec<u8>> {
        proverb_types::replay::SourceCache::read(
            self.cache,
            "native-functions",
            numbered("module", self.module),
            numbered("slot", slot),
            *blake3::hash(key).as_bytes(),
        )
    }

    fn write(&self, slot: usize, key: &[u8], bytes: &[u8]) {
        proverb_types::replay::SourceCache::write(
            self.cache,
            "native-functions",
            numbered("module", self.module),
            numbered("slot", slot),
            *blake3::hash(key).as_bytes(),
            bytes.to_vec(),
        );
    }
}

#[cfg(feature = "kv")]
impl proverb_types::replay::BodyReader for TargetCache {
    fn read_bodies(&self, rows: &[(Identity, Identity, Digest)]) -> Option<Vec<Option<Vec<u8>>>> {
        let db = self.db?;
        let stage = "typed-body";
        debug_assert!(Self::SEVERAL_STAGES.contains(&stage));
        // Pending local writes take precedence, just as for single reads.
        {
            let groups = self.source.lock().unwrap();
            if rows.iter().any(|&(archive, slot, revision)| {
                groups
                    .get(&(stage, archive))
                    .is_some_and(|a| a.pending.contains_key(&(slot, revision)))
            }) {
                return None;
            }
        }
        let keys = rows
            .iter()
            .map(|(archive, slot, revision)| {
                crate::kv::key(&self.item_context, stage, archive, slot, revision)
            })
            .collect::<Vec<_>>();
        db.runtime.block_on(db.gravel()?.read_many(&keys)).ok()
    }
}

impl proverb_types::replay::SourceCache for TargetCache {
    #[cfg(feature = "kv")]
    fn body_reader(&self) -> Option<&dyn proverb_types::replay::BodyReader> {
        self.db?.gravel()?;
        Some(self)
    }

    fn resident(&self) -> Option<&proverb_types::replay::ResidentBodies> {
        self.prior.as_ref()
    }

    fn read(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Digest,
    ) -> Option<Vec<u8>> {
        #[cfg(feature = "kv")]
        if let Some(db) = self.db {
            if let Some(bytes) = self
                .source
                .lock()
                .unwrap()
                .get(&(stage, archive))
                .and_then(|a| a.pending.get(&(slot, revision)))
                .cloned()
            {
                return Some(bytes);
            }
            let context = if Self::SEVERAL_STAGES.contains(&stage) {
                &self.item_context
            } else {
                &self.configuration_context
            };
            return db.read(crate::kv::key(context, stage, &archive, &slot, &revision));
        }
        let archive_identity = archive;
        let mut groups = self.source.lock().unwrap();
        let archive = groups.entry((stage, archive)).or_insert_with(|| {
            read(&self.source_archive(stage, &archive))
                .and_then(SourceArchive::decode)
                .unwrap_or_default()
        });
        let bytes = match archive.pending.get(&(slot, revision)) {
            Some(bytes) => bytes.clone(),
            None => {
                let range = archive.entries.get(&(slot, revision))?;
                archive.bytes[range.clone()].to_vec()
            }
        };
        drop(groups);
        if Self::SEVERAL_STAGES.contains(&stage) {
            self.usage.lock().unwrap().touched.insert(
                usage_key(stage, &archive_identity, &slot, &revision),
                entry_size(bytes.len()),
            );
        }
        Some(bytes)
    }

    fn write(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Digest,
        bytes: Vec<u8>,
    ) {
        if Self::SEVERAL_STAGES.contains(&stage) {
            let mut usage = self.usage.lock().unwrap();
            usage.touched.insert(
                usage_key(stage, &archive, &slot, &revision),
                entry_size(bytes.len()),
            );
            usage.wrote = true;
        }
        self.source
            .lock()
            .unwrap()
            .entry((stage, archive))
            .or_default()
            .pending
            .insert((slot, revision), bytes);
    }
}

/// One atomic archive per module and stage. Payloads are decoded by their
/// owning stage, and unrelated entries stay in their original wire form.
#[derive(Default)]
struct SourceArchive {
    bytes: Vec<u8>,
    entries: BTreeMap<(Identity, Digest), Range<usize>>,
    pending: BTreeMap<(Identity, Digest), Vec<u8>>,
}

impl SourceArchive {
    fn decode(bytes: Vec<u8>) -> Option<Self> {
        let mut entries = BTreeMap::new();
        let mut offset = 0;
        while offset < bytes.len() {
            let header = bytes.get(offset..offset + 72)?;
            let slot: Identity = header[..32].try_into().ok()?;
            let revision = header[32..64].try_into().ok()?;
            let length = usize::try_from(u64::from_le_bytes(header[64..].try_into().ok()?)).ok()?;
            let start = offset + 72;
            let end = start
                .checked_add(length)
                .filter(|end| *end <= bytes.len())?;
            if entries.insert((slot, revision), start..end).is_some() {
                return None;
            }
            offset = end;
        }
        Some(Self {
            bytes,
            entries,
            pending: BTreeMap::new(),
        })
    }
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
