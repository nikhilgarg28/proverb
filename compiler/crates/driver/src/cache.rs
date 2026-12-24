//! Local, versioned build artifacts. Failed computations leave no receipt.
use crate::build::Scratch;
use crate::build_options::Options;
use crate::kv::{Database, LinearPlans};
use crate::manifest::{Resolution, Selected};
use jitter_store::Bytes;
use proverb_resolve::CrateEdges;
use serde::{Serialize, de::DeserializeOwned};
use std::collections::HashMap;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

type Digest = [u8; 32];
use proverb_types::identity::Identity;

#[derive(Default)]
pub(crate) struct SessionBodies {
    context: Digest,
    bodies: proverb_types::replay::ResidentBodies,
}

impl SessionBodies {
    pub(crate) fn portable_candidates(&self) -> Self {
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
    db: Option<Arc<Database>>,
    /// What every build with this compiler and target shares: the stages
    /// keyed by identity and recorded dependencies (RFC 0056), whatever
    /// the packages, their layout or the configuration.
    item_context: Digest,
    configuration_context: Digest,
    directory: PathBuf,
    /// The results of this build. It may still turn out to be wrong.
    source: Mutex<HashMap<Digest, Bytes>>,
}

pub(crate) fn proof_search(cache: Option<&TargetCache>) -> proverb_elab::from_typed::ProofSearch {
    if let Some(cache) = cache
        && let Some(db) = cache.database()
    {
        return proverb_elab::from_typed::ProofSearch::with_plans(LinearPlans {
            db: db.clone(),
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
            |pool| pool.install(|| mapped_identity(path)),
        )
        .ok()?
}

#[cfg(target_os = "linux")]
fn mapped_identity(path: &Path) -> Option<Digest> {
    let mut hash = blake3::Hasher::new();
    hash.update_mmap_rayon(path).ok()?;
    Some(*hash.finalize().as_bytes())
}

pub(crate) fn compiler() -> Option<Digest> {
    compiler_identity(false)
}

/// Called only on a scoped startup worker, before Jitter may fork.
pub(crate) fn session_identity() -> Option<Digest> {
    compiler_identity(true)
}

fn compiler_identity(_pooled: bool) -> Option<Digest> {
    static EXECUTABLE_DIGEST: OnceLock<Option<Digest>> = OnceLock::new();
    *EXECUTABLE_DIGEST.get_or_init(|| {
        #[cfg(target_os = "linux")]
        let path = Path::new("/proc/self/exe");
        #[cfg(target_os = "linux")]
        if let Some(digest) = if _pooled {
            mapped_identity(path)
        } else {
            parallel_image(
                path,
                std::thread::available_parallelism().map_or(1, usize::from),
            )
        } {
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

impl TargetCache {
    pub(crate) fn database(&self) -> Option<&Arc<Database>> {
        self.db.as_ref().filter(|db| db.is_open())
    }

    pub(crate) fn component_key(&self, options: &Options, consumer: &str) -> Option<Digest> {
        self.database()?;
        let mut hash = blake3::Hasher::new();
        hash.update(b"checked-components-v10");
        hash.update(&self.configuration_context);
        encode(
            &mut hash,
            &(consumer, options.release, options.backend.name()),
        );
        Some(*hash.finalize().as_bytes())
    }

    pub(crate) fn components(
        &self,
        key: Digest,
        expected: Option<&str>,
        sibling: Option<&std::sync::Arc<crate::restart::archive::Archive>>,
    ) -> Option<std::sync::Arc<crate::restart::archive::Archive>> {
        let db = self.database()?.clone();
        crate::restart::archive::Archive::open(
            key,
            &db.read_pinned(key)?,
            expected,
            sibling,
            move |id| db.read_pinned(id),
        )
    }

    pub(crate) fn publish_components(&self, closed_library: bool) -> Option<String> {
        let (key, id, payload) = self.pending_components.as_ref()?;
        let rows = crate::restart::archive::pack(*key, payload, *id, closed_library);
        let rows = rows.into_iter().map(|(id, bytes)| (id, bytes.into()));
        self.database()?.publish(rows);
        Some(blake3::Hash::from_bytes(*id).to_hex().to_string())
    }

    /// What a session keeps of type checking, but never across a change of
    /// the compiler's target. What it serves is not read from the store, so
    /// it does not count there as used.
    pub(crate) fn resident<'s>(
        &self,
        state: &'s mut SessionBodies,
    ) -> &'s mut proverb_types::replay::ResidentBodies {
        if state.context != self.item_context {
            *state = SessionBodies {
                context: self.item_context,
                ..Default::default()
            };
        }
        &mut state.bodies
    }

    pub(crate) fn begin_session(
        &mut self,
        state: &mut SessionBodies,
        resolved: &proverb_resolve::Resolved,
        threads: usize,
    ) {
        let bodies = self.resident(state);
        bodies.advance(resolved, threads, crate::pipeline::is_generated);
        self.prior = Some(std::mem::take(bodies));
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
        let directory = blake3::Hash::from(context).to_hex();
        Some(Self {
            prior: None,
            pending_components: None,
            project_library: false,
            component_builder: None,
            db: crate::kv::open(&resolution.cache_root),
            item_context: items,
            configuration_context: context,
            directory: resolution.cache_root.join("v1").join(directory.as_str()),
            source: Mutex::default(),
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

    /// Items are addressed by the identity of their file (RFC 0056), so a
    /// module added elsewhere never moves those of another module.
    fn key(&self, stage: &str, archive: &Identity, slot: &Identity, revision: &Digest) -> Digest {
        let context = if Self::SEVERAL_STAGES.contains(&stage) {
            &self.item_context
        } else {
            &self.configuration_context
        };
        crate::kv::key(context, stage, archive, slot, revision)
    }

    /// The results of this build are right.
    pub fn publish_source_artifacts(&self) {
        let rows = std::mem::take(&mut *self.source.lock().unwrap());
        if let Some(db) = &self.db {
            db.publish(rows);
        }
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

impl proverb_types::replay::BodyReader for TargetCache {
    fn read_bodies(&self, rows: &[(Identity, Identity, Digest)]) -> Option<Vec<Option<Vec<u8>>>> {
        let keys = (rows.iter())
            .map(|(archive, slot, revision)| self.key("typed-body", archive, slot, revision))
            .collect::<Vec<_>>();
        let mut read = self.database()?.read_many(&keys)?;
        let source = self.source.lock().unwrap();
        if !source.is_empty() {
            for (row, key) in read.iter_mut().zip(&keys).filter(|(row, _)| row.is_none()) {
                *row = source.get(key).map(|bytes| bytes.to_vec());
            }
        }
        Some(read)
    }
}

impl proverb_types::replay::SourceCache for TargetCache {
    fn body_reader(&self) -> Option<&dyn proverb_types::replay::BodyReader> {
        self.database()?;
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
        let key = self.key(stage, &archive, &slot, &revision);
        let own = self.source.lock().unwrap().get(&key).cloned();
        own.map(|bytes| bytes.to_vec())
            .or_else(|| self.db.as_ref()?.read(key))
    }

    fn write(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Digest,
        bytes: Vec<u8>,
    ) {
        let key = self.key(stage, &archive, &slot, &revision);
        let bytes = Bytes::from(bytes);
        self.source.lock().unwrap().insert(key, bytes);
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
