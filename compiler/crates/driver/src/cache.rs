//! Local, versioned build artifacts. Failed computations leave no receipt.
use crate::build::Scratch;
use crate::build_options::Options;
use crate::manifest::{Resolution, Selected};
use crate::timings::Timings;
use proverb_core::check_memo::CheckMemo;
use proverb_resolve::CrateEdges;
use proverb_syntax::{Parsed, parse_module};
use serde::{Serialize, de::DeserializeOwned};
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::Read;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

type Digest = [u8; 32];
use proverb_types::identity::Identity;

pub struct TargetCache {
    directory: PathBuf,
    /// What every configuration of the same packages and target shares:
    /// the per-item stages, whose keys already cover each item's selected
    /// text, so a configuration that selects the same item reuses it
    /// (`issues/configuration-in-every-key.md`).
    shared: PathBuf,
    shared_context: Digest,
    /// What every build with this compiler and target shares: the stages
    /// keyed by identity and recorded dependencies (RFC 0056), whatever
    /// the packages, their layout or the configuration.
    items: PathBuf,
    source: Mutex<BTreeMap<(&'static str, Identity), SourceArchive>>,
}

pub(crate) fn compiler() -> Option<Digest> {
    static EXECUTABLE_DIGEST: OnceLock<Option<Digest>> = OnceLock::new();
    *EXECUTABLE_DIGEST.get_or_init(|| {
        let mut hash = blake3::Hasher::new();
        hash.update_reader(File::open(std::env::current_exe().ok()?).ok()?)
            .ok()?;
        Some(*hash.finalize().as_bytes())
    })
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
    pub fn source_memo(&self) -> CheckMemo {
        CheckMemo::new(
            self.shared_context,
            self.read_shared("source-core.json").unwrap_or_default(),
        )
    }

    pub fn save_source_memo(&self, memo: CheckMemo) {
        if memo.checked != 0 {
            self.write_shared("source-core.json", &memo.receipts());
        }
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
            directory: at(context),
            shared: at(shared_context),
            shared_context,
            items: at(items),
            source: Mutex::default(),
        })
    }

    pub fn checked<'a>(
        &self,
        program: &'a proverb_core::Program,
        threads: usize,
        timings: &mut Timings,
    ) -> Result<proverb_erase::Checked<'a>, proverb_erase::Error> {
        let mut memo = CheckMemo::new(
            self.shared_context,
            self.read_shared("core.json").unwrap_or_default(),
        );
        let result = timings.measure("core-check+erase-prepare", || {
            proverb_erase::Checked::with_memo(program, threads, &mut memo)
        });
        timings.reuse("core-check", memo.reused, memo.checked);
        if result.is_ok() && memo.checked != 0 {
            self.write_shared("core.json", &memo.receipts());
        }
        result
    }

    pub fn read<T: DeserializeOwned>(&self, name: &str) -> Option<T> {
        serde_json::from_slice(&read(&self.directory.join(name))?).ok()
    }

    pub fn write(&self, name: &str, value: &impl Serialize) {
        if let Ok(bytes) = serde_json::to_vec(value) {
            write(&self.directory.join(name), &bytes);
        }
    }

    /// A whole-program memo of per-item receipts, shared by configurations.
    fn read_shared<T: DeserializeOwned>(&self, name: &str) -> Option<T> {
        serde_json::from_slice(&read(&self.shared.join(name))?).ok()
    }

    fn write_shared(&self, name: &str, value: &impl Serialize) {
        if let Ok(bytes) = serde_json::to_vec(value) {
            write(&self.shared.join(name), &bytes);
        }
    }

    pub fn read_keyed<T: DeserializeOwned>(&self, name: &str, key: Digest) -> Option<T> {
        let mut file = File::open(self.directory.join(name)).ok()?;
        let mut stored = [0; 32];
        file.read_exact(&mut stored).ok()?;
        if stored != key {
            return None;
        }
        let mut wire = Vec::with_capacity(usize::try_from(file.metadata().ok()?.len()).ok()?);
        wire.extend_from_slice(&stored);
        file.read_to_end(&mut wire).ok()?;
        let verified = verify(wire)?;
        serde_json::from_slice(verified.get(key.len()..)?).ok()
    }

    pub fn write_keyed(&self, name: &str, key: Digest, value: &impl Serialize) {
        let mut wire = key.to_vec();
        if serde_json::to_writer(&mut wire, value).is_ok() {
            write(&self.directory.join(name), &wire);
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

    /// The stages keyed by what an item is, whatever the configuration:
    /// their revisions hash the item's selected text, its bindings and the
    /// target. Machine code stays with its configuration.
    const SHARED_STAGES: [&str; 3] = ["module-signatures", "typed-body", "lowered-body"];

    /// The stages whose entries are filed by what they recorded (RFC
    /// 0056): one identity keeps an entry for each text and each set of
    /// revisions its dependencies had.
    const SEVERAL_STAGES: [&str; 1] = ["typed-body"];

    /// Archives are addressed by their file's identity (RFC 0056), so a
    /// module added elsewhere never moves another module's archive.
    fn source_archive(&self, stage: &str, archive: &Identity) -> PathBuf {
        let directory = if Self::SEVERAL_STAGES.contains(&stage) {
            &self.items
        } else if Self::SHARED_STAGES.contains(&stage) {
            &self.shared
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
            let size = entries.iter().map(|(_, _, bytes)| 72 + bytes.len()).sum();
            let mut wire = Vec::with_capacity(size);
            for (slot, key, bytes) in entries {
                wire.extend_from_slice(&slot);
                wire.extend_from_slice(&key);
                wire.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
                wire.extend_from_slice(bytes);
            }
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

impl proverb_types::replay::SourceCache for TargetCache {
    fn read(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Digest,
    ) -> Option<Vec<u8>> {
        let mut groups = self.source.lock().unwrap();
        let archive = groups.entry((stage, archive)).or_insert_with(|| {
            read(&self.source_archive(stage, &archive))
                .and_then(SourceArchive::decode)
                .unwrap_or_default()
        });
        if let Some(bytes) = archive.pending.get(&(slot, revision)) {
            return Some(bytes.clone());
        }
        let range = archive.entries.get(&(slot, revision))?;
        Some(archive.bytes[range.clone()].to_vec())
    }

    fn write(
        &self,
        stage: &'static str,
        archive: Identity,
        slot: Identity,
        revision: Digest,
        bytes: Vec<u8>,
    ) {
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
