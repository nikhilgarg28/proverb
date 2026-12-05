//! Local, versioned build artifacts. Failed computations leave no receipt.
use crate::build::Scratch;
use crate::build_options::Options;
use crate::manifest::{Resolution, Selected};
use crate::timings::Timings;
use proverb_core::check_memo::CheckMemo;
use proverb_resolve::CrateEdges;
use proverb_syntax::{Parsed, parse_module};
use serde::{Serialize, de::DeserializeOwned};
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

type Digest = [u8; 32];

pub struct TargetCache {
    directory: PathBuf,
    context: Digest,
}

fn compiler() -> Option<Digest> {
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
    pub fn new(
        resolution: &Resolution,
        units: &[&Selected],
        edges: &[CrateEdges],
        options: &Options,
    ) -> Option<Self> {
        let mut hash = blake3::Hasher::new();
        hash.update(&compiler()?);
        encode(
            &mut hash,
            &(options.target, options.test_build, options.needs_entry()),
        );
        encode(&mut hash, &units.len());
        for (unit, edges) in units.iter().zip(edges) {
            let root = unit.root.source()?;
            // Use encoded path bytes to preserve all supported local path names.
            encode(
                &mut hash,
                &(
                    unit.manifest.as_os_str().as_encoded_bytes(),
                    root.as_os_str().as_encoded_bytes(),
                    &unit.name,
                    unit.library,
                    unit.test_build,
                ),
            );
            for atoms in [&unit.configuration.declared, &unit.configuration.enabled] {
                encode(&mut hash, &atoms.len());
                for atom in atoms {
                    use proverb_syntax::configuration::Atom;
                    match atom {
                        Atom::Flag(flag) => encode(&mut hash, &(flag,)),
                        Atom::Value(key, value) => encode(&mut hash, &(key, value)),
                    }
                }
            }
            encode(&mut hash, &(edges.library, edges.aliases.len()));
            for (alias, (id, public)) in &edges.aliases {
                encode(&mut hash, &(alias, id.0, public));
            }
        }
        let context = *hash.finalize().as_bytes();
        let directory = resolution
            .cache_root
            .join("v1")
            .join(blake3::Hash::from(context).to_hex().as_str());
        Some(Self { directory, context })
    }

    pub fn checked<'a>(
        &self,
        program: &'a proverb_core::Program,
        threads: usize,
        timings: &mut Timings,
    ) -> Result<proverb_erase::Checked<'a>, proverb_erase::Error> {
        let mut memo = CheckMemo::new(self.context, self.read("core.json").unwrap_or_default());
        let result = timings.measure("core-check+erase-prepare", || {
            proverb_erase::Checked::with_memo(program, threads, &mut memo)
        });
        timings.reuse("core-check", memo.reused, memo.checked);
        if result.is_ok() && memo.checked != 0 {
            self.write("core.json", &memo.receipts());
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

    pub fn object(&self, key: blake3::Hash) -> PathBuf {
        self.directory.join(format!("{}.o", key.to_hex()))
    }
}

impl proverb_backend_cranelift::FunctionCache for TargetCache {
    fn read(&self, key: &[u8]) -> Option<Vec<u8>> {
        read(
            &self
                .directory
                .join(format!("function-{}", blake3::hash(key).to_hex())),
        )
    }

    fn write(&self, key: &[u8], bytes: &[u8]) {
        write(
            &self
                .directory
                .join(format!("function-{}", blake3::hash(key).to_hex())),
            bytes,
        );
    }
}

/// The checksum also rejects partial writes and corrupt artifacts on disk.
pub fn read(path: &Path) -> Option<Vec<u8>> {
    let mut file = fs::read(path).ok()?;
    let offset = file.len().checked_sub(32)?;
    let (bytes, checksum) = file.split_at(offset);
    if blake3::hash(bytes).as_bytes() != checksum {
        return None;
    }
    file.truncate(offset);
    Some(file)
}

pub fn write(path: &Path, bytes: &[u8]) {
    use std::io::Write;
    let Ok(scratch) = Scratch::new(path) else {
        return;
    };
    let pending = scratch.path.join("data");
    let _ = (|| {
        let mut stream = File::create(&pending)?;
        stream.write_all(bytes)?;
        stream.write_all(blake3::hash(bytes).as_bytes())?;
        drop(stream);
        fs::rename(&pending, path)
    })();
    let _ = fs::remove_dir_all(scratch.path);
}
