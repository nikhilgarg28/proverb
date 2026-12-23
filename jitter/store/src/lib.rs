//! Private local storage for versioned compiler records and native artifacts.
#[cfg(feature = "gravel")]
mod gravel;
mod kv;
#[cfg(feature = "gravel")]
pub use bytes::Bytes as GravelView;
#[cfg(feature = "gravel")]
pub use gravel::{Gravel, GravelStats};
#[cfg(feature = "lmdb")]
mod lmdb;
pub type Bytes = std::sync::Arc<[u8]>;
pub type Key = [u8; 32];
pub fn hash(fields: &[&[u8]]) -> Key {
    let mut h = blake3::Hasher::new();
    for part in fields {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    h.finalize().into()
}

use anyhow::{Result, ensure};
use async_trait::async_trait;
pub use kv::{Batch, Kv};
#[cfg(feature = "lmdb")]
pub use lmdb::Lmdb;
use std::{
    collections::{HashMap, VecDeque},
    io::{ErrorKind, Read, Write},
    path::PathBuf,
    sync::Mutex,
};
#[async_trait]
pub trait Store: Send + Sync + 'static {
    async fn get(&self, key: Key) -> Result<Option<Bytes>>;
    /// Optional best-effort reads of independent immutable objects in key order.
    async fn preload(&self, _keys: &[Key], _max_bytes: usize) -> Result<Vec<Option<Bytes>>> {
        Ok(Vec::new())
    }
    async fn put(&self, key: Key, data: Bytes) -> Result<()>;
}
#[derive(Default)]
struct Entries {
    map: HashMap<Key, Bytes>,
    order: VecDeque<Key>,
    used: usize,
}
/// FIFO byte budget on immutable payloads. At least 128 bytes charged per key.
pub struct Memory {
    budget: usize,
    entries: Mutex<Entries>,
}
impl Default for Memory {
    fn default() -> Self {
        Self::new(64 * 1024 * 1024)
    }
}
impl Memory {
    pub fn new(budget: usize) -> Self {
        Self {
            budget,
            entries: Mutex::default(),
        }
    }
}
#[async_trait]
impl Store for Memory {
    async fn get(&self, key: Key) -> Result<Option<Bytes>> {
        Ok(self.entries.lock().unwrap().map.get(&key).cloned())
    }
    async fn put(&self, key: Key, data: Bytes) -> Result<()> {
        let size = data.len().max(128);
        let mut e = self.entries.lock().unwrap();
        if let Some(old) = e.map.remove(&key) {
            e.order.retain(|k| k != &key);
            e.used -= old.len().max(128);
        }
        if size > self.budget {
            return Ok(());
        }
        while e.used > self.budget - size {
            let first = e.order.pop_front().unwrap();
            e.used -= e.map.remove(&first).unwrap().len().max(128);
        }
        e.used += size;
        e.order.push_back(key);
        e.map.insert(key, data);
        Ok(())
    }
}

/// Only use a private trusted directory. A checksum detects accidental corruption.
pub struct Disk {
    path: PathBuf,
    hot: Memory,
}
const LIMIT: u64 = 64 * 1024 * 1024;
fn decode_record<'a, T: From<&'a [u8]>>(key: &Key, record: &'a [u8]) -> Result<T> {
    ensure!(
        (32..=LIMIT + 32).contains(&(record.len() as u64)),
        "invalid record size"
    );
    let (digest, data) = record.split_at(32);
    ensure!(hash(&[key, data]) == digest, "cache checksum mismatch");
    Ok(T::from(data))
}
impl Disk {
    pub async fn open(path: impl Into<PathBuf>) -> Result<Self> {
        let path = path.into();
        tokio::fs::create_dir_all(&path).await?;
        Ok(Self {
            path,
            hot: Memory::default(),
        })
    }
    fn path(&self, key: Key) -> PathBuf {
        self.path
            .join(blake3::Hash::from_bytes(key).to_hex().as_str())
    }
}
#[async_trait]
impl Store for Disk {
    async fn get(&self, key: Key) -> Result<Option<Bytes>> {
        if let Some(bytes) = self.hot.get(key).await? {
            return Ok(Some(bytes));
        }
        let path = self.path(key);
        let value = tokio::task::spawn_blocking(move || -> Result<Option<Bytes>> {
            let f = match std::fs::File::open(path) {
                Ok(f) => f,
                Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
                Err(e) => return Err(e.into()),
            };
            let mut record = Vec::new();
            f.take(LIMIT + 33).read_to_end(&mut record)?;
            Ok(Some(decode_record(&key, &record)?))
        })
        .await??;
        if let Some(ref data) = value {
            self.hot.put(key, data.clone()).await?;
        }
        Ok(value)
    }
    async fn put(&self, key: Key, data: Bytes) -> Result<()> {
        self.hot.put(key, data.clone()).await?;
        let path = self.path(key);
        tokio::task::spawn_blocking(move || {
            ensure!(
                data.len() as u64 <= LIMIT,
                "artifact too large for disk cache"
            );
            let mut tmp = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
            tmp.write_all(&hash(&[&key, &data]))?;
            tmp.write_all(&data)?;
            tmp.persist(path)?;
            Ok(())
        })
        .await?
    }
}

/// A bounded read-through cache for immutable compiler inputs and artifacts.
/// Read mutable revision heads directly from Kv, never through this wrapper.
pub struct Cached {
    backing: std::sync::Arc<dyn Store>,
    hot: Memory,
}
impl Cached {
    pub fn new(backing: std::sync::Arc<dyn Store>) -> Self {
        Self {
            backing,
            hot: Memory::default(),
        }
    }
}
#[async_trait]
impl Store for Cached {
    async fn get(&self, key: Key) -> Result<Option<Bytes>> {
        if let Some(bytes) = self.hot.get(key).await? {
            return Ok(Some(bytes));
        }
        let value = self.backing.get(key).await?;
        if let Some(ref bytes) = value {
            self.hot.put(key, bytes.clone()).await?;
        }
        Ok(value)
    }
    async fn put(&self, key: Key, data: Bytes) -> Result<()> {
        self.backing.put(key, data.clone()).await?;
        self.hot.put(key, data).await
    }
}

/// Immutable erased IR shared by eager builds, prewarming and Jitter.
/// A change to the wire schema belongs in `compiler`. A change only to
/// the native backend leaves this slot intact. No execution engine or
/// LLVM installation is needed to populate a slot from an eager build.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IrSlot(Key);

impl IrSlot {
    pub fn new(compiler: &str, name: &str, input: &[u8], environment: &Key) -> Self {
        Self::from_digest(compiler, name, blake3::hash(input).as_bytes(), environment)
    }

    /// As `new`, given BLAKE3 of the input bytes.
    pub fn from_digest(compiler: &str, name: &str, input_digest: &Key, environment: &Key) -> Self {
        Self(hash(&[
            b"jitter/ir/v1",
            compiler.as_bytes(),
            name.as_bytes(),
            input_digest,
            environment,
        ]))
    }

    pub fn key(self) -> Key {
        self.0
    }

    /// Call only after the compiler produced the complete record for
    /// these inputs. The format is private to the embedding compiler.
    pub async fn publish(self, store: &dyn Store, bytes: Bytes) -> Result<()> {
        store.put(self.0, bytes).await
    }
}
