//! Independent, immutable artifacts. A successful subset is useful after
//! partial publication. This adapter intentionally does not implement Kv.
use crate::{Bytes, Key, LIMIT, Store, decode_record, hash};
use ::gravel::{DBOptions, ShardOptions, ShardedDB};
use anyhow::{Context, Result, ensure};
use async_trait::async_trait;
use bytes::Bytes as Buffer;
use std::{
    path::Path,
    sync::atomic::{AtomicU64, Ordering::Relaxed},
    time::Instant,
};
use tokio::sync::RwLock;

pub struct Gravel {
    // Only shutdown takes the write side. Reads and publications share it.
    db: RwLock<Option<ShardedDB>>,
    read_batches: AtomicU64,
    reads: AtomicU64,
    hits: AtomicU64,
    puts: AtomicU64,
    batches: AtomicU64,
    read_ns: AtomicU64,
    payload_bytes: AtomicU64,
    decode_ns: AtomicU64,
    response_ns: AtomicU64,
    write_ns: AtomicU64,
    errors: AtomicU64,
}

#[derive(Debug, Default)]
pub struct GravelStats {
    pub read_batches: u64,
    pub reads: u64,
    pub hits: u64,
    pub puts: u64,
    pub batches: u64,
    pub read_ns: u64,
    pub payload_bytes: u64,
    pub decode_ns: u64,
    pub response_ns: u64,
    pub write_ns: u64,
    pub errors: u64,
}

impl Gravel {
    /// One owner process per private cache root. Logical shards persist
    /// across invocations, independently of the number of worker threads.
    pub async fn open(root: impl AsRef<Path>, workers: usize) -> Result<Self> {
        let path = root.as_ref().join("gravel-v1");
        let mut dir = tokio::fs::DirBuilder::new();
        dir.recursive(true);
        #[cfg(unix)]
        dir.mode(0o700);
        dir.create(&path).await?;
        let mut options = ShardOptions::new(DBOptions::new(path, 3, 4 << 20, 8), workers);
        options.shards = 16;
        options.lazy_open = true;
        let db = ShardedDB::open(options).await?;
        Ok(Self {
            db: RwLock::new(Some(db)),
            read_batches: 0.into(),
            reads: 0.into(),
            hits: 0.into(),
            puts: 0.into(),
            batches: 0.into(),
            read_ns: 0.into(),
            payload_bytes: 0.into(),
            decode_ns: 0.into(),
            response_ns: 0.into(),
            write_ns: 0.into(),
            errors: 0.into(),
        })
    }

    /// Consume counters at a quiescent request boundary. Work can overlap.
    pub fn take_stats(&self) -> GravelStats {
        GravelStats {
            read_batches: self.read_batches.swap(0, Relaxed),
            reads: self.reads.swap(0, Relaxed),
            hits: self.hits.swap(0, Relaxed),
            puts: self.puts.swap(0, Relaxed),
            batches: self.batches.swap(0, Relaxed),
            read_ns: self.read_ns.swap(0, Relaxed),
            payload_bytes: self.payload_bytes.swap(0, Relaxed),
            decode_ns: self.decode_ns.swap(0, Relaxed),
            response_ns: self.response_ns.swap(0, Relaxed),
            write_ns: self.write_ns.swap(0, Relaxed),
            errors: self.errors.swap(0, Relaxed),
        }
    }

    /// Drain and sync WALs without forcing a run per touched shard.
    pub async fn shutdown(&self) -> Result<()> {
        if let Some(db) = self.db.write().await.take() {
            db.shutdown().await?;
        }
        Ok(())
    }

    /// Never put a mutable head or a conditionally visible group here.
    /// A failure can leave some or all keys readable on a subsequent run.
    pub async fn publish(&self, puts: Vec<(Key, Bytes)>) -> Result<()> {
        if puts.is_empty() {
            return Ok(());
        }
        let start = Instant::now();
        self.batches.fetch_add(1, Relaxed);
        self.puts.fetch_add(puts.len() as u64, Relaxed);
        let result = async {
            let mut rows = Vec::with_capacity(puts.len());
            for (key, data) in puts {
                ensure!(
                    data.len() as u64 <= LIMIT,
                    "artifact too large for disk cache"
                );
                let mut record = Vec::with_capacity(32 + data.len());
                record.extend_from_slice(&hash(&[&key, &data]));
                record.extend_from_slice(&data);
                rows.push((Buffer::copy_from_slice(&key), Buffer::from(record)));
            }
            let guard = self.db.read().await;
            guard
                .as_ref()
                .context("Gravel cache closed")?
                .put_many(rows)
                .await?;
            Ok(())
        }
        .await;
        self.write_ns
            .fetch_add(start.elapsed().as_nanos() as u64, Relaxed);
        if result.is_err() {
            self.errors.fetch_add(1, Relaxed);
        }
        result
    }
    // Include checksum validation and conversion into the requested
    // owned type. Only successful rows contribute payload bytes.
    fn decode<T: for<'a> From<&'a [u8]>>(&self, key: &Key, record: &[u8]) -> Result<T> {
        let start = Instant::now();
        let result = decode_record(key, record);
        self.decode_ns
            .fetch_add(start.elapsed().as_nanos() as u64, Relaxed);
        if result.is_ok() {
            self.payload_bytes
                .fetch_add((record.len() - 32) as u64, Relaxed);
        }
        result
    }

    /// Submit one request per owner. A bad envelope invalidates only its
    /// row. A failed transport leaves the caller free to retry point reads.
    pub async fn read_many(&self, keys: &[Key]) -> Result<Vec<Option<Vec<u8>>>> {
        if keys.is_empty() {
            return Ok(Vec::new());
        }
        let start = Instant::now();
        self.read_batches.fetch_add(1, Relaxed);
        self.reads.fetch_add(keys.len() as u64, Relaxed);
        let result = async {
            let points = keys
                .iter()
                .map(|k| (Buffer::copy_from_slice(k), 0))
                .collect::<Vec<_>>();
            let guard = self.db.read().await;
            let db = guard.as_ref().context("Gravel cache closed")?;
            let sent = Instant::now();
            let records = db.get_many(&points).await;
            self.response_ns
                .fetch_add(sent.elapsed().as_nanos() as u64, Relaxed);
            let records = records?;
            ensure!(records.len() == keys.len(), "incomplete Gravel response");
            Ok(keys
                .iter()
                .zip(records)
                .map(|(k, r)| match self.decode(k, &r?) {
                    Ok(data) => {
                        self.hits.fetch_add(1, Relaxed);
                        Some(data)
                    }
                    Err(_) => {
                        self.errors.fetch_add(1, Relaxed);
                        None
                    }
                })
                .collect())
        }
        .await;
        self.read_ns
            .fetch_add(start.elapsed().as_nanos() as u64, Relaxed);
        if result.is_err() {
            self.errors.fetch_add(1, Relaxed);
        }
        result
    }

    /// Decode directly into the caller's owned buffer (Vec or Arc).
    pub async fn read<T: for<'a> From<&'a [u8]>>(&self, key: Key) -> Result<Option<T>> {
        let start = Instant::now();
        self.reads.fetch_add(1, Relaxed);
        let result = async {
            let guard = self.db.read().await;
            let db = guard.as_ref().context("Gravel cache closed")?;
            // get_key hashes once and queues directly on the shard owner.
            let lookup = Buffer::copy_from_slice(&key);
            let sent = Instant::now();
            let response = db.get_key(&lookup).await;
            self.response_ns
                .fetch_add(sent.elapsed().as_nanos() as u64, Relaxed);
            response?
                .map(|record| self.decode(&key, &record))
                .transpose()
        }
        .await;
        self.read_ns
            .fetch_add(start.elapsed().as_nanos() as u64, Relaxed);
        match &result {
            Ok(Some(_)) => {
                self.hits.fetch_add(1, Relaxed);
            }
            Err(_) => {
                self.errors.fetch_add(1, Relaxed);
            }
            _ => {}
        }
        result
    }
}
#[async_trait]
impl Store for Gravel {
    async fn get(&self, key: Key) -> Result<Option<Bytes>> {
        self.read(key).await
    }
    async fn put(&self, key: Key, data: Bytes) -> Result<()> {
        self.publish(vec![(key, data)]).await
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[tokio::test]
    async fn lazy_open_partial_batches_and_wal_handoff() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = Gravel::open(dir.path(), 2).await?;
        let root = dir.path().join("gravel-v1");
        assert!(Gravel::open(dir.path(), 1).await.is_err());
        let good = [0; 32];
        let (bad, id) = {
            let db = cache.db.read().await;
            let db = db.as_ref().unwrap();
            let id = db.shard_for(&good);
            (1..=255)
                .map(|i| [i; 32])
                .map(|k| (k, db.shard_for(&k)))
                .find(|(_, shard)| *shard != id)
                .unwrap()
        };
        let blocked = root.join(format!("shard-{id:05}"));
        assert!(!blocked.exists());
        std::fs::write(&blocked, b"not a directory")?;
        let value = Bytes::from(&b"live"[..]);
        assert!(
            cache
                .publish(vec![(good, value.clone()), (bad, value.clone())])
                .await
                .is_err()
        );
        assert_eq!(cache.get(good).await?, Some(value.clone()));
        let stats = cache.take_stats();
        assert_eq!((stats.errors, stats.payload_bytes), (1, 4));
        assert_eq!(cache.take_stats().payload_bytes, 0);
        cache.shutdown().await?;
        assert!(cache.get(good).await.is_err());
        std::fs::remove_file(blocked)?;
        let reopened = Gravel::open(dir.path(), 1).await?;
        assert_eq!(reopened.get(bad).await?, None);
        assert_eq!(reopened.get(good).await?, Some(value));
        reopened.shutdown().await
    }

    #[tokio::test]
    async fn reject_misdirected_records() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let cache = Gravel::open(dir.path(), 1).await?;
        let other = [7; 32];
        let key = [8; 32];
        let record = [hash(&[&other, b"payload"]).as_slice(), b"payload"].concat();
        cache
            .db
            .read()
            .await
            .as_ref()
            .unwrap()
            .put_many([(Buffer::copy_from_slice(&key), record.into())])
            .await?;
        assert!(cache.get(key).await.is_err());
        cache.put(other, Bytes::from(&b"valid"[..])).await?;
        cache.take_stats();
        assert_eq!(
            cache.read_many(&[other, key, [9; 32], other]).await?,
            [Some(b"valid".to_vec()), None, None, Some(b"valid".to_vec())]
        );
        let s = cache.take_stats();
        assert_eq!(s.payload_bytes, 10);
        assert!(s.decode_ns + s.response_ns <= s.read_ns);
        assert_eq!((s.read_batches, s.reads, s.hits, s.errors), (1, 4, 2, 1));
        cache.shutdown().await
    }
}
