//! The only production module that knows about heed. One LMDB environment
//! per cache directory per host. The fork worker never opens or inherits it.
use super::{Batch, Kv, LIMIT, decode_record};
use crate::{Bytes, Key, hash};
use anyhow::{Context, Result, ensure};
use async_trait::async_trait;
use heed::{Database, Env, EnvOpenOptions, WithoutTls, types::Bytes as Raw};
use std::{os::unix::fs::DirBuilderExt, path::PathBuf};

#[derive(Clone)]
pub struct Lmdb {
    env: Env<WithoutTls>,
    db: Database<Raw, Raw>,
}

impl Lmdb {
    /// Single-key read for synchronous callers already on a blocking thread.
    /// Copy the checked payload before closing the transaction. Async callers
    /// should use Kv::read_many to keep page faults off the executor.
    pub fn read_blocking(&self, key: &Key) -> Result<Option<Vec<u8>>> {
        let txn = self.env.read_txn()?;
        self.db
            .get(&txn, key)?
            .map(|record| decode_record(key, record))
            .transpose()
    }

    /// Open once per process and share clones. The map reserves address space
    /// on demand. The disk file grows as pages are committed.
    ///
    /// # Safety
    /// Use a private trusted local directory. All users of this environment
    /// must use LMDB locking. Never truncate, replace or externally mutate
    /// either database file while open, or reuse the mapping after fork.
    pub async unsafe fn open(root: impl Into<PathBuf>) -> Result<Self> {
        let path = root.into().join("lmdb-v1");
        tokio::task::spawn_blocking(move || {
            std::fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(&path)?;
            let mut options = EnvOpenOptions::new().read_txn_without_tls();
            options.map_size(4 * 1024 * 1024 * 1024).max_readers(512);
            // SAFETY: caller upholds the local filesystem and locking contract.
            let env = unsafe { options.open(&path) }
                .with_context(|| format!("opening LMDB at {}", path.display()))?;
            let txn = env.read_txn()?;
            let db = env
                .open_database::<Raw, Raw>(&txn, None)?
                .context("missing main database")?;
            txn.commit()?;
            Ok(Self { env, db })
        })
        .await?
    }
}

#[async_trait]
impl Kv for Lmdb {
    async fn read_many(&self, keys: &[Key]) -> Result<Vec<Option<Bytes>>> {
        if keys.is_empty() {
            return Ok(vec![]);
        }
        let this = self.clone();
        let keys = keys.to_vec();
        tokio::task::spawn_blocking(move || {
            let txn = this.env.read_txn()?;
            keys.into_iter()
                .map(|k| {
                    this.db
                        .get(&txn, &k)?
                        .map(|r| decode_record(&k, r))
                        .transpose()
                })
                .collect()
        })
        .await?
    }

    async fn commit(&self, batch: Batch) -> Result<bool> {
        let this = self.clone();
        tokio::task::spawn_blocking(move || {
            // Do the copying and hashing before taking LMDB's single writer.
            let mut rows = Vec::with_capacity(batch.puts.len());
            for (key, data) in batch.puts {
                ensure!(
                    data.len() as u64 <= LIMIT,
                    "artifact too large for disk cache"
                );
                let mut record = Vec::with_capacity(32 + data.len());
                record.extend_from_slice(&hash(&[&key, &data]));
                record.extend_from_slice(&data);
                rows.push((key, record));
            }
            let mut txn = this.env.write_txn()?;
            if let Some((key, expected)) = batch.guard {
                let current = this
                    .db
                    .get(&txn, &key)?
                    .map(|r| decode_record::<Bytes>(&key, r))
                    .transpose()?;
                if current != expected {
                    return Ok(false);
                }
            }
            for (key, record) in rows {
                this.db.put(&mut txn, &key, &record)?;
            }
            txn.commit()?;
            Ok(true)
        })
        .await?
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Store;

    #[tokio::test]
    async fn blocking_read_observes_only_committed_batches() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let db = unsafe { Lmdb::open(dir.path()).await? };
        let key = [1; 32];
        assert_eq!(db.read_blocking(&key)?, None);
        db.put(key, Bytes::from([1])).await?;
        let first = db.read_blocking(&key)?;
        let batch = Batch {
            guard: Some((key, None)),
            puts: vec![(key, Bytes::from([2]))],
        };
        assert!(!db.commit(batch).await?);
        assert_eq!(db.read_blocking(&key)?, Some(vec![1]));
        db.put(key, Bytes::from([3])).await?;
        assert_eq!(db.read_blocking(&key)?, Some(vec![3]));
        assert_eq!(first, Some(vec![1]));
        Ok(())
    }

    #[tokio::test]
    async fn damaged_or_misplaced_records_are_rejected_and_repairable() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let db = unsafe { Lmdb::open(dir.path()).await? };
        db.put([1; 32], Bytes::from([1])).await?;
        {
            let mut tx = db.env.write_txn()?;
            let record = db.db.get(&tx, &[1; 32])?.unwrap().to_vec();
            db.db.put(&mut tx, &[2; 32], &record)?;
            db.db.put(&mut tx, &[1; 32], b"short")?;
            tx.commit()?;
        }
        for k in [[1; 32], [2; 32]] {
            assert!(db.get(k).await.is_err());
            assert!(db.read_blocking(&k).is_err());
            db.put(k, Bytes::from([5])).await?;
            assert_eq!(db.get(k).await?, Some(Bytes::from([5])));
            assert_eq!(db.read_blocking(&k)?, Some(vec![5]));
        }
        Ok(())
    }
}
