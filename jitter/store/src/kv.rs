//! The persistent backend boundary. Engine-specific transactions and borrowed
//! pages never escape an operation. Only the compiler needs conditional writes.
use super::Store;
use crate::{Bytes, Key};
use anyhow::{Result, ensure};
use async_trait::async_trait;

/// All puts take effect in order or none do. If supplied, the guard compares
/// one existing value (None means absence) in the same transaction as the puts.
/// Use a unique generation in a mutable head if A -> B -> A must be detected.
#[derive(Clone, Default)]
pub struct Batch {
    pub guard: Option<(Key, Option<Bytes>)>,
    pub puts: Vec<(Key, Bytes)>,
}

#[async_trait]
pub trait Kv: Send + Sync + 'static {
    /// One consistent view, in request order including duplicates and misses.
    async fn read_many(&self, keys: &[Key]) -> Result<Vec<Option<Bytes>>>;
    /// False means a guard conflict with no writes. Errors are never conflicts.
    /// If cancelled after submission, check the head before retrying.
    async fn commit(&self, batch: Batch) -> Result<bool>;
}

/// A transactional engine automatically serves Jitter's simpler artifact API.
#[async_trait]
impl<T: Kv + ?Sized> Store for T {
    async fn get(&self, key: Key) -> Result<Option<Bytes>> {
        let mut rows = self.read_many(&[key]).await?;
        ensure!(rows.len() == 1, "invalid KV response length");
        Ok(rows.pop().unwrap())
    }
    async fn put(&self, key: Key, value: Bytes) -> Result<()> {
        let ok = self
            .commit(Batch {
                guard: None,
                puts: vec![(key, value)],
            })
            .await?;
        ensure!(ok, "unguarded KV commit rejected");
        Ok(())
    }
}
