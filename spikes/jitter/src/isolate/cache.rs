//! Keep a bounded hot set of templates. Eviction never retargets live tests.
use super::{Image, Limits, Pool};
use crate::{Key, Program, hash};
use anyhow::{Context, Result, ensure};
use std::{
    collections::VecDeque,
    sync::{Arc, Mutex},
};
use tokio::sync::OnceCell;

type Slot = Arc<OnceCell<Arc<Image>>>;

/// A process-local LRU for one pool, launch configuration and set of roots.
/// Pin an image with its Arc while running a batch. On saturation the caller
/// can release another batch or defer admission without blocking the runtime.
pub struct ImageCache {
    pool: Pool,
    capacity: usize,
    roots: Vec<String>,
    limits: Limits,
    entries: Mutex<VecDeque<(Key, Slot)>>,
}

impl ImageCache {
    pub fn new(pool: Pool, capacity: usize, roots: Vec<String>, limits: Limits) -> Result<Self> {
        ensure!(capacity > 0, "image cache must admit at least one template");
        Ok(Self {
            pool,
            capacity,
            roots,
            limits,
            entries: Mutex::default(),
        })
    }

    /// Identifies program contents under this service's compiler, ABI and
    /// codegen identities. Link progress is deliberately absent from the key.
    pub fn key(&self, program: &Program) -> Key {
        hash(&[&self.pool.client.build, &program.digest])
    }

    pub async fn get(&self, program: Program) -> Result<Arc<Image>> {
        let key = self.key(&program);
        let mut retired = None;
        let slot = {
            let mut entries = self.entries.lock().unwrap();
            let hit = entries
                .iter()
                .position(|(id, _)| *id == key)
                .and_then(|i| entries.remove(i))
                .map(|(_, s)| s);
            let slot = match hit {
                Some(slot) if slot.get().is_some_and(|i| !i.is_live()) => {
                    retired = Some(slot);
                    Slot::default()
                }
                Some(slot) => slot,
                None => {
                    if entries.len() == self.capacity {
                        let i = entries
                            .iter()
                            .position(|(_, slot)| {
                                // A concurrent get pins its OnceCell, and an
                                // outstanding run pins its returned image.
                                Arc::strong_count(slot) == 1
                                    && slot.get().is_none_or(|img| Arc::strong_count(img) == 1)
                            })
                            .context("all image cache slots pinned")?;
                        retired = entries.remove(i).map(|(_, s)| s);
                    }
                    Slot::default()
                }
            };
            entries.push_back((key, slot.clone()));
            slot
        };
        // Process teardown and async preparation both happen outside the lock.
        drop(retired);
        let image = slot
            .get_or_try_init(|| self.pool.prepare(program, &self.roots, self.limits.clone()))
            .await?;
        Ok(image.clone())
    }
}
