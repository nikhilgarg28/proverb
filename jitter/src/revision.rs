//! Immutable compiler inputs, pinned until the last user of an image exits.
use crate::{Function, Program, valid_name};
use anyhow::{Context, Result, ensure};
use async_trait::async_trait;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

/// Writable storage of an image. It is zero when a run starts, and what a
/// run writes to it no other sees. The name excludes the `jitter_data_`
/// prefix. Include layout in every reader's ABI key.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Zeroed {
    pub name: String,
    pub bytes: usize,
    pub align: usize,
}

/// Storage has to fit in memory also where nothing reads it.
pub(crate) fn allocation_size(size: usize, align: usize) -> Result<usize> {
    ensure!(
        size > 0 && align.is_power_of_two(),
        "invalid image data layout"
    );
    size.checked_add(align - 1)
        .filter(|n| *n <= isize::MAX as usize)
        .context("image data too large")
}

/// Constant data, placed in memory when the first body that reads it is
/// linked. No run can write to it.
pub struct Initializer {
    pub align: usize,
    pub(crate) size: usize,
    contents: Contents,
    /// Ordered, non-overlapping byte offsets of native function pointers.
    /// Each target names a lazy call gate in this revision.
    pub functions: Vec<(u32, String)>,
}

type Load = Box<dyn FnOnce() -> Result<Vec<u8>> + Send + Sync>;
enum Contents {
    Ready(Vec<u8>),
    Pending(std::sync::LazyLock<Result<Vec<u8>>, Load>),
}

impl Initializer {
    pub fn new(align: usize, bytes: Vec<u8>, functions: Vec<(u32, String)>) -> Self {
        Self {
            align,
            size: bytes.len(),
            contents: Contents::Ready(bytes),
            functions,
        }
    }

    /// The provider is pinned to this immutable revision. Concurrent runs
    /// share one result. Qualification must precede publication.
    pub fn deferred(
        size: usize,
        align: usize,
        load: impl FnOnce() -> Result<Vec<u8>> + Send + Sync + 'static,
    ) -> Self {
        Self {
            size,
            align,
            functions: Vec::new(),
            contents: Contents::Pending(std::sync::LazyLock::new(Box::new(load))),
        }
    }

    /// Inspect a successful load without starting one.
    pub fn is_materialized(&self) -> bool {
        match &self.contents {
            Contents::Ready(_) => true,
            Contents::Pending(load) => {
                matches!(std::sync::LazyLock::get(load), Some(Ok(bytes)) if bytes.len() == self.size)
            }
        }
    }

    pub(crate) fn bytes(&self) -> Result<&[u8]> {
        let bytes = match &self.contents {
            Contents::Ready(bytes) => bytes,
            Contents::Pending(load) => load.as_ref().map_err(|e| anyhow::anyhow!("{e:#}"))?,
        };
        ensure!(
            bytes.len() == self.size,
            "initializer size differs from its declaration"
        );
        Ok(bytes)
    }
}

/// A revision must keep answering from the same inputs after subsequent edits.
/// Include all codegen dependencies in the function environment when
/// constructing Function values.
#[async_trait]
pub trait Revision: Send + Sync + 'static {
    async fn resolve(&self, name: &str) -> Result<Option<Function>>;

    /// Optional cheap positive evidence for a previously linked body.
    /// Some must agree with resolve. With None a run asks for the body when
    /// it calls it.
    fn retained(&self, _name: &str) -> Option<Function> {
        None
    }

    /// Writable globals required by this image, including runtime state.
    fn zeroed(&self) -> &[Zeroed] {
        &[]
    }

    /// Keys share the same namespace as zeroed storage. Readers must
    /// include the layout in their ABI inputs.
    fn initialized(&self) -> &BTreeMap<String, Initializer> {
        static EMPTY: BTreeMap<String, Initializer> = BTreeMap::new();
        &EMPTY
    }

    /// Adapters with a declaration index can batch this without loading bodies.
    async fn declared(&self, names: &[&str]) -> Result<Vec<bool>> {
        let mut found = Vec::with_capacity(names.len());
        for name in names {
            found.push(self.resolve(name).await?.is_some());
        }
        Ok(found)
    }
}

#[async_trait]
impl Revision for Program {
    fn retained(&self, name: &str) -> Option<Function> {
        self.functions.get(name).cloned()
    }
    async fn resolve(&self, name: &str) -> Result<Option<Function>> {
        Ok(self.retained(name))
    }
    async fn declared(&self, names: &[&str]) -> Result<Vec<bool>> {
        Ok(names.iter().map(|n| self.contains(n)).collect())
    }
}

#[derive(Clone)]
pub struct Snapshot(Arc<dyn Revision>);
impl<R: Revision> From<R> for Snapshot {
    fn from(value: R) -> Self {
        Self(Arc::new(value))
    }
}
impl Snapshot {
    pub(crate) fn retained(&self, name: &str) -> Option<Function> {
        self.0.retained(name).filter(|f| f.name() == name)
    }
    pub(crate) fn zeroed(&self) -> &[Zeroed] {
        self.0.zeroed()
    }

    pub(crate) fn initialized(&self) -> &BTreeMap<String, Initializer> {
        self.0.initialized()
    }

    pub async fn get(&self, name: &str) -> Result<Function> {
        ensure!(valid_name(name), "invalid symbol {name:?}");
        let f = self
            .0
            .resolve(name)
            .await?
            .with_context(|| format!("unknown symbol {name}"))?;
        ensure!(
            f.name() == name,
            "resolver returned {} for {name}",
            f.name()
        );
        Ok(f)
    }

    /// Check the declared storage. That a table names a function which does
    /// not exist is an error even when no run reads it.
    pub(crate) async fn check_storage(&self) -> Result<()> {
        let mut names = BTreeSet::new();
        for region in self.zeroed() {
            ensure!(valid_name(&region.name), "invalid image data name");
            allocation_size(region.bytes, region.align)?;
            ensure!(
                !self.initialized().contains_key(&region.name),
                "duplicate image data name"
            );
        }
        for (name, init) in self.initialized() {
            ensure!(valid_name(name), "invalid image data name");
            allocation_size(init.size, init.align)?;
            let mut end = 0;
            for &(offset, ref name) in &init.functions {
                let at = offset as usize;
                ensure!(
                    at >= end && init.size.saturating_sub(at) >= 8,
                    "invalid image relocation"
                );
                end = at + 8;
                ensure!(valid_name(name), "invalid image function name");
                names.insert(name.as_str());
            }
        }
        self.check_functions(&names.into_iter().collect::<Vec<_>>())
            .await
    }

    pub(crate) async fn check_functions(&self, names: &[&str]) -> Result<()> {
        if !names.is_empty() {
            let found = self.0.declared(names).await?;
            ensure!(found.len() == names.len(), "invalid declaration response");
            for (name, exists) in names.iter().zip(found) {
                ensure!(exists, "missing import jitter_call_{name}");
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Tables(BTreeMap<String, Initializer>);

    #[async_trait]
    impl Revision for Tables {
        fn initialized(&self) -> &BTreeMap<String, Initializer> {
            &self.0
        }
        async fn resolve(&self, _: &str) -> Result<Option<Function>> {
            panic!("checking relocations must not resolve a body")
        }
        async fn declared(&self, names: &[&str]) -> Result<Vec<bool>> {
            if names == ["first", "second"] {
                return Ok(vec![true; 2]);
            }
            assert_eq!(names, ["first", "missing"]);
            Ok(vec![true, false])
        }
    }

    #[tokio::test]
    async fn image_bytes_are_shared_only_after_a_request() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let calls = Arc::new(AtomicUsize::new(0));
        let count = calls.clone();
        let init = Initializer::deferred(3, 1, move || {
            count.fetch_add(1, Ordering::SeqCst);
            Ok(vec![1, 2, 3])
        });
        let snapshot = Snapshot::from(Tables(BTreeMap::from([("plain".into(), init)])));
        snapshot.check_storage().await.unwrap();
        assert!(!snapshot.initialized()["plain"].is_materialized());
        assert_eq!(calls.load(Ordering::SeqCst), 0);
        std::thread::scope(|scope| {
            for _ in 0..4 {
                scope.spawn(|| {
                    assert_eq!(snapshot.initialized()["plain"].bytes().unwrap(), &[1, 2, 3])
                });
            }
        });
        assert!(snapshot.initialized()["plain"].is_materialized());
        assert_eq!(calls.load(Ordering::SeqCst), 1);
        let short = Initializer::deferred(2, 1, || Ok(vec![1]));
        assert!(short.bytes().is_err());
    }

    #[tokio::test]
    async fn unused_plain_data_still_requires_a_valid_layout_and_symbol() {
        for (name, size, align) in [
            ("empty", 0, 1),
            ("bad", 1, 3),
            ("bad-name", 1, 1),
            ("large", 1, 1usize << (usize::BITS - 1)),
        ] {
            let init = Initializer::deferred(size, align, || panic!("unused data was loaded"));
            let snapshot = Snapshot::from(Tables(BTreeMap::from([(name.into(), init)])));
            assert!(snapshot.check_storage().await.is_err(), "{name}");
        }
    }

    #[tokio::test]
    async fn unused_tables_are_checked_without_loading_their_bytes() {
        for offsets in [vec![17], vec![8, 12], vec![8, 0], vec![u32::MAX]] {
            let mut init = Initializer::deferred(24, 8, || panic!("unused table loaded"));
            init.functions = offsets.into_iter().map(|at| (at, "first".into())).collect();
            let snapshot = Snapshot::from(Tables(BTreeMap::from([("table".into(), init)])));
            let error = snapshot.check_storage().await.unwrap_err();
            assert!(error.to_string().contains("invalid image relocation"));
        }
    }

    #[tokio::test]
    async fn missing_table_targets_are_rejected_before_launch() {
        let init = Initializer::new(
            8,
            vec![0; 24],
            vec![
                (0, "first".into()),
                (8, "missing".into()),
                (16, "first".into()),
            ],
        );
        let snapshot = Snapshot::from(Tables(BTreeMap::from([("table".into(), init)])));
        let error = snapshot.check_storage().await.unwrap_err();
        assert!(error.to_string().contains("jitter_call_missing"));
    }
}
