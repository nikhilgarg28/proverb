//! Immutable compiler inputs, pinned until the last user of an image exits.
use crate::{Function, Program, valid_name};
use anyhow::{Context, Result, ensure};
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
    /// The same for pointers to image data, which can lead back here. What
    /// one points to is placed along with it.
    pub data: Vec<(u32, String)>,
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
            data: Vec::new(),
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
            data: Vec::new(),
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
pub trait Revision: Send + Sync + 'static {
    fn resolve(&self, name: &str) -> Result<Option<Function>>;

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
    fn initialized(&self) -> &BTreeMap<String, Arc<Initializer>> {
        static EMPTY: BTreeMap<String, Arc<Initializer>> = BTreeMap::new();
        &EMPTY
    }

    /// One of these. Override it where not all of them are known before
    /// something reads them.
    fn initializer(&self, name: &str) -> Result<Option<Arc<Initializer>>> {
        Ok(self.initialized().get(name).cloned())
    }

    /// Whether it has a function of this name. Override it where that takes
    /// less than its input.
    fn declares(&self, name: &str) -> Result<bool> {
        Ok(self.resolve(name)?.is_some())
    }

    /// Whether a process that enters it has a C function of this name: one of
    /// the C library, or of the library that the process loads for it.
    fn offers(&self, name: &str) -> bool {
        crate::space::offers(name)
    }
}

impl Revision for Program {
    fn retained(&self, name: &str) -> Option<Function> {
        self.functions.get(name).cloned()
    }
    fn resolve(&self, name: &str) -> Result<Option<Function>> {
        Ok(self.retained(name))
    }
    fn declares(&self, name: &str) -> Result<bool> {
        Ok(self.contains(name))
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

    pub(crate) fn initialized(&self) -> &BTreeMap<String, Arc<Initializer>> {
        self.0.initialized()
    }

    pub(crate) fn initializer(&self, name: &str) -> Result<Option<Arc<Initializer>>> {
        self.0.initializer(name)
    }

    pub(crate) fn offers(&self, name: &str) -> bool {
        self.0.offers(name)
    }

    pub(crate) fn declares(&self, name: &str) -> Result<bool> {
        self.0.declares(name)
    }

    pub fn get(&self, name: &str) -> Result<Function> {
        ensure!(valid_name(name), "invalid symbol {name:?}");
        let f = self
            .0
            .resolve(name)?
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
    pub(crate) fn check_storage(&self) -> Result<()> {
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
            let mut offsets: Vec<_> = (init.functions.iter().chain(&init.data))
                .map(|&(at, _)| at as usize)
                .collect();
            for targets in [&init.functions, &init.data] {
                let ordered = targets.is_sorted_by_key(|(at, _)| at);
                ensure!(ordered, "invalid image relocation");
            }
            offsets.sort_unstable();
            let mut end = 0;
            for at in offsets {
                ensure!(
                    at >= end && init.size.saturating_sub(at) >= 8,
                    "invalid image relocation"
                );
                end = at + 8;
            }
            for (_, name) in &init.functions {
                ensure!(valid_name(name), "invalid image function name");
                names.insert(name.as_str());
            }
            for (_, name) in &init.data {
                ensure!(
                    self.initialized().contains_key(name),
                    "undeclared image data {name}"
                );
            }
        }
        names
            .into_iter()
            .try_for_each(|name| self.check_function(name))
    }

    pub(crate) fn check_function(&self, name: &str) -> Result<()> {
        ensure!(self.declares(name)?, "missing import jitter_call_{name}");
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Tables(BTreeMap<String, Arc<Initializer>>);

    impl Revision for Tables {
        fn initialized(&self) -> &BTreeMap<String, Arc<Initializer>> {
            &self.0
        }
        fn resolve(&self, _: &str) -> Result<Option<Function>> {
            panic!("checking relocations must not resolve a body")
        }
        fn declares(&self, name: &str) -> Result<bool> {
            Ok(name == "first")
        }
    }

    #[test]
    fn image_bytes_are_shared_only_after_a_request() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let calls = Arc::new(AtomicUsize::new(0));
        let count = calls.clone();
        let init = Initializer::deferred(3, 1, move || {
            count.fetch_add(1, Ordering::SeqCst);
            Ok(vec![1, 2, 3])
        });
        let snapshot = Snapshot::from(Tables(BTreeMap::from([("plain".into(), init.into())])));
        snapshot.check_storage().unwrap();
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

    #[test]
    fn unused_plain_data_still_requires_a_valid_layout_and_symbol() {
        for (name, size, align) in [
            ("empty", 0, 1),
            ("bad", 1, 3),
            ("bad-name", 1, 1),
            ("large", 1, 1usize << (usize::BITS - 1)),
        ] {
            let init = Initializer::deferred(size, align, || panic!("unused data was loaded"));
            let snapshot = Snapshot::from(Tables(BTreeMap::from([(name.into(), init.into())])));
            assert!(snapshot.check_storage().is_err(), "{name}");
        }
    }

    #[test]
    fn unused_tables_are_checked_without_loading_their_bytes() {
        for offsets in [vec![17], vec![8, 12], vec![8, 0], vec![u32::MAX]] {
            let mut init = Initializer::deferred(24, 8, || panic!("unused table loaded"));
            init.functions = offsets.into_iter().map(|at| (at, "first".into())).collect();
            let snapshot = Snapshot::from(Tables(BTreeMap::from([("table".into(), init.into())])));
            let error = snapshot.check_storage().unwrap_err();
            assert!(error.to_string().contains("invalid image relocation"));
        }
    }

    #[test]
    fn missing_table_targets_are_rejected_before_launch() {
        let init = Initializer::new(
            8,
            vec![0; 24],
            vec![
                (0, "first".into()),
                (8, "missing".into()),
                (16, "first".into()),
            ],
        );
        let snapshot = Snapshot::from(Tables(BTreeMap::from([("table".into(), init.into())])));
        let error = snapshot.check_storage().unwrap_err();
        assert!(error.to_string().contains("jitter_call_missing"));
    }
}
