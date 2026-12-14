//! Immutable compiler inputs, pinned until the last user of an image exits.
use crate::{Function, Key, Program, valid_name};
use anyhow::{Context, Result, ensure};
use async_trait::async_trait;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

/// Storage defined once in an isolated image, before any guest object
/// can link. Each test inherits its own copy on write. The name excludes
/// the `jitter_data_` prefix. Include layout in every reader's ABI key.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Zeroed {
    pub name: String,
    pub bytes: usize,
    pub align: usize,
}

/// Validate the padded allocation even for unused deferred definitions.
pub(crate) fn allocation_size(size: usize, align: usize) -> Result<usize> {
    ensure!(
        size > 0 && align.is_power_of_two(),
        "invalid image data layout"
    );
    size.checked_add(align - 1)
        .filter(|n| *n <= isize::MAX as usize)
        .context("image data too large")
}

/// Initialized data shared by all objects of one revision. Initial
/// bytes without relocations travel on first link. Writes in a forked test
/// remain private to that test.
pub struct Initializer {
    pub align: usize,
    pub bytes: Vec<u8>,
    /// Ordered, non-overlapping byte offsets of native function pointers.
    /// Each target names a lazy call gate in this revision.
    pub functions: Vec<(u32, String)>,
}

/// Identity must be unique within an image cache, including target configuration.
/// A revision must keep answering from the same inputs after subsequent edits.
/// Artifact keys are independent of this ID. Include all codegen dependencies
/// in the function environment when constructing Function values.
#[async_trait]
pub trait Revision: Send + Sync + 'static {
    fn id(&self) -> Key;
    async fn resolve(&self, name: &str) -> Result<Option<Function>>;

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
    fn id(&self) -> Key {
        self.digest
    }
    async fn resolve(&self, name: &str) -> Result<Option<Function>> {
        Ok(self.functions.get(name).cloned())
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
    pub(crate) fn zeroed(&self) -> &[Zeroed] {
        self.0.zeroed()
    }

    pub(crate) fn initialized(&self) -> &BTreeMap<String, Initializer> {
        self.0.initialized()
    }

    pub fn id(&self) -> Key {
        self.0.id()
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

    /// Resolve the declaration batch before delivering bytes to ORC, even
    /// on cache hits. A caller may still be cached after a callee is removed.
    pub(crate) async fn check_imports(&self, bytes: &[u8]) -> Result<()> {
        use object::{Object, ObjectSymbol};
        let mut names = vec![];
        for s in object::File::parse(bytes)?
            .symbols()
            .filter(|s| s.is_global() && s.is_undefined())
        {
            let import = s.name()?;
            if crate::orc::is_runtime_helper(import) {
                continue;
            }
            if let Some(name) = import.strip_prefix("jitter_data_") {
                ensure!(
                    self.zeroed().iter().any(|d| d.name == name)
                        || self.initialized().contains_key(name),
                    "undeclared image data {name}"
                );
                continue;
            }
            let name = import
                .strip_prefix("jitter_call_")
                .filter(|n| valid_name(n))
                .context("invalid object import")?;
            names.push(name);
        }
        self.check_functions(&names).await
    }

    /// Image relocations are imports even when no guest executes the
    /// corresponding branch. Check their pinned declarations in one batch.
    pub(crate) async fn check_initializers(&self) -> Result<()> {
        let mut names = BTreeSet::new();
        for region in self.zeroed() {
            ensure!(
                !self.initialized().contains_key(&region.name),
                "duplicate image data name"
            );
        }
        for (name, init) in self.initialized() {
            ensure!(valid_name(name), "invalid image data name");
            allocation_size(init.bytes.len(), init.align)?;
            for (_, name) in &init.functions {
                ensure!(valid_name(name), "invalid image function name");
                names.insert(name.as_str());
            }
        }
        self.check_functions(&names.into_iter().collect::<Vec<_>>())
            .await
    }

    async fn check_functions(&self, names: &[&str]) -> Result<()> {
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
        fn id(&self) -> Key {
            [0; 32]
        }
        fn initialized(&self) -> &BTreeMap<String, Initializer> {
            &self.0
        }
        async fn resolve(&self, _: &str) -> Result<Option<Function>> {
            panic!("checking relocations must not resolve a body")
        }
        async fn declared(&self, names: &[&str]) -> Result<Vec<bool>> {
            assert_eq!(names, ["first", "missing"]);
            Ok(vec![true, false])
        }
    }

    #[tokio::test]
    async fn unused_plain_data_still_requires_a_valid_layout_and_symbol() {
        for (name, size, align) in [
            ("empty", 0, 1),
            ("bad", 1, 3),
            ("bad-name", 1, 1),
            ("large", 1, 1usize << (usize::BITS - 1)),
        ] {
            let init = Initializer {
                bytes: vec![0; size],
                align,
                functions: vec![],
            };
            let snapshot = Snapshot::from(Tables(BTreeMap::from([(name.into(), init)])));
            assert!(snapshot.check_initializers().await.is_err(), "{name}");
        }
    }

    #[tokio::test]
    async fn missing_table_targets_are_rejected_before_launch() {
        let init = Initializer {
            bytes: vec![0; 24],
            align: 8,
            functions: vec![
                (0, "first".into()),
                (8, "missing".into()),
                (16, "first".into()),
            ],
        };
        let snapshot = Snapshot::from(Tables(BTreeMap::from([("table".into(), init)])));
        let error = snapshot.check_initializers().await.unwrap_err();
        assert!(error.to_string().contains("jitter_call_missing"));
    }
}
