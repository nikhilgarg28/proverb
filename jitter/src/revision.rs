//! Immutable compiler inputs, pinned until the last user of an image exits.
use crate::{Function, Key, Program, valid_name};
use anyhow::{Context, Result, ensure};
use async_trait::async_trait;
use std::{collections::BTreeMap, sync::Arc};

/// Storage defined once in an isolated image, before any guest object
/// can link. Each test inherits its own copy on write. The name excludes
/// the `jitter_data_` prefix. Include layout in every reader's ABI key.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Zeroed {
    pub name: String,
    pub bytes: usize,
    pub align: usize,
}

/// Relocation-free data shared by all objects of one revision. Initial
/// bytes travel only to the parent image. Guest writes in a forked test
/// remain private to that test.
pub struct Initializer {
    pub align: usize,
    pub bytes: Vec<u8>,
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
        if !names.is_empty() {
            let found = self.0.declared(&names).await?;
            ensure!(found.len() == names.len(), "invalid declaration response");
            for (name, exists) in names.into_iter().zip(found) {
                ensure!(exists, "missing import jitter_call_{name}");
            }
        }
        Ok(())
    }
}
