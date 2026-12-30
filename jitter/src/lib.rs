//! Jitter runs functions of a program as they are compiled, each run in a
//! process of its own.
#[cfg(not(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(target_os = "linux", target_arch = "aarch64"),
    all(target_os = "macos", target_arch = "aarch64"),
)))]
compile_error!("Jitter targets Linux on x86-64 or 64-bit ARM, and macOS on ARM.");
#[cfg_attr(target_arch = "x86_64", path = "arch/x86_64.rs")]
#[cfg_attr(target_arch = "aarch64", path = "arch/aarch64.rs")]
mod arch;
#[cfg(any(test, feature = "demo"))]
pub mod demo;
mod engine;
pub mod isolate;
mod link;
#[cfg_attr(target_os = "linux", path = "memory/linux.rs")]
#[cfg_attr(target_os = "macos", path = "memory/macos.rs")]
mod memory;
mod revision;
mod space;
pub use jitter_store as store;
pub use revision::{Initializer, Revision, Snapshot, Zeroed};
mod timing;
use anyhow::{Context, Result, ensure};
pub use engine::{Client, Stats};
use std::{any::Any, collections::BTreeMap, sync::Arc};
pub use timing::{Origin, Source, Stages, Timing, Timings};

pub use arch::ABI;
use jitter_store::hash;
pub use jitter_store::{Bytes, Key};

#[derive(Debug, Clone)]
pub struct Function {
    name: Arc<str>,
    source: Bytes,
    source_digest: Key,
    environment: Key,
    prepared: Option<Arc<dyn Any + Send + Sync>>,
}
impl Function {
    /// The input can be source bytes or an immutable compiler input handle.
    /// Its bytes and environment must fully determine compilation for this name.
    pub fn new(name: &str, source: Bytes, environment: Key) -> Result<Self> {
        ensure!(valid_name(name), "invalid symbol {name:?}");
        Ok(Self {
            name: name.into(),
            source_digest: blake3::hash(&source).into(),
            source,
            environment,
            prepared: None,
        })
    }

    /// With something that spares the code generator work if it is asked for
    /// the object. It must follow from the source.
    pub fn with_prepared(self, prepared: Arc<dyn Any + Send + Sync>) -> Self {
        Self {
            prepared: Some(prepared),
            ..self
        }
    }

    pub fn prepared<T: 'static>(&self) -> Option<&T> {
        self.prepared.as_ref()?.downcast_ref()
    }

    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn source(&self) -> &[u8] {
        &self.source
    }
    pub fn environment(&self) -> Key {
        self.environment
    }
    pub fn body(&self) -> String {
        format!("jitter_body_{}", self.name)
    }
    pub fn gate(&self) -> String {
        format!("jitter_call_{}", self.name)
    }
    fn key(&self, build: &Key) -> Key {
        hash(&[
            build,
            self.name.as_bytes(),
            &self.source_digest,
            &self.environment,
        ])
    }
}
#[derive(Clone)]
pub struct Program {
    functions: Arc<BTreeMap<String, Function>>,
}
impl Program {
    /// Environment must account for dependencies beyond this function's source.
    pub fn new(sources: BTreeMap<String, Bytes>, environment: Key) -> Result<Self> {
        ensure!(!sources.is_empty(), "empty program");
        let mut functions = BTreeMap::new();
        for (name, source) in sources {
            let f = Function::new(&name, source, environment)?;
            functions.insert(name, f);
        }
        Ok(Self {
            functions: Arc::new(functions),
        })
    }
    fn contains(&self, name: &str) -> bool {
        self.functions.contains_key(name)
    }
    pub fn get(&self, name: &str) -> Result<Function> {
        self.functions
            .get(name)
            .cloned()
            .with_context(|| format!("unknown symbol {name}"))
    }
    /// Compare inputs for two snapshots of the same compiler/backend service.
    /// The environment digest must include all external dependencies.
    pub fn differs_from(&self, f: &Function) -> bool {
        self.functions.get(f.name()).is_none_or(|prior| {
            prior.source_digest != f.source_digest || prior.environment != f.environment
        })
    }
    pub fn functions(&self) -> impl Iterator<Item = &Function> {
        self.functions.values()
    }
}
fn valid_name(s: &str) -> bool {
    (1..=128).contains(&s.len()) && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
/// Compiles a function to one PIC ELF object, which exports only
/// `function.body()` and has no data that it writes to. It calls others as
/// `jitter_call_NAME`.
pub trait Codegen: Send + Sync + 'static {
    /// Changes with everything that an object depends on besides its
    /// function's source and environment.
    fn identity(&self) -> &str;
    fn emit(&self, function: &Function) -> Result<Vec<u8>>;
}
