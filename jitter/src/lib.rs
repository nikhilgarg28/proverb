//! Jitter. Lazy linking and sharded artifact resolution.
#[cfg(not(all(target_arch = "x86_64", target_os = "linux")))]
compile_error!("Jitter targets x86-64 Linux with LLVM 19.");
#[cfg(any(test, feature = "demo"))]
pub mod demo;
mod engine;
pub mod isolate;
mod orc;
mod revision;
#[cfg(test)]
mod scheduler_tests;
pub use jitter_store as store;
pub use revision::{Initializer, Revision, Snapshot, Zeroed};
mod timing;
use anyhow::{Context, Result, ensure};
use async_trait::async_trait;
pub use engine::{Client, Config, Service, Stats};
pub use orc::Execution;
use std::{collections::BTreeMap, sync::Arc};
pub use timing::{Origin, Source, Stages, Timing, Timings};
use tokio::sync::{mpsc, oneshot};

use jitter_store::hash;
pub use jitter_store::{Bytes, IrSlot, Key};
pub const ABI: &str = "x86_64-unknown-linux-gnu/sysv/u64-u64/v1";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Priority {
    Demand,
    Prefetch,
}
#[derive(Debug, Clone)]
pub struct Function {
    name: Arc<str>,
    source: Bytes,
    source_digest: Key,
    environment: Key,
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
        })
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
    pub fn ir_slot(&self, compiler: &str) -> IrSlot {
        IrSlot::from_digest(
            compiler,
            self.name(),
            &self.source_digest,
            &self.environment,
        )
    }

    fn keys(&self, compiler: &str, backend: &str) -> (IrSlot, Key) {
        let ir = self.ir_slot(compiler);
        (
            ir,
            hash(&[
                b"jitter/object/v1",
                &ir.key(),
                ABI.as_bytes(),
                backend.as_bytes(),
            ]),
        )
    }
}
#[derive(Clone)]
pub struct Program {
    digest: Key,
    functions: Arc<BTreeMap<String, Function>>,
}
impl Program {
    /// Environment must account for dependencies beyond this function's source.
    pub fn new(sources: BTreeMap<String, Bytes>, environment: Key) -> Result<Self> {
        ensure!(!sources.is_empty(), "empty program");
        let mut functions = BTreeMap::new();
        let mut digest = blake3::Hasher::new();
        digest.update(&environment);
        for (name, source) in sources {
            let f = Function::new(&name, source, environment)?;
            // BTreeMap gives a canonical order. Each entry has a fixed width.
            digest.update(&hash(&[name.as_bytes(), &f.source_digest]));
            functions.insert(name, f);
        }
        Ok(Self {
            functions: Arc::new(functions),
            digest: digest.finalize().into(),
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
#[async_trait]
pub trait Compiler: Send + Sync + 'static {
    fn identity(&self) -> &str;
    async fn compile(&self, function: Function, priority: Priority) -> Result<Bytes>;
}
/// Attach this marker as anyhow context only when the packed input fails
/// validation. Jitter can replace a bad cached record once. Fresh input
/// failures and ordinary codegen errors propagate to the requester.
#[derive(Debug)]
pub struct InvalidIr;
impl std::fmt::Display for InvalidIr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("invalid packed IR")
    }
}
impl std::error::Error for InvalidIr {}

/// Emit one PIC ELF object exporting function.body(). Calls use jitter_call_NAME.
pub trait Codegen: Send + Sync + 'static {
    fn identity(&self) -> &str;
    fn emit(&self, function: &Function, erased: &[u8]) -> Result<Vec<u8>>;
}
pub struct CompileRequest {
    pub function: Function,
    pub priority: Priority,
    pub reply: oneshot::Sender<Result<Bytes>>,
}
pub struct ChannelCompiler {
    identity: String,
    send: mpsc::Sender<CompileRequest>,
}
impl ChannelCompiler {
    pub fn channel(identity: String, capacity: usize) -> (Self, mpsc::Receiver<CompileRequest>) {
        let (send, recv) = mpsc::channel(capacity);
        (Self { identity, send }, recv)
    }
}
#[async_trait]
impl Compiler for ChannelCompiler {
    fn identity(&self) -> &str {
        &self.identity
    }
    async fn compile(&self, function: Function, priority: Priority) -> Result<Bytes> {
        let (reply, rx) = oneshot::channel();
        self.send
            .send(CompileRequest {
                function,
                priority,
                reply,
            })
            .await
            .map_err(|_| anyhow::anyhow!("compiler disconnected"))?;
        rx.await.context("compiler dropped response")?
    }
}
