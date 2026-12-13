//! The launch boundary for an already checked and erased test target.
//! Only pure, isolated units pass qualification. All fallbacks precede
//! execution, and no test is retried after a guest failure.
use crate::timings::Timings;
use anyhow::{Context, Result, ensure};
use jitter::{
    Bytes, Function, Priority, Service,
    isolate::{Image, Limits, Pool},
};
use jitter_store::{Memory, Store};
use proverb_backend_cranelift::{self as native, NativeOptions};
use proverb_codegen::{Prepared, Unit};
use proverb_erase::Linkage;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{Arc, atomic::Ordering},
    time::Duration,
};
use tokio::runtime::Runtime;

struct Item {
    unit: Unit,
    symbols: Vec<String>,
    report: bool,
}

struct Compiler {
    items: BTreeMap<String, Item>,
    options: NativeOptions,
    backend: String,
}

#[async_trait::async_trait]
impl jitter::Compiler for Compiler {
    fn identity(&self) -> &str {
        "proverb/checked-unit/v1"
    }
    async fn compile(&self, f: Function, _: Priority) -> Result<Bytes> {
        // This first adapter indexes erased units at launch. The engine
        // requests one serialized body only after a native and IR miss.
        let item = &self.items[f.name()];
        Ok(serde_json::to_vec(item.unit.program())?.into())
    }
}

impl jitter::Codegen for Compiler {
    fn identity(&self) -> &str {
        &self.backend
    }
    fn emit(&self, f: &Function, bytes: &[u8]) -> Result<Vec<u8>> {
        let item = &self.items[f.name()];
        ensure!(
            blake3::hash(bytes).as_bytes() == f.source(),
            "stale erased unit"
        );
        native::emit_unit(&item.unit, &item.symbols, item.report, &self.options)
            .map(|output| output.object)
            .map_err(anyhow::Error::msg)
    }
}

pub struct Runner {
    entries: BTreeMap<String, String>,
    image: Arc<Image>,
    service: Service,
    runtime: Arc<Runtime>,
}

fn symbol(name: &str) -> String {
    blake3::Hash::from(blake3::derive_key(
        "proverb instance path v1",
        name.as_bytes(),
    ))
    .to_hex()
    .to_string()
}

impl Runner {
    pub fn prepare(
        input: &Prepared<'_>,
        bridges: &BTreeSet<&str>,
        options: &NativeOptions,
        jobs: usize,
        timeout: Duration,
    ) -> Result<Option<Self>> {
        let mut entries = BTreeMap::new();
        let mut sources = BTreeMap::new();
        let mut items = BTreeMap::new();
        let p = input.program();
        if bridges.is_empty()
            || p.target
                .is_some_and(|t| t != proverb_target::Target::host())
        {
            return Ok(None);
        }
        for (id, f) in p
            .functions
            .iter()
            .enumerate()
            .filter(|(i, _)| input.emits(*i))
        {
            let name = symbol(&f.name);
            let report = match &f.linkage {
                Linkage::Export(entry) if bridges.contains(entry.as_str()) => {
                    entries.insert(entry.clone(), name.clone());
                    true
                }
                l if l.is_internal() => false,
                _ => return Ok(None),
            };
            let Some(unit) = Unit::extract(input, id) else {
                return Ok(None);
            };
            let symbols = unit
                .program()
                .functions
                .iter()
                .map(|f| symbol(&f.name))
                .collect();
            let mut digest = blake3::Hasher::new();
            crate::cache::encode(&mut digest, unit.program());
            let source: Bytes = (*digest.finalize().as_bytes()).into();
            if sources.insert(name.clone(), source).is_some() {
                return Ok(None);
            }
            items.insert(
                name,
                Item {
                    unit,
                    symbols,
                    report,
                },
            );
        }
        ensure!(
            entries.len() == bridges.len(),
            "missing selected test bridge"
        );
        let compiler = Arc::new(Compiler {
            items,
            options: options.clone(),
            backend: native::object_context(options).map_err(anyhow::Error::msg)?,
        });
        let environment = crate::cache::compiler().context("reading compiler identity")?;
        let program = jitter::Program::new(sources, environment)?;
        let (runtime, store): (Arc<Runtime>, Arc<dyn Store>) = match crate::kv::database() {
            Some(db) => (db.runtime.clone(), db.store.clone()),
            None => (
                Arc::new(
                    tokio::runtime::Builder::new_multi_thread()
                        .worker_threads(2)
                        .enable_all()
                        .build()?,
                ),
                Arc::new(Memory::default()),
            ),
        };
        let (service, image) = runtime.block_on(async {
            let service =
                Service::start(jitter::Config::default(), store, compiler.clone(), compiler)?;
            let pool = Pool::new(service.client(), std::env::current_exe()?, jobs)?;
            let limits = Limits {
                test: timeout,
                ..Default::default()
            };
            match pool.prepare(program, &[], limits).await {
                Ok(image) => Ok((service, image)),
                Err(error) => {
                    service.shutdown().await?;
                    Err(error)
                }
            }
        })?;
        Ok(Some(Self {
            runtime,
            service,
            image,
            entries,
        }))
    }

    pub fn run(&self, entry: &str) -> Result<Option<u32>> {
        let run = self
            .runtime
            .block_on(self.image.run(&self.entries[entry], 0))?;
        Ok(match run.value as u32 {
            0 => None,
            1 => Some((run.value >> 32) as u32),
            _ => anyhow::bail!("malformed test report"),
        })
    }

    pub fn finish(self, timings: &mut Timings) -> Result<()> {
        self.runtime.block_on(async {
            let flushed = self.image.flush_promotions().await;
            drop(self.image);
            let client = self.service.client();
            self.service.shutdown().await?;
            let stats = client.stats();
            let count =
                |counter: &std::sync::atomic::AtomicU64| counter.load(Ordering::Relaxed) as usize;
            timings.reuse(
                "jitter-object",
                count(&stats.native_hits),
                count(&stats.emits),
            );
            timings.reuse("jitter-ir", count(&stats.ir_hits), count(&stats.compiles));
            flushed?;
            Ok(())
        })
    }
}
