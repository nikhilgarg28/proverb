//! The launch boundary for an already checked and erased test target.
//! Only isolated units with no external effects qualify. Fallbacks precede
//! execution, and no test is retried after a guest failure.
use crate::timings::Timings;
use anyhow::{Context, Result, ensure};
use jitter::{
    Bytes, Function, Priority, Service,
    isolate::{Image, Limits, Pool},
};
use jitter_store::{Memory, Store};
use proverb_backend_cranelift::{self as native, NativeOptions};
use proverb_codegen::{Prepared, UnitRequest, VerifiedProgram};
use proverb_erase::Linkage;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{
        Arc, OnceLock,
        atomic::{AtomicU64, Ordering},
    },
    time::Duration,
};
use tokio::runtime::Runtime;

struct Item {
    request: UnitRequest,
    input: OnceLock<Function>,
    report: bool,
}

struct Compiler {
    items: BTreeMap<String, Item>,
    environment: jitter::Key,
    storage: Vec<jitter::Zeroed>,
    data: BTreeMap<String, jitter::Initializer>,
    backend: native::UnitBackend,
    revision: jitter::Key,
    packed: AtomicU64,
    decoded: AtomicU64,
}

struct View(Arc<Compiler>);

#[async_trait::async_trait]
impl jitter::Revision for View {
    fn id(&self) -> jitter::Key {
        self.0.revision
    }

    fn zeroed(&self) -> &[jitter::Zeroed] {
        &self.0.storage
    }

    fn initialized(&self) -> &BTreeMap<String, jitter::Initializer> {
        &self.0.data
    }

    async fn declared(&self, names: &[&str]) -> Result<Vec<bool>> {
        Ok(names
            .iter()
            .map(|name| self.0.items.contains_key(*name))
            .collect())
    }

    async fn resolve(&self, name: &str) -> Result<Option<Function>> {
        let Some(item) = self.0.items.get(name) else {
            return Ok(None);
        };
        let plan = item
            .request
            .plan()
            .context("qualified unit failed localization")?;
        let input = item.input.get_or_init(|| {
            Function::new(name, plan.fingerprint().into(), self.0.environment)
                .expect("generated symbols are fixed-width hexadecimal")
        });
        Ok(Some(input.clone()))
    }
}

#[async_trait::async_trait]
impl jitter::Compiler for Compiler {
    fn identity(&self) -> &str {
        "proverb/packed-unit/v3"
    }
    async fn compile(&self, f: Function, _: Priority) -> Result<Bytes> {
        let item = &self.items[f.name()];
        let plan = item
            .request
            .plan()
            .context("qualified unit failed localization")?;
        ensure!(plan.fingerprint() == f.source(), "wrong compiler revision");
        let bytes = plan.pack().map_err(anyhow::Error::msg)?;
        self.packed.fetch_add(bytes.len() as u64, Ordering::Relaxed);
        Ok(bytes.into())
    }
}

impl jitter::Codegen for Compiler {
    fn identity(&self) -> &str {
        self.backend.identity()
    }
    fn emit(&self, f: &Function, bytes: &[u8]) -> Result<Vec<u8>> {
        let item = &self.items[f.name()];
        let unit = item
            .request
            .plan()
            .context("qualified unit failed localization")?
            .unpack(bytes)
            .map_err(anyhow::Error::msg)
            .context(jitter::InvalidIr)?;
        self.decoded
            .fetch_add(bytes.len() as u64, Ordering::Relaxed);
        self.backend
            .emit_unit(&unit, item.report)
            .map(|output| output.object)
            .map_err(anyhow::Error::msg)
    }
}

/// Keep artifact bytes and the host runtime across requests, without
/// retaining a guest image or a compiler revision.
#[derive(Default)]
pub struct Resources {
    memory: Arc<Memory>,
    runtime: OnceLock<std::io::Result<Arc<Runtime>>>,
}

impl Resources {
    fn get(&self) -> Result<(Arc<Runtime>, Arc<dyn Store>)> {
        if let Some(db) = crate::kv::database() {
            return Ok((db.runtime.clone(), db.store.clone()));
        }
        let runtime = self
            .runtime
            .get_or_init(|| {
                tokio::runtime::Builder::new_multi_thread()
                    .worker_threads(2)
                    .enable_all()
                    .build()
                    .map(Arc::new)
            })
            .as_ref()
            .map_err(|e| anyhow::anyhow!("{e}"))?;
        Ok((runtime.clone(), self.memory.clone()))
    }
}

pub struct Runner {
    entries: BTreeMap<String, String>,
    image: Arc<Image>,
    service: Service,
    compiler: Arc<Compiler>,
    runtime: Arc<Runtime>,
}

impl Runner {
    pub fn prepare(
        resources: &Resources,
        verified: &VerifiedProgram,
        input: &Prepared<'_>,
        bridges: &BTreeSet<&str>,
        options: &NativeOptions,
        jobs: usize,
        timeout: Duration,
    ) -> Result<Option<Self>> {
        let mut entries = BTreeMap::new();
        let mut items = BTreeMap::new();
        let p = input.program();
        if bridges.is_empty()
            || p.target
                .is_some_and(|t| t != proverb_target::Target::host())
        {
            return Ok(None);
        }
        let mut data = BTreeMap::new();
        let Some(requests) = UnitRequest::selected_with_data(verified, input, |name, data_item| {
            let layout = data_item.layout(data_item.item().ty)?;
            let (align, size) = (layout.align as usize, layout.size as usize);
            let mut functions = Vec::new();
            native::check_image_data(&data_item, |offset, target| {
                let gate = blake3::Hash::from(p.function_symbol(target))
                    .to_hex()
                    .to_string();
                functions.push((offset, gate));
                Ok(())
            })
            .ok()?;
            let mut init = jitter::Initializer::deferred(size, align, move || {
                native::image_bytes(&data_item).map_err(anyhow::Error::msg)
            });
            init.functions = functions;
            data.insert(name, init).is_none().then_some(())
        }) else {
            return Ok(None);
        };
        let mut storage = Vec::new();
        for request in requests {
            if storage.is_empty() && request.uses_slot_stack() {
                storage.extend(
                    native::SLOT_STORAGE.map(|(name, bytes, align)| jitter::Zeroed {
                        name: name.into(),
                        bytes: bytes as usize,
                        align: align as usize,
                    }),
                );
            }
            let f = request.function();
            let name = request.symbol();
            let report = match &f.linkage {
                Linkage::Export(entry) if bridges.contains(entry.as_str()) => {
                    entries.insert(entry.clone(), name.clone());
                    true
                }
                l if l.is_internal() => false,
                _ => return Ok(None),
            };
            if items
                .insert(
                    name,
                    Item {
                        request,
                        input: OnceLock::new(),
                        report,
                    },
                )
                .is_some()
            {
                return Ok(None);
            }
        }
        ensure!(
            entries.len() == bridges.len(),
            "missing selected test bridge"
        );
        // Image IDs are process-local. Stable artifact identities use only
        // the instance inputs, compiler and code generator, never this counter.
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let mut revision = [0; 32];
        revision[..8].copy_from_slice(&NEXT.fetch_add(1, Ordering::Relaxed).to_le_bytes());
        let compiler = Arc::new(Compiler {
            items,
            data,
            storage,
            revision,
            packed: AtomicU64::default(),
            decoded: AtomicU64::default(),
            backend: native::UnitBackend::new(options).map_err(anyhow::Error::msg)?,
            environment: crate::cache::compiler().context("reading compiler identity")?,
        });
        let program = View(compiler.clone());
        let (runtime, store) = resources.get()?;
        let (service, image) = runtime.block_on(async {
            let service = Service::start(
                jitter::Config::default(),
                store,
                compiler.clone(),
                compiler.clone(),
            )?;
            let pool = Pool::new(service.client(), "/proc/self/exe", jobs)?;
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
            compiler,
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
            let mut qualified = 0;
            let mut demanded = 0;
            let mut reused = 0;
            for item in self.compiler.items.values() {
                qualified += usize::from(item.request.reused_qualification());
                demanded += usize::from(item.request.is_materialized());
                reused += usize::from(item.request.reused_plan());
            }
            timings.reuse(
                "jitter-qualification",
                qualified,
                self.compiler.items.len() - qualified,
            );
            timings.reuse("jitter-plan", reused, demanded - reused);
            let (mut plain, mut ready, mut relocations) = (0usize, 0usize, 0usize);
            let mut tables_ready = 0;
            for item in self.compiler.data.values() {
                if item.functions.is_empty() {
                    plain += 1;
                    ready += usize::from(item.is_materialized());
                } else {
                    tables_ready += usize::from(item.is_materialized());
                    relocations += item.functions.len();
                }
            }
            timings.stages.push(serde_json::json!({
                "stage":"jitter-unit","ms":0.0,"eligible":self.compiler.items.len(),
                "tables_selected":self.compiler.data.len()-plain, "tables_ready":tables_ready,
                "plain_selected":plain, "plain_ready":ready, "function_relocations":relocations,
                "resolved":demanded,"packed_bytes":count(&self.compiler.packed),
                "decoded_bytes":count(&self.compiler.decoded)
            }));
            flushed?;
            Ok(())
        })
    }
}
