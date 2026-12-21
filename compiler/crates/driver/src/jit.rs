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
use proverb_codegen::{Prepared, UnitCatalog, UnitRequest, VerifiedProgram};
use proverb_erase::Linkage;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{
        Arc, Mutex, OnceLock,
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
    catalog: UnitCatalog,
    items: Mutex<BTreeMap<String, Arc<Item>>>,
    // Only newly resolved units contribute plan work in this request.
    resolved: Mutex<Vec<Arc<Item>>>,
    environment: jitter::Key,
    storage: Vec<jitter::Zeroed>,
    data: BTreeMap<String, jitter::Initializer>,
    reused_data: usize,
    backend: native::UnitBackend,
    revision: jitter::Key,
    packed: AtomicU64,
    decoded: AtomicU64,
}

impl Compiler {
    fn item(&self, name: &str) -> Option<Arc<Item>> {
        let mut items = self.items.lock().expect("demanded units");
        if let Some(item) = items.get(name) {
            return Some(item.clone());
        }
        let request = self.catalog.request(name)?;
        let item = Arc::new(Item {
            report: matches!(request.function().linkage, Linkage::Export(_)),
            request,
            input: OnceLock::new(),
        });
        items.insert(name.into(), item.clone());
        Some(item)
    }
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
            .map(|name| self.0.catalog.contains(name))
            .collect())
    }

    fn retained(&self, name: &str) -> Option<Function> {
        let digest = self.0.catalog.retained_digest(name)?;
        Function::new(name, digest.into(), self.0.environment).ok()
    }

    async fn resolve(&self, name: &str) -> Result<Option<Function>> {
        let Some(item) = self.0.item(name) else {
            return Ok(None);
        };
        if let Some(input) = item.input.get() {
            return Ok(Some(input.clone()));
        }
        let digest = item
            .request
            .fingerprint()
            .context("qualified unit failed localization")?;
        let input = item.input.get_or_init(|| {
            self.0
                .resolved
                .lock()
                .expect("unit stats")
                .push(item.clone());
            Function::new(name, digest.into(), self.0.environment)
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
        let item = self.item(f.name()).context("unknown unit")?;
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
        let item = self.item(f.name()).context("unknown unit")?;
        let unit = item
            .request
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

// The previous image's gate names and byte offsets, never addresses,
// materialized bytes, or a handle to a previous arena.
struct DataRecipe {
    key: proverb_codegen::ImageDataKey,
    functions: Vec<(u32, String)>,
}

/// One idle template per session. The session fixes native options,
/// worker limits and runtime. Only the single coordinator takes this slot.
#[derive(Default)]
pub struct Resources {
    idle: Mutex<Option<Box<Runner>>>,
    base: Mutex<Option<jitter::isolate::Base>>,
    pub(super) factory: Option<jitter::isolate::ImageFactory>,
    memory: Arc<Memory>,
    recipes: Mutex<BTreeMap<String, DataRecipe>>,
    runtime: OnceLock<std::io::Result<Arc<Runtime>>>,
}

impl Drop for Resources {
    fn drop(&mut self) {
        if let Err(e) = self.release(false) {
            eprintln!("warning: closing Jitter image: {e:#}");
        }
    }
}
impl Resources {
    pub(super) fn retire(&self) -> Result<()> {
        self.release(true)
    }
    fn release(&self, save: bool) -> Result<()> {
        let idle = self.idle.lock().expect("idle runner").take();
        if let Some(runner) = idle {
            *self.base.lock().expect("Jitter base") = runner.close(save)?;
        }
        Ok(())
    }

    fn get(&self) -> Result<(Arc<Runtime>, Arc<dyn Store>)> {
        if let Some(db) = crate::kv::database() {
            return Ok((db.runtime.clone(), db.store()));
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

/// Opt in separately: the worker sends extra data for every materialization.
pub(super) fn trace_objects() -> bool {
    std::env::var_os("PROVERB_JITTER_TIMINGS").is_some()
}

pub struct Runner {
    trace: Option<jitter::Timings>,
    reused: bool,
    factory_hit: Option<bool>,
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
        (jobs, timeout): (usize, Duration),
        timings: &mut Timings,
    ) -> Result<Option<Self>> {
        let mut entries = BTreeMap::new();
        let p = input.program();
        if bridges.is_empty()
            || p.target
                .is_some_and(|t| t != proverb_target::Target::host())
        {
            return Ok(None);
        }
        let idle = resources.idle.lock().expect("idle runner").take();
        if let Some(mut runner) = idle {
            if runner.compiler.catalog.matches_image(input)
                && runner
                    .entries
                    .keys()
                    .map(String::as_str)
                    .eq(bridges.iter().copied())
                && runner.image.is_live()
            {
                runner.reused = true;
                runner.factory_hit = None;
                timings.mark("jitter-image-reuse");
                return Ok(Some(*runner));
            }
            runner.close(false)?;
        }
        let mut data = BTreeMap::new();
        let mut previous = std::mem::take(&mut *resources.recipes.lock().expect("data recipes"));
        let mut recipes = BTreeMap::new();
        let mut reused_data = 0;
        let Some(catalog) = UnitCatalog::select(verified, input, |name, data_item| {
            let layout = data_item.layout(data_item.item().ty)?;
            let (align, size) = (layout.align as usize, layout.size as usize);
            let recipe = match previous.remove(&name).filter(|r| data_item.matches(&r.key)) {
                Some(hit) => {
                    reused_data += 1;
                    hit
                }
                None => {
                    let mut functions = Vec::new();
                    native::check_image_data(&data_item, |offset, target| {
                        let gate = blake3::Hash::from(p.function_symbol(target))
                            .to_hex()
                            .to_string();
                        functions.push((offset, gate));
                        Ok(())
                    })
                    .ok()?;
                    DataRecipe {
                        key: data_item.key(),
                        functions,
                    }
                }
            };
            let mut init = jitter::Initializer::deferred(size, align, move || {
                native::image_bytes(&data_item).map_err(anyhow::Error::msg)
            });
            init.functions = recipe.functions.clone();
            recipes.insert(name.clone(), recipe);
            data.insert(name, init).is_none().then_some(())
        }) else {
            return Ok(None);
        };
        let mut storage = Vec::new();
        if catalog.uses_slot_stack() {
            storage.extend(
                native::SLOT_STORAGE.map(|(name, bytes, align)| jitter::Zeroed {
                    name: name.into(),
                    bytes: bytes as usize,
                    align: align as usize,
                }),
            );
        }
        for (linkage, name) in catalog.externals() {
            match linkage {
                Linkage::Export(entry) if bridges.contains(entry.as_str()) => {
                    if entries.insert(entry.clone(), name).is_some() {
                        return Ok(None);
                    }
                }
                _ => return Ok(None),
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
            catalog,
            items: Mutex::default(),
            resolved: Mutex::default(),
            data,
            reused_data,
            storage,
            revision,
            packed: AtomicU64::default(),
            decoded: AtomicU64::default(),
            backend: native::UnitBackend::new(options).map_err(anyhow::Error::msg)?,
            environment: crate::cache::compiler().context("reading compiler identity")?,
        });
        let program = View(compiler.clone());
        timings.mark("jitter-catalog");
        let (runtime, store) = resources.get()?;
        let base = resources.base.lock().expect("Jitter base").take();
        let trace = trace_objects().then(jitter::Timings::default);
        let (service, image, factory_hit) = runtime.block_on(async {
            let mut service = Service::start_on_host(
                jitter::Config::default(),
                store,
                compiler.clone(),
                compiler.clone(),
            )?;
            if base.is_none() && crate::kv::database().and_then(|db| db.gravel()).is_some() {
                let mut anchor = blake3::Hasher::new();
                anchor.update(&compiler.environment);
                // Fixed-width symbol digests of selected test bridges only.
                for name in entries.values() {
                    anchor.update(name.as_bytes());
                }
                service.preload(anchor.finalize().into());
            }
            let mut client = service.client();
            if let Some(log) = &trace {
                client = client.with_timings(log.clone());
            }
            let pool = Pool::new(client, "/proc/self/exe", jobs)?;
            let limits = Limits {
                test: timeout,
                ..Default::default()
            };
            timings.mark("jitter-service");
            let prepared = match &resources.factory {
                Some(factory) => factory
                    .prepare_revision(&pool, program, &limits, base)
                    .await
                    .map(|(image, reused, work)| {
                        timings.stages.push(serde_json::json!({
                            "stage":"jitter-worker", "ms":0.0, "prestarted":work.prestarted,
                            "acquire_ns":work.acquire.as_nanos(),
                            "orc_ns":work.orc.map(|d| d.as_nanos()),
                        }));
                        timings.reuse("jitter-base", work.inherited, work.checked - work.inherited);
                        (image, Some(reused))
                    }),
                None => pool
                    .prepare(program, &[], limits)
                    .await
                    .map(|image| (image, None)),
            };
            match prepared {
                Ok((image, hit)) => Ok((service, image, hit)),
                Err(error) => {
                    service.shutdown().await?;
                    Err(error)
                }
            }
        })?;
        timings.mark("jitter-image");
        *resources.recipes.lock().expect("data recipes") = recipes;
        Ok(Some(Self {
            trace,
            reused: false,
            factory_hit,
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

    fn close(self, save: bool) -> Result<Option<jitter::isolate::Base>> {
        self.runtime.block_on(async {
            // Only this runner owns the template after test workers join.
            // Wait for cancellation to release the promoter's snapshot.
            let retired = match Arc::try_unwrap(self.image) {
                Ok(image) if save => image.detach().await,
                Ok(image) => image.retire().await.map(|()| None),
                Err(_) => Err(anyhow::anyhow!(
                    "Jitter image still in use after joining workers"
                )),
            };
            self.service.shutdown().await?;
            retired
        })
    }

    pub fn finish(mut self, resources: &Resources, timings: &mut Timings) -> Result<()> {
        let flushed = self.runtime.block_on(self.image.promotion_barrier());
        if let Some(log) = &self.trace {
            timings.stages.push(serde_json::json!({
                "stage":"jitter-materializations", "ms":0.0, "events":log.take()
            }));
        }
        if !self.reused {
            self.runtime.block_on(self.service.finish_preload());
        }
        let client = self.service.client();
        timings.reuse(
            "jitter-template",
            usize::from(self.reused),
            usize::from(!self.reused),
        );
        if let Some(hit) = self.factory_hit {
            timings.reuse("jitter-factory", usize::from(hit), usize::from(!hit));
        }
        let stats = client.stats();
        let count =
            |counter: &std::sync::atomic::AtomicU64| counter.swap(0, Ordering::Relaxed) as usize;
        timings.reuse(
            "jitter-object",
            count(&stats.native_hits),
            count(&stats.emits),
        );
        timings.stages.push(serde_json::json!({
            "stage":"jitter-preload","ms":0.0,"requested":count(&stats.preload_reads),
            "hits":count(&stats.preload_hits),
        }));
        timings.reuse("jitter-ir", count(&stats.ir_hits), count(&stats.compiles));
        let (qualified, fresh) = self.compiler.catalog.qualification_counts();
        let (qualified, fresh) = if self.reused {
            (qualified + fresh, 0)
        } else {
            (qualified, fresh)
        };
        let directory = usize::from(self.reused || self.compiler.catalog.reused_directory());
        timings.reuse("jitter-directory", directory, 1 - directory);
        timings.reuse("jitter-qualification", qualified, fresh);
        let mut demanded = 0;
        let mut reused = 0;
        let mut digest_only = 0;
        for item in self.compiler.resolved.lock().expect("unit stats").drain(..) {
            demanded += 1;
            if item.request.is_materialized() {
                reused += usize::from(item.request.reused_plan());
            } else {
                digest_only += 1;
                reused += 1;
            }
        }
        timings.reuse("jitter-plan", reused, demanded - reused);
        let data_hits = if self.reused {
            self.compiler.data.len()
        } else {
            self.compiler.reused_data
        };
        timings.reuse(
            "jitter-data",
            data_hits,
            self.compiler.data.len() - data_hits,
        );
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
                "stage":"jitter-unit","ms":0.0,"eligible":qualified + fresh,
                "tables_selected":self.compiler.data.len()-plain, "tables_ready":tables_ready,
                "plain_selected":plain, "plain_ready":ready, "function_relocations":relocations,
                "resolved":demanded,"digest_only":digest_only,"packed_bytes":count(&self.compiler.packed),
                "decoded_bytes":count(&self.compiler.decoded)
            }));
        // Never carry a failed promotion barrier across requests.
        if resources.factory.is_some() && flushed.is_ok() && self.image.is_live() {
            *resources.idle.lock().expect("idle runner") = Some(Box::new(self));
        } else {
            self.close(false)?;
        }
        flushed?;
        Ok(())
    }
}
