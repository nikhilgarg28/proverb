//! The launch boundary for an already checked and erased test target.
//! Only isolated units with no external effects qualify. Fallbacks precede
//! execution, and no test is retried after a guest failure.
mod program;
pub use program::Program;

use crate::timings::Timings;
use anyhow::{Context, Result, ensure};
use jitter::{
    Client, Function,
    isolate::{Image, ImageFactory},
};
use jitter_store::{Memory, Store};
use proverb_backend_cranelift::{self as native, NativeOptions};
use proverb_codegen::{Prepared, UnitCatalog, UnitRequest, VerifiedProgram};
use proverb_erase::Linkage;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::{Arc, Mutex, OnceLock, atomic::Ordering},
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
    data: BTreeMap<String, Arc<jitter::Initializer>>,
    reused_data: usize,
    backend: native::UnitBackend,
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

impl jitter::Revision for View {
    fn zeroed(&self) -> &[jitter::Zeroed] {
        &self.0.storage
    }

    fn initialized(&self) -> &BTreeMap<String, Arc<jitter::Initializer>> {
        &self.0.data
    }

    fn declares(&self, name: &str) -> Result<bool> {
        Ok(self.0.catalog.contains(name))
    }

    fn retained(&self, name: &str) -> Option<Function> {
        let digest = self.0.catalog.retained_digest(name)?;
        Function::new(name, digest.into(), self.0.environment).ok()
    }

    fn resolve(&self, name: &str) -> Result<Option<Function>> {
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

impl jitter::Codegen for Compiler {
    fn identity(&self) -> &str {
        self.backend.identity()
    }
    fn emit(&self, f: &Function) -> Result<Vec<u8>> {
        let item = self.item(f.name()).context("unknown unit")?;
        let plan = item.request.plan();
        let plan = plan.context("qualified unit failed localization")?;
        ensure!(plan.fingerprint() == f.source(), "wrong compiler revision");
        (self.backend.emit_unit(&plan.unit(), item.report))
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

/// What a session keeps from one request to the next. It fixes the native
/// options. Only the single coordinator takes the image in `idle`, for a
/// request that needs no other.
pub struct Resources {
    idle: Mutex<Option<Box<Runner>>>,
    last: Mutex<Option<program::Last>>,
    pub(super) factory: ImageFactory,
    memory: Arc<Memory>,
    recipes: Mutex<BTreeMap<String, DataRecipe>>,
    /// Whether functions come from the database too, and go there.
    saved: bool,
    runtime: OnceLock<std::io::Result<Arc<Runtime>>>,
}

impl Default for Resources {
    fn default() -> Self {
        Self::new(true)
    }
}

impl Drop for Resources {
    fn drop(&mut self) {
        self.retire();
    }
}
impl Resources {
    /// Without `saved`, for a command that goes on from no earlier one.
    pub(super) fn new(saved: bool) -> Self {
        // What a test can map beyond what the compiler starts with.
        const MEMORY: u64 = 1 << 30;
        Self {
            idle: Mutex::default(),
            last: Mutex::default(),
            factory: ImageFactory::new("/proc/self/exe", MEMORY),
            memory: Arc::default(),
            recipes: Mutex::default(),
            saved,
            runtime: OnceLock::new(),
        }
    }

    pub(super) fn retire(&self) {
        if let Some(runner) = self.idle.lock().expect("idle runner").take() {
            runner.close();
        }
        if let Some(last) = self.last.lock().expect("last program").take() {
            last.close();
        }
    }

    fn get(&self) -> Result<(Arc<Runtime>, Arc<dyn Store>)> {
        if self.saved
            && let Some(db) = crate::kv::database()
        {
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

/// Opt in separately: this keeps a row for each function that is compiled
/// or linked.
pub(super) fn trace_objects() -> bool {
    std::env::var_os("PROVERB_JITTER_TIMINGS").is_some()
}

/// Where the slots of a unit's locals go.
fn slot_storage() -> Vec<jitter::Zeroed> {
    let storage = native::SLOT_STORAGE.into_iter();
    let zeroed = storage.map(|(name, bytes, align)| jitter::Zeroed {
        name: name.into(),
        bytes: bytes as usize,
        align: align as usize,
    });
    zeroed.collect()
}

pub struct Runner {
    trace: Option<jitter::Timings>,
    reused: bool,
    factory_hit: Option<bool>,
    entries: BTreeMap<String, String>,
    image: Image,
    client: Client,
    compiler: Arc<Compiler>,
    // The client works in it.
    _runtime: Arc<Runtime>,
}

impl Runner {
    pub fn prepare(
        resources: &Resources,
        verified: &VerifiedProgram,
        input: &Prepared<'_>,
        bridges: &BTreeSet<&str>,
        options: &NativeOptions,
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
            runner.close();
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
            data.insert(name, Arc::new(init)).is_none().then_some(())
        }) else {
            return Ok(None);
        };
        let storage = if catalog.uses_slot_stack() {
            slot_storage()
        } else {
            vec![]
        };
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
        let compiler = Arc::new(Compiler {
            catalog,
            items: Mutex::default(),
            resolved: Mutex::default(),
            data,
            reused_data,
            storage,
            backend: native::UnitBackend::new(options).map_err(anyhow::Error::msg)?,
            environment: crate::cache::compiler().context("reading compiler identity")?,
        });
        let program = View(compiler.clone());
        timings.mark("jitter-catalog");
        let (runtime, store) = resources.get()?;
        let trace = trace_objects().then(jitter::Timings::default);
        let client = Client::new(runtime.handle().clone(), store, compiler.clone())?;
        let traced = match &trace {
            Some(log) => client.with_timings(log.clone()),
            None => client.clone(),
        };
        let (image, worker) = resources.factory.prepare(&traced, program, &[])?;
        timings.stages.push(serde_json::json!({
            "stage":"jitter-worker", "ms":0.0, "prestarted":worker.prestarted,
            "acquire_ns":worker.acquire.as_nanos(),
            "start_ns":worker.start.map(|d| d.as_nanos()),
        }));
        timings.mark("jitter-image");
        *resources.recipes.lock().expect("data recipes") = recipes;
        Ok(Some(Self {
            trace,
            reused: false,
            factory_hit: Some(worker.reused),
            _runtime: runtime,
            client,
            compiler,
            image,
            entries,
        }))
    }

    pub fn run(&self, entry: &str, timeout: Duration) -> Result<Option<u32>> {
        let run = self.image.run(&self.entries[entry], 0, timeout)?;
        Ok(match run.value as u32 {
            0 => None,
            1 => Some((run.value >> 32) as u32),
            _ => anyhow::bail!("malformed test report"),
        })
    }

    fn close(self) {
        self.client.saved();
    }

    /// Report what the tests needed, and keep the image if there are
    /// requests to come.
    pub fn finish(self, session: Option<&Resources>, timings: &mut Timings) {
        if let Some(log) = &self.trace {
            timings.stages.push(serde_json::json!({
                "stage":"jitter-materializations", "ms":0.0, "events":log.take()
            }));
        }
        let links = &self.image.links;
        timings.reuse(
            "jitter-link",
            links.taken_over.swap(0, Ordering::Relaxed) as usize,
            links.linked.swap(0, Ordering::Relaxed) as usize,
        );
        timings.reuse(
            "jitter-runner",
            usize::from(self.reused),
            usize::from(!self.reused),
        );
        if let Some(hit) = self.factory_hit {
            timings.reuse("jitter-factory", usize::from(hit), usize::from(!hit));
        }
        let stats = self.client.stats();
        let count =
            |counter: &std::sync::atomic::AtomicU64| counter.swap(0, Ordering::Relaxed) as usize;
        timings.reuse("jitter-object", count(&stats.stored), count(&stats.emitted));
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
            "resolved":demanded,"digest_only":digest_only
        }));
        if let Some(resources) = session
            && self.image.is_live()
        {
            self.client.save();
            *resources.idle.lock().expect("idle runner") = Some(Box::new(self));
        } else {
            self.close();
        }
    }
}
