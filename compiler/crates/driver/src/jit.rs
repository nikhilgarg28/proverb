//! The launch boundary for an already checked and erased test target.
//! Only isolated units qualify, whose one effect is to allocate. Fallbacks precede
//! execution, and no test is retried after a guest failure.
mod program;
pub use program::Program;

use crate::kv::Database;
use crate::timings::Timings;
use anyhow::{Context, Result, ensure};
use jitter::{
    Client, Function,
    isolate::{Image, ImageFactory},
};
use jitter_store::{Memory, Store};
use proverb_backend_cranelift::{self as native, NativeOptions};
use proverb_codegen::{
    Prepared, Reference, UnitCatalog, UnitRequest, VerifiedProgram, image_symbol,
};
use proverb_erase::Linkage;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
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
    tables: Vec<(u32, String)>,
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
}

/// A path to the file that this process runs, even if another one takes its
/// place.
#[cfg(target_os = "linux")]
fn executable() -> PathBuf {
    "/proc/self/exe".into()
}

/// A path to the file that this process runs. It leads nowhere once another one
/// took its place, so no worker is of another version.
#[cfg(target_os = "macos")]
fn executable() -> PathBuf {
    use std::os::unix::fs::MetadataExt;
    static FILE: OnceLock<PathBuf> = OnceLock::new();
    let find = || {
        let path = std::env::current_exe().unwrap_or_default();
        match path.metadata() {
            Ok(file) => format!("/.vol/{}/{}", file.dev(), file.ino()).into(),
            Err(_) => path,
        }
    };
    FILE.get_or_init(find).clone()
}

impl Default for Resources {
    fn default() -> Self {
        // A test can allocate what it could in an executable.
        const MEMORY: u64 = u64::MAX;
        Self {
            idle: Mutex::default(),
            last: Mutex::default(),
            factory: ImageFactory::new(executable(), MEMORY),
            memory: Arc::default(),
            recipes: Mutex::default(),
        }
    }
}

impl Drop for Resources {
    fn drop(&mut self) {
        self.retire();
    }
}
impl Resources {
    pub(super) fn retire(&self) {
        if let Some(runner) = self.idle.lock().expect("idle runner").take() {
            runner.close();
        }
        if let Some(last) = self.last.lock().expect("last program").take() {
            last.close();
        }
    }

    /// Where compiled functions go: into this database, if there is one.
    fn store(&self, db: Option<&Arc<Database>>) -> Arc<dyn Store> {
        match db {
            Some(db) => db.clone(),
            None => self.memory.clone(),
        }
    }
}

/// Opt in separately: this keeps a row for each function that is compiled
/// or linked.
pub(super) fn trace_objects() -> bool {
    std::env::var_os("PROVERB_JITTER_TIMINGS").is_some()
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
        (resources, db): (&Resources, Option<&Arc<Database>>),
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
                    let (mut functions, mut tables) = (Vec::new(), Vec::new());
                    native::check_image_data(&data_item, |offset, target| {
                        match target {
                            Reference::Function(id) => {
                                let gate = blake3::Hash::from(p.function_symbol(id));
                                functions.push((offset, gate.to_hex().to_string()));
                            }
                            Reference::Static(id) => tables.push((offset, image_symbol(p, id))),
                            Reference::ForeignFn(_) => return Err(native::NO_FOREIGN_FN.into()),
                        }
                        Ok(())
                    })
                    .ok()?;
                    DataRecipe {
                        key: data_item.key(),
                        functions,
                        tables,
                    }
                }
            };
            let mut init = jitter::Initializer::deferred(size, align, move || {
                native::image_bytes(&data_item).map_err(anyhow::Error::msg)
            });
            init.functions = recipe.functions.clone();
            init.data = recipe.tables.clone();
            recipes.insert(name.clone(), recipe);
            data.insert(name, Arc::new(init)).is_none().then_some(())
        }) else {
            return Ok(None);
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
            backend: native::UnitBackend::new(options).map_err(anyhow::Error::msg)?,
            environment: crate::cache::compiler().context("reading compiler identity")?,
        });
        let program = View(compiler.clone());
        timings.mark("jitter-catalog");
        let (runtime, store) = (crate::kv::runtime()?, resources.store(db));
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
