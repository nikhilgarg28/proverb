//! What `proverb run` runs in memory. The compiler links `main` and all that
//! it can reach, and the process of the command goes on as that program. The
//! next run links again only what changed.
use super::{Resources, trace_objects};
use crate::kv::Database;
use crate::rust_bridge::Library;
use crate::timings::Timings;
use anyhow::{Context, Result};
use jitter::{
    Client, Function, Initializer,
    isolate::{Changes, Linked, Whole, offers},
};
use proverb_backend_cranelift::{self as native, NativeOptions};
use proverb_codegen::{
    Binding, ImageData, Layouts, Options, Reference, UnitPlan, VerifiedProgram, image_symbol,
    unit_symbol,
};
use proverb_erase::chapter13::{LinkedPatch, Revision};
use std::{
    collections::{BTreeSet, HashMap},
    sync::{Arc, Mutex, MutexGuard, Weak, atomic::Ordering},
};

/// A linked program, for the process of the command that is to run it.
#[derive(Debug)]
pub struct Program {
    pub whole: Whole,
    /// Whether its entry returns an exit code.
    pub returns: bool,
}

impl Program {
    /// Go on as this program, as if the command's shell had started it.
    /// Returns only if that fails.
    pub fn enter(self) -> anyhow::Error {
        for signal in [libc::SIGPIPE, libc::SIGSEGV, libc::SIGBUS] {
            // SAFETY: Gives up what the runtime of this process set.
            unsafe { libc::signal(signal, libc::SIG_DFL) };
        }
        // SAFETY: This process does nothing else, and asks nowhere for these
        // addresses.
        let main = match unsafe { self.whole.enter(abort) } {
            Ok(main) => main,
            Err(e) => return e,
        };
        drop(self.whole);
        let code = if self.returns {
            // SAFETY: The compiler linked a function of this type there.
            unsafe { std::mem::transmute::<*const (), extern "C" fn() -> u32>(main)() }
        } else {
            // SAFETY: As above.
            unsafe { std::mem::transmute::<*const (), extern "C" fn()>(main)() };
            0
        };
        std::process::exit(code as i32)
    }
}

/// How a program in memory aborts, which looks like it does in an executable.
extern "C" fn abort(message: u64) -> ! {
    eprint!("{}", native::abort_message(message).unwrap_or_default());
    std::process::abort()
}

/// The names under which the linker knows some functions, or some data, of a
/// program. Only what linked code refers to has one.
#[derive(Default)]
struct Names {
    of: HashMap<usize, String>,
    ids: HashMap<String, usize>,
}

impl Names {
    fn give(&mut self, id: usize, name: impl FnOnce() -> String) -> &str {
        self.of.entry(id).or_insert_with(|| {
            let name = name();
            self.ids.insert(name.clone(), id);
            name
        })
    }

    /// Take the names of what a patch wrote away, and give those that are
    /// still `there` the one that they have now.
    fn follow(
        &mut self,
        written: &[usize],
        there: impl Fn(usize) -> bool,
        name: impl Fn(usize) -> String,
        changed: &mut BTreeSet<String>,
    ) {
        let mut known = vec![];
        for &id in written {
            if let Some(name) = self.of.remove(&id) {
                if self.ids.get(&name) == Some(&id) {
                    self.ids.remove(&name);
                }
                changed.insert(name);
                known.push(id);
            }
        }
        for id in known.into_iter().filter(|&id| there(id)) {
            self.give(id, || name(id));
        }
    }
}

#[derive(Default)]
struct Symbols {
    functions: Names,
    data: Names,
}

/// This function or data needs more than linked units offer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Unsupported {
    Function(usize),
    Data(usize),
}

impl std::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("not a program for memory")
    }
}

impl std::error::Error for Unsupported {}

/// A program for the linker, which looks at each unit when it gets there.
struct Demanded {
    verified: VerifiedProgram,
    bindings: Arc<Options>,
    symbols: Arc<Mutex<Symbols>>,
    /// The C functions of a library that the program brings along.
    lent: Arc<BTreeSet<String>>,
    /// One for each thread that is at work.
    layouts: Mutex<Vec<Layouts>>,
    environment: jitter::Key,
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(|e| e.into_inner())
}

impl Demanded {
    fn new(
        verified: &VerifiedProgram,
        bindings: &Arc<Options>,
        symbols: &Arc<Mutex<Symbols>>,
        lent: &Arc<BTreeSet<String>>,
    ) -> Result<Self> {
        Ok(Self {
            bindings: bindings.clone(),
            verified: verified.clone(),
            symbols: symbols.clone(),
            lent: lent.clone(),
            layouts: Mutex::default(),
            environment: crate::cache::compiler().context("reading compiler identity")?,
        })
    }
}

impl jitter::Revision for Demanded {
    fn offers(&self, name: &str) -> bool {
        offers(name) || self.lent.contains(name)
    }

    fn declares(&self, name: &str) -> Result<bool> {
        Ok(lock(&self.symbols).functions.ids.contains_key(name))
    }

    fn resolve(&self, name: &str) -> Result<Option<Function>> {
        let Some(&id) = lock(&self.symbols).functions.ids.get(name) else {
            return Ok(None);
        };
        let p = self.verified.interface().program();
        let f = &p.functions[id];
        let binding = match f.body {
            Some(_) => None,
            None => self.bindings.bindings.get(&f.name),
        };
        if matches!(binding, Some(Binding::External(symbol)) if !self.offers(symbol)) {
            anyhow::bail!(Unsupported::Function(id));
        }
        let mut layouts = lock(&self.layouts).pop().unwrap_or_default();
        let unit = UnitPlan::of(&self.verified, id, binding, &mut layouts);
        lock(&self.layouts).push(layouts);
        let unit = unit.ok_or(Unsupported::Function(id))?;
        let mut symbols = lock(&self.symbols);
        unit.references(|reference| {
            match reference {
                Reference::Function(i) => symbols.functions.give(i, || unit_symbol(p, i)),
                Reference::Static(i) => symbols.data.give(i, || image_symbol(p, i)),
                // code that gives out such an address is no unit of its own
                Reference::ForeignFn(_) => return,
            };
        });
        drop(symbols);
        let function = Function::new(name, unit.fingerprint().into(), self.environment)?;
        Ok(Some(function.with_prepared(Arc::new(unit))))
    }

    fn initializer(&self, name: &str) -> Result<Option<Arc<Initializer>>> {
        let Some(&id) = lock(&self.symbols).data.ids.get(name) else {
            return Ok(None);
        };
        let data = ImageData::of(&self.verified, id).ok_or(Unsupported::Data(id))?;
        let layout = data.layout(data.item().ty).context("data has no layout")?;
        let (mut functions, mut tables) = (vec![], vec![]);
        native::check_image_data(&data, |at, target| {
            let mut symbols = lock(&self.symbols);
            let p = data.program();
            match target {
                Reference::Function(i) => {
                    let name = symbols.functions.give(i, || unit_symbol(p, i));
                    functions.push((at, name.to_owned()));
                }
                Reference::Static(i) => {
                    let name = symbols.data.give(i, || image_symbol(p, i));
                    tables.push((at, name.to_owned()));
                }
                Reference::ForeignFn(_) => return Err(native::NO_FOREIGN_FN.into()),
            }
            Ok(())
        })
        .map_err(anyhow::Error::msg)?;
        let bytes = native::image_bytes(&data).map_err(anyhow::Error::msg)?;
        let mut init = Initializer::new(layout.align as usize, bytes, functions);
        init.data = tables;
        Ok(Some(Arc::new(init)))
    }
}

struct Backend(native::UnitBackend);

impl jitter::Codegen for Backend {
    fn identity(&self) -> &str {
        self.0.identity()
    }
    fn emit(&self, f: &Function) -> Result<Vec<u8>> {
        let plan = f.prepared::<UnitPlan>().context("a unit without a plan")?;
        (self.0.emit_unit(&plan.unit(), false))
            .map(|output| output.object)
            .map_err(anyhow::Error::msg)
    }
}

/// How the last `run` ended for the linker, and what changed since. It does
/// not keep the program.
pub(super) struct Last {
    program: Weak<proverb_erase::Program>,
    entry: String,
    bindings: Arc<Options>,
    lent: Arc<BTreeSet<String>>,
    result: std::result::Result<Kept, Unsupported>,
}

struct Kept {
    client: Client,
    symbols: Arc<Mutex<Symbols>>,
    linked: Linked,
    changes: Changes,
}

impl Last {
    pub(super) fn close(self) {
        if let Ok(kept) = self.result {
            kept.client.saved();
        }
    }

    /// Returns whether it is of any use for the program that a patch gives.
    fn follow(&mut self, patch: &LinkedPatch, ir: &proverb_erase::Program) -> bool {
        match &mut self.result {
            Ok(kept) => {
                let mut symbols = lock(&kept.symbols);
                symbols.functions.follow(
                    &patch.functions,
                    |id| {
                        let f = &ir.functions[id];
                        f.body.is_some() || self.bindings.bindings.contains_key(&f.name)
                    },
                    |id| unit_symbol(ir, id),
                    &mut kept.changes.functions,
                );
                symbols.data.follow(
                    &patch.statics,
                    |_| true,
                    |id| image_symbol(ir, id),
                    &mut kept.changes.data,
                );
                // A check can remove the entry and a later edit can put it
                // back under the same name. The entry has no caller to
                // rediscover its slot. Retire this image when its root goes.
                symbols.functions.ids.contains_key(&self.entry)
            }
            Err(Unsupported::Function(id)) => !patch.functions.contains(id),
            Err(Unsupported::Data(id)) => !patch.statics.contains(id),
        }
    }
}

impl Kept {
    fn new(
        (resources, db): (&Resources, Option<&Arc<Database>>),
        verified: &VerifiedProgram,
        (bindings, lent): (&Arc<Options>, &Arc<BTreeSet<String>>),
        (function, entry): (usize, &str),
        options: &NativeOptions,
        threads: usize,
        log: Option<&jitter::Timings>,
    ) -> Result<Self> {
        let backend = native::UnitBackend::new(options).map_err(anyhow::Error::msg)?;
        let (runtime, store) = (crate::kv::runtime()?, resources.store(db));
        let client = Client::new(runtime.handle().clone(), store, Arc::new(Backend(backend)))?;
        let mut symbols = Symbols::default();
        symbols.functions.give(function, || entry.to_owned());
        let symbols = Arc::new(Mutex::new(symbols));
        let program = Demanded::new(verified, bindings, &symbols, lent)?;
        let timed = timed(&client, log);
        let linked = Linked::new(&resources.factory, &timed, program, entry, threads)?;
        Ok(Self {
            client,
            symbols,
            linked,
            changes: Changes::default(),
        })
    }

    fn update(
        &mut self,
        verified: &VerifiedProgram,
        (bindings, lent): (&Arc<Options>, &Arc<BTreeSet<String>>),
        threads: usize,
        log: Option<&jitter::Timings>,
    ) -> Result<()> {
        let changes = std::mem::take(&mut self.changes);
        if changes.functions.is_empty() && changes.data.is_empty() {
            return Ok(());
        }
        let program = Demanded::new(verified, bindings, &self.symbols, lent)?;
        // What the last run compiled may be needed at another address.
        self.client.saved();
        (self.linked).update(&timed(&self.client, log), program, &changes, threads)
    }
}

fn timed(client: &Client, log: Option<&jitter::Timings>) -> Client {
    match log {
        Some(log) => client.with_timings(log.clone()),
        None => client.clone(),
    }
}

impl Resources {
    /// Say that the target of these resources has another program now.
    pub fn follow(&self, revision: &Revision<'_>) {
        let mut last = lock(&self.last);
        let ir = revision.ir();
        let stands = last.as_mut().is_none_or(|last| {
            let same = std::ptr::eq(last.program.as_ptr(), Arc::as_ptr(ir));
            let patch = revision.patch_since(&last.program);
            let stands = same || patch.is_some_and(|patch| last.follow(patch, ir));
            last.program = Arc::downgrade(ir);
            stands
        });
        if !stands && let Some(last) = last.take() {
            last.close();
        }
    }

    /// Link the function in this slot, which starts a program with these
    /// functions from the C library or that one. Returns nothing if the program needs more than linked units offer.
    pub fn link(
        &self,
        db: Option<&Arc<Database>>,
        verified: &VerifiedProgram,
        (function, imports, library): (usize, &[(String, String)], Option<&Library>),
        options: &NativeOptions,
        threads: usize,
        timings: &mut Timings,
    ) -> Result<Option<Program>> {
        let p = verified.program();
        if (p.target).is_some_and(|t| t != proverb_target::Target::host()) {
            return Ok(None);
        }
        let entry = unit_symbol(p, function);
        let bindings = Arc::new(Options::model_memory().with_imports(p, imports));
        let lent = library
            .map(|library| library.names.clone())
            .unwrap_or_default();
        let log = trace_objects().then(jitter::Timings::default);
        let mut last = lock(&self.last);
        let earlier = last.take().filter(|last| {
            std::ptr::eq(last.program.as_ptr(), Arc::as_ptr(p))
                && last.entry == entry
                && last.bindings.bindings == bindings.bindings
                && last.lent == lent
        });
        let earlier = match earlier.map(|last| last.result) {
            Some(Err(unsupported)) => Some(Err(unsupported)),
            Some(Ok(mut kept)) if kept.linked.lasts(&self.factory) => {
                // It may fail for a function that nothing calls any more.
                let updated = kept.update(verified, (&bindings, &lent), threads, log.as_ref());
                updated.is_ok().then_some(Ok(kept))
            }
            _ => None,
        };
        let result = match earlier {
            Some(result) => result,
            None => {
                let entry = (function, &entry[..]);
                let (at, log) = ((self, db), log.as_ref());
                match Kept::new(
                    at,
                    verified,
                    (&bindings, &lent),
                    entry,
                    options,
                    threads,
                    log,
                ) {
                    Ok(kept) => Ok(kept),
                    Err(e) => Err(e.downcast::<Unsupported>()?),
                }
            }
        };
        if let Some(log) = log {
            timings.stages.push(serde_json::json!({
                "stage":"jitter-materializations", "ms":0.0, "events":log.take()
            }));
        }
        let program = match &result {
            Ok(kept) => {
                let (links, stats) = (&kept.linked.links, kept.client.stats());
                let count = |counter: &std::sync::atomic::AtomicU64| {
                    counter.swap(0, Ordering::Relaxed) as usize
                };
                timings.reuse(
                    "jitter-link",
                    count(&links.taken_over),
                    count(&links.linked),
                );
                timings.reuse("jitter-object", count(&stats.stored), count(&stats.emitted));
                kept.client.save();
                let mut whole = kept.linked.whole()?;
                whole.library = library.map(|library| library.path.clone());
                Some(Program {
                    whole,
                    returns: !p.zero_sized(p.functions[function].result),
                })
            }
            Err(_) => {
                timings.add("jitter-fallback", 0.);
                None
            }
        };
        *last = Some(Last {
            program: Arc::downgrade(p),
            entry,
            bindings,
            lent,
            result,
        });
        Ok(program)
    }
}
