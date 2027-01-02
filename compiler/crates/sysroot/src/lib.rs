//! The toolchain's checked standard library (`core.syntax.decls`).
//!
//! The standard library is elaborated and checked once and stored without
//! its proofs: its bodies keep only what erasure reads, and each proof
//! among its definitions only its statement (`Program::stored_library`).
//! A chapter 13 build loads it, admits its definitions without checking
//! them again and checks only its own declarations against it, so no build
//! checks the standard library again. Beside it the library keeps
//! elaboration's view of its declarations, which a build extends with its
//! own instead of building it again from the library's source.
//!
//! A stored library is filed under [`STAMP`], a digest of everything that
//! can change it: the library's source and the compiler crates that make
//! it (see `build.rs`). [`ensure`] loads the library stored under this
//! compiler's stamp, or makes and stores it when there is none, so a
//! rebuilt compiler finds its library without a separate step, and a
//! rebuild that leaves those crates alone (code generation, the driver)
//! keeps it.
//!
//! The libraries live in one directory: `PROVERB_SYSROOT` if set, else
//! `proverb-sysroot` beside the running executable. A test executable
//! (in `deps/`) uses the one beside the compiler of the same profile, so
//! tests and the `proverb` they run share one library.

use proverb_core::chapter13 as c;
use proverb_core::proof_kernel::CheckedLogicEnv;
use proverb_store::Bytes;
use proverb_store::container::{self, Header, kind};
use proverb_store::terms::Store;
use proverb_target::{CModel, Endian, PointerWidth, ScalarAlign, Target};
use std::collections::HashMap;
use std::fs::File;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

/// A per-load observer. Worker intervals may overlap on the same clock.
/// The byte count describes the input section, independent of page faults.
pub type Observer<'a> =
    dyn Fn(&'static str, std::time::Instant, std::time::Instant, usize) + Sync + 'a;
#[derive(Default)]
pub struct Startup<'a> {
    observer: Option<&'a Observer<'a>>,
    pool: Option<&'a rayon_core::ThreadPool>,
}

impl<'a> Startup<'a> {
    pub fn new(observer: Option<&'a Observer<'a>>) -> Self {
        Self {
            observer,
            pool: None,
        }
    }

    // Reuse the session's large stacks. Standalone loaders may run on
    // a small caller stack and must also handle deeply nested Core trees.
    fn join<A: Send, B: Send>(
        &self,
        left: impl FnOnce() -> A + Send,
        right: impl FnOnce() -> B + Send,
    ) -> Option<(A, B)> {
        if let Some(pool) = self.pool {
            return Some(pool.join(left, right));
        }
        std::thread::scope(|scope| {
            let worker = || std::thread::Builder::new().stack_size(1 << 30);
            let a = worker().spawn_scoped(scope, left).ok()?;
            let b = worker().spawn_scoped(scope, right).ok()?;
            let a = a.join();
            let b = b.join();
            Some((a.ok()?, b.ok()?))
        })
    }

    pub fn measure<T>(&self, name: &'static str, bytes: usize, f: impl FnOnce() -> T) -> T {
        let Some(record) = self.observer else {
            return f();
        };
        let start = std::time::Instant::now();
        let value = f();
        record(name, start, std::time::Instant::now(), bytes);
        value
    }
}

/// The digest of the library's source and of the compiler crates that make
/// it, computed when this crate is built.
pub const STAMP: [u8; 32] = include!(concat!(env!("OUT_DIR"), "/stamp.rs"));

/// The target determines both integer contracts and the native-byte methods.
pub const TARGETS: [Target; 4] = [
    Target::LITTLE_64,
    Target::new(PointerWidth::W32, Endian::Little),
    Target::new(PointerWidth::W64, Endian::Big),
    Target::new(PointerWidth::W32, Endian::Big),
];

/// The checked standard library for one target.
pub struct Library {
    target: Target,
    /// The store of the library's own terms, over the prelude's, sealed:
    /// what is stored.
    terms: Arc<Store>,
    /// `terms` with a layer over it in which [`Library::kernel`] admitted
    /// the library's logical declarations, sealed: a build's store is a
    /// layer over it ([`Library::new_store`]).
    pub store: Arc<Store>,
    /// The library's Core program, checked, stored without its proofs.
    pub program: c::Program,
    /// Elaboration's view of the library's declarations.
    pub env: proverb_elab::from_typed::Env,
    /// The library's logical declarations admitted once, in the top layer
    /// of `store`: each check of a program after the library extends it
    /// rather than admitting the library again. None when they are not
    /// admitted, and each check then admits them itself.
    pub kernel: Option<Arc<c::kernel::LibraryKernel>>,
}

impl Library {
    /// The library of a program and view whose terms are in `terms`, its
    /// logical declarations admitted in a layer over it.
    fn new(
        target: Target,
        terms: Arc<Store>,
        mut program: c::Program,
        mut env: proverb_elab::from_typed::Env,
        trace: &Startup<'_>,
    ) -> Library {
        // shared by each build's view, not copied into it
        trace.measure("freeze", 0, || {
            env.freeze();
            program.freeze();
        });
        let mut top = Store::over_sealed(terms.clone());
        let kernel = trace
            .measure("admit", 0, || {
                c::kernel::LibraryKernel::admit(&mut top, &program)
            })
            .ok()
            .map(Arc::new);
        Library {
            target,
            terms,
            store: Arc::new(top),
            program,
            env,
            kernel,
        }
    }

    /// A store for a build against the library: a layer over the
    /// library's, in which the library's terms keep their ids.
    pub fn new_store(&self) -> Store {
        Store::over_sealed(self.store.clone())
    }

    /// The library as programs are elaborated after it.
    pub fn base(&self) -> c::kernel::Base<'_> {
        c::kernel::Base {
            program: &self.program,
            kernel: self.kernel.as_deref(),
        }
    }

    /// What `write` makes, each term as its id in the library's store.
    fn with_ids<T>(&self, write: impl FnOnce() -> T) -> T {
        let mut st = Store::over_sealed(self.terms.clone());
        c::terms::with_ids(&mut st, write)
    }

    /// The library as it is stored, for its target: a container
    /// (`proverb_store::container`) filed under [`STAMP`] whose sections
    /// are the library's term store (the prelude's terms included, at their
    /// ids), and its program and elaboration's view in postcard, each term
    /// written as its id in that store ([`c::terms::with_ids`]).
    fn write(&self) -> Result<Vec<u8>, postcard::Error> {
        let mut header = self.program.clone();
        let bodies = std::mem::take(&mut header.bodies);
        let signatures = std::mem::take(&mut header.fns);
        let program = || {
            Ok::<_, postcard::Error>(pair(
                &postcard::to_allocvec(&(&header, signatures.write_image()?))?,
                &bodies.write_image()?,
            ))
        };
        let (terms, program, env) = std::thread::scope(|s| {
            let terms = s.spawn(|| self.terms.write());
            // Core bodies nest deeply
            let program = std::thread::Builder::new()
                .stack_size(1 << 30)
                .spawn_scoped(s, || self.with_ids(program))
                .expect("a thread to write the program");
            let env = self.with_ids(|| self.env.write_image());
            let done = "a part of the library is written";
            (terms.join().expect(done), program.join().expect(done), env)
        });
        let (program, env) = (program?, env?);
        Ok(container::write(
            Header {
                key: STAMP,
                width: self.target.pointer_width.bits(),
            },
            &[
                (kind::FLAGS, &postcard::to_allocvec(&self.target)?),
                (kind::TERMS, &sealed(terms)),
                (kind::CORE_PROGRAM, &program),
                (kind::ELAB_ENV, &env),
                (kind::RESOLVED_PREFIX, &prefix(self.target).encode()?),
            ],
        ))
    }
}

// The terms are followed by their checksum, so that they start where the
// section does.
fn sealed(mut data: Vec<u8>) -> Vec<u8> {
    let digest = blake3::hash(&data);
    data.extend_from_slice(digest.as_bytes());
    data
}

fn unsealed(section: &[u8]) -> Option<&[u8]> {
    let (data, digest) = section.split_last_chunk::<32>()?;
    (blake3::hash(data).as_bytes() == digest).then_some(data)
}

// A single checksum covers both related tables and the boundary between
// them. The loader can then send borrowed slices to independent decoders.
fn pair(first: &[u8], second: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(40 + first.len() + second.len());
    out.extend_from_slice(&[0; 32]);
    out.extend_from_slice(&(first.len() as u64).to_le_bytes());
    out.extend_from_slice(first);
    out.extend_from_slice(second);
    let digest = blake3::hash(&out[32..]);
    out[..32].copy_from_slice(digest.as_bytes());
    out
}

fn split_pair(section: &[u8]) -> Option<(&[u8], &[u8])> {
    let (digest, data) = section.split_at_checked(32)?;
    if digest != blake3::hash(data).as_bytes() {
        return None;
    }
    let (size, data) = data.split_at_checked(8)?;
    data.split_at_checked(usize::try_from(u64::from_le_bytes(size.try_into().ok()?)).ok()?)
}

fn decode_table<'a, T: serde::Deserialize<'a>>(bytes: &'a [u8]) -> Option<T> {
    let (table, tail) = postcard::take_from_bytes(bytes).ok()?;
    tail.is_empty().then_some(table)
}

/// The standard library resolved and its signatures collected, for a
/// target: the fixed prefix every program's resolution and type checking
/// start from (`proverb_resolve::resolve_beside`,
/// `proverb_types::check_beside_prefix`). Stored with the checked library and
/// shared by all clients of this target in a process.
pub struct Prefix {
    pub resolved: proverb_resolve::StdPrefix,
    pub types: proverb_types::TypesPrefix,
}

impl Prefix {
    // The resolver and type tables use the same closed numbering. Publish
    // them together only in the trusted toolchain image, never a project KV.
    fn encode(&self) -> Result<Vec<u8>, postcard::Error> {
        Ok(pair(
            &self.resolved.write_image()?,
            &self.types.encode_library()?,
        ))
    }

    fn read(target: Target, bytes: &Bytes, trace: &Startup<'_>) -> Option<Self> {
        let image = container::open(bytes)?;
        if image.header
            != (Header {
                key: STAMP,
                width: target.pointer_width.bits(),
            })
            || postcard::from_bytes::<Target>(image.section(kind::FLAGS)?).ok()? != target
        {
            return None;
        }
        let section = image.section(kind::RESOLVED_PREFIX)?;
        let (names, signatures) = split_pair(section)?;
        let (names, signatures) = trace.join(
            || {
                trace.measure("restore-resolved", names.len(), || {
                    proverb_resolve::StdPrefix::read_image(
                        bytes::Bytes::from_owner(bytes.clone()).slice_ref(names),
                    )
                })
            },
            || {
                trace.measure("restore-types", signatures.len(), || {
                    proverb_types::LibrarySignatures::decode(
                        bytes::Bytes::from_owner(bytes.clone()).slice_ref(signatures),
                    )
                })
            },
        )?;
        let (resolved, decoded) = (names?, signatures?);
        if resolved.target() != target {
            return None;
        }
        let types = decoded.bind(&resolved)?;
        Some(Self { resolved, types })
    }
}

static BUILT: OnceLock<Mutex<HashMap<Target, Arc<Prefix>>>> = OnceLock::new();
static LOADED: OnceLock<Mutex<HashMap<Target, Arc<Library>>>> = OnceLock::new();

/// Prepare a fresh session alongside caller work such as reading the
/// compiler identity. Only independent reads of one immutable image run
/// inside the pool. In particular no worker waits on the library locks
/// or enters the cold builder, which can itself request the prefix.
/// Return false when the caller must run its work on the ordinary path.
pub fn prepare_session(target: Target, trace: &Startup<'_>, work: impl FnOnce() + Send) -> bool {
    let Some(bytes) = trace.measure("map", 0, || Bytes::map(&file(&dir()?, target))) else {
        return false;
    };
    let threads = proverb_work::workers(0).min(4);
    let Some((library, prefix)) = restore_session(bytes, target, trace, threads, work) else {
        return false;
    };
    // Publish only after both readers succeed and all workers have exited.
    // Preserve the identity of any rows already returned to another caller.
    BUILT
        .get_or_init(Default::default)
        .lock()
        .unwrap_or_else(|p| p.into_inner())
        .entry(target)
        .or_insert_with(|| Arc::new(prefix));

    LOADED
        .get_or_init(Default::default)
        .lock()
        .unwrap_or_else(|p| p.into_inner())
        .entry(target)
        .or_insert_with(|| Arc::new(library));
    true
}

fn restore_session(
    bytes: Bytes,
    target: Target,
    trace: &Startup<'_>,
    threads: usize,
    work: impl FnOnce() + Send,
) -> Option<(Library, Prefix)> {
    let (library, prefix) = rayon_core::ThreadPoolBuilder::new()
        .num_threads(threads)
        .stack_size(1 << 30)
        .build_scoped(
            |thread| thread.run(),
            |pool| {
                let trace = &Startup {
                    observer: trace.observer,
                    pool: Some(pool),
                };
                trace.measure("prepared-image", bytes.len(), || {
                    pool.join(
                        || {
                            pool.join(
                                || decode_observed(bytes.clone(), target, trace),
                                || {
                                    trace.measure("frontend-prefix", 0, || {
                                        Prefix::read(target, &bytes, trace)
                                    })
                                },
                            )
                        },
                        work,
                    )
                    .0
                })
            },
        )
        .ok()?;
    Some((library?, prefix?))
}

/// The [`Prefix`] for `target`, built on first use in this process, of
/// the library in its own module tree (`std::range::Range`): what every
/// build resolves beside (`proverb_resolve::resolve_organized_beside` for
/// packages with manifests and single files, `proverb_resolve::resolve_beside`
/// for packages without), so that it and the stored library name each item
/// the same way.
pub fn prefix(target: proverb_target::Target) -> Arc<Prefix> {
    prefix_observed(target, &Startup::default())
}

/// Record resolution and type collection separately on first use.
pub fn prefix_observed(target: Target, trace: &Startup<'_>) -> Arc<Prefix> {
    let built = BUILT.get_or_init(Default::default);
    let mut built = built.lock().unwrap_or_else(|p| p.into_inner());
    built
        .entry(target)
        .or_insert_with(|| {
            if let Some(dir) = dir()
                && let Some(bytes) = Bytes::map(&file(&dir, target))
                && let Some(prefix) = Prefix::read(target, &bytes, trace)
            {
                return Arc::new(prefix);
            }
            let resolved = trace.measure("resolve-prefix", 0, || {
                proverb_resolve::StdPrefix::organized(target, 0)
            });
            let types = trace.measure("types-prefix", 0, || {
                proverb_types::TypesPrefix::new(&resolved, 0)
            });
            Arc::new(Prefix { resolved, types })
        })
        .clone()
}

/// Where the libraries are kept.
pub fn dir() -> Option<PathBuf> {
    if let Some(d) = std::env::var_os("PROVERB_SYSROOT") {
        return Some(PathBuf::from(d));
    }
    let exe = std::env::current_exe().ok()?;
    Some(beside(&exe)?.join("proverb-sysroot"))
}

/// The directory of the compiler that `exe` belongs to: its own or, for a
/// test executable, that of its profile, so that every test shares one copy.
/// Cargo keeps a test executable in the profile's `deps` or, since Rust
/// 1.101, in `build/<package>/<hash>/out`.
fn beside(exe: &Path) -> Option<&Path> {
    let own = exe.parent()?;
    let named = |d: &Path, name: &str| d.file_name().is_some_and(|n| n == name);
    if named(own, "deps") {
        return own.parent();
    }
    let build = own.ancestors().nth(3);
    match build.filter(|build| named(own, "out") && named(build, "build")) {
        Some(build) => build.parent(),
        None => Some(own),
    }
}

fn file(dir: &Path, target: Target) -> PathBuf {
    let order = match target.endian {
        Endian::Little => "le",
        Endian::Big => "be",
    };
    // The C model is part of the name only when it is not the pointer-sized
    // one, which the C type names of `std::ffi` follow.
    let mut c = String::new();
    if target.c != CModel::pointer_sized(target.pointer_width) {
        let sign = if target.c.char_signed { "s" } else { "u" };
        c = format!("-c{sign}{}", target.c.long.bits());
    }
    // The alignment of scalars, too, is named only when it is not their size.
    let mut align = String::new();
    if target.scalar_align != ScalarAlign::NATURAL {
        let ScalarAlign { u64, u128, f64 } = target.scalar_align;
        align = format!("-a{u64}.{u128}.{f64}");
    }
    // So is the architecture whose asm code the library has.
    let mut asm = String::new();
    if target.asm() != Target::new(target.pointer_width, target.endian).asm() {
        asm = format!("-{}", target.asm().map_or("noasm", |arch| arch.name()));
    }
    dir.join(format!(
        "std-{}-{order}{c}{align}{asm}.core",
        target.pointer_width.bits()
    ))
}

/// The library for this target, stored under
/// [`STAMP`], made and stored first if there is none. Loaded once per
/// process. If it cannot be stored (a read-only toolchain directory), it
/// is made and used anyway, and `warn` is told why.
pub fn ensure(target: Target, warn: &mut dyn FnMut(String)) -> Result<Arc<Library>, String> {
    ensure_observed(target, warn, &Startup::default())
}

/// As in ensure, reporting only work actually performed.
pub fn ensure_observed(
    target: Target,
    warn: &mut dyn FnMut(String),
    trace: &Startup<'_>,
) -> Result<Arc<Library>, String> {
    let loaded = LOADED.get_or_init(Default::default);
    // one target at a time: two threads never make the same library
    let mut loaded = loaded.lock().unwrap_or_else(|p| p.into_inner());
    if let Some(library) = loaded.get(&target) {
        return Ok(library.clone());
    }
    let dir = dir().ok_or("the toolchain directory cannot be found")?;
    let library = Arc::new(load_or_make(&dir, target, warn, trace)?);
    loaded.insert(target, library.clone());
    Ok(library)
}

fn load_or_make(
    dir: &Path,
    target: Target,
    warn: &mut dyn FnMut(String),
    trace: &Startup<'_>,
) -> Result<Library, String> {
    let path = file(dir, target);
    if let Some(library) = load(&path, target, trace) {
        return Ok(library);
    }
    // Another process may be making it: wait for it rather than make it
    // twice. Without a lock (no directory) every process makes its own.
    let lock = std::fs::create_dir_all(dir)
        .and_then(|()| File::create(path.with_extension("lock")))
        .and_then(|f| f.lock().map(|()| f));
    if lock.is_ok()
        && let Some(library) = load(&path, target, trace)
    {
        return Ok(library);
    }
    let library = trace.measure("build-library", 0, || make(target, 0))?;
    if let Err(e) = store(&path, &library) {
        warn(format!(
            "the standard library is checked but cannot be stored at {}: {e}",
            path.display()
        ));
    }
    drop(lock);
    Ok(library)
}

/// Elaborate and check the standard library this compiler carries.
/// `threads` is a worker count (0 uses every core).
pub fn make(target: Target, threads: usize) -> Result<Library, String> {
    let (st, program, env) = made(target, threads)?;
    let library = Library::kept(target, &st, program, env);
    proverb_work::free_aside(st);
    library
}

/// Use exactly the same target for source selection and proof checking.
/// `threads` is a worker count (0 uses every core). It never changes what
/// is made.
fn made(
    target: Target,
    threads: usize,
) -> Result<(Store, c::Program, proverb_elab::from_typed::Env), String> {
    let (resolved, checked) = checked_source(&prefix(target))?;
    let mut st = c::new_store();
    let (program, env) =
        proverb_elab::from_source::stored_std_library(&mut st, &resolved, &checked, threads)?;
    proverb_work::free_aside((resolved, checked));
    if let Some(found) = proverb_core::generics::instances::check(&program) {
        return Err(found.error().to_string());
    }
    Ok((st, program, env))
}

/// The library elaborated and checked, with the environment its logical
/// declarations were admitted to. That one has their proofs, which the
/// stored library leaves out.
pub fn elaborated(
    st: &mut Store,
    target: Target,
    threads: usize,
) -> Result<(c::Program, proverb_elab::from_typed::Env, CheckedLogicEnv), String> {
    let (resolved, checked) = checked_source(&prefix(target))?;
    let (program, env, logic) =
        proverb_elab::from_source::std_library(st, &resolved, &checked, threads)?;
    if let Some(found) = proverb_core::generics::instances::check(&program) {
        return Err(found.error().to_string());
    }
    Ok((program, env, logic))
}

fn checked_source(
    prefix: &Prefix,
) -> Result<(proverb_resolve::Resolved, proverb_types::Checked), String> {
    // The library as every build resolves it (its own module tree), beside
    // one package: only a world with a package beside the library names
    // the library's declarations for elaboration.
    let script = proverb_resolve::organization::read_embedded_script(
        "example",
        "fn main() {}",
        &Default::default(),
    )
    .map_err(|e| format!("the package beside the library: {e}"))?;
    let target = prefix.resolved.target();
    let resolved = proverb_resolve::resolve_organized_beside(
        &prefix.resolved,
        vec![script.source],
        script.parsed,
        script.modules.into_iter().map(Some).collect(),
        vec![proverb_resolve::CrateEdges::default()],
        0,
    );
    // Reuse the same signatures as a client. A cold sysroot must still
    // type-check every library body before it can be stored.
    let checked = proverb_types::check_with_prefix(&prefix.types, &resolved, 0, true, target);
    if resolved.errors() > 0 || checked.errors() > 0 {
        return Err("the standard library does not resolve and type check".into());
    }
    Ok((resolved, checked))
}

impl Library {
    /// The library of `program` and `env`, whose terms are in `st`, with
    /// only the terms they hold copied into a store of its own: what
    /// elaborating and checking made on the way is left behind.
    fn kept(
        target: Target,
        st: &Store,
        mut program: c::Program,
        mut env: proverb_elab::from_typed::Env,
    ) -> Result<Library, String> {
        let mut kept = c::new_store();
        let mut m = c::ids::Moved::new(st, &mut kept);
        program.ids(&mut m);
        env.ids(&mut m);
        let models = env.model_inductives.iter().flat_map(|i| i.terms());
        for t in program.shared().chain(models) {
            t.intern(&mut kept)?;
        }
        for t in env.shared() {
            t.intern(&mut kept)?;
        }
        let kept = Arc::new(kept);
        Ok(Library::new(
            target,
            kept,
            program,
            env,
            &Startup::default(),
        ))
    }
}

/// Make the library and store it under this compiler's stamp, replacing
/// any stored one.
pub fn rebuild(target: Target) -> Result<(PathBuf, u64), String> {
    let dir = dir().ok_or("the toolchain directory cannot be found")?;
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let library = make(target, 0)?;
    let path = file(&dir, target);
    let size = store(&path, &library).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok((path, size))
}

fn store(path: &Path, library: &Library) -> std::io::Result<u64> {
    let bytes = library.write().map_err(std::io::Error::other)?;
    replace(path, &bytes)?;
    Ok(bytes.len() as u64)
}

/// Written whole, then moved in place, so no reader sees half a file (and a
/// reader that mapped the old one keeps its contents).
fn replace(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    let mut part = path.as_os_str().to_owned();
    part.push(format!(".part{}", std::process::id()));
    let mut f = File::create(&part)?;
    f.write_all(bytes)?;
    f.sync_all()?;
    std::fs::rename(&part, path)
}

/// The library at `path` if it is stored under this compiler's stamp.
fn load(path: &Path, target: Target, trace: &Startup<'_>) -> Option<Library> {
    let bytes = trace.measure("map", 0, || Bytes::map(path))?;
    decode_observed(bytes, target, trace)
}

/// The library stored in `bytes`, or `None` when it is of another
/// compiler or target or damaged. The term store is checked whole, and each
/// term of the program and of the view is a checked id in it. It holds the
/// prelude's terms at their ids, since [`Library::kept`] made it over the
/// prelude's store and the stamp covers the prelude: a load need not read
/// the prelude. Core bodies nest deeply: the decoding thread gets the stack
/// that nesting needs.
#[cfg(test)]
fn decode(bytes: Bytes, target: Target) -> Option<Library> {
    decode_observed(bytes, target, &Startup::default())
}

fn decode_observed(bytes: Bytes, target: Target, trace: &Startup<'_>) -> Option<Library> {
    let file = trace.measure("container", bytes.len(), || container::open(&bytes))?;
    let width = target.pointer_width.bits();
    if file.header != (Header { key: STAMP, width })
        || postcard::from_bytes::<Target>(file.section(kind::FLAGS)?).ok()? != target
    {
        return None;
    }
    let at = |k: u32| {
        let start = file.offset(k)?;
        Some(start..start + file.section(k)?.len())
    };
    let (terms, program, env) = (
        file.section(kind::TERMS)?,
        at(kind::CORE_PROGRAM)?,
        at(kind::ELAB_ENV)?,
    );
    let program_end = program.end;
    let (program, bodies) = trace.measure("validate-program", program.len(), || {
        split_pair(&bytes[program])
    })?;
    // Nothing checks the library's terms again, so a damaged one must not
    // be read. The two take separate threads.
    let (terms_hold, st) = trace.join(
        || trace.measure("validate-terms", terms.len(), || unsealed(terms).is_some()),
        || {
            let data = terms.get(..terms.len().checked_sub(32)?)?;
            trace.measure("terms", data.len(), || Store::read_unindexed(data).ok())
        },
    )?;
    let st = st?;
    if !terms_hold {
        return None;
    }
    // Both decoders accept only ids of this checked store, each with a
    // store over it and an id codec of its own. They read terms by id, so
    // the table that admission looks terms up in is made beside them.
    let st = Arc::new(st);
    let decode_tables = || {
        let (mut header, signatures) = trace.measure("decode-program", program.len(), || {
            c::terms::with_stored(&st, || decode_table::<(c::Program, &[u8])>(program))
        })?;
        if !header.bodies.is_empty() || !header.fns.is_empty() {
            return None;
        }
        // The signature directory ends immediately before the body
        // records, under the same checked section digest.
        let end = program_end - bodies.len();
        header.fns = trace.measure("index-signatures", signatures.len(), || {
            c::Signatures::read_image(&bytes, end - signatures.len()..end, &st)
        })?;
        Some(header)
    };
    let decode_runtime = || {
        let env = trace.measure("decode-env", env.len(), || {
            proverb_elab::from_typed::Env::read_image(&bytes, env, &st)
        })?;
        let bodies = trace.measure("decode-bodies", bodies.len(), || {
            c::Bodies::read_image(&bytes, program_end - bodies.len()..program_end, &st)
        })?;
        Some((bodies, env))
    };
    let (indexed, decoded) = trace.join(
        || trace.measure("index-terms", terms.len(), || st.index()),
        || trace.join(decode_tables, decode_runtime),
    )?;
    indexed.ok()?;
    let (tables, runtime) = decoded?;
    let mut program = tables?;
    let (bodies, env) = runtime?;
    program.bodies = bodies;
    Some(trace.measure("freeze-admit", 0, || {
        Library::new(target, st, program, env, trace)
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_executable_of_a_profile_finds_the_same_directory() {
        for exe in [
            "target/debug/proverb",
            "target/debug/deps/chapter13-0123",
            "target/debug/build/proverb-testkit/0123/out/chapter13-0123",
        ] {
            assert_eq!(
                beside(Path::new(exe)),
                Some(Path::new("target/debug")),
                "{exe}"
            );
        }
        // a directory that is only called `out` holds a compiler of its own
        for exe in ["out/proverb", "a/b/c/out/proverb"] {
            assert_eq!(beside(Path::new(exe)), Path::new(exe).parent(), "{exe}");
        }
    }

    #[test]
    fn building_with_the_prefix_keeps_every_standard_library_body() {
        for target in TARGETS {
            let (resolved, checked) = checked_source(&prefix(target)).unwrap();
            assert_eq!(checked.sigs.target, target);
            let whole = proverb_types::check_for_target(&resolved, 1, true, target);
            assert_eq!(whole.errors(), 0, "{}", whole.render(&resolved));
            let every = proverb_types::typed_out::emit_std_named(&resolved, &whole, 1);
            let prefix = proverb_types::typed_out::emit_std_named(&resolved, &checked, 0);
            assert!(!every.is_empty());
            assert_eq!(every.len(), prefix.len());
            for (expected, actual) in every.into_iter().zip(prefix) {
                assert_eq!(expected, actual, "{}", expected.1);
            }
        }
    }

    #[test]
    fn restored_frontend_matches_clean_library_on_each_target() {
        for target in TARGETS {
            let resolved = proverb_resolve::StdPrefix::organized(target, 1);
            let types = proverb_types::TypesPrefix::new(&resolved, 1);
            let clean = Prefix { resolved, types };
            let bytes = clean.encode().unwrap();
            let header = Header {
                key: STAMP,
                width: target.pointer_width.bits(),
            };
            let flags = postcard::to_allocvec(&target).unwrap();
            let packed = |section: &[u8]| {
                container::write(
                    header,
                    &[(kind::FLAGS, &flags), (kind::RESOLVED_PREFIX, section)],
                )
            };
            let image = packed(&bytes);
            let restored = Prefix::read(target, &Bytes::from(image), &Startup::default())
                .expect("restore shipped frontend");
            for file in &restored.resolved.resolved().world.files {
                assert_eq!(file.parsed.tree.image_work(), (file.parsed.tree.len(), 0));
            }
            let (functions, loaded) = restored.types.function_image_work();
            assert!(functions > 0);
            assert_eq!(loaded, 0);
            let (rows, decoded) = restored.resolved.use_image_work();
            assert!(rows > 0);
            assert_eq!(decoded, 0);
            let client = restored.resolved.resolved().files.clone();
            assert_eq!(restored.resolved.use_image_work(), (rows, 0));
            let emit = |p: &Prefix| {
                let (r, c) = checked_source(p).expect("check every library body");
                proverb_types::typed_out::emit_std_named(&r, &c, 0)
            };
            assert_eq!(emit(&clean), emit(&restored));
            assert_eq!(restored.types.function_image_work(), (functions, functions));
            let original = &clean.resolved.resolved().files;
            assert_eq!(original.len(), client.len());
            for (a, b) in original.iter().zip(&client) {
                assert_eq!(a.uses[..], b.uses[..]);
            }
            assert_eq!(restored.resolved.use_image_work(), (rows, rows));
            let mut bad = bytes;
            *bad.last_mut().unwrap() ^= 1;
            assert!(
                Prefix::read(target, &Bytes::from(packed(&bad)), &Startup::default()).is_none()
            );
            assert!(
                Prefix::read(
                    target,
                    &Bytes::from(packed(&bad[..12])),
                    &Startup::default()
                )
                .is_none()
            );
        }
    }

    // A missing admission position may be omitted in JSON. In the
    // positional cache format it needs its own None tag, even when a
    // second inductive (or the definition it follows) comes next.
    #[test]
    fn optional_program_fields_keep_their_binary_positions() {
        use proverb_core::proof_kernel::{Inductive, Term};
        let mut st = c::new_store();
        for pointer_width in [Some(64), None] {
            let mut p = c::Program {
                pointer_width,
                ..Default::default()
            };
            for (name, after) in [("First", None), ("Second", Some("first"))] {
                p.inductives.push(Inductive {
                    group: vec![],
                    level_params: 0,
                    name: name.into(),
                    params: 0,
                    r#type: Term::Sort { level: 1.into() }.into(),
                    ctors: vec![],
                    after: after.map(str::to_owned),
                });
            }
            // An implicit tag has no bit patterns. Omitting the empty
            // vector would consume the next field as a vector length.
            for (name, declared) in [("Implicit", false), ("Explicit", true)] {
                p.enums.push(c::EnumDecl {
                    in_register: false,
                    in_memory: false,
                    storage: None,
                    fixed_layout: false,
                    name: name.into(),
                    type_params: vec![],
                    variants: vec![("A".into(), vec![]), ("B".into(), vec![])],
                    linear: false,
                    plain: true,
                    copy: true,
                    drop: None,
                    model: None,
                    union: false,
                    tag: declared.then_some(c::Ty::Int {
                        width: 8,
                        signed: false,
                        size: false,
                    }),
                    tag_values: if declared { vec![1, 9] } else { vec![] },
                    phantom: false,
                    derived_drop: false,
                    closed: vec![],
                });
            }
            c::terms::with_ids(&mut st, || {
                let bytes = postcard::to_allocvec(&p).unwrap();
                assert_eq!(postcard::from_bytes::<c::Program>(&bytes).unwrap(), p);
            });
        }
    }

    // The same for the place whose pointer a `needs` entry is.
    #[test]
    fn a_needs_entry_with_no_place_keeps_its_binary_position() {
        let mut st = c::new_store();
        let ty = c::LogicalTy::Ty {
            r#type: c::tree::id(&mut st, &c::tree::c("Ptr", &[])),
        };
        let entry = |name: &str, place| c::NeedsParam {
            name: name.into(),
            ty: ty.clone(),
            place,
            form: None,
        };
        let needs = vec![
            entry("h", None),
            entry("q", Some(("x".to_owned(), vec!["f".to_owned()]))),
            entry("k", None),
        ];
        c::terms::with_ids(&mut st, || {
            let bytes = postcard::to_allocvec(&needs).unwrap();
            let read: Vec<c::NeedsParam> = postcard::from_bytes(&bytes).unwrap();
            assert_eq!(read, needs);
        });
    }

    fn round_trip(library: &Library) {
        let bytes = library.write().unwrap();
        assert!(
            Prefix::read(
                library.target,
                &Bytes::from(bytes.clone()),
                &Startup::default()
            )
            .is_some()
        );
        let back =
            decode(Bytes::from(bytes.clone()), library.target).expect("the library reads back");
        assert!(back.kernel.is_some());
        let (tables, loaded) = back.env.image_work();
        assert!(tables > 0);
        assert_eq!(loaded, 0);
        let (rows, decoded) = back.program.bodies.image_work();
        assert!(rows > 0);
        assert_eq!(decoded, 0);
        let clone = back.program.clone();
        let (signatures, eager, decoded) = clone.fns.image_work();
        assert_eq!(signatures, library.program.fns.len());
        assert!(eager > 0 && eager < signatures);
        assert_eq!(decoded, eager);
        assert!(clone.fns.names().eq(library.program.fns.names()));
        assert!(
            clone
                .fns
                .generic_names()
                .eq(library.program.fns.generic_names())
        );
        assert_eq!(clone.fns.image_work().2, eager);
        // Sharing decisions consult exact calls and address requests even
        // when the enclosing body has not been materialized.
        let calls = |bodies: &c::Bodies, i| {
            let mut result = Vec::new();
            bodies.uses(i).visit(|u| result.push(format!("{u:?}")));
            result
        };
        for i in 0..clone.bodies.len() {
            assert_eq!(calls(&clone.bodies, i), calls(&library.program.bodies, i));
        }
        assert_eq!(clone.bodies.image_work(), (rows, 0));
        let mut fork = clone.clone();
        fork.bodies.replace(
            0,
            &c::Stmt::RetPlaces {
                ps: vec![],
                gives: vec![],
            },
        );
        assert_ne!(fork.bodies.row(0), clone.bodies.row(0));
        assert_eq!(clone.definitions[0], library.program.definitions[0]);
        assert_eq!(back.program, library.program);
        assert_eq!(back.program.bodies.image_work(), (rows, rows));
        assert_eq!(back.program.fns.image_work().2, signatures);
        assert_eq!(back.env, library.env);
        // what a load relies on without checking it
        assert!(back.terms.extends(c::prelude_store()));
        // written again from what was read: the same bytes
        assert_eq!(back.write().unwrap(), bytes);
        for other in TARGETS {
            if other != library.target {
                assert_ne!(
                    file(Path::new("."), library.target),
                    file(Path::new("."), other)
                );
                assert!(decode(Bytes::from(bytes.clone()), other).is_none());
                assert!(
                    Prefix::read(other, &Bytes::from(bytes.clone()), &Startup::default()).is_none()
                );
            }
        }
        // Rebuild a valid container with identical sections. A damaged
        // checksum would test corruption instead of stamp invalidation.
        let original = container::open(&bytes).unwrap();
        for kind in [kind::TERMS, kind::CORE_PROGRAM, kind::ELAB_ENV] {
            let mut bad = bytes.clone();
            bad[original.offset(kind).unwrap() + 32] ^= 1;
            assert!(decode(Bytes::from(bad), library.target).is_none());
        }
        let (header, bodies) = split_pair(original.section(kind::CORE_PROGRAM).unwrap()).unwrap();
        for section in [
            pair(header, &bodies[..bodies.len() - 1]),
            pair(header, &[bodies, &[0]].concat()),
            pair(&[header, &[0]].concat(), bodies),
        ] {
            let parts: Vec<_> = original
                .kinds()
                .map(|k| {
                    (
                        k,
                        if k == kind::CORE_PROGRAM {
                            section.as_slice()
                        } else {
                            original.section(k).unwrap()
                        },
                    )
                })
                .collect();
            let damaged = container::write(original.header, &parts);
            assert!(decode(Bytes::from(damaged), library.target).is_none());
        }
        let mut stale = original.header;
        stale.key[0] ^= 1;
        let sections: Vec<_> = original
            .kinds()
            .map(|k| (k, original.section(k).unwrap()))
            .collect();
        let old = container::write(stale, &sections);
        assert!(container::open(&old).is_some());
        assert!(
            Prefix::read(
                library.target,
                &Bytes::from(old.clone()),
                &Startup::default()
            )
            .is_none()
        );
        for threads in [1, 4] {
            let observe = |name, _, _, _| {
                if name != "prepared-image" {
                    assert!(rayon_core::current_thread_index().is_some());
                    assert_eq!(rayon_core::current_num_threads(), threads);
                }
            };
            let trace = Startup::new(Some(&observe));
            for (image, valid) in [(&bytes, true), (&old, false)] {
                let mut ran = false;
                let loaded = restore_session(
                    Bytes::from(image.clone()),
                    library.target,
                    &trace,
                    threads,
                    || {
                        assert!(rayon_core::current_thread_index().is_some());
                        ran = true;
                    },
                );
                assert!(ran);
                assert_eq!(loaded.is_some(), valid);
            }
        }
        assert!(decode(Bytes::from(old), library.target).is_none());
        let mut bad = bytes.clone();
        let n = bad.len();
        bad[n / 2] ^= 0x55;
        let _ = decode(Bytes::from(bad), library.target);
    }

    /// Two targets that differ only in how they align scalars have two
    /// libraries, since proofs know the sizes that follow from it.
    #[test]
    fn the_alignment_of_scalars_names_the_stored_library() {
        let [linux, windows] = ["i686-unknown-linux-gnu", "i686-pc-windows-msvc"]
            .map(|triple| Target::from_triple(triple).unwrap());
        assert_eq!(linux.c, windows.c);
        let name = |t| file(Path::new("."), t);
        assert_eq!(name(windows), Path::new("./std-32-le.core"));
        assert_eq!(name(linux), Path::new("./std-32-le-a4.16.4.core"));
    }

    /// The stored bytes do not depend on how many workers made them.
    #[test]
    fn the_library_is_the_same_on_any_thread_count() {
        let bytes = |threads| {
            let target = Target::LITTLE_64;
            let (st, program, env) = made(target, threads).expect("the standard library is made");
            Library::kept(target, &st, program, env)
                .unwrap()
                .write()
                .unwrap()
        };
        // one after the other: making it takes several gigabytes
        let (one, many) = (bytes(1), bytes(8));
        assert!(one == many, "the library differs on eight workers");
    }

    /// A made library reads back from its stored bytes: otherwise every
    /// build would make it again.
    #[test]
    fn a_stored_library_reads_back() {
        let (mut st, program, env) =
            made(Target::LITTLE_64, 0).expect("the standard library is made");
        // named as every build names it: in std's own module tree
        assert!(
            program
                .structs
                .iter()
                .any(|s| s.name == "std::range::Range"),
            "the library is not named by its own module tree"
        );
        let kept = Library::kept(Target::LITTLE_64, &st, program.clone(), env.clone());
        let library = kept.unwrap();
        assert!(library.terms.len() < st.len());
        assert!(library.kernel.is_some(), "the library is admitted");
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(1 << 30)
                .spawn_scoped(s, || {
                    // what was kept is what was made, term for term
                    let mut kept = library.new_store();
                    let trees =
                        |st: &mut Store, p: &c::Program, e: &proverb_elab::from_typed::Env| {
                            c::terms::with_store(st, || serde_json::to_string(&(p, e)).unwrap())
                        };
                    assert!(
                        trees(&mut st, &program, &env)
                            == trees(&mut kept, &library.program, &library.env),
                        "the kept library differs from the one made"
                    );
                    round_trip(&library);
                })
                .unwrap()
                .join()
                .unwrap()
        });
    }
}
