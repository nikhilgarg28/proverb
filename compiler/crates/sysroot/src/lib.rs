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
//! The library's item paths depend on how its modules are laid out, so
//! there is one library per [`Layout`]: a package with a manifest (or a
//! single source file) reads std's organized module tree, one without reads
//! its files as the legacy layout does, and each build links the library of
//! the layout it resolved with.
//!
//! The libraries live in one directory: `PROVERB_SYSROOT` if set, else
//! `proverb-sysroot` beside the running executable. A test executable
//! (in `deps/`) uses the one beside the compiler of the same profile, so
//! tests and the `proverb` they run share one library.

use proverb_core::chapter13 as c;
use proverb_store::Bytes;
use proverb_store::container::{self, Header, kind};
use proverb_store::terms::{Frozen, Store};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

/// The digest of the library's source and of the compiler crates that make
/// it, computed when this crate is built.
pub const STAMP: [u8; 32] = include!(concat!(env!("OUT_DIR"), "/stamp.rs"));

/// The pointer widths with a library. 32-bit targets wait on a standard
/// library coverage list of their own.
pub const WIDTHS: [u32; 1] = [64];

/// How a build lays out the standard library's modules, which decides the
/// library's item paths (`std::range::Range` or `std::ops::Range`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Layout {
    /// Packages without a manifest: each file of `std/` is a module by its
    /// path (`proverb_resolve::with_std_for_target`).
    Loose,
    /// Packages with a manifest, single source files included: std's own
    /// module tree (`proverb_resolve::organized_standard`).
    Organized,
}

impl Layout {
    pub const ALL: [Layout; 2] = [Layout::Loose, Layout::Organized];

    /// The stored file's name for pointer width `width`.
    fn file_name(self, width: u32) -> String {
        match self {
            Layout::Loose => format!("std-{width}.core"),
            Layout::Organized => format!("std-{width}-organized.core"),
        }
    }
}

/// The checked standard library for one pointer width and layout.
pub struct Library {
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
    /// The library of a program and view whose terms are in `st`, its
    /// logical declarations admitted in a layer over `st`.
    fn new(st: Store, mut program: c::Program, mut env: proverb_elab::from_typed::Env) -> Library {
        // shared by each build's view, not copied into it
        env.freeze();
        program.freeze();
        let terms = Arc::new(st);
        let mut top = Store::over_sealed(terms.clone());
        let kernel = c::kernel::LibraryKernel::admit(&mut top, &program)
            .ok()
            .map(Arc::new);
        Library {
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

    /// The library as it is stored, for pointer width `width`: a container
    /// (`proverb_store::container`) filed under [`STAMP`] whose sections
    /// are the library's term store (the prelude's terms included, at their
    /// ids), and its program and elaboration's view in postcard, each term
    /// written as its id in that store ([`c::terms::with_ids`]).
    fn write(&self, width: u32) -> Result<Vec<u8>, postcard::Error> {
        let terms = self.terms.write();
        let mut st = Store::over_sealed(self.terms.clone());
        let (program, env) = c::terms::with_ids(&mut st, || {
            Ok::<_, postcard::Error>((
                postcard::to_allocvec(&self.program)?,
                postcard::to_allocvec(&self.env)?,
            ))
        })?;
        Ok(container::write(
            Header { key: STAMP, width },
            &[
                (kind::TERMS, &terms),
                (kind::CORE_PROGRAM, &program),
                (kind::ELAB_ENV, &env),
            ],
        ))
    }

    /// The names of the library's functions, whose bodies are checked
    /// already, and of its logical definitions, admitted without checking.
    pub fn checked_fns(&self) -> std::collections::HashSet<String> {
        self.program
            .fns
            .iter()
            .map(|(n, _)| n.clone())
            .chain(self.program.erased_fns.iter().map(|(n, _)| n.clone()))
            .chain(self.program.definitions.iter().map(|d| d.name.clone()))
            .collect()
    }
}

/// The standard library resolved and its signatures collected, for a
/// target: the fixed prefix every program's resolution and type checking
/// start from (`proverb_resolve::resolve_beside`,
/// `proverb_types::check_beside_prefix`). Built once per process and
/// target; building it costs about as little as loading it would, so it is
/// not stored.
pub struct Prefix {
    pub resolved: proverb_resolve::StdPrefix,
    pub types: proverb_types::TypesPrefix,
}

/// The [`Prefix`] for `target`, built on first use in this process, of
/// the library as packages without manifests load it
/// (`proverb_resolve::resolve_beside`).
pub fn prefix(target: proverb_target::Target) -> Arc<Prefix> {
    built(target, false)
}

/// The [`Prefix`] for `target` of the library as packages with manifests
/// load it (`proverb_resolve::resolve_organized_beside`).
pub fn organized_prefix(target: proverb_target::Target) -> Arc<Prefix> {
    built(target, true)
}

fn built(target: proverb_target::Target, organized: bool) -> Arc<Prefix> {
    type Built = std::collections::HashMap<(proverb_target::Target, bool), Arc<Prefix>>;
    static BUILT: OnceLock<Mutex<Built>> = OnceLock::new();
    let built = BUILT.get_or_init(Default::default);
    let mut built = built.lock().unwrap_or_else(|p| p.into_inner());
    built
        .entry((target, organized))
        .or_insert_with(|| {
            let resolved = if organized {
                proverb_resolve::StdPrefix::organized(target, 0)
            } else {
                proverb_resolve::StdPrefix::new(target, 0)
            };
            let types = proverb_types::TypesPrefix::new(&resolved, 0);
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
    let mut beside = exe.parent()?;
    // a test executable: the compiler of its profile is one level up
    if beside.file_name().is_some_and(|n| n == "deps") {
        beside = beside.parent()?;
    }
    Some(beside.join("proverb-sysroot"))
}

fn file(dir: &Path, width: u32, layout: Layout) -> PathBuf {
    dir.join(layout.file_name(width))
}

/// The library for pointers of `width` bits laid out as `layout`: the one
/// stored under
/// [`STAMP`], made and stored first if there is none. Loaded once per
/// process. If it cannot be stored (a read-only toolchain directory), it
/// is made and used anyway, and `warn` is told why.
pub fn ensure(
    width: u32,
    layout: Layout,
    warn: &mut dyn FnMut(String),
) -> Result<Arc<Library>, String> {
    type Loaded = BTreeMap<(u32, Layout), Arc<Library>>;
    static LOADED: OnceLock<Mutex<Loaded>> = OnceLock::new();
    let loaded = LOADED.get_or_init(Default::default);
    // one library at a time: two threads never make the same library
    let mut loaded = loaded.lock().unwrap_or_else(|p| p.into_inner());
    if let Some(library) = loaded.get(&(width, layout)) {
        return Ok(library.clone());
    }
    let dir = dir().ok_or("the toolchain directory cannot be found")?;
    let library = Arc::new(load_or_make(&dir, width, layout, warn)?);
    loaded.insert((width, layout), library.clone());
    Ok(library)
}

fn load_or_make(
    dir: &Path,
    width: u32,
    layout: Layout,
    warn: &mut dyn FnMut(String),
) -> Result<Library, String> {
    let path = file(dir, width, layout);
    if let Some(library) = load(&path, width) {
        return Ok(library);
    }
    // Another process may be making it: wait for it rather than make it
    // twice. Without a lock (no directory) every process makes its own.
    let lock = std::fs::create_dir_all(dir)
        .and_then(|()| File::create(path.with_extension("lock")))
        .and_then(|f| f.lock().map(|()| f));
    if lock.is_ok()
        && let Some(library) = load(&path, width)
    {
        return Ok(library);
    }
    let library = make(width, layout)?;
    if let Err(e) = store(&path, &library, width) {
        warn(format!(
            "the standard library is checked but cannot be stored at {}: {e}",
            path.display()
        ));
    }
    drop(lock);
    Ok(library)
}

/// Elaborate and check the standard library this compiler carries, laid
/// out as `layout`.
pub fn make(width: u32, layout: Layout) -> Result<Library, String> {
    if !WIDTHS.contains(&width) {
        return Err(format!(
            "the standard library is not yet available for {width}-bit targets"
        ));
    }
    let (st, program, env) = made(width, layout)?;
    Ok(Library::kept(&st, program, env))
}

/// The library's program and view, and the store elaborating and checking
/// them made their terms in.
fn made(
    width: u32,
    layout: Layout,
) -> Result<(Store, c::Program, proverb_elab::from_typed::Env), String> {
    let target = proverb_target::Target {
        pointer_width: proverb_target::PointerWidth::from_bits(width)
            .ok_or_else(|| format!("no {width}-bit target"))?,
        ..proverb_target::Target::host()
    };
    // The library resolved as a build of that layout resolves it: beside
    // one package, since only a world with a package beside the library
    // names the library's declarations for elaboration.
    const BESIDE: &str = "fn main() {}";
    let resolved = match layout {
        Layout::Loose => {
            let prefix = proverb_resolve::StdPrefix::new(target, 0);
            let sources = proverb_resolve::PackageSource::from_example(BESIDE);
            let parsed = proverb_resolve::parse_all(&sources, 0);
            proverb_resolve::resolve_beside(&prefix, sources, parsed, 0)
        }
        Layout::Organized => {
            let prefix = proverb_resolve::StdPrefix::organized(target, 0);
            let script = proverb_resolve::organization::read_embedded_script(
                "example",
                BESIDE,
                &Default::default(),
            )
            .map_err(|e| format!("the package beside the library: {e}"))?;
            proverb_resolve::resolve_organized_beside(
                &prefix,
                vec![script.source],
                script.parsed,
                script.modules.into_iter().map(Some).collect(),
                vec![proverb_resolve::CrateEdges::default()],
                0,
            )
        }
    };
    let checked = proverb_types::check_with_locals(&resolved, 1);
    if resolved.errors() > 0 || checked.errors() > 0 {
        return Err("the standard library does not resolve and type check".into());
    }
    // checked here, so stored without its proofs (only erasure reads a
    // library body again)
    let mut st = c::new_store();
    let program = proverb_elab::from_source::std_library(&mut st, &resolved, &checked, width)?
        .stored_library(&mut st)?;
    let env = proverb_elab::from_source::std_env(&mut st, &resolved, &checked, width)?;
    Ok((st, program, env))
}

impl Library {
    /// The library of `program` and `env`, whose terms are in `st`, with
    /// only the terms they hold copied into a store of its own: what
    /// elaborating and checking made on the way is left behind.
    fn kept(
        st: &Store,
        mut program: c::Program,
        mut env: proverb_elab::from_typed::Env,
    ) -> Library {
        let mut kept = c::new_store();
        let mut m = c::ids::Moved::new(st, &mut kept);
        program.ids(&mut m);
        env.ids(&mut m);
        Library::new(kept, program, env)
    }
}

/// Make the library and store it under this compiler's stamp, replacing
/// any stored one.
pub fn rebuild(width: u32, layout: Layout) -> Result<(PathBuf, u64), String> {
    let dir = dir().ok_or("the toolchain directory cannot be found")?;
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let library = make(width, layout)?;
    let path = file(&dir, width, layout);
    let size = store(&path, &library, width).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok((path, size))
}

/// Written whole, then moved in place, so no reader sees half a library
/// (and a reader that mapped the old file keeps its contents).
fn store(path: &Path, library: &Library, width: u32) -> std::io::Result<u64> {
    let bytes = library.write(width).map_err(std::io::Error::other)?;
    let part = path.with_extension(format!("part{}", std::process::id()));
    let mut f = File::create(&part)?;
    f.write_all(&bytes)?;
    f.sync_all()?;
    std::fs::rename(&part, path)?;
    Ok(bytes.len() as u64)
}

/// The library at `path` if it is stored under this compiler's stamp,
/// mapped: its terms are read in place.
fn load(path: &Path, width: u32) -> Option<Library> {
    decode(Bytes::map(path)?, width)
}

/// The library stored in `bytes`, or `None` when it is of another
/// compiler or width or damaged. The term store is checked whole and must
/// hold the prelude's terms at their ids; each term of the program and of
/// the view is a checked id in it. Core bodies nest deeply: the decoding
/// thread gets the stack that nesting needs.
fn decode(bytes: Bytes, width: u32) -> Option<Library> {
    let file = container::open(&bytes)?;
    if file.header != (Header { key: STAMP, width }) {
        return None;
    }
    let at = |k: u32| {
        let start = file.offset(k)?;
        Some(start..start + file.section(k)?.len())
    };
    let (terms, program, env) = (
        at(kind::TERMS)?,
        at(kind::CORE_PROGRAM)?,
        at(kind::ELAB_ENV)?,
    );
    let frozen = Frozen::open(bytes.clone(), terms).ok()?;
    let mut st = Store::over(Arc::new(frozen));
    if !st.extends(c::prelude_store()) {
        return None;
    }
    let (program, env) = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                c::terms::with_ids(&mut st, || {
                    Some((
                        postcard::from_bytes::<c::Program>(&bytes[program]).ok()?,
                        postcard::from_bytes::<proverb_elab::from_typed::Env>(&bytes[env]).ok()?,
                    ))
                })
            })
            .ok()?
            .join()
            .ok()?
    })?;
    Some(Library::new(st, program, env))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn round_trip(library: &Library) {
        let bytes = library.write(64).unwrap();
        let back = decode(Bytes::from(bytes.clone()), 64).expect("the library reads back");
        assert_eq!(back.program, library.program);
        assert_eq!(back.env, library.env);
        // written again from what was read: the same bytes
        assert_eq!(back.write(64).unwrap(), bytes);
        // another width or a damaged file is refused
        assert!(decode(Bytes::from(bytes.clone()), 32).is_none());
        let mut bad = bytes.clone();
        let n = bad.len();
        bad[n / 2] ^= 0x55;
        let _ = decode(Bytes::from(bad), 64);
    }

    /// A made library reads back from its stored bytes: otherwise every
    /// build would make it again.
    #[test]
    fn a_stored_library_reads_back() {
        let (mut st, program, env) = made(64, Layout::Loose).expect("the standard library is made");
        let library = Library::kept(&st, program.clone(), env.clone());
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

    /// The two layouts give the library's items different paths, which is
    /// why each has a library: a build links the one it resolved with.
    #[test]
    fn each_layout_has_its_own_item_paths() {
        let structs = |layout| {
            let (_, program, _) = made(64, layout).expect("the standard library is made");
            program
                .structs
                .iter()
                .map(|s| s.name.clone())
                .collect::<std::collections::BTreeSet<_>>()
        };
        let (loose, organized) = (structs(Layout::Loose), structs(Layout::Organized));
        assert!(loose.contains("std::ops::Range"), "{loose:?}");
        assert!(organized.contains("std::range::Range"), "{organized:?}");
    }
}
