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
use proverb_store::terms::{Frozen, Store};
use proverb_target::{CModel, Endian, PointerWidth, ScalarAlign, Target};
use std::collections::HashMap;
use std::fs::File;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, OnceLock};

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
    ) -> Library {
        // shared by each build's view, not copied into it
        env.freeze();
        program.freeze();
        let mut top = Store::over_sealed(terms.clone());
        let kernel = c::kernel::LibraryKernel::admit(&mut top, &program)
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

    /// The library as it is stored, for its target: a container
    /// (`proverb_store::container`) filed under [`STAMP`] whose sections
    /// are the library's term store (the prelude's terms included, at their
    /// ids), and its program and elaboration's view in postcard, each term
    /// written as its id in that store ([`c::terms::with_ids`]).
    fn write(&self) -> Result<Vec<u8>, postcard::Error> {
        let terms = self.terms.write();
        let mut st = Store::over_sealed(self.terms.clone());
        let (program, env) = c::terms::with_ids(&mut st, || {
            Ok::<_, postcard::Error>((
                postcard::to_allocvec(&self.program)?,
                postcard::to_allocvec(&self.env)?,
            ))
        })?;
        Ok(container::write(
            Header {
                key: STAMP,
                width: self.target.pointer_width.bits(),
            },
            &[
                (kind::FLAGS, &postcard::to_allocvec(&self.target)?),
                (kind::TERMS, &terms),
                (kind::CORE_PROGRAM, &program),
                (kind::ELAB_ENV, &env),
            ],
        ))
    }
}

/// The standard library resolved and its signatures collected, for a
/// target: the fixed prefix every program's resolution and type checking
/// start from (`proverb_resolve::resolve_beside`,
/// `proverb_types::check_beside_prefix`). Stored in a file of its own
/// beside the checked library, which is made with it: reading it takes a
/// small part of the time that parsing and resolving the library does.
pub struct Prefix {
    pub resolved: proverb_resolve::StdPrefix,
    pub types: proverb_types::TypesPrefix,
}

impl Prefix {
    fn make(target: Target) -> Prefix {
        let resolved = proverb_resolve::StdPrefix::organized(target, 0);
        let types = proverb_types::TypesPrefix::new(&resolved, 0);
        Prefix { resolved, types }
    }

    fn write(&self) -> Option<Vec<u8>> {
        Some(container::write(
            Header {
                key: STAMP,
                width: self.resolved.target().pointer_width.bits(),
            },
            &[
                (kind::RESOLVED_PREFIX, &self.resolved.write()?),
                (kind::SIGNATURES, &self.types.write()?),
            ],
        ))
    }

    /// The prefix stored in `bytes`, or `None` when it is of another
    /// compiler or target or damaged.
    fn read(bytes: &[u8], target: Target) -> Option<Prefix> {
        let file = container::open(bytes)?;
        let width = target.pointer_width.bits();
        if file.header != (Header { key: STAMP, width }) {
            return None;
        }
        let resolved = file.section(kind::RESOLVED_PREFIX)?;
        let types = file.section(kind::SIGNATURES)?;
        let (resolved, types) = std::thread::scope(|s| {
            let types = s.spawn(|| proverb_types::LibrarySignatures::read(types));
            let resolved = proverb_resolve::StdPrefix::read(resolved, 0);
            (resolved, types.join().ok().flatten())
        });
        let resolved = resolved?;
        if resolved.target() != target {
            return None;
        }
        let types = types?.beside(&resolved)?;
        Some(Prefix { resolved, types })
    }

    fn load_or_make(target: Target) -> Prefix {
        let path = dir().map(|dir| file(&dir, target).with_extension("source"));
        let stored = path.as_deref().and_then(Bytes::map);
        if let Some(prefix) = stored.and_then(|bytes| Prefix::read(&bytes, target)) {
            return prefix;
        }
        let prefix = Prefix::make(target);
        // A build does without the file: `ensure` warns of a directory that
        // cannot be written.
        if let (Some(path), Some(bytes)) = (path, prefix.write()) {
            let _ = path.parent().map(std::fs::create_dir_all);
            let _ = replace(&path, &bytes);
        }
        prefix
    }
}

/// The [`Prefix`] for `target`, read or made on first use in this process, of
/// the library in its own module tree (`std::range::Range`): what every
/// build resolves beside (`proverb_resolve::resolve_organized_beside` for
/// packages with manifests and single files, `proverb_resolve::resolve_beside`
/// for packages without), so that it and the stored library name each item
/// the same way.
pub fn prefix(target: proverb_target::Target) -> Arc<Prefix> {
    type Built = std::collections::HashMap<proverb_target::Target, Arc<Prefix>>;
    static BUILT: OnceLock<Mutex<Built>> = OnceLock::new();
    let built = BUILT.get_or_init(Default::default);
    let mut built = built.lock().unwrap_or_else(|p| p.into_inner());
    built
        .entry(target)
        .or_insert_with(|| Arc::new(Prefix::load_or_make(target)))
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
    static LOADED: OnceLock<Mutex<HashMap<Target, Arc<Library>>>> = OnceLock::new();
    let loaded = LOADED.get_or_init(Default::default);
    // one target at a time: two threads never make the same library
    let mut loaded = loaded.lock().unwrap_or_else(|p| p.into_inner());
    if let Some(library) = loaded.get(&target) {
        return Ok(library.clone());
    }
    let dir = dir().ok_or("the toolchain directory cannot be found")?;
    let library = Arc::new(load_or_make(&dir, target, warn)?);
    loaded.insert(target, library.clone());
    Ok(library)
}

fn load_or_make(
    dir: &Path,
    target: Target,
    warn: &mut dyn FnMut(String),
) -> Result<Library, String> {
    let path = file(dir, target);
    if let Some(library) = load(&path, target) {
        return Ok(library);
    }
    // Another process may be making it: wait for it rather than make it
    // twice. Without a lock (no directory) every process makes its own.
    let lock = std::fs::create_dir_all(dir)
        .and_then(|()| File::create(path.with_extension("lock")))
        .and_then(|f| f.lock().map(|()| f));
    if lock.is_ok()
        && let Some(library) = load(&path, target)
    {
        return Ok(library);
    }
    let library = make(target, 0)?;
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
    Library::kept(target, &st, program, env)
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
        Ok(Library::new(target, Arc::new(kept), program, env))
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

/// The library at `path` if it is stored under this compiler's stamp,
/// mapped: its terms are read in place.
fn load(path: &Path, target: Target) -> Option<Library> {
    decode(Bytes::map(path)?, target)
}

/// The library stored in `bytes`, or `None` when it is of another
/// compiler or target or damaged. The term store is checked whole, and each
/// term of the program and of the view is a checked id in it. It holds the
/// prelude's terms at their ids, since [`Library::kept`] made it over the
/// prelude's store and the stamp covers the prelude: a load need not read
/// the prelude. Core bodies nest deeply: the decoding
/// thread gets the stack that nesting needs.
fn decode(bytes: Bytes, target: Target) -> Option<Library> {
    let file = container::open(&bytes)?;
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
        at(kind::TERMS)?,
        at(kind::CORE_PROGRAM)?,
        at(kind::ELAB_ENV)?,
    );
    let frozen = Frozen::open(bytes.clone(), terms).ok()?;
    let st = Arc::new(Store::over(Arc::new(frozen)));
    let (program, env) = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                c::terms::with_stored(&st, || {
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
    Some(Library::new(target, st, program, env))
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
            // as a build finds it: written once and read back
            let bytes = Prefix::make(target).write().unwrap();
            let prefix = Prefix::read(&bytes, target).expect("the prefix reads back");
            for other in TARGETS {
                assert_eq!(Prefix::read(&bytes, other).is_some(), other == target);
            }
            let mut stale = bytes;
            stale[16] ^= 1; // in the stamp
            assert!(Prefix::read(&stale, target).is_none());
            let (resolved, checked) = checked_source(&prefix).unwrap();
            assert_eq!(checked.sigs.target, target);
            let whole = proverb_types::check_for_target(&resolved, 1, true, target);
            assert_eq!(whole.errors(), 0, "{}", whole.render(&resolved));
            let every = proverb_types::typed_out::emit_std_named(&resolved, &whole);
            let prefix = proverb_types::typed_out::emit_std_named(&resolved, &checked);
            assert!(!every.is_empty());
            assert_eq!(every.len(), prefix.len());
            for (expected, actual) in every.into_iter().zip(prefix) {
                assert_eq!(expected, actual, "{}", expected.1);
            }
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
                    name: name.into(),
                    params: 0,
                    r#type: Term::Sort { level: 1 }.into(),
                    ctors: vec![],
                    after: after.map(str::to_owned),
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
        let back =
            decode(Bytes::from(bytes.clone()), library.target).expect("the library reads back");
        assert_eq!(back.program, library.program);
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
            }
        }
        // Rebuild a valid container with identical sections. A damaged
        // checksum would test corruption instead of stamp invalidation.
        let original = container::open(&bytes).unwrap();
        let mut stale = original.header;
        stale.key[0] ^= 1;
        let sections: Vec<_> = original
            .kinds()
            .map(|k| (k, original.section(k).unwrap()))
            .collect();
        let old = container::write(stale, &sections);
        assert!(container::open(&old).is_some());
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
