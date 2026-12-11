//! The toolchain's checked standard library (`core.syntax.decls`): `proverb
//! std build` elaborates and checks the covered standard library once and
//! stores it beside the compiler without its proofs: its bodies keep only
//! what erasure reads, and each proof among its definitions only its
//! statement (`Program::stored_library`). A chapter 13 build loads it,
//! admits its definitions without checking them again and checks only its
//! own declarations against it, so no build checks the standard library
//! again. Beside it the library keeps elaboration's view of its
//! declarations, which a build extends with its own instead of building
//! it again from the library's source.
//!
//! The stored library names the compiler that made it (a digest of the
//! executable): one made by another compiler is refused, never used.

use crate::pipeline::{Failure, Result};
use proverb_core::chapter13 as c;
use std::path::PathBuf;
use std::process::ExitCode;

/// The pointer widths with a library. 32-bit targets wait on a standard
/// library coverage list of their own.
const WIDTHS: [u32; 1] = [64];

/// Where the toolchain keeps its libraries: `PROVERB_SYSROOT`, else
/// `proverb-sysroot` beside the compiler.
fn dir() -> Option<PathBuf> {
    if let Some(d) = std::env::var_os("PROVERB_SYSROOT") {
        return Some(PathBuf::from(d));
    }
    Some(
        std::env::current_exe()
            .ok()?
            .parent()?
            .join("proverb-sysroot"),
    )
}

fn file(width: u32) -> Option<PathBuf> {
    Some(dir()?.join(format!("std-{width}.core")))
}

fn missing(why: &str) -> Failure {
    Failure::new(
        903,
        format!("the toolchain's standard library {why}"),
        "Run `proverb std build` once for this compiler.",
    )
}

/// A stored library: the checked program and elaboration's view of it.
pub struct Library {
    pub program: c::Program,
    pub env: proverb_elab::from_typed::Env,
}

/// The checked standard library for a target with pointers of `width` bits.
pub fn load(width: u32) -> Result<Library> {
    if !WIDTHS.contains(&width) {
        return Err(Failure::new(
            903,
            format!("the standard library is not yet available for {width}-bit targets"),
            "Build for a 64-bit target.",
        ));
    }
    let path = file(width).ok_or_else(|| missing("has no place beside the compiler"))?;
    let bytes = std::fs::read(&path).map_err(|_| missing("is not built"))?;
    let compiler =
        crate::cache::compiler().ok_or_else(|| missing("cannot be matched to this compiler"))?;
    let Some((made_by, program)) = bytes.split_at_checked(compiler.len()) else {
        return Err(missing("is damaged"));
    };
    if made_by != compiler {
        return Err(missing("was built by another compiler"));
    }
    read_program(program).ok_or_else(|| missing("is damaged"))
}

/// A stored library. Proof terms nest far deeper than JSON readers allow by
/// default, so the depth limit is off and the reading thread gets the
/// stack the nesting needs.
fn read_program(json: &[u8]) -> Option<Library> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(s, || {
                let mut de = serde_json::Deserializer::from_slice(json);
                de.disable_recursion_limit();
                let (program, env) = serde::Deserialize::deserialize(&mut de).ok()?;
                de.end().ok()?;
                Some(Library { program, env })
            })
            .ok()?
            .join()
            .ok()?
    })
}

/// The names of the library's functions, whose bodies are checked
/// already, and of its logical definitions, admitted without checking.
pub fn checked_fns(library: &c::Program) -> std::collections::HashSet<String> {
    library
        .fns
        .iter()
        .map(|(n, _)| n.clone())
        .chain(library.erased_fns.iter().map(|(n, _)| n.clone()))
        .chain(library.definitions.iter().map(|d| d.name.clone()))
        .collect()
}

/// `proverb std build`: the libraries for every pointer width.
pub fn command(args: &[String]) -> ExitCode {
    if args.first().map(String::as_str) != Some("build") || args.len() > 1 {
        eprintln!("usage: proverb std build");
        return ExitCode::from(2);
    }
    let (Some(dir), Some(compiler)) = (dir(), crate::cache::compiler()) else {
        eprintln!("error: cannot find the compiler's own executable");
        return ExitCode::FAILURE;
    };
    let resolved =
        proverb_resolve::resolve(proverb_resolve::PackageSource::from_example("fn main() {}"));
    let checked = proverb_types::check_with_locals(&resolved, 1);
    if resolved.errors() > 0 || checked.errors() > 0 {
        eprintln!("error: the standard library does not resolve and type check");
        return ExitCode::FAILURE;
    }
    if let Err(e) = std::fs::create_dir_all(&dir) {
        eprintln!("error: {}: {e}", dir.display());
        return ExitCode::FAILURE;
    }
    for width in WIDTHS {
        let library = match proverb_elab::from_source::std_library(&resolved, &checked, width) {
            // checked here, so stored without its proofs (only erasure
            // reads a library body again)
            Ok(l) => match l.stored_library() {
                Ok(l) => l,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::FAILURE;
                }
            },
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::FAILURE;
            }
        };
        let env = match proverb_elab::from_source::std_env(&resolved, &checked, width) {
            Ok(env) => env,
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::FAILURE;
            }
        };
        let mut bytes = compiler.to_vec();
        serde_json::to_writer(&mut bytes, &(&library, &env)).expect("a library serializes");
        let path = dir.join(format!("std-{width}.core"));
        // Written whole, then moved in place, so a build never reads half.
        let part = path.with_extension("part");
        if let Err(e) = std::fs::write(&part, &bytes).and_then(|()| std::fs::rename(&part, &path)) {
            eprintln!("error: {}: {e}", path.display());
            return ExitCode::FAILURE;
        }
        eprintln!("Built {} ({} KiB)", path.display(), bytes.len() / 1024);
    }
    ExitCode::SUCCESS
}
