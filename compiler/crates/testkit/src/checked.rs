//! Source regression tests use the installed prefix just like the driver.
use proverb_core::chapter13::Program;
use proverb_core::generics::instances::{Instances, Library};
use proverb_erase::chapter13::Checked13;
use proverb_resolve::{PackageSource, parse_all, resolve_beside};
use proverb_store::terms::Store;
use proverb_target::Target;

/// Retain the client bodies for independent elaboration. The evaluator
/// is needed earlier too, to publish computed methods before lookup.
pub(crate) fn check_client(
    prefix: &proverb_types::TypesPrefix,
    resolved: &proverb_resolve::Resolved,
    workers: usize,
    target: Target,
) -> proverb_types::Checked {
    proverb_types::check_beside_prefix_using(
        prefix,
        resolved,
        workers,
        true,
        target,
        Some(proverb_elab::macro_code::prepare),
    )
}

pub fn with_program<R>(
    source: &str,
    target: Target,
    inspect: impl FnOnce(Checked13<'_>, String) -> R,
) -> Result<R, String> {
    with_source(source, target, 1, |_, _| (), |p, main, ()| inspect(p, main))
}

pub fn with_source<I, R>(
    source: &str,
    target: Target,
    workers: usize,
    interface: impl FnOnce(&proverb_resolve::Resolved, &proverb_types::Sigs) -> I,
    inspect: impl FnOnce(Checked13<'_>, String, I) -> R,
) -> Result<R, String> {
    let prefix = proverb_sysroot::prefix(target);
    let sources = PackageSource::from_example(source);
    let parsed = parse_all(&sources, workers);
    let resolved = resolve_beside(&prefix.resolved, sources, parsed, workers);
    with_resolved(resolved, target, workers, interface, inspect)
}

/// Check a current single-file program with its declared module visibility.
pub fn with_script<I, R>(
    source: &str,
    target: Target,
    workers: usize,
    interface: impl FnOnce(&proverb_resolve::Resolved, &proverb_types::Sigs) -> I,
    inspect: impl FnOnce(Checked13<'_>, String, I) -> R,
) -> Result<R, String> {
    let resolved = resolve_script(source, target, workers)?;
    with_resolved(resolved, target, workers, interface, inspect)
}

fn resolve_script(
    source: &str,
    target: Target,
    workers: usize,
) -> Result<proverb_resolve::Resolved, String> {
    let script =
        proverb_resolve::organization::read_embedded_script("example", source, &Default::default())
            .map_err(|e| e.to_string())?;
    Ok(proverb_resolve::resolve_organized_beside(
        &proverb_sysroot::prefix(target).resolved,
        vec![script.source],
        script.parsed,
        script.modules.into_iter().map(Some).collect(),
        vec![Default::default()],
        workers,
    ))
}

fn with_resolved<I, R>(
    resolved: proverb_resolve::Resolved,
    target: Target,
    workers: usize,
    interface: impl FnOnce(&proverb_resolve::Resolved, &proverb_types::Sigs) -> I,
    inspect: impl FnOnce(Checked13<'_>, String, I) -> R,
) -> Result<R, String> {
    let prefix = proverb_sysroot::prefix(target);
    if resolved.errors() != 0 {
        return Err(resolved.render());
    }
    let typed = check_client(&prefix.types, &resolved, workers, target);
    if typed.errors() != 0 {
        return Err(typed.render(&resolved));
    }
    let info = interface(&resolved, &typed.sigs);
    let root = resolved.world.packages[resolved.world.root_package().0 as usize].root;
    let main = format!("{}::main", resolved.world.module(root).path.join("::"));
    verify(&resolved, typed, target, workers, |checked, _| {
        inspect(checked, main, info)
    })
    .map_err(Rejection::message)
}

/// The Core program of a single-file source program, std before it, in its
/// store: elaborated, but not checked.
pub fn elaborated(source: &str, target: Target) -> Result<(Store, Program), String> {
    let prefix = proverb_sysroot::prefix(target);
    let sources = PackageSource::from_example(source);
    let parsed = parse_all(&sources, 1);
    let resolved = resolve_beside(&prefix.resolved, sources, parsed, 1);
    if resolved.errors() != 0 {
        return Err(resolved.render());
    }
    let typed = check_client(&prefix.types, &resolved, 1, target);
    if typed.errors() != 0 {
        return Err(typed.render(&resolved));
    }
    let lib = proverb_sysroot::ensure(target, &mut |warning| eprintln!("{warning}"))?;
    let (store, program, _) = elaborate(&lib, &resolved, typed, 1).map_err(|e| e.why)?;
    Ok((store, program))
}

/// The Core of a single-file program without std's, as text: elaborated, but
/// not checked. Two programs with the same text get the same verdict.
pub fn core_text(source: &str, target: Target) -> Result<String, String> {
    let (mut store, program) = elaborated(source, target)?;
    let lib = proverb_sysroot::ensure(target, &mut |warning| eprintln!("{warning}"))?;
    let own = (program.declarations_after(&lib.program))
        .ok_or("the program does not start with the library")?;
    let last = lib.program.definitions.iter().next_back();
    let own = own.without_snapshots(last.map(|d| d.name.as_str()));
    proverb_core::chapter13::terms::with_store(&mut store, || serde_json::to_string(&own))
        .map_err(|e| e.to_string())
}

/// A checked single-file program with every proof in place, std before it,
/// in its store. `library` is the std it is checked after.
pub fn finished(
    source: &str,
    target: Target,
    library: &proverb_sysroot::Library,
) -> Result<(Store, Program), String> {
    let prefix = proverb_sysroot::prefix(target);
    let resolved = resolve_script(source, target, 1)?;
    if resolved.errors() != 0 {
        return Err(resolved.render());
    }
    let typed = check_client(&prefix.types, &resolved, 1, target);
    if typed.errors() != 0 {
        return Err(typed.render(&resolved));
    }
    let mut elaborated = declared(library, &resolved, typed, 1).map_err(Rejection::message)?;
    checked(library, &mut elaborated, 1).map_err(Rejection::message)?;
    let (store, program, _) = elaborated;
    Ok((store, program))
}

pub(crate) enum Rejection {
    Instances(Box<Result<(u32, proverb_syntax::Diagnostic), proverb_elab::diagnostics::Failure>>),
    Elaboration(Box<proverb_elab::from_source::Stop>),
    Core(
        Box<proverb_core::chapter13::error::CoreError>,
        Vec<proverb_elab::from_typed::FnOrigins>,
    ),
}

impl Rejection {
    fn message(self) -> String {
        match self {
            Rejection::Instances(d) => match *d {
                Ok((_, d)) => d.message,
                Err(e) => e.message,
            },
            Rejection::Elaboration(stop) => stop.why,
            Rejection::Core(error, _) => error.to_string(),
        }
    }
}

pub(crate) fn verify<R>(
    resolved: &proverb_resolve::Resolved,
    typed: proverb_types::Checked,
    target: Target,
    workers: usize,
    inspect: impl FnOnce(Checked13<'_>, &[proverb_elab::from_typed::FnOrigins]) -> R,
) -> Result<R, Rejection> {
    let lib = proverb_sysroot::ensure(target, &mut |warning| eprintln!("{warning}")).unwrap();
    let mut elaborated = declared(&lib, resolved, typed, workers)?;
    checked(&lib, &mut elaborated, workers).map(|(checked, origins)| inspect(checked, origins))
}

fn checked<'p>(
    lib: &proverb_sysroot::Library,
    (store, program, origins): &'p mut Elaborated,
    workers: usize,
) -> Result<(Checked13<'p>, &'p [proverb_elab::from_typed::FnOrigins]), Rejection> {
    let program = Checked13::filling_parallel(
        store,
        program,
        &proverb_elab::from_typed::FactSearch,
        proverb_core::chapter13::check::Passes::Two,
        lib.kernel.as_deref(),
        workers,
    )
    .map_err(|e| Rejection::Core(Box::new(e), std::mem::take(origins)))?;
    Ok((program, origins))
}

type Elaborated = (Store, Program, Vec<proverb_elab::from_typed::FnOrigins>);

/// The elaborated program with its host entry, its instances checked.
fn declared(
    lib: &proverb_sysroot::Library,
    resolved: &proverb_resolve::Resolved,
    typed: proverb_types::Checked,
    workers: usize,
) -> Result<Elaborated, Rejection> {
    // `main` and what std can grant it (`fn.entry.roots`), as the
    // driver finds them, for the host entry below.
    let root = resolved.world.packages[resolved.world.root_package().0 as usize].root;
    let main = format!("{}::main", resolved.world.module(root).path.join("::"));
    let start = proverb_elab::entry::Start::new(resolved, &typed.sigs);
    let (mut store, mut program, origins) = elaborate(lib, resolved, typed, workers)
        .map_err(|e| Rejection::Elaboration(Box::new(e)))?;
    // When `main` takes roots, the host calls an entry that has `start`
    // grant them (RFC 0080 D7), as the driver adds it; it is checked with
    // the rest, and `host_root` names it.
    if let Some((sig, body)) = start
        .as_ref()
        // a root taken otherwise than once by value leaves `main` itself the
        // entry, which entry validation rejects
        .and_then(|s| {
            let functions = proverb_elab::entry::Functions::of(&program);
            proverb_elab::entry::host_entry(&functions, &main, &s.grants(&mut store), false)
                .ok()
                .flatten()
        })
    {
        let entry = proverb_elab::entry::HOST_ENTRY.to_string();
        program.fns.push((entry.clone(), sig));
        program.bodies.push((entry, body));
    }
    let instances = Instances::default().check(&program, Library::Checked);
    if let Some(found) = instances.rejected {
        return Err(Rejection::Instances(Box::new(
            proverb_elab::diagnostics::rejected(&found, &origins, resolved),
        )));
    }
    Ok((store, program, origins))
}

fn elaborate(
    lib: &proverb_sysroot::Library,
    resolved: &proverb_resolve::Resolved,
    typed: proverb_types::Checked,
    workers: usize,
) -> Result<Elaborated, proverb_elab::from_source::Stop> {
    let mut store = lib.new_store();
    let (program, origins) = proverb_elab::from_source::chapter13_program_parallel(
        &mut store,
        resolved,
        typed,
        &lib.env,
        lib.base(),
        workers,
        None,
    )?;
    Ok((store, program, origins))
}

/// The function the host calls for `main` (a Core name): the host entry
/// when the program has one (`main` takes roots), else `main` itself.
pub fn host_root(program: &proverb_core::chapter13::Program, main: &str) -> String {
    let entry = proverb_elab::entry::HOST_ENTRY;
    if program.fns.iter().any(|(n, _)| n == entry) {
        entry.to_string()
    } else {
        main.to_string()
    }
}
