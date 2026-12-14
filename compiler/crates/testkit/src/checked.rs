//! Source regression tests use the installed prefix just like the driver.
use proverb_erase::chapter13::Checked13;
use proverb_resolve::{PackageSource, parse_all, resolve_beside};
use proverb_target::Target;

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
    if resolved.errors() != 0 {
        return Err(resolved.render());
    }
    let typed = proverb_types::check_with_prefix(&prefix.types, &resolved, workers, true, target);
    if typed.errors() != 0 {
        return Err(typed.render(&resolved));
    }
    let info = interface(&resolved, &typed.sigs);
    let root = resolved.world.packages[resolved.world.root_package().0 as usize].root;
    let main = format!("{}::main", resolved.world.module(root).path.join("::"));
    let lib = proverb_sysroot::ensure(target, &mut |warning| eprintln!("{warning}")).unwrap();
    let mut store = lib.new_store();
    let (mut program, _) = proverb_elab::from_source::chapter13_program_parallel(
        &mut store,
        &resolved,
        typed,
        &lib.env,
        &lib.program,
        workers.into(),
        None,
    )
    .map_err(|e| e.why)?;
    let checked = Checked13::filling_parallel(
        &mut store,
        &mut program,
        &proverb_elab::from_typed::FactSearch,
        lib.kernel.as_deref(),
        workers,
    )
    .map_err(|e| e.to_string())?;
    Ok(inspect(checked, main, info))
}
