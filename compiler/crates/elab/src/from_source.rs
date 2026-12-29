//! A checked source package taken to one chapter 13 program: the typed trees
//! of the package and of the standard library, then elaboration of the whole
//! program. The driver's chapter 13 path and `cargo xtask pipeline` both
//! start here.

use proverb_core::chapter13 as c;
use proverb_core::proof_kernel::CheckedLogicEnv;
use proverb_resolve::Resolved;
use proverb_store::terms::Store;
use proverb_types::typed_out;

use crate::from_typed::{
    Env, FnOrigins, after_with_workers, elaborate_program_over, elaborate_program_with_origins,
};

/// A checked source declaration for the target's C interface. Layouts
/// can be required by a public signature even without a public name.
pub enum ForeignDecl {
    Function(String, String),
    Struct(String, Option<String>),
    Alias(String, c::Ty),
}

/// Keep publication outside Core. Type checking already establishes the
/// permitted C value shapes. Diagnose backend limitations at the declaring
/// source, including unused layouts and transparent aliases. `concerned` are
/// the files with a declaration that has the word `extern`, or more.
pub fn foreign_declarations(
    resolved: &Resolved,
    sigs: &proverb_types::Sigs,
    concerned: &[bool],
    mut emit: impl FnMut(ForeignDecl),
) -> Result<(), Box<(proverb_resolve::FileId, proverb_syntax::Diagnostic)>> {
    use proverb_core::chapter13::Ty;
    use proverb_resolve::{ItemKind, Vis};
    use proverb_syntax::Diagnostic;
    use proverb_types::{IntTy, Kind, typed_out::item_path};
    let kind = |ty| sigs.interner.global_kind(ty);
    if !concerned.contains(&true) {
        return Ok(());
    }
    for (id, item) in resolved.world.items.iter() {
        if resolved.world.in_std(item.module) || !concerned[item.file.0 as usize] {
            continue;
        }
        let public = item.vis == Vis::Public;
        let unsupported = |at, label| {
            let d = Diagnostic::new(
                crate::codes::NOT_YET,
                "the compiler cannot translate the floating-point C ABI yet",
                at,
                label,
            );
            Box::new((item.file, d))
        };
        match item.kind {
            ItemKind::Fn => {
                let decl = resolved.world.file(item.file).parsed.tree.node(item.node);
                if decl.child(proverb_syntax::Kind::Extern).is_none() {
                    continue;
                }
                let Some(fid) = sigs.fn_of_item.get(&id) else {
                    continue;
                };
                let f = &sigs.fns[fid.0 as usize];
                if std::iter::once(f.ret)
                    .chain(f.params.iter().map(|p| p.ty))
                    .any(|ty| matches!(kind(ty), Kind::Float(_)))
                {
                    return Err(unsupported(item.name_span, "extern signature"));
                }
                if public {
                    emit(ForeignDecl::Function(
                        item_path(resolved, sigs, id),
                        item.name.clone(),
                    ));
                }
            }
            ItemKind::Struct => {
                let Some(adt) = sigs.adts.get(&id).filter(|a| a.foreign) else {
                    continue;
                };
                if let Some(f) = adt
                    .fields
                    .iter()
                    .find(|f| matches!(kind(f.ty), Kind::Float(_)))
                {
                    return Err(unsupported(
                        f.span,
                        "this field uses a float in an extern layout",
                    ));
                }
                emit(ForeignDecl::Struct(
                    item_path(resolved, sigs, id),
                    public.then(|| item.name.clone()),
                ));
            }
            ItemKind::Type => {
                let Some(ty) = sigs.foreign_aliases.get(&id) else {
                    continue;
                };
                let ty = match kind(*ty) {
                    Kind::Float(_) => {
                        return Err(unsupported(
                            item.name_span,
                            "this extern alias names a float",
                        ));
                    }
                    Kind::Bool => Ty::Bool,
                    Kind::Int(i) => Ty::Int {
                        width: i.bits(sigs.target),
                        signed: i.signed(),
                        size: matches!(i, IntTy::Isize | IntTy::Usize),
                    },
                    Kind::Adt(a, _) => Ty::Named {
                        name: item_path(resolved, sigs, a),
                        args: vec![],
                        indices: vec![],
                        evidence: Default::default(),
                    },
                    _ => {
                        return Err(Box::new((
                            item.file,
                            Diagnostic::new(
                                proverb_syntax::Code(900),
                                "unsupported extern alias",
                                item.name_span,
                                "Use a C-compatible type.",
                            ),
                        )));
                    }
                };
                if public {
                    emit(ForeignDecl::Alias(item.name.clone(), ty));
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// Where a program stops before it is one chapter 13 program, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stop {
    /// `"typed trees"` or `"elaboration"`.
    pub stage: &'static str,
    pub why: String,
    /// A source error at a particular node.
    pub diagnostic: Option<(crate::from_typed::SourceError, proverb_typed::NodeId)>,
    /// A compiler bug, not a form left for later (P0907).
    pub internal: bool,
    /// The source node the stop is about, when its declaration is known.
    pub at: Option<(u32, proverb_typed::NodeId)>,
}

/// The chapter 13 program of a resolved, type-checked package (checked with
/// local types), for the target it was checked for, with where each
/// function's statements come from in the source.
///
/// All declarations, including the standard library, must elaborate.
/// The program's terms are in `st`, a store over the prelude's ([`c::new_store`]).
pub fn chapter13_program(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    whole_program(
        st,
        checked.sigs.target,
        own_trees(resolved, checked)?,
        std_trees(resolved, checked, 1)?,
    )
}

fn whole_program(
    st: &mut Store,
    target: proverb_target::Target,
    mut decls: Vec<proverb_typed::TypedDecl>,
    std: Vec<proverb_typed::TypedDecl>,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    let source = Env::on(target).source(&decls);
    decls.extend(std);
    let env = source.with(st, &decls);
    elaborate_program_with_origins(st, &env, &decls).map_err(elaboration_stop)
}

/// The typed trees of a program's own declarations.
fn own_trees(
    resolved: &Resolved,
    checked: &proverb_types::Checked,
) -> Result<Vec<proverb_typed::TypedDecl>, Stop> {
    collect_trees(typed_out::emit_all(resolved, checked))
}

fn collect_trees<T>(trees: Vec<(u32, Result<T, typed_out::Unsupported>)>) -> Result<Vec<T>, Stop> {
    let mut own = Vec::with_capacity(trees.len());
    for (file, tree) in trees {
        own.push(tree.map_err(|why| {
            use crate::from_typed::{SourceError, SourceMessage};
            use typed_out::SourceProblem;
            let (code, message, help) = match why.problem {
                Some(SourceProblem::UndeterminedNeed(key)) => (
                    crate::codes::UNDETERMINED_NEED.0,
                    SourceMessage::Undetermined(key.as_str().into()),
                    "Write it as a generic argument to the call, or pass the permission with `#`.",
                ),
                Some(SourceProblem::RuntimeCallInLogic) => (
                    proverb_types::codes::RUNTIME_CALL_IN_LOGIC.0,
                    SourceMessage::Plain("logical code cannot call a runtime function"),
                    "Call a logic fn here, or compute the value in runtime code and pass it in.",
                ),
                Some(SourceProblem::MissingRecordIndices) => (
                    proverb_types::codes::WRONG_COUNT.0,
                    SourceMessage::Plain("this record type requires logical indices"),
                    "Write the index arguments in parentheses after the record type.",
                ),
                None => (
                    crate::codes::NOT_YET.0,
                    SourceMessage::Unsupported(why.what.clone().into()),
                    crate::codes::NOT_YET_HELP,
                ),
            };
            Stop {
                stage: "typed trees",
                diagnostic: Some((
                    SourceError {
                        file,
                        code,
                        message,
                        help: help.into(),
                    },
                    proverb_typed::NodeId(why.node),
                )),
                why: why.what,
                internal: false,
                at: Some((file, proverb_typed::NodeId(why.node))),
            }
        })?);
    }
    Ok(own)
}

/// Use the same complete set of declarations in source and stored builds.
fn std_trees(
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    threads: usize,
) -> Result<Vec<proverb_typed::TypedDecl>, Stop> {
    let mut std = vec![];
    for (_, path, tree) in typed_out::emit_std_named(resolved, checked, threads) {
        std.push(tree.map_err(|why| Stop {
            stage: "typed trees",
            why: format!("the standard library's `{path}`: {}", why.what),
            diagnostic: None,
            internal: false,
            at: None,
        })?);
    }
    Ok(std)
}

fn elaboration_stop(e: crate::from_typed::Unsupported) -> Stop {
    Stop {
        stage: "elaboration",
        why: e.to_string(),
        diagnostic: e.diagnostic.map(|d| (d, e.node)),
        internal: e.internal,
        at: e.file.map(|file| (file, e.node)),
    }
}

/// Return the checked library and the very environment used to elaborate
/// it. Clients extend the latter with their own declarations ([`Env::with`]).
/// Both share the terms in `st` and the target of the typed declarations.
///
/// The standard library's declarations form one checked program,
/// after the prelude, every proof the checker found written in: what the
/// compiler is built with, so that no build checks it again
/// (`core.syntax.decls`). `threads` workers elaborate and check bodies
/// (0 uses every core). The library does not depend on how many. The
/// admitted logic is for [`c::Program::stored_library`].
pub fn std_library(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    threads: usize,
) -> Result<(c::Program, Env, CheckedLogicEnv), String> {
    let (program, mut env, logic, _) = checked_library(st, resolved, checked, threads)?;
    env.freeze();
    Ok((program, env, logic))
}

/// The checked prefix exported to clients. Keep the original library
/// available separately for replay of its own proofs, which can depend
/// on the bodies behind module specs.
pub fn stored_std_library(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    threads: usize,
) -> Result<(c::Program, Env), String> {
    let (program, mut env, logic, std) = checked_library(st, resolved, checked, threads)?;
    // Only erasure reads a library body again.
    let mut program = program.stored_library(st, logic)?;
    seal_implementations(resolved, &std, &mut program, &mut env);
    proverb_work::free_aside(std);
    env.freeze();
    Ok((program, env))
}

/// The checked library, the view a client extends with its own layer
/// (`Env::freeze`), the admitted logic and the declarations they came from.
fn checked_library(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    threads: usize,
) -> Result<
    (
        c::Program,
        Env,
        CheckedLogicEnv,
        Vec<proverb_typed::TypedDecl>,
    ),
    String,
> {
    let std = std_trees(resolved, checked, threads).map_err(|s| s.why)?;
    let env = Env::on(checked.sigs.target).with_inputs(st, &std, threads);
    let render = |(file, diagnostic): (u32, proverb_syntax::Diagnostic)| {
        let f = &resolved.world.files[file as usize];
        let source = f.source();
        proverb_syntax::render_text(&source, &diagnostic)
    };
    let (program, origins, logic) = elaborate_program_over(
        st,
        &env,
        &std,
        c::prelude(),
        threads.into(),
        Some(&checked.sigs.identities),
        None,
    )
    .map_err(|e| {
        let stop = elaboration_stop(e);
        let detail = crate::diagnostics::elaboration(&stop, resolved)
            .map(render)
            .unwrap_or(stop.why);
        format!("the standard library does not elaborate: {detail}")
    })?;
    let mut program = program.after(c::prelude());
    let search = crate::from_typed::FactSearch;
    let logic = c::check::check_and_fill_library(st, &mut program, &search, threads, logic)
        .map_err(|e| {
            let detail = crate::diagnostics::rejection(&e, &origins, |file| {
                let f = resolved.world.files.get(file as usize)?;
                Some((&f.parsed.tree, &f.text))
            })
            .map(render)
            .unwrap_or_else(|_| e.to_string());
            format!("the standard library does not check: {detail}")
        })?;
    Ok((program, env, logic, std))
}

/// A replacement library is checked from source. Keep the origins for
/// failures in its bodies as well as failures in the client.
pub enum OverrideError {
    Source(Stop),
    Check(Box<c::error::CoreError>, Vec<FnOrigins>),
}

impl From<Stop> for OverrideError {
    fn from(value: Stop) -> Self {
        Self::Source(value)
    }
}

/// Check a source override with the same visibility boundary as a sysroot.
/// The returned program contains the full library and the client's filled
/// proofs, so it can still be replayed from scratch without a trusted image.
pub fn chapter13_override(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
) -> Result<(c::Program, Vec<FnOrigins>), OverrideError> {
    let target = checked.sigs.target;
    let own = own_trees(resolved, checked)?;
    let std = std_trees(resolved, checked, 1)?;
    if own.is_empty() || !std.iter().any(|d| hidden_body(resolved, d)) {
        let (p, origins) = whole_program(st, target, own, std)?;
        return Ok((p.after(c::prelude()), origins));
    }
    let mut env = Env::on(target).with(st, &std);
    let (p, mut origins) =
        elaborate_program_with_origins(st, &env, &std).map_err(elaboration_stop)?;
    let mut full = p.after(c::prelude());
    if let Err(e) = crate::from_typed::fill_holes(st, &mut full) {
        return Err(OverrideError::Check(Box::new(e), origins));
    }
    full.freeze();
    let mut exported = full.clone();
    seal_implementations(resolved, &std, &mut exported, &mut env);
    exported.freeze();
    env.freeze();
    let internal = |why: String| Stop {
        stage: "elaboration",
        why,
        diagnostic: None,
        internal: true,
        at: None,
    };
    // Only the just-checked declarations, with fewer reductions, are
    // admitted as the prefix. No override gets persisted as a sysroot.
    let prefix = c::kernel::LibraryKernel::admit(st, &exported).map_err(|e| internal(e.why))?;
    let (mut linked, client) = elaborate_client(
        st,
        own,
        Some(&checked.sigs.identities),
        &env,
        c::kernel::Base {
            program: &exported,
            kernel: Some(&prefix),
        },
        1.into(),
        None,
    )?;
    origins.extend(client);
    if let Err(e) = c::check::check_and_fill(
        st,
        &mut linked,
        &crate::from_typed::FactSearch,
        Some(&prefix),
        1,
    ) {
        return Err(OverrideError::Check(Box::new(e), origins));
    }
    let suffix = linked
        .declarations_after(&exported)
        .ok_or_else(|| internal("client changed the checked library prefix".into()))?;
    Ok((suffix.after(&full), origins))
}

fn hidden_body(resolved: &Resolved, d: &proverb_typed::TypedDecl) -> bool {
    matches!(&d.kind, proverb_typed::DeclKind::LogicFn(f)
        if f.body.is_some() && !f.attrs.constant && !f.attrs.structural_comparison
        && f.attrs.lang.is_none() && resolved.inside_implementation(proverb_resolve::FileId(d.file)))
}

// The name at a call can be public even when its definition lives
// behind an impl mod. Seal both the kernel definition and the copy
// used by elaboration. Constants, primitive reductions and derived
// structural comparisons keep their specified computation rules.
fn seal_implementations(
    resolved: &Resolved,
    std: &[proverb_typed::TypedDecl],
    program: &mut c::Program,
    env: &mut Env,
) {
    let mut hidden = std::collections::BTreeSet::new();
    for d in std {
        if hidden_body(resolved, d) {
            let path = d.path_of(d.path);
            hidden.insert(path);
            if let Some(def) = env.logic_fns.get_mut(path) {
                def.opaque = true;
            }
        }
    }
    for i in 0..program.definitions.len() {
        if hidden.contains(program.definitions.name(i)) {
            let mut def = program.definitions.get(i).expect("a definition").clone();
            def.opaque_body = true;
            program.definitions.set(i, def);
        }
    }
}

/// [`chapter13_program`] against the library and view made by
/// [`std_library`]: only the program's own declarations are elaborated, and they
/// follow the library. Check the result with
/// [`c::check::check_program_over`], with the library's admitted environment.
pub fn chapter13_program_after(
    st: &mut Store,
    resolved: &Resolved,
    checked: &proverb_types::Checked,
    std_env: &Env,
    library: &c::Program,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    elaborate_client(
        st,
        own_trees(resolved, checked)?,
        Some(&checked.sigs.identities),
        std_env,
        library.into(),
        1.into(),
        None,
    )
}

/// Elaborate independent declarations against the same immutable environment.
pub fn chapter13_program_parallel<'b>(
    st: &mut Store,
    resolved: &Resolved,
    checked: impl Into<crate::from_typed::Exported>,
    std_env: &Env,
    library: impl Into<c::kernel::Base<'b>>,
    schedule: proverb_work::Schedule<'_>,
    cache: Option<&mut crate::from_typed::ElaborationCache>,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    let (program, origins) = chapter13_revision(
        st,
        resolved,
        checked,
        std_env,
        library,
        schedule,
        cache,
        &mut |_, _| Ok(None),
    )?;
    Ok((program, origins.into_iter().collect()))
}

/// Elaborate a program and add its host entries (`entry`), which have no
/// origins. Where the host refuses one, the caller will reject the program,
/// and the session keeps none of it. The client pages are shared with the
/// next live revision.
#[allow(clippy::too_many_arguments)]
pub fn chapter13_revision<'b>(
    st: &mut Store,
    resolved: &Resolved,
    checked: impl Into<crate::from_typed::Exported>,
    std_env: &Env,
    library: impl Into<c::kernel::Base<'b>>,
    schedule: proverb_work::Schedule<'_>,
    mut cache: Option<&mut crate::from_typed::ElaborationCache>,
    host: &mut crate::entry::Host<'_>,
) -> Result<(c::Program, proverb_core::layered::LayeredVec<FnOrigins>), Stop> {
    let checked = checked.into();
    let library = library.into();
    let base = library.program;
    if let Some(live) = cache.as_deref_mut()
        && let Some(output) = live.replace(st, std_env, base, &checked, schedule.threads, host)
    {
        if cfg!(debug_assertions) {
            assert_replaced(
                st, resolved, checked, std_env, base, schedule, live, host, &output,
            );
        }
        return output.map_err(elaboration_stop);
    }
    let version = checked.export_version();
    let (checked, replay) = checked.consume(cache.as_deref_mut());
    let identities = checked.sigs.identities.clone();
    let own = collect_trees(typed_out::into_shared(resolved, checked))?;
    let (mut program, mut origins) = elaborate_client(
        st,
        own,
        Some(&identities),
        std_env,
        library,
        schedule,
        replay,
    )?;
    let entries = crate::entry::add(&mut program, base.fns.len(), host).ok();
    if let Some(live) = cache.as_deref_mut() {
        live.place(base, &mut program, &mut origins);
    }
    let mut origins = origins.into();
    if let Some((live, entries)) = cache.zip(entries) {
        live.retain_assembly(version, base, &mut program, &mut origins, entries);
    }
    Ok((program, origins))
}

type Revised = Result<
    (c::Program, proverb_core::layered::LayeredVec<FnOrigins>),
    crate::from_typed::Unsupported,
>;

/// Compare a program in which functions were replaced with one elaborated
/// as a whole. A session chose the order of its rows, never what each is.
#[allow(clippy::too_many_arguments)]
fn assert_replaced(
    st: &mut Store,
    resolved: &Resolved,
    checked: crate::from_typed::Exported,
    std_env: &Env,
    library: &c::Program,
    schedule: proverb_work::Schedule<'_>,
    live: &mut crate::from_typed::ElaborationCache,
    host: &mut crate::entry::Host<'_>,
    output: &Revised,
) {
    let (checked, _) = checked.consume(None);
    let identities = checked.sigs.identities.clone();
    let Ok(own) = collect_trees(typed_out::into_shared(resolved, checked)) else {
        unreachable!("every declaration was exported");
    };
    let env = std_env
        .clone()
        .source(&own)
        .with_inputs(st, &own, schedule.threads);
    let whole = after_with_workers(st, &env, &own, library, schedule, Some(&identities), None);
    match (whole, output) {
        (Ok((mut program, origins)), Ok(edited)) => {
            let _ = crate::entry::add(&mut program, library.fns.len(), host);
            live.assert_revision(&env, library, program, origins, edited);
        }
        (Err(_), Err(_)) => {}
        (whole, _) => panic!("an edit left another verdict: {:?}", whole.err()),
    }
}

fn elaborate_client(
    st: &mut Store,
    own: Vec<impl crate::from_typed::Tree>,
    identities: Option<&proverb_types::identity::Identities>,
    std_env: &Env,
    library: c::kernel::Base<'_>,
    schedule: proverb_work::Schedule<'_>,
    cache: Option<crate::from_typed::Replay<'_>>,
) -> Result<(c::Program, Vec<FnOrigins>), Stop> {
    if let Some(mut replay) = cache {
        let env = replay.environment(st, std_env, &own, schedule.threads);
        return after_with_workers(st, &env, &own, library, schedule, identities, Some(replay))
            .map_err(elaboration_stop);
    }
    let env = std_env
        .clone()
        .source(&own)
        .with_inputs(st, &own, schedule.threads);
    after_with_workers(st, &env, &own, library, schedule, identities, cache)
        .map_err(elaboration_stop)
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_client_cannot_identify_an_allocator_by_its_implementation() {
        let text = "use std::alloc::{Allocator, Issuer, SYS};
            logic fn same_ids() -> @(<Malloc as Allocator>::id() === Issuer::Direct(SYS)) { _ }
            fn main() {}";
        let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let std = std_trees(&resolved, &checked, 1).unwrap();
        let st = &mut c::new_store();
        let mut env = Env::of(st, 64, &std);
        // Check the real id definitions with what they name and nothing else
        // of std. The view resolves trait selections, so no implementation
        // enters Core, nor the trait, whose other members name all of typed
        // memory.
        let (selection, std_part): (Vec<_>, Vec<_>) = std
            .iter()
            .map(|d| (d.path_of(d.path), d))
            .partition(|(name, d)| {
                matches!(d.kind, proverb_typed::DeclKind::Impl(_))
                    || name.starts_with("std::alloc::Allocator")
            });
        let mut wanted: std::collections::BTreeSet<&str> = std_part
            .iter()
            .map(|(name, _)| *name)
            .filter(|name| name.starts_with("std::alloc::impl#") && name.ends_with("::id"))
            .collect();
        assert_eq!(wanted.len(), 2);
        loop {
            let before = wanted.len();
            for (name, d) in &std_part {
                if wanted.contains(name) {
                    wanted.extend(d.paths.iter().map(String::as_str));
                }
            }
            if wanted.len() == before {
                break;
            }
        }
        let ids: Vec<_> = std_part
            .into_iter()
            .filter(|(name, _)| wanted.contains(name))
            .map(|(_, d)| d.clone())
            .collect();
        let selection = selection
            .into_iter()
            .filter(|(name, _)| name.starts_with("std::alloc::"))
            .map(|(_, d)| d.clone());
        let part: Vec<_> = ids.iter().cloned().chain(selection).collect();
        // Built here, not as a finished library (`Env::of`): its models are
        // this program's own.
        let part = Env::empty(64).with(st, &part);
        env.freeze();
        let (p, _) = elaborate_program_with_origins(st, &part, &ids).unwrap();
        let mut library = p.after(c::prelude());
        let logic = c::check::check_and_fill_library(
            st,
            &mut library,
            &crate::from_typed::FactSearch,
            1,
            None,
        )
        .unwrap();
        let mut library = library.stored_library(st, logic).unwrap();
        chapter13_program_after(st, &resolved, &checked, &env, &library)
            .expect("the implementation can justify forwarding");
        seal_implementations(&resolved, &std, &mut library, &mut env);
        env.freeze();
        let stop = chapter13_program_after(st, &resolved, &checked, &env, &library)
            .expect_err("the client used a hidden equation");
        assert_eq!(stop.diagnostic.unwrap().0.code, 312);

        let same = text
            .replace("Issuer::Direct(SYS)", "<Malloc as Allocator>::id()")
            .replace("Issuer, SYS", "Issuer");
        let resolved =
            proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&same));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        chapter13_program_after(st, &resolved, &checked, &env, &library)
            .expect("the public id remains usable without its implementation");
    }

    use super::*;

    /// The checker starts from the logic elaboration admitted only if both
    /// declare the same, in the same places. Otherwise it admits every
    /// definition again, which for the standard library is a second or two.
    #[test]
    fn logic_left_by_elaboration_declares_what_the_program_does() {
        let text = "
            logic fn twice(n: Nat) -> Nat { n + n }
            prop Even(n: Nat) { Of(k: Nat) => { twice(k) === n } }
            logic fn four() -> @(Even(twice(2))) { Even::Of(2) @ _ }
            prop Both(n: Nat, m: Nat) { Of => { Even(n) && Even(m) } }
            prop Plain(n: Nat) { Of => { n === n } }
            logic fn both() -> @(Both(twice(2), twice(2))) { Both::Of @ (four(), four()) }
            fn main() -> u32 { 0 }
        ";
        let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let own = own_trees(&resolved, &checked).unwrap();
        let st = &mut c::new_store();
        let env = Env::empty(64).source(&own).with(st, &own);
        let (p, _, logic) =
            elaborate_program_over(st, &env, &own, c::prelude(), 1.into(), None, None).unwrap();
        let p = p.after(c::prelude());
        let follows = |name: &str| {
            let i = p.inductives.iter().find(|i| i.name.ends_with(name));
            i.unwrap()
                .after
                .clone()
                .map(|d| d.rsplit("::").next().unwrap().to_string())
        };
        assert_eq!(follows("::Even").as_deref(), Some("twice"));
        assert_eq!(follows("::Both").as_deref(), Some("twice"));
        assert_eq!(follows("::Plain"), None);
        let logic = logic.unwrap();
        assert!(logic.declared_after(st, p.inductives.iter(), p.reserved.iter()));
    }

    #[test]
    fn never_result_has_no_core_constructor() {
        use c::error::Rule;
        let text = include_str!("../tests/never-result.prvb");
        let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let own = own_trees(&resolved, &checked).unwrap();
        let st = &mut c::new_store();
        let env = Env::empty(64).source(&own).with(st, &own);
        let (p, _) = elaborate_program_with_origins(st, &env, &own).unwrap();
        let mut program = p.after(c::prelude());
        crate::from_typed::fill_holes(st, &mut program).unwrap();
        let spin = program
            .fns
            .iter()
            .find(|(n, _)| n.ends_with("::spin"))
            .unwrap();
        assert!(matches!(
            spin.1.ret,
            c::FnResult::Owned { ty: c::Ty::Never }
        ));

        let mut inhabited = program.clone();
        let decl = inhabited
            .enums
            .find_mut(|d| d.name.ends_with("::NoEvent"))
            .unwrap();
        decl.variants.push(("Present".into(), vec![]));
        // its snapshot type would be another
        let of = |c: &str| c::snaps::owner(c).is_some_and(|n| n.ends_with("::NoEvent"));
        (inhabited.snaps.make_mut()).retain(|d| !d.name.ends_with("::NoEvent"));
        (inhabited.inductives.make_mut()).retain(|i| !of(&i.name));
        (inhabited.definitions.make_mut()).retain(|d| !of(&d.name));
        assert_eq!(
            c::check::check_program(st, &inhabited).unwrap_err().rule,
            Rule::CheckCase
        );

        let mut forged = program;
        forged
            .bodies
            .find_mut(|(n, _)| n.ends_with("::spin"))
            .unwrap()
            .1 = c::Stmt::Ret {
            o: c::Operand::Const { c: c::Const::Unit },
            gives: vec![],
        };
        assert_eq!(
            c::check::check_program(st, &forged).unwrap_err().rule,
            Rule::CheckReturn
        );
    }

    #[test]
    fn only_a_single_surviving_arm_keeps_its_guard() {
        for (body, valid) in [
            ("if d == 0 { return 0; } n / d", true),
            ("if d != 0 { } else { return 0; } n / d", true),
            (
                "if d == 0 { return 0; } if n == 0 { return 0; } (d / n) / d",
                true,
            ),
            (
                "let mut x = n; if d == 0 { return 0; } else { x = 1; } x / d",
                true,
            ),
            ("let mut x = d; if x == 0 { x = 1; return 0; } n / x", true),
            (
                "let mut x = d; if x == 0 { return 0; } else { x = 0; } n / x",
                false,
            ),
            ("if d == 0 { } n / d", false),
            ("if d != 0 { return 0; } n / d", false),
            ("let mut x = d; if x == 0 { return 0; } x = 0; n / x", false),
        ] {
            let text = format!("fn divide(n: u32, d: u32) -> u32 {{ {body} }}");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(resolved.errors(), 0, "{text}: {}", resolved.render());
            assert_eq!(checked.errors(), 0, "{text}: {}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).expect(&text);
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).expect(&text);
            let mut program = p.after(c::prelude());
            let verified = crate::from_typed::fill_holes(st, &mut program);
            if valid {
                assert!(verified.is_ok(), "{text}: {verified:?}");
            } else {
                assert_eq!(
                    verified.unwrap_err().rule,
                    c::error::Rule::ElabHole,
                    "{text}"
                );
            }
        }
    }

    #[test]
    fn locate_only_the_failed_certificate_in_a_rejected_definition() {
        // In the first the computation fails. In the others it succeeds, but
        // proves a proposition other than the declared one: that is the
        // program's error also where the definition leaves proofs to find.
        let other = "this proof could not be checked against the declared result";
        for (text, expected) in [
            (
                "logic fn bad() -> @(2 === 3) { prove!(2 === 3) by compute }",
                "cannot prove 2 === 3 by compute",
            ),
            (
                "logic fn bad() -> @(2 === 3) { prove!(2 === 2) by compute }",
                other,
            ),
            (
                "logic fn bad(n: Nat, h: @(n < 1)) -> @(2 === 3) { let k = prove!(n < 1); prove!(2 === 2) }",
                other,
            ),
        ] {
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let own = own_trees(&resolved, &checked).expect(text);
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let error = elaborate_program_with_origins(st, &env, &own).expect_err(text);
            assert!(!error.internal, "{text}: {error:?}");
            let diagnostic = error.diagnostic.expect(text);
            assert_eq!(diagnostic.code, 312, "{text}");
            assert_eq!(diagnostic.message.render(), expected, "{text}");
        }
    }

    /// Whether `text` checks: a proof of another proposition is found where
    /// its definition is admitted, which elaboration does itself when the
    /// definition leaves proofs to find.
    fn check_logical_definition(text: &str, valid: bool) {
        let r = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
        assert_eq!(r.errors(), 0, "{}", r.render());
        let checked = proverb_types::check_with_locals(&r, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&r));
        let own = own_trees(&r, &checked).expect(text);
        let st = &mut c::new_store();
        let env = Env::empty(64).source(&own).with(st, &own);
        let result = match elaborate_program_with_origins(st, &env, &own) {
            Ok((p, _)) => crate::from_typed::fill_holes(st, &mut p.after(c::prelude()))
                .map_err(|e| format!("{e:?}")),
            Err(e) => {
                assert!(!e.internal, "{text}: {e:?}");
                Err(format!("{e:?}"))
            }
        };
        assert_eq!(result.is_ok(), valid, "{text}: {result:?}");
    }

    #[test]
    fn extensionality_uses_every_direct_data_fact() {
        check_logical_definition(
            "#[derive(Logical)] struct Positive { n: Nat, pos: @(0 < n) }
             logic fn equal(a: Positive, b: Positive, h: @(a.n === b.n)) -> @(a === b) { _ }
             #[derive(Logical)] struct Window { lo: Nat, hi: Nat, valid: @(lo <= hi) }
             logic fn both(a: Window, b: Window, r: @(a.hi === b.hi), l: @(a.lo === b.lo)) -> @(a === b) { _ }
             #[derive(Logical)] struct Pair<T: Logical> { a: T, b: T, consistent: @(a === b) }
             logic fn pair<T: Logical>(x: Pair<T>, y: Pair<T>, a: @(x.a === y.a), b: @(x.b === y.b)) -> @(x === y) { _ }",
            true,
        );
    }

    #[test]
    fn extensionality_never_forgets_data() {
        for other in ["tag: Nat", "condition: Prop, evidence: @condition"] {
            check_logical_definition(
                &format!(
                    "#[derive(Logical)] struct Tagged {{ n: Nat, pos: @(0 < n), {other} }}
                  logic fn equal(a: Tagged, b: Tagged, h: @(a.n === b.n)) -> @(a === b) {{ _ }}"
                ),
                false,
            );
        }
    }

    #[test]
    fn extensionality_leaves_plain_records_alone() {
        check_logical_definition(
            "#[derive(Logical)] struct Pair { a: Nat, b: Nat }
             logic fn same(p: Pair, q: Pair, h: @(p.a === q.a), k: @(p.b === q.b)) -> @(p === q) { _ }",
            false,
        );
    }

    #[test]
    fn extensionality_width_limit() {
        for n in [16, 17] {
            let fields = (0..(n - 1))
                .map(|i| format!("v{i}: Nat"))
                .collect::<Vec<_>>()
                .join(", ");
            let facts = (0..(n - 1))
                .map(|i| format!("h{i}: @(a.v{i} === b.v{i})"))
                .collect::<Vec<_>>()
                .join(", ");
            check_logical_definition(
                &format!(
                    "#[derive(Logical)] struct Row {{ {fields}, positive: @(0 < v0) }}
                logic fn equal(a: Row, b: Row, {facts}) -> @(a === b) {{ _ }}"
                ),
                n == 16,
            );
        }
    }

    #[test]
    fn logical_struct_proof_fields() {
        check_logical_definition(
            "#[derive(Logical)] struct Positive { n: Nat, pos: @(0 < n) }
             logic fn make(n: Nat, h: @(0 < n)) -> Positive { Positive { pos: _, n } }
             logic fn read(p: Positive) -> @(0 < p.n) { let h = p.pos; h }
             logic fn split(p: Positive) -> @(0 < p.n) {
                 match p { Positive { n, pos } => pos }
             }
             #[derive(Logical)] struct Wrapped<A: Logical> { item: A }
             logic fn wrap_item<A: Logical>(item: A) -> Wrapped<A> { Wrapped { item } }
             logic fn unwrap<A: Logical>(w: Wrapped<A>) -> A { w.item }
             #[derive(Logical)] struct Same<A: Logical> { x: A, y: A, eq: @(x === y) }
             logic fn eq<A: Logical>(p: Same<A>) -> @(p.x === p.y) { p.eq }
             #[derive(Logical)] struct Rose { n: Nat, pos: @(0 < n), kids: Many<Rose> }
             #[derive(Logical)] enum Many<T: Logical> { Nil, Cons(T, Many<T>) }
             #[derive(Logical)] struct Outer { inner: Positive }
             logic fn wrap(inner: Positive) -> Outer { Outer { inner } }",
            true,
        );
    }

    #[test]
    fn logical_struct_proof_fields_reject_stale_evidence() {
        for body in [
            "logic fn bad(n: Nat, pos: @(0 < n)) -> Positive { Positive { n: 0, pos } }",
            "logic fn bad(n: Nat, pos: @(0 < n)) -> Positive { Positive { n: 0, pos: _ } }",
            "logic fn bad(p: Positive, q: Positive) -> @(0 < p.n) { q.pos }",
        ] {
            check_logical_definition(
                &format!("#[derive(Logical)] struct Positive {{ n: Nat, pos: @(0 < n) }} {body}"),
                false,
            );
        }
    }

    #[test]
    fn logical_struct_proof_fields_name_earlier_proofs() {
        check_logical_definition(
            "#[derive(Logical)] struct Twice { n: Nat, ok: @(0 < n), eq: @(ok === ok) }
             logic fn read(x: Twice) -> @(x.ok === x.ok) { x.eq }",
            true,
        );
    }

    #[test]
    fn logical_parameters_can_be_reused_without_a_copy_bound() {
        check_logical_definition(
            "#[derive(Logical)] struct Key { at: Nat }
             logic fn keep<T: Logical>(x: T) -> T { x }
             logic fn twice<T: Logical>(x: T) -> (T, T) { (keep(x), x) }
             logic fn use_key(k: Key) -> (Key, Key) { twice(k) }",
            true,
        );
    }

    #[test]
    fn proof_equality_requires_one_proposition() {
        check_logical_definition(
            "logic fn same(p: Prop, a: @p, b: @p) -> @(a === b) { _ }",
            true,
        );
        check_logical_definition(
            "logic fn apply(p: Prop, a: @p, b: @p, f: @p -> Prop, h: @(f(a))) -> @(f(b)) { h }",
            true,
        );
        for (other, valid) in [("p", true), ("q", false)] {
            let text = format!(
                "logic fn compare(p: Prop, q: Prop, a: @p, b: @{other}) -> @(a === b) {{ prove!(a === a) by compute }}"
            );
            check_logical_definition(&text, valid);
        }
    }

    #[test]
    fn proof_arrows_keep_both_outer_propositions() {
        for (result, valid) in [("@p -> @q", true), ("@q -> @q", false), ("@p -> @p", false)] {
            let text = format!("logic fn keep(p: Prop, q: Prop, f: @p -> @q) -> {result} {{ f }}");
            check_logical_definition(&text, valid);
        }
    }

    #[test]
    fn named_procedures_and_implicit_proof_goals() {
        for (text, valid) in [
            (
                "#[derive(Logical, Copy)] enum Piece { Empty }
              logic fn unique(a: Piece, b: Piece) -> @(a === b) {
                match a { Piece::Empty => match b { Piece::Empty => _ } }
              }",
                true,
            ),
            (
                "#[derive(Logical, Copy)] enum Piece { Empty, Full }
              logic fn bad(a: Piece) -> @(a === Piece::Empty) {
                match a { Piece::Empty => _, Piece::Full => _ }
              }",
                false,
            ),
            ("fn same(x: u32) { prove!(x == x) by compute; }", true),
            (
                "fn inc(x: u32) needs(@(x < 10)) { prove!(x + 1 <= 10) by linear; }",
                true,
            ),
            (
                "fn add(x: u32) -> u32 needs(@(x < 10)) { x + 1 by linear }",
                true,
            ),
            (
                "fn add(x: u32) -> u32 needs(@(x < 10)) { x + 1 by compute }",
                false,
            ),
            (
                "fn third(xs: [u32; 4], i: usize, h: @(i < 4)) -> u32 { xs[i] by h }",
                true,
            ),
            (
                "fn wrong(xs: [u32; 4], i: usize, h: @(i < 4), bad: @(i < 5)) -> u32 { xs[i] by bad }",
                false,
            ),
            (
                "fn third(xs: [u32; 4], i: usize, h: @(i < 3)) -> u32 { xs[i] by linear }",
                true,
            ),
            (
                "fn set(xs: &mut [u32], i: usize, h: @(i < xs.len())) { (xs[i] by h) = 0; }",
                true,
            ),
            (
                "fn last_index(xs: &[u32], h: @(1 <= xs.len())) -> usize { xs.len() - 1 by h }",
                true,
            ),
            ("fn constant() -> u32 { 1u32 + 2u32 by compute }", true),
            ("fn low(x: u32, h: @(x < 256)) -> u8 { x as u8 by h }", true),
            (
                "fn low(x: u32, h: @(x < 256), bad: @(x < 257)) -> u8 { x as u8 by bad }",
                false,
            ),
            (
                "fn low(x: u32) -> u8 needs(@(x < 252)) { x as u8 by linear }",
                true,
            ),
            (
                "fn mid(lo: u32, hi: u32) -> u32 needs(@(lo <= hi)) { lo + (hi - lo) / 2 by linear }",
                true,
            ),
            ("fn reflexive(b: bool) { prove!(b === b); }", true),
            (
                "fn reflexive(b: bool) { prove!(b === b) by linear; }",
                false,
            ),
            (
                "logic fn inc(n: Nat, h: @(n < 10)) -> @(n + 1 <= 10) { prove!(n + 1 <= 10) by linear }",
                true,
            ),
            ("fn le(x: u32) { prove!(x <= x) by compute; }", true),
            (
                "fn pair(x: u32) { prove!(x == x && 2 < 3) by compute; }",
                true,
            ),
            ("fn left() { prove!(1 === 1 || 2 === 3) by compute; }", true),
            ("fn right() { prove!(1 === 2 || 2 <= 3) by compute; }", true),
            (
                "fn neither() { prove!(1 === 2 || 3 < 2) by compute; }",
                false,
            ),
            (
                "logic fn choose(n: Nat) -> @((n === n && 1 === 2) || 2 <= 3) { prove!((n === n && 1 === 2) || 2 <= 3) by compute }",
                true,
            ),
            (
                "logic fn no_fact(p: Prop, h: @p) -> @(p || 1 === 2) { prove!(p || 1 === 2) by compute }",
                false,
            ),
            (
                "logic fn cast(a: Nat, b: Nat, h: @(a === b)) -> @(a === b) { rewrite a => b by h; prove!(a === b) by compute }",
                true,
            ),
            (
                "logic fn cast(a: Nat, b: Nat, h: @(a === b)) -> @(a === b) { rewrite a => b by h; prove!(1 === 2) by compute }",
                false,
            ),
            (
                "logic fn cast(a: Nat, b: Nat, c: Nat, h: @(a === b), k: @(b === c)) -> @(a === c) { rewrite a => b by h; rewrite b => c by k; prove!(a === c) by compute }",
                true,
            ),
            (
                "logic fn identity(n: Nat) -> Nat { n }\nlogic fn law(n: Nat) -> @(identity(n) === n) { let unrelated: @(n === n) = { rewrite identity(n) => (n) by prove!(identity(n) === unfold!(identity(n))); _ }; _ }",
                false,
            ),
            (
                "logic fn identity(n: Nat) -> Nat { n }\nlogic fn law(n: Nat) -> @(identity(n) === n) { let h: @(identity(n) === n) = { rewrite identity(n) => (n) by prove!(identity(n) === unfold!(identity(n))); _ }; h }",
                true,
            ),
            (
                "logic fn same(n: Nat) -> @(n === n) { rewrite n => n by (prove!(n === n) by compute); prove!(n === n) by compute }",
                true,
            ),
            (
                "logic fn same(n: Nat) -> @(n === n) { rewrite n => n by (prove!(1 === 2) by compute); prove!(n === n) by compute }",
                false,
            ),
            (
                "logic fn same(n: Nat) -> @(n === n) { rewrite n => n by (prove!(1 === 1) by compute); prove!(n === n) by compute }",
                false,
            ),
            ("fn sum() { prove!(1 + 2 === 3) by compute; }", true),
            ("fn wrong() { prove!(1 + 2 === 4) by compute; }", false),
            ("fn wrong() { prove!(false) by compute; }", false),
            (
                "logic fn named(n: Nat) -> @(n === n) { prove!(n === n) by compute }",
                true,
            ),
            (
                "logic fn different(n: Nat, m: Nat, h: @(n === m)) -> @(n === m) { prove!(n === m) by compute }",
                false,
            ),
            (
                "fn from_fact(x: u32, y: u32) needs(@(x === y)) { prove!(x === y); }",
                true,
            ),
            (
                "fn from_fact(x: u32, y: u32) needs(@(x === y)) { prove!(x === y) by compute; }",
                false,
            ),
            (
                "logic fn hidden(n: Nat) -> Prop { n === n } logic fn use_it(n: Nat) -> @(hidden(n)) { prove!(hidden(n)) by compute }",
                false,
            ),
        ] {
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(resolved.errors(), 0, "{text}: {}", resolved.render());
            assert_eq!(checked.errors(), 0, "{text}: {}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).expect(text);
            let st = &mut c::new_store();
            // Brackets resolve through the actual std Index and IndexMut bodies.
            let std = std_trees(&resolved, &checked, 1).expect(text);
            let env = Env::of(st, 64, &std).source(&own).with(st, &own);
            let result = elaborate_program_with_origins(st, &env, &own);
            match result {
                Ok((p, _)) => {
                    let mut program = p.after(c::prelude());
                    let verified = crate::from_typed::fill_holes(st, &mut program);
                    assert_eq!(verified.is_ok(), valid, "{text}: {verified:?}");
                }
                Err(e) => {
                    assert!(!valid, "{text}: {e:?}");
                    assert_eq!(
                        e.diagnostic.as_ref().map(|d| d.code),
                        Some(312),
                        "{text}: {e:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_static_keeps_its_place_and_the_initializer_is_checked() {
        for (text, valid) in [
            ("fn get() -> u32 { ANSWER }", true),
            ("fn get() -> u32 { VALUE }", true),
            (
                "fn read(x: &u32) -> u32 { x } fn get() -> u32 { read(&ANSWER) }",
                true,
            ),
            ("fn write() { ANSWER = 0u32; }", false),
        ] {
            let text = format!("const VALUE: u32 = 42u32; static ANSWER: u32 = VALUE; {text}");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            if checked.errors() > 0 {
                assert!(!valid, "{text}");
                continue;
            }
            assert!(typed_out::declaration_errors(&resolved, &checked).is_empty());
            let own = own_trees(&resolved, &checked).unwrap();
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).unwrap();
            assert_eq!(p.statics.len(), 1);
            let mut p = p.after(c::prelude());
            let result = crate::from_typed::fill_holes(st, &mut p);
            assert_eq!(result.is_ok(), valid, "{text}: {result:?}");
        }
    }

    #[test]
    fn retained_declarations_match_clean_elaboration_in_source_order() {
        use crate::from_typed::ElaborationCache;
        let mut cache = ElaborationCache::default();
        let mut st = c::new_store();
        let mut run = |st: &mut Store, values: [u32; 5], reverse: bool, width, misses, pulled| {
            let text = values
                .iter()
                .enumerate()
                .map(|(i, v)| format!("fn item{i}() -> u32 {{ {v}u32 }}\n"))
                .collect::<String>();
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let mut own = own_trees(&resolved, &checked).unwrap();
            assert_eq!(own.len(), 5);
            if reverse {
                own.reverse();
            }
            let env = Env::empty(width).source(&own).with(st, &own);
            let depth = st.lineage().len();
            let ids = &checked.sigs.identities;
            let last = own.last().unwrap();
            let key = ids
                .of(proverb_resolve::FileId(last.file), last.node.0)
                .unwrap();
            let requests = proverb_work::Requests::default();
            let _ticket = requests.request(key, proverb_work::Priority::Blocking);
            let actual = after_with_workers(
                st,
                &env,
                &own,
                c::prelude(),
                proverb_work::Schedule {
                    threads: 3,
                    requests: Some(&requests),
                },
                Some(ids),
                Some((&mut cache).into()),
            )
            .unwrap();
            assert_eq!(cache.counts(), (own.len() - misses, misses));
            assert_eq!(actual.1.last().unwrap().identity, Some(key));
            assert_eq!(requests.dispatched(), pulled);
            if misses == 0 {
                assert_eq!(st.lineage().len(), depth);
            }
            // The single-threaded control has no requests and no cache,
            // but must receive the same source identities and term arena.
            // Compare both the program and every published origin.
            let clean = after_with_workers(st, &env, &own, c::prelude(), 1.into(), Some(ids), None)
                .unwrap();
            assert_eq!(actual, clean);
        };
        run(&mut st, [1; 5], false, 64, 5, 1);
        run(&mut st, [1; 5], true, 64, 0, 0);
        run(&mut st, [2, 1, 2, 1, 2], false, 64, 3, 1);
        run(&mut st, [2; 5], false, 64, 2, 0);
        run(&mut st, [2; 5], false, 32, 5, 1);
        run(&mut st, [2; 5], false, 32, 0, 0);
        run(&mut c::new_store(), [2; 5], false, 32, 5, 1);
    }

    #[test]
    fn changed_contracts_refresh_only_readers_of_each_input() {
        use crate::from_typed::FactSearch;
        let mut cache = crate::from_typed::ElaborationCache::default();
        let st = &mut c::new_store();
        let mut checker = c::check::FillingSession::new(FactSearch, None);
        for (revision, (post, bound, misses)) in [
            ("", 10, 4),
            ("gives(@(r === n))", 10, 2),
            // Same binder count, only the leaf needs new lowering.
            ("gives(@(r === r))", 10, 1),
            ("gives(@(r === r))", 10, 0),
            ("", 10, 2),
            // Wrong proof, repeat the invalid revision, then revert.
            ("", 11, 2),
            ("", 11, 0),
            ("", 10, 2),
        ]
        .into_iter()
        .enumerate()
        {
            let text = format!(
                "fn root(n: u32, h: @(n < 10)) -> u32 {{ caller(n, h) }}
                 fn caller(n: u32, h: @(n < 10)) -> u32 {{ leaf(n, h) }}
                 fn independent(n: u32) -> u32 {{ n }}
                 fn leaf(n: u32, _h: @(n < {bound})) -> (r: u32) {post} {{ n }}"
            );
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 3);
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).unwrap();
            let env = Env::empty(64).source(&own).with(st, &own);
            let ids = Some(checked.sigs.identities.as_ref());
            let live = after_with_workers(
                st,
                &env,
                &own,
                c::prelude(),
                3.into(),
                ids,
                Some((&mut cache).into()),
            )
            .unwrap();
            let fresh =
                after_with_workers(st, &env, &own, c::prelude(), 1.into(), ids, None).unwrap();
            assert_eq!(live, fresh);
            assert_eq!(cache.counts(), (4 - misses, misses), "{post}");
            let (mut program, mut control) = (live.0, fresh.0);
            let expected = c::check::check_and_fill(st, &mut control, &FactSearch, None, 1);
            assert_eq!(expected.is_ok(), bound == 10, "{text}: {expected:?}");
            let result = checker.check_and_fill(st, &mut program, 3);
            assert_eq!(result.as_ref().err(), expected.as_ref().err(), "{text}");
            // A different guarantee with the same binder count can reuse
            // raw lowering, but the direct caller needs a fresh judgment.
            if let Ok(reused) = result {
                let total = program.bodies.len() + program.erased_fns.len();
                match revision {
                    0 => assert_eq!(reused, 0),
                    1 | 2 | 4 => {
                        assert_eq!(reused, total - 2);
                        let delta = checker.changes().unwrap();
                        assert!(!delta.declarations_reused);
                        assert_eq!(delta.previous_signatures.len(), 1);
                    }
                    3 | 7 => assert_eq!(reused, total),
                    _ => unreachable!(),
                }
            }
            assert_eq!(program, control);
        }
    }

    #[test]
    fn logical_body_edits_refresh_only_the_definition_and_explicit_openers() {
        use crate::from_typed::FactSearch;
        let mut checker = c::check::FillingSession::new(FactSearch, None);
        let mut cache = crate::from_typed::ElaborationCache::default();
        let st = &mut c::new_store();
        for (bound, open, workers, misses, retain_checks) in [
            (10, true, 1, 4, false),
            (11, true, 3, 2, false),
            (11, true, 1, 0, true),
            (10, true, 2, 2, false),
            // Dropping the last opener removes the generated equation.
            // The subsequent body edit changes only an opaque value.
            (10, false, 2, 2, false),
            (11, false, 3, 1, true),
            (11, true, 1, 2, false),
        ] {
            let opening = if open {
                "let _k: @(unfold!(p(n))) = h;"
            } else {
                ""
            };
            let text = format!(
                "
                logic fn p(n: Nat) -> Prop {{ n < {bound} }}
                fn use_name(n: u32) -> u32 needs(@(p(n))) {{ n }}
                fn other(n: u32) -> u32 {{ n }}
                fn use_body(n: u32) -> u32 needs(h: @(p(n))) {{
                    {opening} n
                }}
            "
            );
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, workers);
            let own = own_trees(&resolved, &checked).unwrap();
            let env = Env::empty(64).source(&own).with(st, &own);
            let ids = Some(checked.sigs.identities.as_ref());
            let live = after_with_workers(
                st,
                &env,
                &own,
                c::prelude(),
                workers.into(),
                ids,
                Some((&mut cache).into()),
            )
            .unwrap();
            let fresh =
                after_with_workers(st, &env, &own, c::prelude(), 1.into(), ids, None).unwrap();
            assert_eq!(live, fresh);
            let (mut p, mut control) = (live.0, fresh.0);
            c::check::check_and_fill(st, &mut control, &FactSearch, None, 1).unwrap();
            let reused = checker.check_and_fill(st, &mut p, workers).unwrap();
            assert_eq!(p, control);
            let all = p.bodies.len() + p.erased_fns.len();
            assert_eq!(reused, if retain_checks { all } else { 0 });
            assert_eq!(cache.counts(), (4 - misses, misses));
        }
    }

    mod proof_branch_review;
    mod proof_join_review;

    #[test]
    fn bound_dictionary_uses_the_associated_items_snapshot() {
        // The witness for Wrap must take the same Item snapshot as the
        // bound on its source. A fresh hidden parameter fails Core admission.
        check_example(
            r#"
trait Source {
    type Item;
    logic fn seen(x: Snap<Self::Item>) -> Prop;
    fn forward(&self) -> bool { relay(&self) }
}
fn relay<S: ?Discard + Source>(_s: &S) -> bool { true }
struct Wrap<A,I: Source<Item = A>> { value: A, source: I }
impl<A,I: Source<Item = A>> Source for Wrap<A,I> {
    type Item = A;
    logic fn seen(x: Snap<A>) -> Prop { I::seen(x) }
}
// Source does not fix Item on the supertrait edge.
trait Derived: Source {}
impl<A,I: Source<Item = A>> Derived for Wrap<A,I> {}
"#,
        )
        .unwrap();
    }

    #[test]
    fn moving_indexed_field_determines_call_indices() {
        let source = r#"
use foundation::logical::Nat;
struct Piece<a: Nat, n: Nat> { value: u32 }
struct Owner { a: Nat, c: Nat, cells: Piece<a, c>, rest: Piece<a, c> }
fn consume<a: Nat, n: Nat>(p: Piece<a, n>, _r: Piece<a, n>) -> u32 { p.value }
fn release(owner: Owner) -> u32 { consume(owner.cells, owner.rest) }
"#;
        check_example(source).unwrap();
        let single = source
            .replace(", _r: Piece<a, n>", "")
            .replace(", owner.rest", "");
        check_example(&single).unwrap();
        // Capturing indices cannot allow a second move from the same place.
        let repeated = source.replace("owner.rest", "owner.cells");
        assert!(check_example(&repeated).is_err());
    }

    #[test]
    fn structural_models_keep_both_generic_argument_positions() {
        let source = r#"
struct Pair<A,B> { first: A, evidence: @(0 === 0), second: B }
logic fn projected<A,B>(x: Snap<Pair<A,B>>) -> @(model!(x).second === model!(x.second)) { _ }
"#;
        check_example(source).unwrap();
        // Equal argument types do not make the two fields interchangeable.
        let same = source.replace(
            "projected<A,B>(x: Snap<Pair<A,B>>",
            "projected<A>(x: Snap<Pair<A,A>>",
        );
        check_example(&same).unwrap();
        rejected_proof(&same.replace("model!(x.second)", "model!(x.first)"));
    }

    fn check_example(text: &str) -> Result<(), c::error::CoreError> {
        checked_example(text).map(|_| ())
    }

    fn checked_example(text: &str) -> Result<(Store, c::Program), c::error::CoreError> {
        let (mut store, mut program) = unfilled_example(text);
        crate::from_typed::fill_holes(&mut store, &mut program)?;
        Ok((store, program))
    }

    fn unfilled_example(text: &str) -> (Store, c::Program) {
        let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let own = own_trees(&resolved, &checked).expect("typed trees");
        let mut store = c::new_store();
        let st = &mut store;
        let env = Env::empty(64).source(&own).with(st, &own);
        let (p, _) = elaborate_program_with_origins(st, &env, &own).expect("source elaboration");
        (store, p.after(c::prelude()))
    }

    #[test]
    fn an_opened_predicate_may_be_named_equiv() {
        let source = r#"logic fn relation(n: Nat) -> Prop { n === n }
fn identity(x: u32) -> (r: u32)
    gives(@(relation(x))) {
    let known: @(relation(x)) = prove!(unfold!(relation(x)));
    x
}"#;
        for name in ["relation", "equiv"] {
            let named = source.replace("relation", name);
            check_example(&named).unwrap();
            let closed = named
                .lines()
                .filter(|line| !line.contains("let known"))
                .collect::<Vec<_>>()
                .join("\n");
            assert!(check_example(&closed).is_err());
        }
    }

    #[test]
    fn destruct_uses_the_defining_scope_of_the_body() {
        let (mut st, mut p) = checked_example(
            "#[derive(!Discard)] struct Ticket {}
            fn redeem(t: Ticket) { let Ticket {} = t; }",
        )
        .unwrap();
        let scope = p
            .structs
            .iter()
            .find(|d| d.name.ends_with("::Ticket"))
            .unwrap()
            .sealed
            .clone();
        let sig = &mut p
            .fns
            .find_mut(|(name, _)| name.ends_with("::redeem"))
            .unwrap()
            .1;
        assert!(scope.is_some());
        assert_eq!(sig.module, scope);
        sig.module = Some("unrelated".into());
        let err = c::check::check_program(&mut st, &p)
            .unwrap_err()
            .to_string();
        assert!(err.contains("perm.struct"), "{err}");
    }

    #[test]
    fn loop_proof_reassignment_on_every_backedge() {
        let source = r#"logic fn same(n: Nat) -> Prop { n === n }
fn learn(n: u32) -> (r: u32) gives(@(same(r))) {
    let known: @(same(n)) = prove!(unfold!(same(n)));
    n
}
fn example(stop: bool) {
    let mut n = learn(0);
    let mut h: @(same(n)) = _;
    loop {
        n = learn(1);
        h = _;
        if stop { break; } else { continue; }
    }
}
"#;
        check_example(source).unwrap();
        let stale = source.replace(
            "h = _;\n        if stop { break; }",
            "if stop { h = _; break; }",
        );
        assert_ne!(source, stale);
        assert_eq!(
            check_example(&stale).unwrap_err().cause,
            Some(c::error::Cause::JoinProof)
        );
        check_example("fn unit() { loop { break; } }").unwrap();
    }

    #[test]
    fn logical_binding_failure_is_distinct_from_a_bad_return() {
        let example =
            include_str!("../../../../litmus/unfold-term/open-wrong-application.reject.prvb");
        let second = example.replace("let k:", "let first = a; let k:");
        for (text, index) in [(example, 0), (&second, 1)] {
            let err = check_example(text).unwrap_err();
            assert_eq!(err.cause, Some(c::error::Cause::LogicalBinding(index)));
        }
        let valid_let = example.replace("unfold!(small(b))", "unfold!(small(a))");
        let err = check_example(&valid_let).unwrap_err();
        assert_eq!(err.rule, c::error::Rule::SyntaxDecls);
        assert_eq!(err.cause, None);
        check_example(&valid_let.replace("@(b < 10)", "@(a < 10)")).unwrap();
    }

    #[test]
    fn values_precede_later_operand_effects() {
        let source = r#"
struct Pair { second: u32, first: u32 }
fn reset(x: &mut u32) -> (r: u32) gives(@(r === 2), @(final!(x) === 100)) { x = 100; 2 }
fn consume(x: u32, y: u32) needs(@(x === 40), @(y === 2)) {}
fn check() {
    let mut x = 40u32;
    let sum = x + reset(&mut x);
    prove!(sum === 42);
    x = 40;
    consume(x, reset(&mut x));
    x = 40;
    let pair = Pair { first: x, second: reset(&mut x) };
    prove!(pair.first === 40);
    prove!(pair.second === 2);
    prove!(x === 100);
}
"#;
        check_example(source).unwrap();
        assert!(check_example(&source.replace("sum === 42", "sum === 102")).is_err());
    }

    #[test]
    fn proof_branches() {
        let text = "fn update(mut n: u32, b: bool) needs(@(n === 0)) {
            let mut p: @(n === 0) = _;
            if b { n = 0; p = _; } else { n = 1; }
            prove!(n === 0) by p;
        }";
        assert!(check_example(text).is_err());
        check_example(&text.replace("n = 1;", "n = 0; p = _;")).unwrap();
        for text in [
            include_str!("../tests/generic-historical-proofs.prvb"),
            include_str!("../tests/generic-kept-joins.prvb"),
            include_str!("../tests/generic-conditional-proofs.prvb"),
        ] {
            check_example(text).unwrap();
        }
    }

    #[test]
    fn proof_blocks_check_their_result_before_ending_local_facts() {
        let text = "fn check(n: u32) {
            let h: @(n === n) = { prove!(n === n); _ };
            prove!(n === n) by h;
        }";
        check_example(text).unwrap();
        assert!(check_example(&text.replace("@(n === n)", "@(n === 0)")).is_err());
    }

    #[test]
    fn character_patterns_compare_the_code_point() {
        check_example(include_str!("../tests/character-match-proofs.prvb")).unwrap();
    }

    #[test]
    fn character_construction_requires_both_scalar_bounds() {
        for (expression, valid) in [
            ("0xD7FF", true),
            ("0xD800", false),
            ("0xDFFF", false),
            ("0xE000", true),
            ("0x10FFFF", true),
            ("0x110000", false),
            ("n", false),
            ("c as u32", true),
        ] {
            let text = format!("fn make(c: char, n: u32) -> char {{ char::from({expression}) }}");
            let result = check_example(&text);
            assert_eq!(result.is_ok(), valid, "{text}: {result:?}");
        }
    }

    #[test]
    fn only_a_copied_argument_is_read_before_a_call_takes_its_place() {
        use c::error::Rule::{CheckApart, CheckHold, ElabHole};
        const DECLS: &str = "fn put(to: &mut u32, n: u32) gives(@(final!(to) === n)) { to = n; }
        fn add(to: &mut u32, n: u32) needs(@(n < 100)) gives(@(final!(to) === n + 1)) { to = n + 1; }
        fn copy(to: &mut u32, from: &u32) { to = from; }
        fn both(a: &mut u32, b: &mut u32) {}
        ";
        let check = |body: &str| check_example(&format!("{DECLS}{body}"));
        let grown = |n: u32| {
            check(&format!(
                "fn f() -> (r: u32) gives(@(r === {n})) {{ let mut n = 4u32; add(&mut n, n); n }}"
            ))
        };
        grown(5).unwrap();
        for wrong in [4, 6] {
            assert_eq!(grown(wrong).unwrap_err().rule, ElabHole);
        }
        for (body, rule) in [
            ("fn f(n: &mut u32) { copy(&mut n, &n); }", CheckApart),
            ("fn f(n: &mut u32) { both(&mut n, &mut n); }", CheckApart),
            (
                "fn f(mut n: u32) { let a = &mut n; put(&mut a, n); a = 1; }",
                CheckHold,
            ),
        ] {
            assert_eq!(check(body).unwrap_err().rule, rule, "{body}");
        }
    }

    #[test]
    fn a_call_cannot_borrow_what_another_argument_moves() {
        use c::error::Cause::{PartlyMoved, UnavailableMove};
        const DECLS: &str = "struct Token { n: u32 }
        struct Pair { a: Token, b: Token, n: u32 }
        fn lend(t: &mut Token, with: Token) {}
        fn show(t: &Token, with: Token) {}
        fn lend_pair(p: &mut Pair, with: Token) {}
        fn show_pair(p: &Pair, with: Token) {}
        ";
        let check = |body: &str| check_example(&format!("{DECLS}{body}"));
        check("fn f(mut p: Pair) { lend(&mut p.a, p.b); }").unwrap();
        for (body, cause) in [
            ("fn f(mut t: Token) { lend(&mut t, t); }", UnavailableMove),
            ("fn f(t: Token) { show(&t, t); }", UnavailableMove),
            ("fn f(mut p: Pair) { lend_pair(&mut p, p.a); }", PartlyMoved),
            ("fn f(p: Pair) { show_pair(&p, p.a); }", PartlyMoved),
        ] {
            assert_eq!(check(body).unwrap_err().cause, Some(cause), "{body}");
        }
    }

    #[test]
    fn a_borrowed_match_checks_access_even_without_pattern_bindings() {
        let src = "fn f(mut n: u32) -> u32 {
            let alias = &n;
            match &mut n { 7 => alias, _ => 0 }
        }";
        assert_eq!(
            check_example(src).unwrap_err().rule,
            c::error::Rule::CheckApart
        );
        check_example(&src.replace("&mut n", "&n")).unwrap();
        check_example(
            "fn f(n: &mut u32) -> u32 {
            match &mut n { 7 => { n = 42; n }, _ => 0 }
        }",
        )
        .unwrap();
    }

    #[test]
    fn logical_defaults_use_only_earlier_fields_and_honor_overrides() {
        check_example(r#"
trait Family {
    type Out: Logical;
    logic fn lift(a: Nat) -> Out;
    logic fn same(a: Out) -> @(a === a) { _ }
    logic fn law(n: Nat) -> @(Self::lift(n) === Self::lift(n)) { Self::same(Self::lift(n)) }
}
impl Family for u32 {
    type Out = bool;
    logic fn lift(a: Nat) -> bool { true }
}
impl Family for u64 {
    type Out = Nat;
    logic fn lift(a: Nat) -> Nat { a }
    logic fn same(a: Nat) -> @(a === a) { _ }
}
logic fn law(n: Nat) -> @(n === n) { <u64 as Family>::same(n) }
logic fn test(n: Nat) -> @(<u32 as Family>::lift(n) === <u32 as Family>::lift(n)) { <u32 as Family>::law(n) }
"#).unwrap();
    }

    #[test]
    fn logical_defaults_only_require_the_fields_used_by_a_proof_helper() {
        let good = r#"
trait Good {
    logic fn base(n: Nat) -> @(n === n);
    logic fn law(n: Nat) -> @(n === n) { helper<Self>(n) }
}
logic fn helper<T: ?Discard + Good>(n: Nat) -> @(n === n) {
    T::base(n)
}
"#;
        check_example(good).unwrap();
        let bad = good.replace("T::base(n)", "T::law(n)");
        assert!(rejected_proof(&bad).contains("helper"));
        let qualified = r#"
trait Bad { logic fn law(n:Nat)->@(n === n) { helper<Self>(n) } }
logic fn helper<T:?Discard + Bad>(n:Nat)->@(n === n) { <T as Bad>::law(n) }
"#;
        for suffix in [
            "",
            "struct S {} impl Bad for S { logic fn law(n:Nat)->@(n === n) { _ } }",
        ] {
            assert!(rejected_proof(&format!("{qualified} {suffix}")).contains("helper"));
        }
        let wrong = good.replace("law(n: Nat) -> @(n === n)", "law(n: Nat) -> @(n === 0)");
        assert!(check_example(&wrong).is_err());
    }

    fn rejected_proof(text: &str) -> String {
        let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(resolved.errors(), 0, "{}", resolved.render());
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let own = own_trees(&resolved, &checked).expect("typed trees");
        let st = &mut c::new_store();
        let env = Env::empty(64).source(&own).with(st, &own);
        let error = elaborate_program_with_origins(st, &env, &own).unwrap_err();
        let diagnostic = error.diagnostic.expect(&error.construct);
        assert_eq!(diagnostic.code, 312);
        diagnostic.help
    }

    #[test]
    fn logical_defaults_follow_helper_type_arguments() {
        // Same finite substitutions as the independent native reference. Concrete
        // S and abstract Self have equal models here; source identity must survive.
        for first in 0..4 {
            for second in 0..4 {
                let actual = |i| if first & (1 << i) != 0 { "Self" } else { "S" };
                let param = |i| if i == 0 { "A" } else { "B" };
                let source=format!("trait Good {{ logic fn law(n:Nat)->@(n === n) {{ relay<{},{}>(n) }} }}
                struct S {{}} impl Good for S {{ logic fn law(n:Nat)->@(n === n) {{ _ }} }}
                logic fn relay<A:?Discard+Good,B:?Discard+Good>(n:Nat)->@(n === n) {{ forward<{},{}>(n) }}
                logic fn forward<A:?Discard+Good,B:?Discard+Good>(n:Nat)->@(n === n) {{ B::law(n) }}",
                actual(0),actual(1),param(second%2),param(second/2));
                if first & (1 << (second / 2)) != 0 {
                    assert!(rejected_proof(&source).contains("relay, forward"));
                } else {
                    check_example(&source).unwrap();
                }
            }
        }
    }

    #[test]
    fn logical_defaults_can_use_later_acyclic_fields() {
        let source = r#"
trait Family {
    logic fn first(n: Nat) -> @(n === n) { Self::second(n) }
    logic fn second(n: Nat) -> @(n === n) { Self::base(n) }
    logic fn base(n: Nat) -> @(n === n);
}
struct S {}
impl Family for S {
    logic fn base(n: Nat) -> @(n === n) { _ }
}
logic fn law(n: Nat) -> @(n === n) { <S as Family>::first(n) }
"#;
        check_example(source).unwrap();
    }

    #[test]
    fn logical_defaults_are_checked_even_when_every_impl_overrides() {
        let src = r#"
trait Family {
    logic fn law(n: Nat) -> @(n === 0) { _ }
}
"#;
        rejected_proof(src);
        rejected_proof("trait Bad { logic fn law(n: Nat) -> @(n === n) { Self::law(n) } }");
        rejected_proof(
            r#"
trait Bad {
    logic fn first(n: Nat) -> @(n === n) { Self::second(n) }
    logic fn second(n: Nat) -> @(n === n) { Self::first(n) }
}
"#,
        );
        let overridden = r#"
trait Family {
    logic fn pred(n: Nat) -> Prop;
    logic fn law(n: Nat) -> @(Self::pred(n)) { _ }
}
impl Family for u32 {
    logic fn pred(n: Nat) -> Prop { n === n }
    logic fn law(n: Nat) -> @(Self::pred(n)) {
        prove!(unfold!(Self::pred(n)))
    }
}
"#;
        check_example(&overridden.replace("Self::pred(n)) { _ }", "Self::pred(n));")).unwrap();
        rejected_proof(overridden);
    }

    #[test]
    fn logical_defaults_in_generic_witnesses() {
        check_example(include_str!(
            "../tests/generic-implementation-defaults.prvb"
        ))
        .unwrap();
    }

    #[test]
    fn receiver_snapshot_is_distinct_from_the_model_in_a_default_law() {
        check_example(
            r#"
trait View {
    type Out: Logical;
    logic fn image(s: Snap<Self>) -> Out;
    logic fn stable(s: Snap<Self>) -> @(Self::image(s) === Self::image(s)) { _ }
}
impl View for u8 {
    type Out = Snap<Self>;
    logic fn image(s: Snap<Self>) -> Out { s }
}
fn inspect(x: u8) {
    prove(<u8 as View>::image(snap!(x)) === <u8 as View>::image(snap!(x)))
        by <u8 as View>::stable(snap!(x));
}
"#,
        )
        .unwrap();
    }

    #[test]
    fn loop_exits_keep_what_every_exit_knows() {
        // Owner decision 11 (M1-500): the facts shared by the
        // condition-false exit and every `break` are known after the loop,
        // so a lone condition-false exit exports the negated condition.
        check_example(include_str!("../tests/generic-while-conditions.prvb")).unwrap();
        check_example(
            "fn f(mut x: bool) { while x { loop { x = false; break; } } prove(x === false); }",
        )
        .unwrap();
        check_example("fn climb(n: u32) -> (r: u32) gives(@(r >= n)) { let mut i = 0u32; while i < n gives(@(i >= n)) { i += 1; } i }").unwrap();
        // A `break` that knows nothing about `x` keeps the negated
        // condition from the loop's exits; the claim the condition-false
        // exit refutes is not known either; a loop's facts end with the
        // block that holds it.
        for wrong in [
            "fn f(mut x: bool) { while x { break; } prove(x === false); }",
            "fn f(mut x: bool) { while x { loop { x = false; break; } } prove(x === true); }",
            "fn f(mut x: bool) { { while x { x = false; }; } prove(x === false); }",
        ] {
            assert!(check_example(wrong).is_err(), "{wrong}");
        }
    }

    /// The branches of a compound condition know what it came to
    /// (`logic.facts.flow`, `testkit/tests/source-runs/condition-*.prvb`),
    /// and nothing about which test decided it.
    #[test]
    fn a_branch_knows_no_more_than_its_condition_says() {
        for (right, wrong) in [
            ("if a || b { prove!(a || b); }", "if a || b { prove!(a); }"),
            ("if a || b { prove!(a || b); }", "if a || b { prove!(b); }"),
            (
                "if a && b { } else { prove!(!(a && b)); }",
                "if a && b { } else { prove!(!a); }",
            ),
            (
                "if !(a || b) { } else { prove!(a || b); }",
                "if !(a || b) { } else { prove!(a && b); }",
            ),
            (
                "if x > 3 || y > 3 { prove!(x > 3 || y > 3); }",
                "if x > 3 || y > 3 { prove!(x > 4 || y > 4); }",
            ),
            (
                "if a && b { return; } prove!(!(a && b));",
                "if a && b { return; } prove!(!a);",
            ),
            (
                "if a || b { return; } prove!(!a && !b);",
                "if a || b { } prove!(!a && !b);",
            ),
            // a place written since then is no longer the one tested
            (
                "let mut z = x; if z > 3 || y > 3 { prove!(z > 3 || y > 3); z = 0; }",
                "let mut z = x; if z > 3 || y > 3 { z = 0; prove!(z > 3 || y > 3); }",
            ),
            // so also of a value computed from places
            (
                "let mut z = x / 2; if z + 1 > 3 || y > 3 { prove!(z + 1 > 3 || y > 3); z = 0; }",
                "let mut z = x / 2; if z + 1 > 3 || y > 3 { z = 0; prove!(z + 1 > 3 || y > 3); }",
            ),
            (
                "if y > 3 && x % 4 == 1 { } else { prove!(!(y > 3 && x % 4 == 1)); }",
                "if y > 3 && x % 4 == 1 { } else { prove!(!(y > 3 && x % 4 == 2)); }",
            ),
            (
                "if h: x / 2 < 4 { let k: @(x / 2 < 4) = h; }",
                "if h: x / 2 < 4 { let k: @(x / 2 < 3) = h; }",
            ),
            // a name proves in the other branch that the condition is false
            (
                "if h: x < 4 { } else { let g = h; let k: @(!(x < 4)) = g; }",
                "if h: x < 4 { } else { let g = h; let k: @(x < 4) = g; }",
            ),
            (
                "let mut z = x; if h: z < 4 && a { } else { z = 0; let k: @(!(x < 4 && a)) = h; }",
                "let mut z = x; if h: z < 4 && a { } else { z = 0; let k: @(!(z < 4 && a)) = h; }",
            ),
            // a proof a branch or a test assigns goes on with the paths that
            // ran it, and one that writes what it reads assigns it again
            (
                "let mut z = 1u32; let mut h: @(z < 3) = _;
                 if a && b { z = 2; h = _; } let k: @(z < 3) = h;",
                "let mut z = 1u32; let mut h: @(z < 3) = _;
                 if a && b { z = 4; } let k: @(z < 3) = h;",
            ),
            (
                "let mut z = 1u32; let mut h: @(z < 3) = _;
                 if a && ({ z = 2; h = _; z }) > y { } let k: @(z < 3) = h;",
                "let mut z = 1u32; let mut h: @(z < 3) = _;
                 if a && ({ z = 4; z }) > y { } let k: @(z < 3) = h;",
            ),
        ] {
            let program = |body| format!("fn f(a: bool, b: bool, x: u32, y: u32) {{ {body} }}");
            check_example(&program(right)).expect(right);
            assert!(check_example(&program(wrong)).is_err(), "{wrong}");
        }
    }

    #[test]
    fn snapshot_of_bounded_integer_snapshot_is_identity() {
        check_example("logic fn capture(x: Snap<u8>) -> Snap<u8> { snap!(x) }").unwrap();
    }

    #[test]
    fn result_index_names_an_earlier_logical_result_in_expressions() {
        let source = r#"struct Packet<n: Nat> { value: u8 }
logic fn next(x: Nat) -> Nat { x }
fn pair() -> (a: Nat, b: Nat, p: Packet<{next(a)}>) {
    loop {}
}
fn receive() {
    let (first, second, packet) = pair();
}"#;
        for (text, index) in [
            (source.to_owned(), 0),
            (source.replace("next(a)", "next(b)"), 1),
        ] {
            let (mut st, p) = checked_example(&text).unwrap();
            let (_, sig) = p
                .fns
                .iter()
                .find(|(name, _)| name.ends_with("::pair"))
                .unwrap();
            // the logical results come first among the `gives`, and the
            // result's type names them (`core.check.logical-results`)
            assert_eq!(sig.results, 2);
            let c::FnResult::Owned {
                ty: c::Ty::Named { indices, .. },
            } = &sig.ret
            else {
                panic!()
            };
            let (_, args) = c::terms::mk::spine(&st, indices[0]);
            let named = c::terms::mk::var(&mut st, &sig.gives[index].0);
            assert_eq!(args[..], [named]);
        }
    }

    #[test]
    fn destructure_compound_result_index_with_captured_parameter() {
        checked_example(
            r#"struct Packet<n: Nat> { value: u8 }
logic fn amount(x: Nat, n: Nat) -> Nat { x + n }
fn pair(n: Nat) -> (a: Nat, b: u8, p: Packet<{amount(a, n)}>) {
    loop {}
}
fn receive(al: Nat) {
    let (first, second, packet) = pair(al);
}"#,
        )
        .unwrap();
    }

    #[test]
    fn inferred_sibling_index_of_borrowed_field() {
        let source = r#"struct Packet<T, n: Nat> { value: T }
struct Bag<T> { n: Nat, other: Nat, packet: Packet<T, n> }
fn access<T, n: Nat>(p: &Packet<T, n>) -> (v: &T) { &p.value }
fn inspect<T>(b: &Bag<T>) -> (v: &T) {
    let me = snap!(b);
    access<T, {me.n}>(&b.packet)
}"#;
        check_example(source).unwrap();
        assert!(check_example(&source.replace("me.n", "me.other")).is_err());
    }

    #[test]
    fn supply_a_logical_lambda_inside_a_runtime_function() {
        let source = r#"struct Packet { bits: u32, history: Nat -> Prop }
fn make(bits: u32) -> (out: Packet)
    gives(@(out.bits === bits), @((out.history)(42)))
{
    let history: Nat -> Prop = |n: Nat| n === 42;
    Packet { bits, history }
}"#;
        check_example(source).unwrap();
        assert!(check_example(&source.replace("n === 42", "n === 43")).is_err());
    }

    #[test]
    fn move_an_erased_function_and_restore_a_proof_field() {
        let source = include_str!("../tests/restore-ghost-field.prvb");
        check_example(source).unwrap();
        assert!(check_example(&source.replace("input.bits !== 0", "input.bits === 0")).is_err());
    }

    #[test]
    fn borrowed_field_infers_opaque_sibling_from_snapshot() {
        let source = r#"#[derive(Logical, Copy)]
struct Key { id: Nat }
struct Packet<T, n: Key> { value: T }
struct Bag<T> { n: Key, other: Key, packet: Packet<T, n> }
fn access<T, n: Key>(p: &Packet<T, n>, k: Key) -> (v: &T)
    needs(@(n === k)) { &p.value }
fn inspect<T>(b: &Bag<T>) -> (v: &T) {
    let me = snap!(b);
    access(&b.packet, me.n)
}"#;
        check_example(source).unwrap();
        assert!(check_example(&source.replace("me.n", "me.other")).is_err());
    }

    #[test]
    fn indexed_snapshot_result_and_literal_bind_the_same_length() {
        let source = r#"struct Packet<n: Nat> { size: Nat, counted: @(size === n) }
logic fn pack<n: Nat>(x: Nat, counted: @(x === n)) -> Snap<Packet<n>> {
    let size = x;
    Packet { size, counted }
}"#;
        check_example(source).unwrap();
        // The argument proof cannot be reused at an unrelated index.
        let bad = source
            .replace("pack<n: Nat>", "pack<n: Nat, m: Nat>")
            .replace("Snap<Packet<n>>", "Snap<Packet<m>>");
        rejected_proof(&bad);
    }

    #[test]
    fn snapshot_of_proof_keeps_its_proposition() {
        check_example("logic fn keep(p: Prop, h: Snap<Snap<@p>>) -> @p { h }").unwrap();
    }

    #[test]
    fn snapshot_of_final_value_uses_the_exit_snapshot() {
        check_example(
            r#"
fn replace(x: &mut u8, y: u8)
    gives(@(snap!(final!(x)) === snap!(y)), @(final!(x) === y)) { x = y; }
"#,
        )
        .unwrap();
    }

    #[test]
    fn receiver_snapshot_on_aggregates() {
        check_example(include_str!("../tests/aggregate-snapshot-witness.prvb")).unwrap();
    }

    #[test]
    fn logical_associated_outputs_follow_the_selected_witness() {
        check_example(
            r#"
trait Family {
    type Out: Logical;
    logic fn lift(a: Nat) -> Out;
}
impl Family for u32 {
    type Out = bool;
    logic fn lift(a: Nat) -> Self::Out { true }
}
impl Family for u64 {
    type Out = Nat;
    logic fn lift(a: Nat) -> Nat { a }
}
struct Wrap<T> { value: T }
impl<T: Family> Family for Wrap<T> {
    type Out = T::Out;
    logic fn lift(a: Nat) -> Self::Out { T::lift(a) }
}
logic fn convert<T: Family>(a: Nat) -> <T as Family>::Out { T::lift(a) }
logic fn flag(a: Nat) -> bool { convert<u32>(a) }
logic fn count(a: Nat) -> Nat { convert<u64>(a) }
logic fn nested(a: Nat) -> @(convert<Wrap<u32>>(a) === convert<Wrap<u32>>(a)) { _ }
"#,
        )
        .unwrap();
    }

    #[test]
    fn a_law_can_call_another_member_inside_a_predicate() {
        check_example(r#"
trait Test {
    logic fn project(n: Nat) -> Nat;
    logic fn pred(n: Nat) -> Prop;
    logic fn law(n: Nat, h: @(Self::pred(Self::project(n)))) -> @(Self::pred(Self::project(n)));
}
struct S {}
impl Test for S {
    logic fn project(n: Nat) -> Nat { n }
    logic fn pred(n: Nat) -> Prop { n === 7 }
    logic fn law(n: Nat, h: @(Self::pred(Self::project(n)))) -> @(Self::pred(Self::project(n))) { h }
}
"#).unwrap();
    }

    #[test]
    fn restated_equations_expose_the_body_only_at_concrete_calls() {
        let text = r#"
trait Test {
    logic fn pred(n: Nat) -> Prop;
    logic fn law(n: Nat) -> @(Self::pred(n) === Self::pred(n));
}
struct S {}
impl Test for S {
    logic fn pred(n: Nat) -> Prop { n === 7 }
    logic fn law(n: Nat) -> @(Self::pred(n) === unfold!(Self::pred(n))) {
        prove!(Self::pred(n) === unfold!(Self::pred(n)))
    }
}
"#;
        check_example(text).unwrap();
    }

    const RESTATED: &str = r#"
struct ResultValue { value: usize }
trait Test {
    logic fn pred(n: Nat) -> Prop;
    logic fn law(n: Nat, h: @(Self::pred(n))) -> @(Self::pred(n));
    fn read(&mut self) -> (n: ResultValue) gives(@(Self::pred(n.value)));
}
struct S {}
impl Test for S {
    logic fn pred(n: Nat) -> Prop { n === 7 }
    logic fn law(n: Nat, h: @(unfold!(Self::pred(n)))) -> @(unfold!(Self::pred(n))) { h }
    fn read(&mut self) -> (n: ResultValue) gives(@(unfold!(Self::pred(n.value)))) { ResultValue { value: 7 } }
}
 "#;

    #[test]
    fn pulling_a_method_schedules_its_contract_adapter_too() {
        use crate::from_typed::FactSearch;
        use proverb_work::{Priority, Requests, Schedule};
        let resolved =
            proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(RESTATED));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        let own = own_trees(&resolved, &checked).unwrap();
        let mut st = c::new_store();
        let env = Env::empty(64).source(&own).with(&mut st, &own);
        let (mut p, origins) = after_with_workers(
            &mut st,
            &env,
            &own,
            c::prelude(),
            1.into(),
            Some(&checked.sigs.identities),
            None,
        )
        .unwrap();
        let method = origins.iter().find(|o| o.contract.is_some()).unwrap();
        let origins = proverb_core::layered::LayeredVec::from(origins.clone());
        let requests = Requests::default();
        let _ticket = requests.request(method.identity.unwrap(), Priority::Blocking);
        let plan = c::check::BodySchedule {
            schedule: Schedule {
                threads: 1,
                requests: Some(&requests),
            },
            identity: &|name| FnOrigins::scheduled(&origins, name),
        };
        let mut control = p.clone();
        c::check::check_and_fill(&mut st, &mut control, &FactSearch, None, 1).unwrap();
        c::check::FillingSession::new(FactSearch, None)
            .check_and_fill(&mut st, &mut p, plan)
            .unwrap();
        assert_eq!(requests.dispatched(), 2);
        assert_eq!(p, control);
    }

    #[test]
    fn restated_contracts_transport_proofs_only_at_the_interface() {
        let text = RESTATED;
        check_example(text).unwrap();
        let written = text.replace("unfold!(Self::pred(n))", "n === 7");
        check_example(&written).unwrap();
        let different = written
            .replace("n === 7", "n === 8")
            .replace("Prop { n === 8 }", "Prop { n === 7 }");
        rejected_proof(&different);
    }

    #[test]
    fn restated_preconditions_use_the_equation_for_their_own_slot() {
        let src = r#"
trait Test {
    logic fn first(a: Nat) -> Prop;
    logic fn second(a: Nat) -> Prop;
    fn get(self, n: u32) -> u32 needs(@(Self::first(n)), @(Self::second(n)));
}
struct S {}
impl Test for S {
    logic fn first(a: Nat) -> Prop { a < 100 }
    logic fn second(a: Nat) -> Prop { a < 100 }
    fn get(self, n: u32) -> u32 needs(@(n < 100), @(n < 100)) { n }
}
"#;
        check_example(src).unwrap();
        assert!(check_example(&src.replace("n < 100", "n < 101")).is_err());
    }

    #[test]
    fn a_written_postcondition_is_checked_at_the_trait_arguments() {
        let text = r#"
trait Get {
    logic fn read(n: Nat, r: Nat) -> Prop;
    fn get(&self, n: u32) -> (r: u32) gives(@(Self::read(n, r)));
}
struct S {}
impl Get for S {
    logic fn read(n: Nat, r: Nat) -> Prop { r === n }
    fn get(&self, x: u32) -> (v: u32) gives(@(v === x)) { x }
}
"#;
        check_example(text).unwrap();
        assert!(check_example(&text.replace("v === x", "v === v")).is_err());
    }

    #[test]
    fn selecting_a_trait_member_does_not_open_its_body() {
        let source = "trait Value { logic fn value() -> Nat; }
            struct S {}
            impl Value for S { logic fn value() -> Nat { 7 } }";
        for (body, valid) in [
            ("_", false),
            ("prove!(S::value() === unfold!(S::value()))", true),
        ] {
            let text =
                format!("{source} impl S {{ logic fn law() -> @(S::value() === 7) {{ {body} }} }}");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(resolved.errors(), 0, "{}", resolved.render());
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).expect("typed trees");
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let result = elaborate_program_with_origins(st, &env, &own);
            if valid {
                let (p, _) = result.expect("explicit opening");
                crate::from_typed::fill_holes(st, &mut p.after(c::prelude())).unwrap();
            } else {
                let error = result.expect_err("implicit reduction");
                assert_eq!(error.diagnostic.expect("proof diagnostic").code, 312);
            }
        }
    }

    #[test]
    fn only_named_bodies_get_equations_and_only_written_sites_use_them() {
        use proverb_core::proof_kernel::unfold::equation_name;
        let source = "
            logic fn closed(n: Nat) -> Nat { n + 1 }
            logic fn p(n: Nat) -> Prop { n < 10 }
            logic fn open(n: Nat, h: @(p(n))) -> @(n < 10) {
                let k: @(unfold!(p(n))) = h;
                k
            }
        ";
        for extra in [
            "",
            "logic fn implicit(n: Nat, h: @(p(n))) -> @(n < 10) { h }",
        ] {
            let text = format!("{source}{extra}");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let own = own_trees(&resolved, &checked).expect("typed trees");
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).expect("elaboration");
            let closed = p
                .definitions
                .iter()
                .find(|d| d.name == "example::closed")
                .unwrap();
            assert!(closed.opaque_body);
            assert!(
                !p.definitions
                    .iter()
                    .any(|d| d.name == equation_name(&closed.name))
            );
            assert!(
                p.definitions
                    .iter()
                    .any(|d| d.name == equation_name("example::p"))
            );
            let mut program = p.after(c::prelude());
            let result = crate::from_typed::fill_holes(st, &mut program);
            if extra.is_empty() {
                result.unwrap();
            } else {
                assert_eq!(result.unwrap_err().decl, "example::implicit");
            }
        }
    }

    #[test]
    fn comparison_operands_live_until_the_last_link() {
        use crate::from_typed::FactSearch;
        let text = "
            fn inside(lo: u32, i: u32, n: u32) -> bool needs(@(i < 100)) {
                lo <= (i + 1 by linear) < n
            }
            fn id(x: u32) -> u32 { x }
            fn nested(a: u32, b: u32) -> bool { 0 <= id(a) < id(b) <= 100 }";
        let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(text));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
        let own = own_trees(&resolved, &checked).unwrap();
        let st = &mut c::new_store();
        let env = Env::empty(64).source(&own).with(st, &own);
        let (p, _) = elaborate_program_with_origins(st, &env, &own).unwrap();
        c::check::check_and_fill(st, &mut p.after(c::prelude()), &FactSearch, None, 1).unwrap();
    }

    #[test]
    fn compound_assignment_checks_its_procedure_separately_from_the_rhs() {
        use crate::from_typed::FactSearch;
        for (rhs, outer, valid) in [
            ("linear", "linear", true),
            ("compute", "linear", false),
            ("linear", "compute", false),
        ] {
            let text = format!(
                "fn bump(n: u32) -> u32 needs(@(n < 10)) {{
                let mut x = n;
                x += (n + 1 by {rhs}) by {outer};
                x
            }}"
            );
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).unwrap();
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).unwrap();
            let result =
                c::check::check_and_fill(st, &mut p.after(c::prelude()), &FactSearch, None, 1);
            assert_eq!(result.is_ok(), valid, "{text}: {result:?}");
        }
    }

    #[test]
    fn live_search_tracks_procedure_changes_on_the_same_obligation() {
        use crate::from_typed::FactSearch;
        let st = &mut c::new_store();
        let mut live = c::check::FillingSession::new(FactSearch, None);
        for (by, valid) in [
            ("", true),
            (" by linear", true),
            (" by compute", false),
            (" by linear", true),
        ] {
            let text = format!("fn add(x: u32) -> u32 needs(@(x < 10)) {{ x + 1{by} }}");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(checked.errors(), 0, "{text}: {}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).unwrap();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).unwrap();
            let mut candidate = p.after(c::prelude());
            let mut clean = candidate.clone();
            let fresh = c::check::check_and_fill(st, &mut clean, &FactSearch, None, 1);
            assert_eq!(fresh.is_ok(), valid, "{text}: {fresh:?}");
            let result = live.check_and_fill(st, &mut candidate, 2);
            assert_eq!(result.as_ref().err(), fresh.as_ref().err(), "{text}");
            assert_eq!(candidate, clean, "{text}");
        }
    }

    #[test]
    fn live_search_tracks_the_called_contract_across_source_edits() {
        use crate::from_typed::FactSearch;
        let st = &mut c::new_store();
        let mut live = c::check::FillingSession::new(FactSearch, None);
        let mut total = 0;
        // The caller stays byte-for-byte unchanged on the bad edit.
        for (i, (needs, arg, leaf)) in [
            (true, true, true),
            (true, true, false),
            (false, true, false),
            (true, true, false),
            (false, false, false),
        ]
        .into_iter()
        .enumerate()
        {
            let text = format!(
                "fn require(x: bool) needs(@(x === {needs})) {{}}
                 fn call() {{ require({arg}); }}
                 fn unrelated() -> bool {{ {leaf} }}"
            );
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let own = own_trees(&resolved, &checked).unwrap();
            let env = Env::empty(64).source(&own).with(st, &own);
            let (p, _) = elaborate_program_with_origins(st, &env, &own).unwrap();
            let mut p = p.after(c::prelude());
            let mut control = p.clone();
            let fresh = c::check::check_and_fill(st, &mut control, &FactSearch, None, 1);
            assert_eq!(fresh.is_err(), i == 2);
            if fresh.is_ok() {
                assert_ne!(control, p, "expected an actual proof hole");
            }
            let result = live.check_and_fill(st, &mut p, 2);
            assert_eq!(result.as_ref().err(), fresh.as_ref().err());
            assert_eq!(p, control);
            match i {
                0 => {
                    assert_eq!(result.unwrap(), 0);
                    total = p.bodies.len() + p.erased_fns.len();
                }
                1 => assert_eq!(result.unwrap(), total - 1),
                2 => assert_eq!(result.unwrap_err().rule, c::error::Rule::ElabHole),
                3 => assert_eq!(result.unwrap(), total),
                4 => {
                    assert_eq!(result.unwrap(), total - 2);
                    let delta = live.changes().unwrap();
                    assert!(!delta.declarations_reused);
                    assert_eq!(delta.previous_signatures.len(), 1);
                }
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn contract_proofs_keep_their_function_across_unrelated_declarations() {
        for (n, valid) in [(2, true), (0, false)] {
            let source = format!(
                "logic fn pred(n: Nat) -> Nat needs(@(1 <= n)) {{ n }}
                 fn before() {{}}
                 fn first() needs(@(unfold!(pred(1)) === 1)) {{}}
                 fn between() {{}}
                 fn second() needs(@(unfold!(pred({n})) === {n})) {{}}"
            );
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&source));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            assert_eq!(checked.errors(), 0, "{}", checked.render(&resolved));
            let own = own_trees(&resolved, &checked).unwrap();
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            let result = elaborate_program_with_origins(st, &env, &own);
            if valid {
                let (program, _) = result.unwrap();
                c::check::check_program(st, &program.after(c::prelude())).unwrap();
            } else {
                assert_eq!(result.unwrap_err().diagnostic.unwrap().code, 312);
            }
        }
    }

    #[test]
    fn an_unused_proof_binder_still_requires_evidence_at_an_opening() {
        for code in [
            "fn bad(x: u32) needs(@(unfold!(pred(x)) <= x)) {}",
            "fn bad() { prove!(unfold!(pred(0)) === 0); }",
        ] {
            let source = format!("logic fn pred(n: Nat) -> Nat needs(@(1 <= n)) {{ n }} {code}");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&source));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let own = own_trees(&resolved, &checked).unwrap();
            let st = &mut c::new_store();
            let env = Env::empty(64).source(&own).with(st, &own);
            match elaborate_program_with_origins(st, &env, &own) {
                Err(e) => assert_eq!(e.diagnostic.unwrap().code, 312),
                Ok((p, _)) => {
                    let mut p = p.after(c::prelude());
                    let err = crate::from_typed::fill_holes(st, &mut p).unwrap_err();
                    assert_eq!(err.rule, c::error::Rule::ElabHole);
                }
            }
        }
    }

    #[test]
    fn semantic_claim_rules_require_the_erased_holding_declaration() {
        let resolved =
            proverb_resolve::resolve(proverb_resolve::PackageSource::from_example("fn main() {}"));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        let mut decls = std_trees(&resolved, &checked, 1).unwrap();
        let mut st = c::new_store();
        let env = Env::of(&mut st, 64, &decls);
        for op in ["split", "join", "exchange"] {
            assert!(
                env.semantic_access
                    .contains(&format!("foundation::corp::Holding::{op}"))
            );
        }
        assert!(
            !env.semantic_access
                .contains("foundation::perm::Share::split")
        );
        // The memory primitive determines the family even when none
        // of the trait, associated type or record names are familiar.
        let mut take = decls
            .iter()
            .find(|d| d.path_of(d.path) == "foundation::corp::take_at")
            .unwrap()
            .clone();
        for path in &mut take.paths {
            *path = path
                .replace("::Corp", "::Registry")
                .replace("::Holding", "::Permit");
        }
        let proverb_typed::DeclKind::Fn(f) = &mut take.kind else {
            unreachable!()
        };
        for bound in &mut f.type_params[2].bounds {
            for (name, _) in &mut bound.bindings {
                *name = "Entry".into();
            }
        }
        let proverb_typed::DeclKind::Fn(f) = &take.kind else {
            unreachable!()
        };
        assert_eq!(
            Env::memory_dependency(&take, f),
            Some((
                "foundation::corp::Registry".into(),
                "Entry".into(),
                "foundation::corp::Permit".into()
            ))
        );
        let split = "foundation::corp::Holding::split";
        let d = decls
            .iter_mut()
            .find(|d| d.path_of(d.path) == split)
            .unwrap();
        let proverb_typed::DeclKind::Fn(f) = &mut d.kind else {
            unreachable!()
        };
        f.attrs.erase = false;
        f.attrs.erased = false;
        assert!(!Env::of(&mut st, 64, &decls).semantic_access.contains(split));
    }

    #[test]
    fn model_lookup_uses_the_type_namespace_in_either_order() {
        let resolved = proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(
            "fn value() -> u32 { 1u32 }",
        ));
        let checked = proverb_types::check_with_locals(&resolved, 1);
        let mut decls = std_trees(&resolved, &checked, 1).unwrap();
        let mut st = c::new_store();
        let baseline = Env::of(&mut st, 64, &decls);
        let (path, model) = baseline.own_models.iter().next().expect("std Ref model");
        // Exercise the typed boundary independently of the surface
        // syntax and the current order chosen by typed export.
        let mut function = own_trees(&resolved, &checked).unwrap().pop().unwrap();
        function.paths[function.path.0 as usize] = path.clone();
        decls.push(function);
        assert_eq!(
            Env::of(&mut st, 64, &decls).own_models.get(path),
            Some(model)
        );
        decls.rotate_right(1);
        assert_eq!(
            Env::of(&mut st, 64, &decls).own_models.get(path),
            Some(model)
        );
    }

    /// A library's view extended with a program's declarations is the view
    /// of both together.
    #[test]
    fn the_library_view_extended_is_the_whole_view() {
        let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../testkit/tests/source-runs/");
        for name in [
            "size-int-impls.prvb",
            "where-bound-call.prvb",
            "where-bounds.prvb",
            "member-models.prvb",
        ] {
            let text = std::fs::read_to_string(format!("{dir}{name}")).expect("the program reads");
            let resolved =
                proverb_resolve::resolve(proverb_resolve::PackageSource::from_example(&text));
            let checked = proverb_types::check_with_locals(&resolved, 1);
            let own = own_trees(&resolved, &checked).expect("typed trees");
            let std = std_trees(&resolved, &checked, 1).expect("typed trees");
            let all: Vec<_> = std.iter().chain(&own).cloned().collect();
            let st = &mut c::new_store();
            let library = Env::of(st, 64, &std);
            let extended = library.clone().with(st, &own);
            let (path, definition) = library.logic_fns.all().pop_first().expect("std logic");
            assert!(
                std::ptr::eq(definition, &extended.logic_fns[path]),
                "{name}: extending the environment copied a library definition"
            );
            assert!(
                extended == Env::of(st, 64, &all),
                "{name}: the extended view differs"
            );
        }
    }
}
