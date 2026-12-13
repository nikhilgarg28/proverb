//! Type checking of runtime code: what type each expression has, and
//! whether the program uses each value as its type allows.
//!
//! The input is what name resolution made. Signatures are read first, once,
//! and are then only read: no body's check depends on another's, so bodies
//! are checked in parallel. What this stage does and leaves to later
//! stages is written out in `TYPES.md`.

mod associated;
mod check;
pub mod codes;
mod coherence;
mod declaring;
mod defaults;
mod finite;
mod foreign;
mod founded;
pub mod identity;
pub mod items;
pub mod keys;
mod members;
mod projection;
mod queries;
pub mod record;
pub mod replay;
mod specs;
pub mod ty;
pub mod typed_out;

pub use check::{Body, BodyCall, BodyConstruction, BodyLocal, BodyOpened, Lending};
pub use declaring::{DeriveUse, Placed, Required, Run, fixed_runs, recorded_runs};
pub use items::{
    AdtKind, AdtSig, AssociatedSig, FnId, FnSig, Generic, GenericKind, ImplId, ImplSig, Mode, Sigs,
};
pub use queries::{
    class_evidence, class_evidence_in_body, implementation_dependencies, unsupported_supertrait,
};
pub use ty::{HIDDEN_COPY, HIDDEN_LINEAR, HIDDEN_LOGICAL, IntTy, Kind, List, Std, Ty, View};

use crate::ty::FastMap;
use items::Reader;
use proverb_resolve::{FileId, ItemId, Resolved, in_parallel};
use proverb_syntax::{Diagnostic, Source, Span};

/// What type checking found in one file.
#[derive(Default)]
pub struct FileTypes {
    /// the file's type errors, in the order of the text
    pub diags: Vec<Diagnostic>,
    /// each local of a checked body, with where it is declared and its
    /// type as found; kept only by `check_with_locals`
    pub locals: Vec<(Span, String, String)>,
}

pub struct Checked {
    /// one per file of the resolved world
    pub files: Vec<FileTypes>,
    /// the signatures every body was checked against
    pub sigs: Sigs,
    /// one per function of `sigs`: the types found in its body, if they
    /// were kept and it has a body that was checked
    pub bodies: Vec<Option<Body>>,
    /// one per function of `sigs`: for a function whose body is not checked
    /// as runtime code, the types found in its signature's logical code,
    /// if they were kept and it has any
    pub logical: Vec<Option<Body>>,
    /// one per implementation of `sigs`, one per associated type of it:
    /// the types found in the logical code of its value, if they were kept
    /// and it has any (`type Bound<p: Prop> = @p;`)
    pub associated: Vec<Vec<Option<Body>>>,
    /// for each struct whose field types hold logical code, the types found
    /// in it (`small: @(n < 100)`), if they were kept
    pub structs: FastMap<ItemId, Body>,
    /// Present for bodies checked with source artifact reuse.
    pub revisions: Vec<Option<replay::Revision>>,
    /// The identities stored results are filed under, when checked with
    /// source artifact reuse.
    pub identities: Option<std::sync::Arc<identity::Identities>>,
    /// What the stages after type checking key their results by, when
    /// checked with source artifact reuse (RFC 0056).
    pub incremental: Option<Incremental>,
    /// The uses of declaring macros (`#[derive(m)]`), when the package has
    /// any and was checked in the order of `macro.fn.tier`
    /// ([`check_declaring`]).
    pub declaring: Option<Declaring>,
}

/// A package with uses of declaring macros, checked in the order of
/// `macro.fn.tier`: the declaring closure first, then, once the uses have
/// run, the rest ([`finish_declaring`]).
pub struct Declaring {
    /// every `#[derive(m)]` of a macro, in the order of the items
    pub uses: Vec<DeriveUse>,
    /// the functions of the declaring closure: the declaring macros and
    /// every function they reach, by the order they were found
    pub closure: Vec<FnId>,
    /// whether the rest of the package is still to be checked
    pub pending: bool,
    /// what each use's run gave, once it has run
    pub runs: Vec<declaring::Run>,
    /// whether the types of locals are kept
    locals: bool,
    /// whether the standard library's bodies are checked
    std_bodies: bool,
    /// what the closure's checks found beyond its typed bodies, kept for
    /// the rest: they are not checked twice
    carried: FastMap<FnId, Carried>,
    /// what the checks of implementations' associated values and of
    /// structs reported: they do not wait on the uses, and are not done
    /// again
    other_diags: Vec<(FileId, Diagnostic)>,
    /// what was reused of the signatures (RFC 0056)
    signatures: replay::Reuse,
    signatures_differ: Vec<FileId>,
}

/// What a body's check found besides its typed bodies.
struct Carried {
    diags: Vec<(FileId, Diagnostic)>,
    locals: Vec<(Span, String, String)>,
    callees: Vec<(u32, FnId)>,
}

/// What the checks of associated values and of structs keep: the bodies
/// of [`Checked::associated`] and [`Checked::structs`].
type Others = (Vec<Vec<Option<Body>>>, FastMap<ItemId, Body>);

/// Which bodies one call of the checker checks (`macro.fn.tier`).
enum Phase {
    /// every body
    Whole,
    /// the declaring closure alone, where the package uses a declaring
    /// macro; every body where it does not
    Declaring,
    /// the rest, after the closure's check, with what the uses' runs
    /// generate
    Rest(Box<Checked>, Vec<declaring::Run>),
}

/// The revisions of this build and, for each function, the keys its typed
/// body's stored entry recorded.
pub struct Incremental {
    revisions: replay::Revisions,
    layouts: replay::Revision,
    impl_equalities: bool,
    body_keys: Vec<Option<Vec<keys::Key>>>,
    /// each function's content hash, where its body was checked
    contents: Vec<Option<replay::Revision>>,
}

impl Checked {
    /// The current revisions of recorded dependencies, for a later stage
    /// (RFC 0056); none without source artifact reuse.
    pub fn current<'a>(&'a self, resolved: &'a Resolved) -> Option<keys::Current<'a>> {
        let incremental = self.incremental.as_ref()?;
        Some(keys::Current::new(
            resolved,
            &incremental.revisions,
            &self.sigs,
            incremental.layouts,
            incremental.impl_equalities,
        ))
    }

    /// The content hash of function `id`'s text, if its body was checked
    /// with source artifact reuse.
    pub fn content(&self, id: FnId) -> Option<replay::Revision> {
        *self.incremental.as_ref()?.contents.get(id.0 as usize)?
    }

    /// The keys function `id`'s typed body was stored under, if it was.
    pub fn body_keys(&self, id: FnId) -> Option<&[keys::Key]> {
        self.incremental
            .as_ref()?
            .body_keys
            .get(id.0 as usize)?
            .as_deref()
    }
}

/// Check the bodies of every function of the packages on `threads` threads
/// (0: as many as the machine has).
pub fn check(resolved: &Resolved, threads: usize) -> Checked {
    run(
        resolved,
        threads,
        false,
        proverb_target::Target::host(),
        None,
        true,
        None,
        Phase::Whole,
    )
    .0
}

/// `check`, keeping the type found for each expression and local: for
/// `Checked::dump` and for elaboration.
pub fn check_with_locals(resolved: &Resolved, threads: usize) -> Checked {
    run(
        resolved,
        threads,
        true,
        proverb_target::Target::host(),
        None,
        true,
        None,
        Phase::Whole,
    )
    .0
}

/// Check with explicit target assumptions; the result retains them for elaboration.
pub fn check_for_target(
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
) -> Checked {
    run(
        resolved,
        threads,
        locals,
        target,
        None,
        true,
        None,
        Phase::Whole,
    )
    .0
}

/// `check_for_target`, leaving the bodies of the standard library's
/// functions, implementations and structs unchecked when it is loaded beside
/// other packages: their signatures are read as usual, and no body's check
/// depends on another's, so what is found in the other packages is the
/// same. For callers that read nothing of the standard library's bodies.
pub fn check_beside_checked_std(
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
) -> Checked {
    run(
        resolved,
        threads,
        locals,
        target,
        None,
        false,
        None,
        Phase::Whole,
    )
    .0
}

/// `check_for_target` in the order of `macro.fn.tier` (RFC 0016): where
/// the package uses a declaring macro (`#[derive(m)]`), only the
/// signatures and the declaring closure's bodies are checked, and
/// `declaring` lists the uses, for them to run before
/// [`finish_declaring`] checks the rest. Without such a use it is
/// `check_for_target`.
pub fn check_declaring(
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
    prefix: Option<&TypesPrefix>,
) -> Checked {
    run(
        resolved,
        threads,
        locals,
        target,
        None,
        true,
        prefix,
        Phase::Declaring,
    )
    .0
}

/// [`check_declaring`] with source artifact reuse, as [`check_with_cache`].
pub fn check_declaring_with_cache(
    resolved: &Resolved,
    threads: usize,
    target: proverb_target::Target,
    cache: &dyn replay::SourceCache,
    verify: bool,
    prefix: Option<&TypesPrefix>,
) -> (Checked, SourceReuse) {
    run(
        resolved,
        threads,
        true,
        target,
        Some((cache, verify)),
        true,
        prefix,
        Phase::Declaring,
    )
}

/// The rest of a package [`check_declaring`] checked the declaring closure
/// of: every other body, against the same signatures. The closure's bodies
/// are not checked again. A `checked` with no pending rest is given back.
pub fn finish_declaring(
    resolved: &Resolved,
    checked: Checked,
    runs: Vec<declaring::Run>,
    threads: usize,
    cache: Option<(&dyn replay::SourceCache, bool)>,
    prefix: Option<&TypesPrefix>,
) -> (Checked, SourceReuse) {
    if !checked.declaring.as_ref().is_some_and(|d| d.pending) {
        return (checked, SourceReuse::default());
    }
    let target = checked.sigs.target;
    let locals = checked.declaring.as_ref().is_some_and(|d| d.locals);
    let std_bodies = checked.declaring.as_ref().is_some_and(|d| d.std_bodies);
    run(
        resolved,
        threads,
        locals,
        target,
        cache,
        std_bodies,
        prefix,
        Phase::Rest(Box::new(checked), runs),
    )
}

/// [`check_declaring`] and then [`finish_declaring`], with the runs of the
/// uses recorded rather than run: `runs` reads them off the uses the first
/// phase found. For the tests of the checker and the comparison with the
/// reference, which run no macro code.
pub fn check_with_runs(
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
    std_bodies: bool,
    runs: impl FnOnce(&Checked) -> Vec<declaring::Run>,
) -> Checked {
    let checked = run(
        resolved,
        threads,
        locals,
        target,
        None,
        std_bodies,
        None,
        Phase::Declaring,
    )
    .0;
    let runs = runs(&checked);
    finish_declaring(resolved, checked, runs, threads, None, None).0
}

/// What type checking finds of the standard library alone, to start each
/// program from: its declarations' identities and merged signatures. The
/// library is loaded first, so they are a prefix of every program's.
pub struct TypesPrefix {
    identities: identity::Identities,
    merged: items::Merged,
    /// what the reporting passes over every declaration find of the
    /// library (`reports`)
    reports: Vec<(FileId, Diagnostic)>,
}

impl TypesPrefix {
    pub fn new(std: &proverb_resolve::StdPrefix, threads: usize) -> TypesPrefix {
        let resolved = std.resolved();
        let identities = identity::Identities::new(&resolved.world);
        let mut sigs = items::collect(resolved, threads);
        sigs.target = std.target();
        sigs.identities = std::sync::Arc::new(identities.clone());
        let reader = Reader::new(resolved);
        derive(&reader, &mut sigs);
        let foreign = foreign::Values::new(&sigs);
        let reports = reports(&reader, &sigs, &foreign);
        TypesPrefix {
            identities,
            merged: items::Merged::done(sigs, resolved),
            reports,
        }
    }
}

/// `check_beside_checked_std` for a program resolved after `std`'s prefix
/// (`proverb_resolve::resolve_beside`): the library's identities and
/// signatures are not found again.
pub fn check_beside_prefix(
    prefix: &TypesPrefix,
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
) -> Checked {
    run(
        resolved,
        threads,
        locals,
        target,
        None,
        false,
        Some(prefix),
        Phase::Whole,
    )
    .0
}

/// `check_for_target` for a program resolved after `std`'s prefix: the
/// library's bodies are checked too, for the stages that lower some of
/// them from source; its identities and signatures are not found again.
pub fn check_with_prefix(
    prefix: &TypesPrefix,
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
) -> Checked {
    run(
        resolved,
        threads,
        locals,
        target,
        None,
        true,
        Some(prefix),
        Phase::Whole,
    )
    .0
}

/// Reuse clean declaration shards and body checks. Diagnostics are always
/// computed for dirty items using their current source locations. With a
/// `prefix`, the program was resolved after it, and the library's
/// signatures are not collected again.
pub fn check_with_cache(
    resolved: &Resolved,
    threads: usize,
    target: proverb_target::Target,
    cache: &dyn replay::SourceCache,
    verify: bool,
    prefix: Option<&TypesPrefix>,
) -> (Checked, SourceReuse) {
    run(
        resolved,
        threads,
        true,
        target,
        Some((cache, verify)),
        true,
        prefix,
        Phase::Whole,
    )
}

#[derive(Default)]
pub struct SourceReuse {
    pub signatures: replay::Reuse,
    pub bodies: replay::Reuse,
    /// With verification (`--verify-incremental`, RFC 0056): each function
    /// whose reused body differs from the one computed afresh.
    pub differs: Vec<FnId>,
    /// With verification: each file whose reused signatures differ from
    /// those collected afresh.
    pub signatures_differ: Vec<FileId>,
}

#[allow(clippy::too_many_arguments)]
fn run(
    resolved: &Resolved,
    threads: usize,
    locals: bool,
    target: proverb_target::Target,
    cache: Option<(&dyn replay::SourceCache, bool)>,
    std_bodies: bool,
    prefix: Option<&TypesPrefix>,
    phase: Phase,
) -> (Checked, SourceReuse) {
    // whether a body is left unchecked: one of the standard library's,
    // when the caller reads none of them
    let skipped = |file: FileId| !std_bodies && resolved.world.beside_std(file);
    let verify = cache.is_some_and(|(_, verify)| verify);
    let cache = cache.map(|(cache, _)| cache);
    // every declaration's identity: what stored results are filed under
    // and what keeps the names of nested functions and implementations
    // apart (RFC 0056)
    let first = matches!(phase, Phase::Declaring);
    // the closure's check, when this is the rest's: its signatures are
    // this check's, and its bodies are not checked again
    let (earlier, mut declared, runs) = match phase {
        Phase::Rest(mut checked, runs) => {
            let declared = checked.declaring.take();
            (Some(*checked), declared, runs)
        }
        _ => (None, None, Vec::new()),
    };
    // the closure's typed bodies, by function, when this is the rest's
    let mut earlier_bodies: Vec<(Option<Body>, Option<Body>)> = Vec::new();
    // and the checks the closure's did of associated values and structs
    let mut earlier_others: Option<Others> = None;
    let (identities, table, mut sigs, signatures, signatures_differ) = match earlier {
        Some(earlier) => {
            let declared = declared.as_mut().expect("a rest has a closure checked");
            earlier_bodies = earlier.bodies.into_iter().zip(earlier.logical).collect();
            earlier_others = Some((earlier.associated, earlier.structs));
            let identities = earlier.sigs.identities.clone();
            let table = earlier.incremental.map(|i| i.revisions);
            (
                identities,
                table,
                earlier.sigs,
                std::mem::take(&mut declared.signatures),
                std::mem::take(&mut declared.signatures_differ),
            )
        }
        None => {
            let identities = std::sync::Arc::new(match prefix {
                Some(p) => {
                    let mut identities = p.identities.clone();
                    identities.extend(&resolved.world);
                    identities
                }
                None => identity::Identities::new(&resolved.world),
            });
            let table = cache.map(|_| replay::Revisions::new(resolved, target, identities.clone()));
            let (mut sigs, signatures, signatures_differ) = items::collect_with_cache(
                resolved,
                threads,
                cache.zip(table.as_ref()),
                verify,
                prefix.map(|p| &p.merged),
            );
            sigs.target = target;
            sigs.identities = identities.clone();
            let reader = Reader::new(resolved);
            derive(&reader, &mut sigs);
            let (uses, rejected) = declaring::uses(&reader, &sigs);
            sigs.diags.extend(rejected);
            if first && !uses.is_empty() {
                declared = Some(Declaring {
                    uses,
                    closure: Vec::new(),
                    pending: true,
                    locals,
                    std_bodies,
                    runs: Vec::new(),
                    carried: FastMap::default(),
                    other_diags: Vec::new(),
                    signatures: replay::Reuse::default(),
                    signatures_differ: Vec::new(),
                });
            }
            (identities, table, sigs, signatures, signatures_differ)
        }
    };
    let incremental = cache.zip(table.as_ref());
    let reader = Reader::new(resolved);
    // what the uses of declaring macros generate, entered beside what is
    // written (`macro.fn.tier`, step 4)
    if let Some(declared) = &declared
        && !runs.is_empty()
    {
        let reported = declaring::inject(&reader, &mut sigs, &declared.uses, &runs);
        sigs.diags.extend(reported);
        // what the runs required of the subjects' fields, against the
        // implementations written and generated (`macro.require`)
        let body = |f: FnId| {
            earlier_bodies
                .get(f.0 as usize)
                .and_then(|(b, _)| b.as_ref())
        };
        let unmet = declaring::requirements(&reader, &sigs, &declared.uses, &runs, &body);
        sigs.diags.extend(unmet);
    }
    if let Some(declared) = &mut declared {
        declared.runs = runs;
    }
    // where the package uses declaring macros, the closure is checked
    // first, alone, and the rest after the uses ran (`macro.fn.tier`)
    let closure_phase = first && declared.is_some();
    let foreign = foreign::Values::new(&sigs);
    let reference = |name| {
        sigs.adts.iter().find_map(|(&id, declaration)| {
            if resolved.world.is_std_item(id, "lifetime", name) {
                declaration
                    .generics
                    .first()?
                    .opaque_index
                    .map(|key| (id, key))
            } else {
                None
            }
        })
    };
    let cx = check::Cx {
        foreign: &foreign,
        reader,
        sigs: &sigs,
        shared_reference: reference("Ref"),
        mutable_reference: reference("RefMut"),
        locals,
        impl_equalities: sigs.impls.iter().any(|i| !i.equalities.is_empty()),
    };
    let lookup = incremental.map(|_| replay::Lookup::new(&sigs));
    let layouts = keys::layouts(&identities, &resolved.world, &foreign);
    let current = incremental.map(|(_, revisions)| {
        keys::Current::new(resolved, revisions, &sigs, layouts, cx.impl_equalities)
    });
    // the closure's checks: found now, the first time, or kept from it
    let mut given: Vec<std::sync::Mutex<Option<check::FnResult>>> =
        (0..sigs.fns.len()).map(|_| Default::default()).collect();
    let mut in_closure = vec![false; sigs.fns.len()];
    if let Some(declared) = &mut declared {
        if closure_phase {
            let (closure, found) = declaring::closure(&cx, &declared.uses, threads);
            declared.closure = closure;
            for (id, r) in found {
                *given[id.0 as usize]
                    .get_mut()
                    .unwrap_or_else(|p| p.into_inner()) = Some(r);
            }
        } else {
            for &id in &declared.closure {
                let i = id.0 as usize;
                let (body, logical) = std::mem::take(&mut earlier_bodies[i]);
                let carried = declared.carried.remove(&id);
                let (diags, locals, callees) = carried
                    .map(|c| (c.diags, c.locals, c.callees))
                    .unwrap_or_default();
                *given[i].get_mut().unwrap_or_else(|p| p.into_inner()) = Some(check::FnResult {
                    diags,
                    locals,
                    body,
                    logical,
                    callees,
                    hidden: None,
                });
            }
        }
        for &id in &declared.closure {
            in_closure[id.0 as usize] = true;
        }
    }
    let results = in_parallel(sigs.fns.len(), threads, |i| {
        // the keys of the stored entry this body was reused from or added
        // as, for the stages after it (RFC 0056)
        let mut used: Option<Vec<keys::Key>> = None;
        let mut text: Option<replay::Revision> = None;
        let mut body = || {
            let id = FnId(i as u32);
            if let Some(found) = given[i].lock().unwrap_or_else(|p| p.into_inner()).take() {
                return (found, None);
            }
            // the first check of a package with declaring macros checks
            // the closure alone; a generated method's body is its
            // template's, checked with the macro
            if (closure_phase && !in_closure[i]) || sigs.fns[i].generated.is_some() {
                return (check::FnResult::default(), None);
            }
            if skipped(sigs.fns[i].file) {
                // what a `Some` result hides is part of what a caller sees
                // of the function (`gen.some.result`), found from its body
                if sigs.fns[i].opaques.is_empty() {
                    return (check::FnResult::default(), None);
                }
                let hidden = check::check_fn(&cx, id).hidden;
                return (
                    check::FnResult {
                        hidden,
                        ..Default::default()
                    },
                    None,
                );
            }
            let Some((cache, revisions)) = incremental else {
                return (check::check_fn(&cx, id), None);
            };
            let signature = &sigs.fns[i];
            let file = resolved.world.file(signature.file);
            let decl = file.parsed.tree.node(signature.node);
            if decl.child(proverb_syntax::Kind::Block).is_none() {
                return (check::check_fn(&cx, id), None);
            }
            let content = revisions.content(resolved, signature.file, decl);
            text = Some(content);
            // the key of the stages still keyed by numbering
            // what the stages after this one find the body by
            let key = content;
            if signature.logic {
                // checked each build, but what it read keys its proofs
                let (body, deps) = record::scoped(|| {
                    record::record(record::Dep::Std);
                    check::check_fn(&cx, id)
                });
                used = current
                    .as_ref()
                    .and_then(|current| current.keys(&deps, signature.file, decl));
                return (body, Some((key, Outcome::Logical)));
            }
            let archive = revisions.identities.file(signature.file);
            let (Some(slot), Some(current)) = (
                revisions.identities.of(signature.file, signature.node),
                current.as_ref(),
            ) else {
                return (check::check_fn(&cx, id), None);
            };
            // RFC 0056: the dependency lists stored for this text, then the
            // entry of the list whose revisions are those of this build
            let mut lists: Vec<Vec<keys::Key>> = cache
                .read("typed-body", archive, slot, replay::lists_at(content))
                .and_then(|wire| postcard::from_bytes(&wire).ok())
                .unwrap_or_default();
            for list in &lists {
                let Some(revision) = current.list(list) else {
                    continue;
                };
                if let Some(wire) = cache.read(
                    "typed-body",
                    archive,
                    slot,
                    replay::entry_at(content, revision),
                ) && let Some(lookup) = &lookup
                    && let Some(body) = replay::decode_body(
                        &sigs,
                        &resolved.world,
                        &revisions.identities,
                        lookup,
                        signature.file,
                        decl,
                        &wire,
                    )
                {
                    if verify {
                        // the same bytes as a fresh check, or a reported difference
                        let fresh = check::check_fn(&cx, id);
                        let same = replay::encode_body(
                            &sigs,
                            &resolved.world,
                            &revisions.identities,
                            decl,
                            &fresh,
                        )
                        .is_some_and(|fresh| {
                            replay::encode_body(
                                &sigs,
                                &resolved.world,
                                &revisions.identities,
                                decl,
                                &body,
                            )
                            .is_some_and(|reused| reused == fresh)
                        });
                        if !same {
                            return (fresh, Some((key, Outcome::Differs)));
                        }
                    }
                    // a signature's logical code alone is not counted
                    used = Some(list.clone());
                    let status = body.body.is_some().then_some((key, Outcome::Reused));
                    return (body, status);
                }
            }
            // what the check consults, by identity, is stored with the result
            let (body, deps) = record::scoped(|| {
                // every body reads the standard library
                record::record(record::Dep::Std);
                check::check_fn(&cx, id)
            });
            if deps.contains(&record::Dep::Whole) {
                WHOLE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
            let counted = body.body.is_some() || !body.diags.is_empty();
            if let Some(keys) = current.keys(&deps, signature.file, decl)
                && let Some(wire) =
                    replay::encode_body(&sigs, &resolved.world, &revisions.identities, decl, &body)
                && let Some(revision) = current.list(&keys)
            {
                if !lists.contains(&keys) {
                    lists.push(keys);
                    if let Ok(bytes) = postcard::to_allocvec(&lists) {
                        cache.write(
                            "typed-body",
                            archive,
                            slot,
                            replay::lists_at(content),
                            bytes,
                        );
                    }
                }
                let at = replay::entry_at(content, revision);
                cache.write("typed-body", archive, slot, at, wire);
                used = lists.last().cloned();
            }
            (body, counted.then_some((key, Outcome::Computed)))
        };
        let (result, status) = body();
        (result, status, used, text)
    });
    // the rest's associated values and structs were checked with the
    // closure: they do not wait on the uses
    let rest = earlier_others.is_some();
    let associated_results = in_parallel(sigs.impls.len(), threads, |i| {
        if rest || skipped(sigs.impls[i].file) {
            return (0..sigs.impls[i].associated.len())
                .map(|_| check::FnResult::default())
                .collect();
        }
        (0..sigs.impls[i].associated.len())
            .map(|k| check::check_associated(&cx, ImplId(i as u32), k))
            .collect::<Vec<_>>()
    });
    let mut struct_items: Vec<ItemId> = sigs.adts.keys().copied().collect();
    struct_items.sort_by_key(|id| id.0);
    let struct_results = in_parallel(struct_items.len(), threads, |i| {
        if rest || skipped(sigs.adts[&struct_items[i]].file) {
            return check::FnResult::default();
        }
        check::check_struct(&cx, struct_items[i])
    });
    let mut files: Vec<FileTypes> = resolved
        .world
        .files
        .iter()
        .map(|_| FileTypes::default())
        .collect();
    for (file, d) in &sigs.diags {
        files[file.0 as usize].diags.push(d.clone());
    }
    // the prefix's, found once; the passes over every declaration wait
    // on the declarations the uses of declaring macros add
    let found = prefix.map_or(&[][..], |p| &p.reports);
    if !closure_phase {
        for (file, d) in reports(&cx.reader, &sigs, &foreign)
            .into_iter()
            .chain(found.iter().cloned())
        {
            files[file.0 as usize].diags.push(d);
        }
    }
    let mut bodies = Vec::with_capacity(results.len());
    let mut logical = Vec::with_capacity(results.len());
    let mut callees = Vec::with_capacity(results.len());
    let mut body_reuse = replay::Reuse::default();
    let mut revisions = if incremental.is_some() {
        Vec::with_capacity(results.len())
    } else {
        vec![]
    };
    let mut differs = Vec::new();
    let mut hidden = Vec::new();
    let mut body_keys = Vec::with_capacity(results.len());
    let mut contents = Vec::with_capacity(results.len());
    for (i, (f, (r, status, used, text))) in sigs.fns.iter().zip(results).enumerate() {
        body_keys.push(used);
        contents.push(text);
        match status {
            Some((_, Outcome::Reused)) => body_reuse.record(true),
            Some((_, Outcome::Computed)) => body_reuse.record(false),
            Some((_, Outcome::Differs)) => {
                body_reuse.record(true);
                differs.push(FnId(i as u32));
            }
            _ => {}
        }
        if incremental.is_some() {
            revisions.push(status.map(|(key, _)| key));
        }
        // what the rest is given of the closure's check
        if closure_phase
            && in_closure[i]
            && let Some(declared) = &mut declared
        {
            declared.carried.insert(
                FnId(i as u32),
                Carried {
                    diags: r.diags.clone(),
                    locals: r.locals.clone(),
                    callees: r.callees.clone(),
                },
            );
        }
        for (file, d) in r.diags {
            files[file.0 as usize].diags.push(d);
        }
        files[f.file.0 as usize].locals.extend(r.locals);
        if let Some(h) = r.hidden {
            hidden.push((FnId(i as u32), h));
        }
        bodies.push(r.body);
        logical.push(r.logical);
        callees.push(r.callees);
    }
    // what the checks of associated values and structs report
    let mut associated_diags: Vec<(FileId, Diagnostic)> = Vec::new();
    let mut associated = Vec::with_capacity(associated_results.len());
    for results in associated_results {
        let mut bodies = Vec::with_capacity(results.len());
        for r in results {
            for (file, d) in r.diags {
                associated_diags.push((file, d.clone()));
                files[file.0 as usize].diags.push(d);
            }
            bodies.push(r.logical);
        }
        associated.push(bodies);
    }
    let mut structs = FastMap::default();
    for (item, r) in struct_items.iter().zip(struct_results) {
        for (file, d) in r.diags {
            associated_diags.push((file, d.clone()));
            files[file.0 as usize].diags.push(d);
        }
        if let Some(body) = r.logical {
            structs.insert(*item, body);
        }
    }
    if let Some(declared) = &mut declared {
        if closure_phase {
            // what these checks reported, for the rest to report again
            declared.other_diags = associated_diags.clone();
        } else if let Some((kept_associated, kept_structs)) = earlier_others {
            associated = kept_associated;
            // a generated implementation has no associated values yet
            associated.resize_with(sigs.impls.len(), Vec::new);
            structs = kept_structs;
            for (file, d) in std::mem::take(&mut declared.other_diags) {
                files[file.0 as usize].diags.push(d);
            }
        }
    }
    // which imports a body uses is known once every body is checked
    if !closure_phase {
        for (file, d) in unused_trait_imports(resolved, &sigs, &callees) {
            files[file.0 as usize].diags.push(d);
        }
    }
    if let Some(declared) = &mut declared {
        declared.pending = closure_phase;
        if closure_phase {
            declared.signatures = signatures;
            declared.signatures_differ = signatures_differ.clone();
        }
    }
    for f in &mut files {
        f.diags.sort_by_key(|d| d.primary.span.start);
        // a declaration's error is found at each use that expands it
        f.diags.dedup();
        f.locals.sort_by_key(|(s, _, _)| s.start);
    }
    let impl_equalities = cx.impl_equalities;
    drop(current);
    drop(lookup);
    drop(foreign);
    // the hidden types of `Some` results, in the declarations' types, and
    // the results that hold their own (`gen.some.result`)
    for (f, h) in hidden {
        let mut memo = FastMap::default();
        let types = h
            .types
            .iter()
            .map(|&t| ty::import_type(&mut sigs.interner, h.view(), t, &mut memo))
            .collect();
        sigs.hidden.insert(f, types);
    }
    // such a result's type has no end, so later stages do not see it
    for (f, file, d) in check::own_results(&sigs) {
        sigs.hidden.remove(&f);
        let diags = &mut files[file.0 as usize].diags;
        diags.push(d);
        diags.sort_by_key(|d| d.primary.span.start);
    }
    (
        Checked {
            files,
            sigs,
            bodies,
            logical,
            associated,
            structs,
            revisions,
            identities: table.as_ref().map(|table| table.identities.clone()),
            incremental: table.map(|revisions| Incremental {
                revisions,
                layouts,
                impl_equalities,
                body_keys,
                contents,
            }),
            declaring: declared,
        },
        SourceReuse {
            signatures,
            bodies: body_reuse,
            differs,
            signatures_differ,
        },
    )
}

/// Bodies computed afresh whose check read a whole table (RFC 0056 step 2:
/// these are the reads still to narrow).
static WHOLE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// How many bodies computed so far read a whole table.
pub fn whole_reads() -> usize {
    if std::env::var_os("PROVERB_WIDE_READS").is_some() {
        for (at, n) in record::wide_reads().iter().take(40) {
            eprintln!("{n:8} {at}");
        }
    }
    WHOLE.load(std::sync::atomic::Ordering::Relaxed)
}

/// What became of a body under source artifact reuse.
#[derive(Clone, Copy)]
enum Outcome {
    /// a logical function's body: checked, never stored
    Logical,
    Reused,
    Computed,
    /// reused, and found different from a fresh check, which is kept
    Differs,
}

/// The trait imports that neither a name nor a method call used (RFC 0050
/// U1): resolution left them here, since only the checked calls show
/// which methods went through which trait.
fn unused_trait_imports(
    resolved: &Resolved,
    sigs: &items::Sigs,
    callees: &[Vec<(u32, FnId)>],
) -> Vec<(FileId, Diagnostic)> {
    if resolved.trait_imports.is_empty() {
        return Vec::new();
    }
    let world = &resolved.world;
    // each call of a trait's member, or of a member of its implementation:
    // the trait, and the call's file and place
    let mut through = Vec::new();
    for (sig, calls) in sigs.fns.iter().zip(callees) {
        let tree = &world.file(sig.file).parsed.tree;
        for &(node, function) in calls {
            let callee = &sigs.fns[function.0 as usize];
            let trait_id = callee.trait_owner.or_else(|| {
                let owner = &sigs.impls[callee.owner?.0 as usize];
                match owner.interface {
                    Some((proverb_resolve::Def::Item(id), _)) => Some(id),
                    _ => None,
                }
            });
            if let Some(trait_id) = trait_id {
                through.push((trait_id, sig.file, tree.node(node).span()));
            }
        }
    }
    let module = |file: FileId| world.file(file).module;
    resolved
        .trait_imports
        .iter()
        .filter(|import| {
            !through.iter().any(|&(trait_id, file, at)| {
                trait_id == import.trait_id
                    && match import.within {
                        Some(block) => {
                            file == import.file && block.start <= at.start && at.end <= block.end
                        }
                        None => module(file) == module(import.file),
                    }
            })
        })
        .map(|import| (import.file, import.warning.clone()))
        .collect()
}

impl Checked {
    /// Every error, as text, in the order of the files.
    pub fn render(&self, resolved: &Resolved) -> String {
        let mut out = String::new();
        for (types, file) in self.files.iter().zip(&resolved.world.files) {
            let source = Source::new(&file.path, &file.text);
            for d in &types.diags {
                out.push_str(&proverb_syntax::render_text(&source, d));
                out.push('\n');
            }
        }
        out
    }

    /// The errors: diagnostics that reject the program.
    pub fn errors(&self) -> usize {
        self.files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .count()
    }

    /// The warnings, which reject nothing.
    pub fn warnings(&self) -> usize {
        self.files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| d.is_warning())
            .count()
    }

    /// Each local and its type, one to a line: for tests and for
    /// `proverb check --types`.
    pub fn dump(&self, resolved: &Resolved) -> String {
        let mut out = String::new();
        for (types, file) in self.files.iter().zip(&resolved.world.files) {
            if types.locals.is_empty() {
                continue;
            }
            let source = Source::new(&file.path, &file.text);
            out.push_str(&format!("{}:\n", file.path));
            for (span, name, ty) in &types.locals {
                let (line, col) = source.line_col(span.start);
                out.push_str(&format!("  {line}:{col} {name}: {ty}\n"));
            }
        }
        out
    }
}

/// What a function's bounds fix through their traits: a bound `W: Words`
/// with `trait Words: Source<Item = u32>` fixes `<W as Source>::Item` in
/// the function too, through every supertrait in turn.
/// What the passes over every declaration derive into `sigs`, and what
/// they find wrong, of the declarations they have not been through
/// (`Sigs::done`).
fn derive(reader: &Reader<'_>, sigs: &mut Sigs) {
    // termination by form (RFC 0044): no other analysis runs
    let founded = founded::check(reader, sigs);
    sigs.diags.extend(founded.diags);
    sigs.invalid_associated_traits.extend(founded.rejected);
    sigs.self_requiring_traits = founded.self_requiring;
    let (mut finite, inline) = finite::check(reader, sigs);
    let written: Vec<_> = sigs
        .interner
        .written
        .iter()
        .filter(|(_, file, _)| !sigs.done(*file))
        .copied()
        .collect();
    let at_call = finite::at_call(sigs, &inline);
    finite.extend(finite::trait_values(
        reader,
        &sigs.interner,
        &inline,
        &at_call,
        &written,
    ));
    finite.retain(|(file, _)| !sigs.done(*file));
    sigs.diags.extend(finite);
    sigs.held_inline = inline;
    sigs.held_at_call = at_call;
    implied_equalities(sigs);
    defaults::lower(reader, sigs);
    specs::check(reader, sigs);
}

/// What the reporting passes over every declaration find of those they
/// have not been through (`Sigs::done`). What they find of a done file's
/// declarations reads only done files', and was found with them.
fn reports(
    reader: &Reader<'_>,
    sigs: &Sigs,
    foreign: &foreign::Values,
) -> Vec<(FileId, Diagnostic)> {
    classes(reader, sigs)
        .into_iter()
        .chain(own_clashes(reader, sigs))
        .chain(coherence::check(reader, sigs))
        .chain(members::check(reader, sigs))
        .chain(founded::requirements(reader, sigs))
        .chain(defaults::check(reader, sigs))
        .chain(foreign::types(reader, foreign))
        .filter(|(file, _)| !sigs.done(*file))
        .collect()
}

fn implied_equalities(sigs: &mut items::Sigs) {
    use ty::Store;
    for f in 0..sigs.fns.len() {
        if sigs.done(sigs.fns[f].file) {
            continue;
        }
        let mut todo: Vec<items::TraitApplication> = sigs.fns[f].bounds.clone();
        let mut seen: Vec<items::TraitApplication> = Vec::new();
        let mut found = Vec::new();
        while let Some(b) = todo.pop() {
            if seen.contains(&b) || seen.len() > 256 {
                continue;
            }
            seen.push(b.clone());
            let Some(tr) = sigs.traits.get(&b.interface) else {
                continue;
            };
            if tr.generics.len() != b.arguments.len() {
                continue;
            }
            let head: Vec<Ty> = std::iter::once(b.receiver)
                .chain(b.arguments.iter().copied())
                .collect();
            for e in &tr.equalities {
                found.push(items::Equality {
                    projection: sigs.interner.subst(e.projection, &head),
                    value: sigs.interner.subst(e.value, &head),
                    file: e.file,
                    node: e.node,
                });
            }
            for r in &tr.bounds {
                let receiver = sigs.interner.subst(r.receiver, &head);
                let arguments = r
                    .arguments
                    .iter()
                    .map(|t| sigs.interner.subst(*t, &head))
                    .collect();
                todo.push(items::TraitApplication {
                    interface: r.interface,
                    receiver,
                    arguments,
                });
            }
        }
        let own = &mut sigs.fns[f].equalities;
        for e in found {
            if !own.iter().any(|o| o.projection == e.projection) {
                own.push(e);
            }
        }
    }
}

/// What `Snap<arg>` is when it is not a type of its own
/// (`types.logical.snapshot`): a logical type, `bool` and a snapshot are
/// their own snapshots, and a deed's is the unit value
/// (`types.logical.snapshot.perm`). `None`: an opaque snapshot type (an
/// integer's bounded type, a run-time struct's or enum's, a parameter's
/// that is not `Logical`), or one not known yet.
pub(crate) fn snap_reduce<S: ty::Store>(
    store: &mut S,
    logical_adt: impl Fn(ItemId) -> bool,
    generics: &[items::Generic],
    arg: Ty,
) -> Option<Ty> {
    match store.kind(arg) {
        k if k.logical() => Some(arg),
        Kind::Bool | Kind::Unknown | Kind::Error => Some(arg),
        Kind::Std(Std::Deed, _) => Some(store.unit()),
        Kind::Adt(id, _) if logical_adt(id) => Some(arg),
        Kind::Param(i) if generics.get(i as usize).is_some_and(|g| g.logical) => Some(arg),
        _ => None,
    }
}

/// `Snap<arg>`, reduced where it is not a type of its own.
pub(crate) fn snap_of<S: ty::Store>(
    store: &mut S,
    logical_adt: impl Fn(ItemId) -> bool,
    generics: &[items::Generic],
    arg: Ty,
) -> Ty {
    match snap_reduce(store, logical_adt, generics, arg) {
        Some(t) => t,
        None => {
            let l = store.mk_list(&[arg]);
            store.mk(Kind::Std(Std::Snap, l))
        }
    }
}

/// Whether values of a type may be used by value any number of times.
/// `None`: not known here.
fn copy(sigs: &Sigs, generics: &[items::Generic], t: Ty) -> Option<bool> {
    let i = &sigs.interner;
    match i.global_kind(t) {
        Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char => Some(true),
        Kind::Std(Std::Ptr, _) | Kind::FnPtr(..) => Some(true),
        Kind::Std(Std::Deed, _) => Some(false),
        Kind::Tuple(l) => i
            .global_list(l)
            .iter()
            .map(|t| copy(sigs, generics, *t))
            .try_fold(true, |all, c| c.map(|c| all && c)),
        Kind::Array(e, _) => copy(sigs, generics, e),
        Kind::Adt(id, _) => sigs.adts.get(&id).map(|a| a.copy),
        Kind::Param(p) => generics.get(p as usize).map(|g| g.copy),
        _ => None,
    }
}

/// Whether values of a type must be used exactly once
/// (`types.class.discard`). `None`: not known here.
fn linear(sigs: &Sigs, t: Ty) -> Option<bool> {
    let i = &sigs.interner;
    match i.global_kind(t) {
        Kind::Int(_) | Kind::Float(_) | Kind::Bool | Kind::Char | Kind::Str => Some(false),
        Kind::Std(Std::Ptr | Std::Deed, _) => Some(false),
        // a tuple or an array is linear when a part is
        Kind::Tuple(l) => {
            let mut any = Some(false);
            for t in i.global_list(l) {
                match linear(sigs, *t) {
                    Some(true) => return Some(true),
                    None => any = None,
                    Some(false) => {}
                }
            }
            any
        }
        Kind::Array(e, _) | Kind::Slice(e) => linear(sigs, e),
        // logical values are copied and dropped freely
        Kind::Nat | Kind::LogicInt | Kind::Prop | Kind::Proof | Kind::Arrow(..) => Some(false),
        // a function's address is `Copy` (`fn.pointer`)
        Kind::FnPtr(..) => Some(false),
        // linear when declared so, or when a `?Discard` parameter is given a
        // linear type (`types.class.discard.param`)
        Kind::Adt(id, l) => {
            let a = sigs.adts.get(&id)?;
            if a.not_discard {
                return Some(true);
            }
            let mut any = Some(false);
            for (g, t) in a.generics.iter().zip(i.global_list(l)) {
                if !g.maybe_linear {
                    continue;
                }
                match linear(sigs, *t) {
                    Some(true) => return Some(true),
                    None => any = None,
                    Some(false) => {}
                }
            }
            any
        }
        // a `?Discard` parameter does not count (`types.class.discard.param`)
        Kind::Param(_) => Some(false),
        _ => None,
    }
}

/// What the class a struct or enum declares requires of its fields
/// (`types.class.copy`, `types.class.discard.fields`).
/// A parameter bounded both `Copy` and `?Discard`: a `Copy` value is
/// always dropped freely (`types.class.copy`).
fn copy_parameters(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut seen = std::collections::BTreeSet::new();
    let lists = sigs
        .adts
        .values()
        .map(|a| (a.file, &a.generics))
        .chain(sigs.traits.values().map(|t| (t.file, &t.generics)))
        .chain(sigs.impls.iter().map(|i| (i.file, &i.generics)))
        .chain(sigs.fns.iter().map(|f| (f.file, &f.generics)));
    for (file, generics) in lists {
        for g in generics {
            if g.copy && g.maybe_linear && g.decl != u32::MAX {
                seen.insert((file.0, g.decl, g.name.clone()));
            }
        }
    }
    seen.into_iter()
        .map(|(file, decl, name)| {
            let file = FileId(file);
            let span = reader.node(file, decl).span();
            (
                file,
                Diagnostic::new(
                    codes::COPY_FIELD,
                    format!("`{name}` is bounded both `Copy` and `?Discard`"),
                    span,
                    "a `Copy` parameter is always discardable",
                )
                .note("a `Copy` value is copied and dropped freely, so it cannot be linear")
                .help("remove `Copy`, or remove `?Discard`"),
            )
        })
        .collect()
}

fn classes(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = copy_parameters(reader, sigs);
    let mut adts: Vec<&AdtSig> = sigs.adts.values().collect();
    adts.sort_by_key(|a| a.item.0);
    for adt in adts {
        if adt.logical || adt.kind == AdtKind::Union {
            continue;
        }
        let parts: Vec<(&str, Span, Ty, bool)> = adt
            .fields
            .iter()
            .map(|f| (f.name.as_str(), f.span, f.ty, f.logical && !f.proof))
            .chain(adt.variants.iter().flat_map(|v| {
                v.payload
                    .iter()
                    .map(move |t| (v.name.as_str(), v.span, *t, false))
            }))
            .collect();
        let shown = |t: Ty| show(reader, sigs, &adt.generics, t);
        if adt.copy {
            for (name, span, ty, logical) in &parts {
                let bad = if *logical {
                    Some("holds a non-copyable logical value or permission".to_string())
                } else if copy(sigs, &adt.generics, *ty) == Some(false) {
                    Some(format!("is `{}`, which is not `Copy`", shown(*ty)))
                } else {
                    None
                };
                if let Some(why) = bad {
                    let what = if adt.kind == AdtKind::Enum {
                        "variant"
                    } else {
                        "field"
                    };
                    out.push((
                        adt.file,
                        Diagnostic::new(
                            codes::COPY_FIELD,
                            format!("`{}` is declared `Copy`, and its {what} `{name}` {why}", adt.name),
                            *span,
                            format!("this {what} is not `Copy`"),
                        )
                        .also(adt.class_span, "declared `Copy` here")
                        .note("a `Copy` type is used by value any number of times, so each of its parts must be"),
                    ));
                }
            }
        }
        let linear_parts: Vec<&(&str, Span, Ty, bool)> = parts
            .iter()
            .filter(|(_, _, ty, logical)| !logical && linear(sigs, *ty) == Some(true))
            .collect();
        let drops =
            sigs.impls_of.get(&adt.item).into_iter().flatten().find(
                |i| matches!(&sigs.impls[i.0 as usize].interface, Some((_, n)) if n == "Drop"),
            );
        // a `Copy` value is duplicated and dropped freely, so it has no
        // `drop` to run and is never linear (`types.class.copy`)
        if adt.copy && (adt.not_discard || drops.is_some()) {
            let (other, conflict) = if adt.not_discard {
                ("`!Discard`", "declared `!Discard`")
            } else {
                ("`Drop`", "implements `Drop`")
            };
            let also = if adt.not_discard {
                "be declared"
            } else {
                "implement"
            };
            out.push((
                adt.file,
                Diagnostic::new(
                    codes::COPY_FIELD,
                    format!("`{}` is declared `Copy` and also {conflict}", adt.name),
                    adt.class_span,
                    "declared `Copy` here",
                )
                .note(format!(
                    "a `Copy` value is copied and dropped freely, so its type cannot also {also} {other}"
                ))
                .help(format!("remove `Copy`, or remove {other}")),
            ));
            continue;
        }
        match (linear_parts.first(), adt.not_discard, drops) {
            (Some((name, span, ty, _)), false, None) => {
                let what = if adt.kind == AdtKind::Enum {
                    "variant"
                } else {
                    "field"
                };
                let d = Diagnostic::new(
                    codes::LINEAR_FIELD,
                    if adt.kind == AdtKind::Enum {
                        format!(
                            "`{}` holds a linear value in its {what} `{name}`, and neither declares `!Discard` nor implements `Drop`",
                            adt.name
                        )
                    } else {
                        format!(
                            "`{}` has a linear {what} `{name}`, and neither declares `!Discard` nor implements `Drop`",
                            adt.name
                        )
                    },
                    *span,
                    format!("`{}` must be used exactly once", shown(*ty)),
                )
                .note("a value of a linear type cannot be dropped, so neither can one that holds it unless its `Drop` consumes it; linearity is not inferred from fields");
                // with no class written, the change is mechanical
                let d = if adt.class_span == name_span(reader, adt) {
                    d.fix(
                        format!("declare `{}` linear too", adt.name),
                        Span::at(adt_name_end(reader, adt)),
                        ": !Discard",
                    )
                } else {
                    d.help(format!(
                        "declare `{}` linear too, with `!Discard` in its class",
                        adt.name
                    ))
                };
                let d = d.help(format!(
                    "or implement `Drop` for `{}` and consume `{name}` there",
                    adt.name
                ));
                out.push((adt.file, d));
            }
            (_, true, Some(i)) => {
                let imp = &sigs.impls[i.0 as usize];
                let at = reader.node(imp.file, imp.node).span();
                let d = Diagnostic::new(
                    codes::LINEAR_FIELD,
                    format!("`{}` is declared `!Discard` and also implements `Drop`", adt.name),
                    adt.class_span,
                    "declared `!Discard` here",
                )
                .note("a value of a type declared `!Discard` never goes out of scope implicitly, so its `drop` would never run (`values.drop.discharges`)");
                let d = if imp.file == adt.file {
                    d.also(at, "and `Drop` is implemented here")
                } else {
                    let f = reader.resolved().world.file(imp.file);
                    d.related(
                        &Source::new(&f.path, &f.text),
                        at,
                        "and `Drop` is implemented here",
                    )
                };
                out.push((adt.file, d));
            }
            _ => {}
        }
    }
    out.extend(associated_classes(reader, sigs));
    out
}

/// An implementation's associated value has the classes its trait declares
/// (`gen.assoc.discard`): it is `Copy` where the trait asks for `Copy`, and
/// discardable unless the trait declares it `?Discard`.
fn associated_classes(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let mut out = vec![];
    for imp in sigs.impls.iter().filter(|imp| !sigs.done(imp.file)) {
        let Some((proverb_resolve::Def::Item(interface), _)) = &imp.interface else {
            continue;
        };
        let Some(tr) = sigs.traits.get(interface) else {
            continue;
        };
        for a in &imp.associated {
            let Some(value) = a.value else { continue };
            let Some(declared) = tr.associated.iter().find(|d| d.name == a.name) else {
                continue;
            };
            let missing = queries::associated_value_classes(
                reader,
                sigs,
                &sigs.interner,
                (imp.file, &imp.generics, &imp.bounds),
                value,
                declared.copy,
                declared.discard,
            );
            // what the trait solver cannot represent is left to the core
            let failure = match missing {
                Ok(Some(queries::Class::Copy)) => {
                    Some(("is not `Copy`", format!("`{}` is declared `Copy`", a.name)))
                }
                Ok(Some(queries::Class::Discard)) => Some((
                    "is linear",
                    format!("`{}` is not declared `?Discard`", a.name),
                )),
                Ok(None) | Err(_) => None,
            };
            let Some((what, why)) = failure else { continue };
            let tree = reader.tree(imp.file);
            let member = tree.node(a.node);
            let span = member
                .children()
                .find(|c| items::is_type_node(c.kind()))
                .map_or(member.span(), |t| t.span());
            let shown = show(reader, sigs, &imp.generics, value);
            let d = Diagnostic::new(
                codes::GENERIC_REQUIREMENT,
                format!("`{shown}` {what}, and {why}"),
                span,
                format!("`{shown}` {what}"),
            );
            let at = reader.node(tr.file, declared.node).span();
            let d = if tr.file == imp.file {
                d.also(at, "declared here")
            } else {
                let f = reader.resolved().world.file(tr.file);
                d.related(&Source::new(&f.path, &f.text), at, "declared here")
            };
            out.push((imp.file, d));
        }
    }
    out
}

/// Two own methods of a type with one name: an error at the later
/// (`mod.method.clash`). A type's own methods are those of its `impl`
/// blocks in the module that declares it, traits' included.
fn own_clashes(reader: &Reader<'_>, sigs: &Sigs) -> Vec<(FileId, Diagnostic)> {
    let world = &reader.resolved().world;
    let mut out = Vec::new();
    let mut adts: Vec<(&proverb_resolve::ItemId, &Vec<items::ImplId>)> =
        sigs.impls_of.iter().collect();
    adts.sort_by_key(|(id, _)| id.0);
    for (adt, impls) in adts {
        let module = world.item(*adt).module;
        let mut seen: Vec<&items::FnSig> = Vec::new();
        for imp in impls {
            let imp = &sigs.impls[imp.0 as usize];
            if imp.interface.is_some()
                || (!world.organized_modules.contains_key(&module)
                    && world.file(imp.home().0).module != module)
            {
                continue;
            }
            for f in &imp.methods {
                let f = &sigs.fns[f.0 as usize];
                match seen.iter().find(|g| g.name == f.name) {
                    // a generated method is rejected at the use that
                    // generated it (`macro.collision`)
                    Some(first) if f.generated.is_some() => {
                        out.push(collision(reader, world.item(*adt).name.as_str(), first, f));
                    }
                    Some(first) => {
                        let mut d = Diagnostic::new(
                            codes::METHOD_CLASH,
                            format!(
                                "`{}` already has a method named `{}`",
                                world.item(*adt).name,
                                f.name
                            ),
                            f.name_span,
                            "a second method of this name",
                        );
                        d = if first.file == f.file {
                            d.also(first.name_span, "the first")
                        } else {
                            let other = world.file(first.file);
                            d.related(
                                &Source::new(&other.path, &other.text),
                                first.name_span,
                                "the first",
                            )
                        };
                        d = d
                            .note("ordinary methods in the type's own module must have distinct names; trait members retain their trait application identity")
                            .help("rename one of them");
                        out.push((f.file, d));
                    }
                    None => seen.push(f),
                }
            }
        }
    }
    out
}

/// A method a derive generated whose name the subject has already
/// (`macro.collision`): written, or generated by an earlier use. Written
/// methods come first, since what derives generate is entered after them.
fn collision(
    reader: &Reader<'_>,
    subject: &str,
    first: &items::FnSig,
    f: &items::FnSig,
) -> (FileId, Diagnostic) {
    let world = &reader.resolved().world;
    let g = f.generated.expect("a generated method");
    let site = reader.node(g.site.0, g.site.1).span();
    let in_file = |d: Diagnostic, file: FileId, span: Span, label: &str| {
        if file == g.site.0 {
            d.also(span, label)
        } else {
            let other = world.file(file);
            d.related(&Source::new(&other.path, &other.text), span, label)
        }
    };
    let d = match first.generated {
        Some(earlier) => {
            let d = Diagnostic::new(
                codes::MACRO_COLLISION,
                format!("`{}` is generated twice for `{subject}`", f.name),
                site,
                format!("this derive generates `{}`", f.name),
            );
            let at = reader.node(earlier.site.0, earlier.site.1).span();
            in_file(d, earlier.site.0, at, "and so does this one")
        }
        None => {
            let d = Diagnostic::new(
                codes::MACRO_COLLISION,
                format!("`{}` is already declared for `{subject}`", f.name),
                site,
                format!("this derive generates `{}`", f.name),
            );
            in_file(d, first.file, first.name_span, "declared here")
        }
    };
    let d = in_file(d, f.file, f.name_span, "in this template");
    (
        g.site.0,
        d.note("a name a macro generates must not be one its subject has already")
            .help("rename the method, or derive only one of the macros"),
    )
}

fn name_span(reader: &Reader<'_>, adt: &AdtSig) -> Span {
    reader.resolved().world.item(adt.item).name_span
}

/// Where a class would be written: after the name and its generics.
fn adt_name_end(reader: &Reader<'_>, adt: &AdtSig) -> u32 {
    let item = reader.resolved().world.item(adt.item);
    let decl = reader.node(item.file, item.node);
    decl.child(proverb_syntax::Kind::Generics)
        .map_or(item.name_span.end, |g| g.span().end)
}

fn show(reader: &Reader<'_>, sigs: &Sigs, generics: &[items::Generic], t: Ty) -> String {
    show_in(reader, &sigs.interner, generics, t)
}

/// A type as it is written, read from `store`.
pub(crate) fn show_in(
    reader: &Reader<'_>,
    i: &impl ty::Store,
    generics: &[items::Generic],
    t: Ty,
) -> String {
    let list = |l| -> Vec<String> {
        (0..i.len(l))
            .map(|j| show_in(reader, i, generics, i.at(l, j)))
            .collect()
    };
    match i.kind(t) {
        Kind::Int(n) => n.name().to_string(),
        Kind::Float(w) => format!("f{w}"),
        Kind::Bool => "bool".to_string(),
        Kind::Char => "char".to_string(),
        Kind::Str => "str".to_string(),
        Kind::Tuple(l) => format!("({})", list(l).join(", ")),
        Kind::Array(e, Some(n)) => format!("[{}; {n}]", show_in(reader, i, generics, e)),
        Kind::Array(e, None) => format!("[{}; _]", show_in(reader, i, generics, e)),
        Kind::Slice(e) => format!("[{}]", show_in(reader, i, generics, e)),
        Kind::Adt(id, l) => {
            let name = &reader.resolved().world.item(id).name;
            let args = list(l);
            if args.is_empty() {
                name.clone()
            } else {
                format!("{name}<{}>", args.join(", "))
            }
        }
        Kind::Std(s, l) if list(l).is_empty() => s.name().to_string(),
        // a permission, as it is written: `Alive(k)`
        Kind::Std(Std::Alive, l) => format!("Alive({})", list(l).join(", ")),
        Kind::Std(s, l) => format!("{}<{}>", s.name(), list(l).join(", ")),
        Kind::Nat => "Nat".to_string(),
        Kind::LogicInt => "Int".to_string(),
        Kind::Prop => "Prop".to_string(),
        Kind::Proof => "@(..)".to_string(),
        Kind::Arrow(a, b) => format!(
            "{} -> {}",
            show_in(reader, i, generics, a),
            show_in(reader, i, generics, b)
        ),
        Kind::FnPtr(l, r, ext) => {
            let ret = match i.kind(r) {
                Kind::Tuple(u) if i.len(u) == 0 => String::new(),
                _ => format!(" -> {}", show_in(reader, i, generics, r)),
            };
            let ext = if ext { "extern " } else { "" };
            format!("{ext}fn({}){ret}", list(l).join(", "))
        }
        Kind::Lent(t, m) => {
            let amp = if m { "&mut " } else { "&" };
            format!("{amp}{}", show_in(reader, i, generics, t))
        }
        Kind::Param(p) => generics
            .get(p as usize)
            .map_or_else(|| "_".to_string(), |g| g.name.clone()),
        // `<X as Tr<B..>>::N`
        Kind::Associated(tr, member, l) => {
            let parts = list(l);
            let world = &reader.resolved().world;
            let item = world.item(tr);
            let name = reader.node(item.file, member).text(reader.text(item.file));
            let Some((receiver, args)) = parts.split_first() else {
                return "_".to_string();
            };
            let tr = if args.is_empty() {
                item.name.clone()
            } else {
                format!("{}<{}>", item.name, args.join(", "))
            };
            format!("<{receiver} as {tr}>::{name}")
        }
        _ => "_".to_string(),
    }
}
