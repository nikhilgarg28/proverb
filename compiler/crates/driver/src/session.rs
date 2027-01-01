//! What a process keeps from one command to the next. The daemon serves all
//! commands of a workspace with one session.
use crate::build_options::{Mode, Options};
use crate::manifest::Selected;
use crate::pipeline::{self, Chapter13, Chapter13Source, Metadata, ModuleParses, PackageInput};
use crate::pipeline::{FrontendSession, Result};
use crate::testing::{Bridges, HarnessOptions, TestList};
use crate::timings::Timings;
use proverb_codegen::{DirectPublication, Exports, Publication, VerifiedProgram};
use proverb_core::chapter13::check::{FillingSession, FunctionPositions};
use proverb_elab::from_typed::FactSearch;
use proverb_erase::chapter13::{
    Checked13, Erasure, LibraryInstances, LiveSession, Policy, Revision,
};
use proverb_syntax::configuration::Configuration;
use proverb_sysroot::{Library, Startup};
use std::path::PathBuf;
use std::sync::{Arc, Mutex, Weak};

/// How many targets stay that the last command did not use.
const IDLE_TARGETS: usize = 8;

#[derive(Default)]
pub(crate) struct Session {
    pub(crate) modules: ModuleParses,
    /// Commands only get ready for the next time they are given.
    pub(crate) ahead: bool,
    /// The one that was used last comes last.
    targets: Vec<(Key, Target)>,
    standards: Vec<Standard>,
    #[cfg(jit)]
    pub(crate) jitter: Arc<crate::jit::Resources>,
}

/// The standard library for one target, which a process keeps to its end.
struct Standard {
    target: proverb_target::Target,
    library: &'static Library,
    instances: Vec<(Policy, Arc<LibraryInstances>)>,
}

/// What makes a crate target another one. A lookup selects a candidate only.
/// The actual guards are store lineage, the validated library and declaration
/// environment, and the body itself.
#[derive(Clone, PartialEq)]
pub(crate) struct Key {
    manifest: PathBuf,
    root: PathBuf,
    name: String,
    library: bool,
    test_build: bool,
    configuration: Configuration,
    target: proverb_target::Target,
    policy: Policy,
}

impl Key {
    pub(crate) fn new(options: &Options, package: &PackageInput<'_>) -> Self {
        let unit: &Selected = &package.graph.units[package.root];
        Self {
            manifest: unit.manifest.clone(),
            root: unit.root.clone(),
            name: unit.name.clone(),
            library: unit.library,
            test_build: options.test_build,
            configuration: unit.configuration.clone(),
            target: options.target,
            policy: options.erasure(),
        }
    }
}

impl Session {
    /// One that is never taken apart: the process ends with it.
    pub(crate) fn forever() -> &'static mut Self {
        Box::leak(Box::default())
    }

    /// Wait until what is meant for the next process is on its way to disk,
    /// and until the process that runs tests is gone.
    pub(crate) fn save(&self) {
        #[cfg(jit)]
        {
            self.jitter.retire();
            self.jitter.factory.close();
        }
    }

    /// The folders that have the sources of the last commands.
    #[cfg(unix)]
    pub(crate) fn folders(&self) -> std::collections::BTreeSet<PathBuf> {
        self.modules.folders()
    }

    /// Do now, while nobody waits, one part of what the next edit would have
    /// to do first. Says whether there are more parts after this one.
    #[cfg(unix)]
    pub(crate) fn prepare(&mut self, part: usize) -> bool {
        for (_, target) in &mut self.targets {
            let frontend = &mut target.frontend;
            match (part, &mut target.live) {
                (0, _) => frontend.prepare_types(),
                (1, _) => frontend.prepare_elaboration(),
                (_, Some(live)) => {
                    if let Some(st) = &mut frontend.terms {
                        live.session.prepare(st);
                    }
                }
                _ => {}
            }
        }
        part < 2
    }

    /// Do a command, with what is kept of its targets if its options allow
    /// that. A release build starts afresh, so that the same source always
    /// gives the same program.
    pub(crate) fn serve<T>(
        &mut self,
        options: &Options,
        work: impl FnOnce(Option<&mut Self>) -> Result<T>,
    ) -> Result<T> {
        if options.afresh() {
            return work(None);
        }
        self.begin(options.target, &Startup::default())?;
        let result = work(Some(self));
        self.end(suspect(&result));
        result
    }

    /// Get the standard library ready, before a command uses any target.
    /// Identify the running executable once, in parallel with that.
    /// Never trust path, size or timestamp as identity.
    pub(crate) fn begin(
        &mut self,
        target: proverb_target::Target,
        trace: &Startup<'_>,
    ) -> Result<()> {
        if self.standards.iter().any(|s| s.target == target) {
            return Ok(());
        }
        if !proverb_sysroot::prepare_session(target, trace, || {
            trace.measure("identity", 0, crate::cache::compiler);
        }) {
            trace.measure("identity", 0, crate::cache::compiler);
            trace.measure("prelude", 0, proverb_core::chapter13::prelude_store);
            trace.measure("frontend-prefix", 0, || {
                proverb_sysroot::prefix_observed(target, trace)
            });
        }
        let library = crate::sysroot::load_observed(target, trace)?;
        self.standards.push(Standard {
            target,
            library: Box::leak(Box::new(library)),
            instances: vec![],
        });
        Ok(())
    }

    /// Forget what the last commands did not use, or everything if what is
    /// kept is suspect.
    pub(crate) fn end(&mut self, discard: bool) {
        self.modules.finish(discard);
        let limit = if discard { 0 } else { IDLE_TARGETS };
        let idle = self.targets.iter().filter(|(_, t)| !t.used).count();
        // Those that the command used are the last ones.
        self.targets.drain(..idle.saturating_sub(limit));
        if discard {
            self.targets.clear();
        }
        for (_, target) in &mut self.targets {
            target.used = false;
        }
    }

    pub(crate) fn library(&self, target: proverb_target::Target) -> &'static Library {
        let mut standards = self.standards.iter();
        let found = standards.find(|s| s.target == target);
        found.expect("the command has begun").library
    }

    fn instances(&mut self, key: &Key) -> Option<Arc<LibraryInstances>> {
        let mut standards = self.standards.iter_mut();
        let standard = standards.find(|s| s.target == key.target)?;
        let mut known = standard.instances.iter();
        if let Some((_, known)) = known.find(|(policy, _)| *policy == key.policy) {
            return Some(known.clone());
        }
        let kernel = standard.library.kernel.clone()?;
        let new = Arc::new(LibraryInstances::new(kernel, key.target, key.policy));
        standard.instances.push((key.policy, new.clone()));
        Some(new)
    }

    /// What another target of the same package knows of functions. They
    /// may have different feature selections and numbering, so this shares
    /// candidates only.
    fn candidates(&self, key: &Key) -> crate::cache::SessionBodies {
        let of_package = |known: &Key| known.manifest == key.manifest && known.target == key.target;
        let known = self.targets.iter().filter(|(known, _)| of_package(known));
        let nearest = known.max_by_key(|(known, _)| known.root == key.root);
        nearest.map_or_else(Default::default, |(_, sibling)| {
            sibling.frontend.bodies.portable_candidates()
        })
    }

    pub(crate) fn target(&mut self, key: &Key) -> &mut Target {
        let known = self.targets.iter().position(|(known, _)| known == key);
        let mut state = match known {
            Some(at) => self.targets.remove(at).1,
            None => self.fresh(key, self.candidates(key)),
        };
        // A store only grows, so start afresh when most of it is of earlier
        // revisions. A command that has begun with a target goes on with it.
        let terms = state.frontend.terms.as_ref().filter(|_| !state.used);
        if terms.is_some_and(|st| outgrown(st, &mut state.settled)) {
            // Only the source cache is independent of the Core store.
            // Admission, elaboration and publication all restart together.
            state = self.fresh(key, state.frontend.bodies);
        }
        state.used = true;
        self.targets.push((key.clone(), state));
        &mut self.targets.last_mut().expect("just added").1
    }

    fn fresh(&mut self, key: &Key, bodies: crate::cache::SessionBodies) -> Target {
        Target {
            used: true,
            frontend: FrontendSession::new(self.modules.clone(), bodies),
            library: self.library(key.target),
            instances: self.instances(key),
            settled: None,
            live: None,
            bridges: None,
            published: Published::default(),
            headers: Arc::default(),
            #[cfg(jit)]
            jitter: self.jitter.clone(),
        }
    }
}

/// Whether a store holds much more than it did after the first command that
/// used it, or has little room left.
fn outgrown(st: &proverb_store::terms::Store, settled: &mut Option<u32>) -> bool {
    const SLACK: u32 = 1 << 22;
    let places = st.counts().places;
    let settled = *settled.get_or_insert(places);
    let most = settled.saturating_mul(3).saturating_add(SLACK);
    places > most.min(u32::MAX / 4 * 3)
}

/// Whether what a command left is suspect: a comparison failed.
pub(crate) fn suspect<T>(result: &Result<T>) -> bool {
    result.as_ref().is_err_and(|failure| failure.code == 906)
}

/// One crate target under one configuration.
pub(crate) struct Target {
    /// By the current command.
    used: bool,
    pub(crate) frontend: pipeline::FrontendSession,
    library: &'static Library,
    instances: Option<Arc<LibraryInstances>>,
    /// How much the store of its terms held after the first command.
    settled: Option<u32>,
    live: Option<Admission>,
    bridges: Option<Bridges>,
    published: Published,
    /// The C headers that its import blocks agree with.
    pub(crate) headers: Arc<Mutex<proverb_c_headers::Confirmed>>,
    #[cfg(jit)]
    pub(crate) jitter: Arc<crate::jit::Resources>,
}

/// What a command wants to have of a program.
pub(crate) enum Wanted<'a, 'b> {
    /// These tests of it.
    Tests(&'a HarnessOptions),
    /// All of it, or what `main` reaches to run it.
    Program(&'a mut Admit<'b>),
}

/// What a caller has to say to a checked program before it is erased. It can
/// also erase it itself.
pub(crate) type Admit<'a> = dyn FnMut(&Chapter13Source, &Checked13<'_>, &mut Timings) -> Result<Option<VerifiedProgram>>
    + 'a;

struct Admission {
    session: LiveSession<FillingSession<'static, FactSearch>>,
    /// The unused proofs and permissions, and what was printed of them.
    unused: (proverb_elab::from_typed::Unused, pipeline::Reports),
}

#[derive(Default)]
struct Published {
    direct: DirectPublication,
    reports: Option<Reports>,
    rest: DirectPublication,
}

/// Why the rest of a program is not fit to run.
enum Unfit {
    Untranslated(proverb_erase::Error),
    Invalid(pipeline::Failure),
}

impl From<proverb_erase::Error> for Unfit {
    fn from(e: proverb_erase::Error) -> Self {
        Self::Untranslated(e)
    }
}

struct Reports {
    source: Weak<proverb_erase::Program>,
    tests: Arc<TestList>,
    wanted: Arc<[usize]>,
    exports: Arc<Exports>,
    verified: VerifiedProgram,
}

impl Target {
    /// The position in `program`, which this target compiled last, of the
    /// function of this name.
    pub(crate) fn position(&self, program: &proverb_erase::Program, name: &str) -> Option<usize> {
        self.live.as_ref()?.session.position(program, name)
    }

    /// Its runtime program, and where its functions are.
    pub(crate) fn check(
        &mut self,
        input: &mut Chapter13,
        loaded: &Metadata,
        options: &Options,
        timings: &mut Timings,
        command: Wanted<'_, '_>,
    ) -> Result<(VerifiedProgram, FunctionPositions)> {
        let (tests, fns) = (&loaded.tests, &input.program.fns);
        let mut bridges = self.bridges.take();
        let bridges = match bridges.take_if(|known| known.follow(tests, fns)) {
            Some(known) => known,
            None => Bridges::new(tests, fns, |name| {
                self.frontend.position(&input.program, name)
            })?,
        };
        let bridges = self.bridges.insert(bridges);
        // Return the store even when admission rejects the revision.
        self.frontend.terms = Some(std::mem::take(&mut input.store));
        let st = self.frontend.terms.as_mut().unwrap();
        let source = &input.source;
        let program = &mut input.program;
        let mut bodies = program.bodies.len() + program.erased_fns.len();
        let threads = pipeline::projection_threads(options.threads, loaded.restored_declarations);
        // A session keeps functions in an order of its own.
        let places = std::sync::OnceLock::new();
        let written = |name: &str| {
            let places = places.get_or_init(|| {
                let places = source.origins.iter();
                places
                    .map(|o| (o.name.as_str(), (o.file, o.decl.0)))
                    .collect::<std::collections::HashMap<_, _>>()
            });
            places.get(name).copied()
        };
        let written: proverb_core::chapter13::check::Written<'_> = &written;
        let reference =
            crate::build::proof_reference(source, options, timings, st, program, Some(written));
        let live = self.live.get_or_insert_with(|| Admission {
            session: LiveSession::with_search(FactSearch, self.library.kernel.as_deref())
                .with_passes(options.passes()),
            unused: Default::default(),
        });
        live.session.start_from(input.logic.take());
        let result = timings.measure("chapter13-check", || {
            (live.session).check_and_fill_written(st, program, threads, Some(written))
        });
        loaded.settle_growth(timings, options.json)?;
        crate::build::compare_proofs(
            result.as_ref().map(|actual| actual.checked().program()),
            reference,
        )?;
        let admitted =
            result.map_err(|e| crate::build::chapter13_rejection(source, loaded, options, &e))?;
        if self.library.kernel.is_some() {
            bodies -= self.library.program.bodies.len() + self.library.program.erased_fns.len();
        }
        timings.stages.push(serde_json::json!({
            "stage":"admission-work","ms":0.0,"sparse":admitted.sparse,
            "body_jobs":if admitted.sparse {bodies-admitted.retained_checks}else{bodies}
        }));
        let reused = usize::from(admitted.admission_reused);
        timings.reuse("admitted-logic", reused, 1 - reused);
        let (kept, checked) = admitted.definition_reuse;
        timings.reuse("admitted-definition", kept, checked);
        timings.reuse(
            "checked-body",
            admitted.retained_checks,
            bodies - admitted.retained_checks,
        );
        crate::build::finish_chapter13_check(
            source,
            loaded,
            options,
            admitted.checked(),
            &mut live.unused,
        )?;
        bridges.unchanged(admitted.checked().program())?;
        let fail = |e| crate::build::unsupported(e, source, loaded, options.json);
        let mut wanted = Arc::default();
        // A check says what cannot be translated wherever it is.
        let roots = match command {
            Wanted::Tests(flags) => {
                wanted = loaded.tests.wanted(flags);
                Some(bridges.roots(&wanted, admitted.checked()))
            }
            Wanted::Program(admit) => {
                if let Some(verified) = admit(source, admitted.checked(), timings)? {
                    return Ok((verified, admitted.checked().functions().clone()));
                }
                let main = source.main.as_deref();
                let main = main.filter(|_| options.mode == Mode::Run);
                main.map(|main| admitted.checked().roots([main]))
            }
        };
        let roots = roots.transpose().map_err(fail)?;
        // Compare the complete linked program before publication. The
        // reference independently discovers, lowers and links every instance.
        let reference = options.verify_incremental.then(|| {
            timings.measure("verify-erasure", || {
                Erasure::new(admitted.checked(), options.target, options.erasure())?
                    .beside(self.library.kernel.as_deref())
                    .collect_from(roots.as_ref(), 1)
            })
        });
        let result = timings.measure("erase", || {
            // A program that is restored in part is no base for an edit.
            let admitted = if loaded.restored_declarations.is_some() {
                admitted.project_client()
            } else {
                admitted
            };
            let admitted = match &roots {
                Some(roots) => admitted.only(roots.clone()),
                None => admitted,
            };
            admitted.erase_with_library(
                options.target,
                options.erasure(),
                threads,
                self.instances.as_deref(),
            )
        });
        if let Some(expected) = &reference {
            let same = match (&result, expected) {
                (Ok(live), Ok(clean)) => live.ir().matches(clean).is_ok(),
                (live, clean) => live.as_ref().err() == clean.as_ref().err(),
            };
            if !same {
                return Err(pipeline::Failure::mismatch("runtime program"));
            }
        }
        let revision = result.map_err(fail)?;
        timings.reuse(
            "erased-instance",
            revision.retained_instances,
            revision.lowered_instances,
        );
        timings.reuse(
            "linked-instance",
            // The slot of a function that is gone is written but stays empty.
            (revision.retained_instances + revision.lowered_instances)
                .saturating_sub(revision.linked_instances),
            revision.linked_instances,
        );
        let (publication, hit) = timings.measure("verify-interface", || {
            publish(
                &mut self.published,
                #[cfg(jit)]
                &self.jitter,
                &revision,
                |name| live.session.position(revision.ir(), name),
                (&loaded.tests, &wanted),
                threads,
            )
        })?;
        let Publication {
            verified,
            retained_checks: retained,
            reused_types,
            reused_foreign,
            copied_functions,
        } = publication;
        timings.reuse(
            "published-function",
            revision.ir().functions.len() - copied_functions,
            copied_functions,
        );
        timings.reuse(
            "verified-ir-body",
            retained,
            revision.ir().functions.len() - retained,
        );
        timings.reuse(
            "verified-type-table",
            usize::from(reused_types),
            usize::from(!reused_types),
        );
        timings.reuse(
            "verified-foreign",
            usize::from(reused_foreign),
            usize::from(!reused_foreign),
        );
        timings.reuse("verified-interface", usize::from(hit), usize::from(!hit));
        if let Some(Ok(mut fresh)) = reference {
            let tests: Vec<_> = wanted.iter().map(|&i| &loaded.tests[i]).collect();
            timings.measure("verify-publication", || {
                crate::testing::publish_reports(&mut fresh, &tests)?;
                if verified.interface().program().matches(&fresh).is_err()
                    || proverb_codegen::Interface::new(&fresh, 1).is_err()
                {
                    return Err(pipeline::Failure::mismatch("published test program"));
                }
                Ok(())
            })?;
            if let Some(roots) = &roots {
                let checked = revision.checked();
                crate::testing::verify_projection(
                    checked, &fresh, &tests, roots, options, timings,
                )?;
            }
        }
        let functions = revision.checked().functions().clone();
        Ok((verified, functions))
    }

    /// Translate what the last [`Target::check`] of this program left out, to
    /// say what cannot be.
    pub(crate) fn check_rest(
        &mut self,
        input: &Chapter13,
        loaded: &Metadata,
        options: &Options,
        functions: FunctionPositions,
        timings: &mut Timings,
    ) -> Result<()> {
        let live = self.live.as_mut().expect("a target that was checked");
        let st = self.frontend.terms.as_ref().expect("its terms");
        let checked = || Checked13::again(st, &input.program, functions.clone());
        let reference = options.verify_incremental.then(|| {
            timings.measure("verify-rest", || {
                Erasure::new(&checked(), options.target, options.erasure())?
                    .beside(self.library.kernel.as_deref())
                    .collect(1)
            })
        });
        let threads = pipeline::projection_threads(options.threads, loaded.restored_declarations);
        let audited = reference.is_some();
        let mut reuse = (0, 0);
        let result = timings.measure("erase-rest", || {
            live.session.check_rest(
                checked(),
                (options.target, options.erasure()),
                audited,
                self.instances.as_deref(),
                threads,
                |revision| {
                    if let Some(Ok(clean)) = &reference
                        && revision.ir().matches(clean).is_err()
                    {
                        return Err(Unfit::Invalid(pipeline::Failure::mismatch("whole program")));
                    }
                    reuse = (revision.retained_instances, revision.lowered_instances);
                    let verified = self.published.rest.publish(revision, threads);
                    // The session takes the code apart next, in place if
                    // nothing else holds it.
                    verified
                        .map(drop)
                        .map_err(|e| Unfit::Invalid(crate::build::backend_error(e)))
                },
            )
        });
        timings.reuse("rest-instance", reuse.0, reuse.1);
        let failure = |e| crate::build::unsupported(e, &input.source, loaded, options.json);
        match (result, reference) {
            (Ok(_), Some(Err(_))) => Err(pipeline::Failure::mismatch("whole program")),
            (Ok(_), _) => Ok(()),
            (Err(Unfit::Untranslated(e)), Some(clean)) if clean.as_ref().err() != Some(&e) => {
                Err(pipeline::Failure::mismatch("whole program"))
            }
            (Err(Unfit::Untranslated(e)), _) => Err(failure(e)),
            (Err(Unfit::Invalid(failure)), _) => Err(failure),
        }
    }
}

fn publish(
    published: &mut Published,
    #[cfg(jit)] resources: &crate::jit::Resources,
    revision: &Revision<'_>,
    at: impl Fn(&str) -> Option<usize>,
    (tests, wanted): (&Arc<TestList>, &Arc<[usize]>),
    threads: usize,
) -> Result<(Publication, bool)> {
    if wanted.is_empty() {
        published.reports = None;
        #[cfg(jit)]
        resources.follow(revision);
        return published
            .direct
            .publish(revision, threads)
            .map_err(crate::build::backend_error);
    }
    let previous = &mut published.reports;
    // Publication changes linkage. Reuse only if both the immutable
    // linked input and the entire mapping of declared reports match.
    let source = Arc::downgrade(revision.ir());
    let same = |old: &&Reports| old.wanted == *wanted && old.tests.same(tests);
    let matching = previous.as_ref().filter(same);
    if let Some(old) = matching.filter(|old| old.source.ptr_eq(&source)) {
        return Ok((
            Publication {
                verified: old.verified.clone(),
                retained_checks: revision.ir().functions.len(),
                reused_types: true,
                reused_foreign: true,
                copied_functions: 0,
            },
            true,
        ));
    }
    // The linker writes no type that was there, so a report bridge has the
    // shape that it had unless it was linked again.
    let kept = matching.filter(|old| {
        let patch = revision.patch_since(&old.source);
        let written = |i| old.exports.functions.contains_key(i);
        patch.is_some_and(|patch| !patch.functions.iter().any(written))
    });
    let exports = match kept {
        Some(old) => old.exports.clone(),
        None => {
            let ir = revision.ir();
            let names = ir.functions.iter().map(|f| f.name.as_str());
            let tests: Vec<_> = wanted.iter().map(|&i| &tests[i]).collect();
            let indices = crate::testing::bridge_slots(&tests, at, names)?;
            Arc::new(crate::testing::report_exports_at(ir, &tests, &indices)?)
        }
    };
    // A retained runner pins its published program. Release it before
    // the publisher tries to patch that allocation in place.
    #[cfg(jit)]
    if previous.is_some() {
        resources.retire();
    }
    let publication = VerifiedProgram::publish_revision(
        revision,
        exports.clone(),
        previous.take().map(|p| p.verified),
        threads,
    )
    .map_err(crate::build::backend_error)?;
    *previous = Some(Reports {
        source,
        tests: tests.clone(),
        wanted: wanted.clone(),
        exports,
        verified: publication.verified.clone(),
    });
    Ok((publication, false))
}
