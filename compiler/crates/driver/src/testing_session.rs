//! Repeated test requests with fixed compiler options. Each request still
//! goes through normal package resolution, diagnostics and launch checks.
use super::{HarnessOptions, Options, Test, Timings, backend_error, publish_reports};
use crate::pipeline::{self, Chapter13, Metadata, Result};
use proverb_codegen::{DirectPublication, Publication, VerifiedProgram};
use proverb_core::chapter13::check::FillingSession;
use proverb_elab::from_typed::ProofSearch;
use proverb_erase::chapter13::{LibraryInstances, LiveSession, Revision};
use proverb_sysroot::Library;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::{Arc, OnceLock, Weak};

pub(super) fn serve(options: &Options, flags: &HarnessOptions, main_ns: Option<u64>) -> ExitCode {
    let session_ns = crate::timings::monotonic_ns();
    let startup = std::time::Instant::now();
    let intervals = std::sync::Mutex::new(Vec::new());
    let record =
        |name: &'static str, start: std::time::Instant, end: std::time::Instant, bytes: usize| {
            intervals.lock().unwrap().push((
                name,
                start.duration_since(startup).as_nanos() as u64,
                end.duration_since(startup).as_nanos() as u64,
                bytes,
            ));
        };
    let trace = &proverb_sysroot::Startup::new(options.timings.then_some(&record));
    // Read and hash the running executable once, in parallel with loading
    // the standard library. Never trust path, size or timestamp as identity.
    if options.standard.is_none()
        && !proverb_sysroot::prepare_session(options.target, trace, || {
            trace.measure("identity", 0, crate::cache::session_identity);
        })
    {
        trace.measure("identity", 0, crate::cache::compiler);
        trace.measure("prelude", 0, proverb_core::chapter13::prelude_store);
        trace.measure("frontend-prefix", 0, || {
            proverb_sysroot::prefix_observed(options.target, trace)
        });
    }
    let library = match crate::sysroot::load_observed(options.target, trace) {
        Ok(lib) => lib,
        Err(err) => {
            pipeline::render_failure(&err, options);
            return ExitCode::FAILURE;
        }
    };
    let mut live = trace.measure("instances", 0, || Session {
        flags,
        library: &library,
        instances: library.kernel.as_ref().map(|k| {
            Arc::new(LibraryInstances::new(
                k.clone(),
                options.target,
                options.erasure(),
            ))
        }),
        targets: BTreeMap::new(),
        modules: Default::default(),
    });
    let startup = startup.elapsed();
    let mut intervals = intervals.into_inner().unwrap();
    let mut last = ExitCode::SUCCESS;
    for (i, line) in io::stdin().lines().enumerate() {
        let request_ns = if i == 0 && options.timings {
            crate::timings::monotonic_ns()
        } else {
            None
        };
        let mut timings = Timings::new();
        if options.timings {
            timings.wall = Some(Vec::new());
            if i == 0 {
                // Before the first request, outside the coordinator clock.
                intervals.sort_unstable_by_key(|v| v.1);
                timings.stages.push(serde_json::json!({"stage":"session-startup","ms":startup.as_secs_f64()*1000.,
                   "main_ns":main_ns,"session_ns":session_ns,"request_ns":request_ns,
                   "intervals": intervals.iter().map(|&(name,start,end,bytes)|serde_json::json!({"name":name,"start_ns":start,"end_ns":end,"input_bytes":bytes})).collect::<Vec<_>>() }));
            }
        }
        match line.as_deref() {
            Ok("run") => {}
            Ok(line) => {
                let edit = line
                    .strip_prefix("run ")
                    .and_then(|json| serde_json::from_str::<pipeline::SourceEdit>(json).ok());
                if edit
                    .filter(|edit| edit.base == i)
                    .and_then(|edit| live.modules.replace(edit))
                    .is_none()
                {
                    eprintln!(
                        "error: send `run` or replace a UTF-8 byte range of a module from revision {i}"
                    );
                    return ExitCode::from(2);
                }
            }
            Err(e) => {
                eprintln!("error: cannot read the next test request: {e}");
                return ExitCode::FAILURE;
            }
        }
        #[cfg(feature = "jitter")]
        if i == 0
            && flags.jitter
            && let Some(factory) = &flags.resources.factory
        {
            // Only the blank process may start before acceptance. Failure
            // to speculate leaves the normal launch path available.
            timings.measure("jitter-prestart", || {
                let _ = factory.prestart(
                    "/proc/self/exe",
                    &jitter::isolate::Limits::default(),
                    crate::jit::trace_objects(),
                );
            });
        }
        #[cfg(feature = "kv")]
        // An explicit base snapshot usually needs most of the shards.
        // Keep ordinary filesystem discovery and live edits lazy.
        let recovery = if i == 0 && live.modules.pinned() {
            crate::kv::prepare()
        } else {
            None
        };
        timings.mark("request");
        let result = super::run(options, flags, &mut timings, Some(&mut live));
        #[cfg(feature = "kv")]
        if let Some(finish) = recovery {
            timings.measure("cache-join", finish);
        }
        if options.timings {
            if options.standard.is_none() {
                if i == 0 {
                    let prefix = proverb_sysroot::prefix(options.target);
                    let (rows, copied) = prefix
                        .resolved
                        .resolved()
                        .world
                        .files
                        .iter()
                        .map(|f| f.parsed.tree.image_work())
                        .fold((0, 0), |(a, b), (n, m)| (a + n, b + m));
                    timings.stages.push(
                        serde_json::json!({"stage":"library-syntax","rows":rows,"decoded":copied}),
                    );
                    let (rows, decoded) = prefix.types.function_image_work();
                    timings.stages.push(serde_json::json!({"stage":"library-typed-functions","rows":rows,"decoded":decoded}));
                    let (rows, decoded) = prefix.resolved.use_image_work();
                    timings.stages.push(
                        serde_json::json!({"stage":"library-uses","rows":rows,"decoded":decoded}),
                    );
                }
                let (rows, decoded) = proverb_core::chapter13::prelude().definitions.image_work();
                timings.stages.push(
                    serde_json::json!({"stage":"library-prelude","rows":rows,"decoded":decoded}),
                );
            }
            let (rows, decoded) = library.program.definitions.image_work();
            timings.stages.push(
                serde_json::json!({"stage":"library-definitions","rows":rows,"decoded":decoded}),
            );
            let (rows, eager, decoded) = library.program.fns.image_work();
            timings.stages.push(serde_json::json!({"stage":"library-signatures","rows":rows,"decoded":decoded,"eager":eager}));
            let (rows, decoded) = library.program.bodies.image_work();
            timings
                .stages
                .push(serde_json::json!({"stage":"library-bodies","rows":rows,"decoded":decoded,"eager":library.program.bodies.len()-rows}));
            let (rows, decoded) = library.env.image_work();
            timings.stages.push(
                serde_json::json!({"stage":"library-elaboration","rows":rows,"decoded":decoded}),
            );
        }
        timings.mark("cleanup");
        // Never carry a suspect session forward after a failed comparison.
        let discard = result.as_ref().is_err_and(|failure| failure.code == 906);
        let snapshot = live.modules.snapshot().filter(|_| result.is_ok());
        live.modules.measure(&mut timings);
        live.modules.finish(discard);
        if discard {
            live.targets.clear();
        }
        let success = matches!(result, Ok(true));
        last = super::finish(options, &timings, result);
        let mut event = serde_json::json!({
            "event": "revision-complete", "revision": i + 1, "success": success,
        });
        if let Some(snapshot) = snapshot {
            event["snapshot"] = snapshot.into();
        }
        if options.timings {
            #[cfg(feature = "kv")]
            {
                event["cache"] = crate::kv::stats();
            }
            event["stages"] = std::mem::take(&mut timings.stages).into();
            timings.mark("summary");
            event["wall_ns"] = serde_json::json!(timings.wall);
        }
        println!("{event}");
        if io::stdout().flush().is_err() {
            return ExitCode::FAILURE;
        }
    }
    last
}

// A lookup selects a candidate only. The actual guards are store lineage,
// the validated library and declaration environment, and the body itself.
#[derive(Eq, PartialEq, Ord, PartialOrd)]
struct Key {
    manifest: PathBuf,
    bin: Option<String>,
    integration: Option<String>,
    test_build: bool,
}

impl From<&Options> for Key {
    fn from(options: &Options) -> Self {
        Self {
            manifest: options.manifest.clone().expect("resolved manifest"),
            bin: options.bin.clone(),
            integration: options.integration.clone(),
            test_build: options.test_build,
        }
    }
}

pub(super) struct Session<'lib> {
    pub(super) flags: &'lib HarnessOptions,
    library: &'lib Library,
    instances: Option<Arc<LibraryInstances>>,
    pub(super) modules: crate::pipeline::ModuleParses,
    targets: BTreeMap<Key, Target<'lib>>,
}

impl<'lib> Session<'lib> {
    pub(super) fn retain<'a>(&mut self, configs: impl Iterator<Item = &'a Options>) {
        let active: BTreeSet<_> = configs.map(Key::from).collect();
        self.targets.retain(|key, _| active.contains(key));
    }

    /// A pinned request is always the first request. Seed the sibling from
    /// the completed production frontend, then give one worker sole ownership.
    pub(super) fn take_frontend(&mut self, options: &Options) -> pipeline::FrontendSession {
        debug_assert!(self.modules.pinned());
        std::mem::take(&mut self.target(options).frontend)
    }

    pub(super) fn target(&mut self, options: &Options) -> &mut Target<'lib> {
        let make = || Target {
            frontend: Default::default(),
            library: self.library,
            instances: self.instances.clone(),
            live: None,
            published: Published::default(),
            bridges: None,
            #[cfg(feature = "jitter")]
            resources: &self.flags.resources,
        };
        let key = Key::from(options);
        // A fresh test target may have different feature selections and
        // numbering. Share candidates only, before its first load.
        #[cfg(feature = "kv")]
        let seed = if key.test_build && !self.targets.contains_key(&key) {
            let mut production = Key::from(options);
            production.test_build = false;
            self.targets
                .get(&production)
                .map(|sibling| sibling.frontend.bodies.portable_candidates())
        } else {
            None
        };
        let state = self.targets.entry(key).or_insert_with(make);
        #[cfg(feature = "kv")]
        if let Some(seed) = seed {
            state.frontend.bodies = seed;
        }
        // Worker forks seal a store layer. Bound lookup depth and avoid
        // retaining obsolete terms indefinitely in a long-running process.
        if state
            .frontend
            .terms
            .as_ref()
            .is_some_and(|s| s.lineage().len() >= 64)
        {
            // Only the source cache is independent of the Core store.
            // Admission, elaboration and publication all restart together.
            let mut fresh = make();
            fresh.frontend.bodies = std::mem::take(&mut state.frontend.bodies);
            *state = fresh;
        }
        state.frontend.modules = self.modules.clone();
        state
    }
}

pub(super) struct Target<'lib> {
    pub(super) frontend: crate::pipeline::FrontendSession,
    library: &'lib Library,
    instances: Option<Arc<LibraryInstances>>,
    live: Option<Admission<'lib>>,
    published: Published,
    bridges: Option<BridgeIndex>,
    #[cfg(feature = "jitter")]
    resources: &'lib crate::jit::Resources,
}

struct Admission<'lib> {
    search: ProofSearch,
    session: LiveSession<FillingSession<'lib, ProofSearch>>,
}

#[derive(Default)]
struct Published {
    direct: DirectPublication,
    reports: Option<Reports>,
}

struct Reports {
    source: Weak<proverb_erase::Program>,
    bridges: Vec<(String, String)>,
    indices: Vec<usize>,
    verified: VerifiedProgram,
}

struct BridgeIndex {
    signatures: proverb_core::chapter13::Signatures,
    paths: Vec<String>,
    slots: Vec<usize>,
}

impl Target<'_> {
    pub(super) fn bridge_slots(
        &mut self,
        input: &mut Chapter13,
        tests: &[Test],
        timings: &mut Timings,
    ) -> Result<Vec<usize>> {
        // A new signature can introduce a duplicate bridge anywhere.
        // Require the same complete signature table and test order.
        if let Some(old) = &self.bridges
            && old.paths.iter().eq(tests.iter().map(|t| &t.path))
            && old
                .signatures
                .client_changes(&input.program.fns)
                .is_some_and(|changes| changes.is_empty())
        {
            timings.reuse("source-bridge-index", 1, 0);
            return Ok(old.slots.clone());
        }
        let fns = &input.program.fns;
        let slots = super::bridge_indices(tests, fns.names().map(String::as_str))?;
        self.bridges = fns.shared_clients().then(|| BridgeIndex {
            signatures: fns.clone(),
            paths: tests.iter().map(|t| t.path.clone()).collect(),
            slots: slots.clone(),
        });
        timings.reuse("source-bridge-index", 0, 1);
        Ok(slots)
    }

    pub(super) fn check(
        &mut self,
        input: &mut Chapter13,
        loaded: &Metadata,
        options: &Options,
        timings: &mut Timings,
        flags: &HarnessOptions,
        validate: impl FnOnce(&proverb_core::chapter13::Program) -> Result<()>,
    ) -> Result<(VerifiedProgram, bool)> {
        // Return the store even when admission rejects the revision.
        self.frontend.terms = Some(std::mem::take(&mut input.store));
        let st = self.frontend.terms.as_mut().unwrap();
        let source = &input.source;
        let program = &mut input.program;
        let mut bodies = program.bodies.len() + program.erased_fns.len();
        let threads = pipeline::projection_threads(options.threads, loaded.restored_declarations);
        let schedule = proverb_work::Schedule {
            threads,
            requests: source.requests.as_ref(),
        };
        // Host entry synthesis may rename origins after loading. That
        // operation detaches the shared suffix and requires a local index.
        let local = OnceLock::new();
        let identities = if source.origins.shared_clients() {
            &loaded.declarations.scheduling
        } else {
            &local
        };
        let ready = identities.get().is_some();
        let plan = proverb_core::chapter13::check::BodySchedule {
            schedule,
            identity: &|name| {
                schedule.requests?;
                identities
                    .get_or_init(|| {
                        source
                            .origins
                            .iter()
                            .flat_map(|o| o.scheduling_keys())
                            .map(|(name, key)| (name.to_owned(), key))
                            .collect()
                    })
                    .get(name)
                    .copied()
            },
        };
        let reference = crate::build::proof_reference(source, options, timings, st, program);
        // The first load supplies this target's cache context. A live
        // target retains one search policy for the lifetime of its fills.
        let live = self.live.get_or_insert_with(|| {
            let search = crate::cache::proof_search(loaded.cache.as_ref());
            Admission {
                session: LiveSession::with_search(search.clone(), self.library.kernel.as_deref()),
                search,
            }
        });
        let result = timings.measure("chapter13-check", || {
            live.session.check_and_fill(st, program, plan)
        });
        timings.proof_plans(&live.search);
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
        let (kept, checked) = admitted.primitive_reuse;
        timings.reuse("primitive-bound", kept, checked);
        let reused = usize::from(admitted.admission_reused);
        timings.reuse("admitted-logic", reused, 1 - reused);
        let (kept, checked) = admitted.definition_reuse;
        timings.reuse("admitted-definition", kept, checked);
        timings.reuse(
            "checked-body",
            admitted.retained_checks,
            bodies - admitted.retained_checks,
        );
        crate::build::finish_chapter13_check(source, loaded, options, admitted.checked())?;
        validate(admitted.checked().program())?;
        // Compare the complete linked program before publication. The
        // reference independently discovers, lowers and links every instance.
        let reference = options.verify_incremental.then(|| {
            timings.measure("verify-erasure", || {
                proverb_erase::chapter13::erase_with(
                    admitted.checked(),
                    options.target,
                    options.erasure(),
                    1,
                )
            })
        });
        let before = source.requests.as_ref().map(|r| r.dispatched());
        let result = timings.measure("test-erase", || {
            let admitted = if loaded.cache.as_ref().is_some_and(|c| c.project_library) {
                admitted.project_client()
            } else {
                admitted
            };
            admitted.erase_with_library(
                options.target,
                options.erasure(),
                plan,
                self.instances.as_deref(),
            )
        });
        if let Some((requests, before)) = source.requests.as_ref().zip(before) {
            let jobs = requests.dispatched();
            timings.stages.push(serde_json::json!({
                "stage": "priority-dispatch", "ms": 0.0, "jobs": jobs, "erasure": jobs - before,
                "identity_index_built": !ready && identities.get().is_some(), "identity_index_retained":ready
            }));
        }
        if let Some(expected) = &reference {
            let same = match (&result, expected) {
                (Ok(live), Ok(clean)) => live.ir().matches(clean).is_ok(),
                (live, clean) => live.as_ref().err() == clean.as_ref().err(),
            };
            if !same {
                return Err(pipeline::Failure::mismatch("runtime program"));
            }
        }
        let revision = result.map_err(|e| backend_error(e.to_string()))?;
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
        let (publication, reuse) = timings.measure("test-verify-interface", || {
            publish(
                &mut self.published,
                #[cfg(feature = "jitter")]
                self.resources,
                &revision,
                &loaded.tests,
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
        let hit = matches!(reuse, Reuse::Image);
        timings.reuse("verified-interface", usize::from(hit), usize::from(!hit));
        if !loaded.tests.is_empty() {
            let bridge_hit = !matches!(reuse, Reuse::None);
            timings.reuse(
                "runtime-bridge-index",
                usize::from(bridge_hit),
                usize::from(!bridge_hit),
            );
        }
        if let Some(Ok(mut fresh)) = reference {
            timings.measure("verify-publication", || {
                publish_reports(&mut fresh, &loaded.tests)?;
                if verified.interface().program().matches(&fresh).is_err()
                    || proverb_codegen::Interface::new(&fresh, 1).is_err()
                {
                    return Err(pipeline::Failure::mismatch("published test program"));
                }
                Ok(())
            })?;
            super::verify_projection(
                revision.checked(),
                &fresh,
                &loaded.tests,
                flags,
                options,
                timings,
            )?;
        }
        Ok((verified, revision.closed_library))
    }
}

enum Reuse {
    Image,
    BridgeSlots,
    None,
}

fn publish(
    published: &mut Published,
    #[cfg(feature = "jitter")] resources: &crate::jit::Resources,
    revision: &Revision<'_>,
    tests: &[Test],
    threads: usize,
) -> Result<(Publication, Reuse)> {
    if tests.is_empty() {
        published.reports = None;
        return published
            .direct
            .publish(revision, threads)
            .map(|(publication, hit)| (publication, if hit { Reuse::Image } else { Reuse::None }))
            .map_err(backend_error);
    }
    let previous = &mut published.reports;
    // Publication changes linkage. Reuse only if both the immutable
    // linked input and the entire mapping of declared reports match.
    let source = Arc::downgrade(revision.ir());
    let matching = previous.as_ref().filter(|old| {
        old.bridges
            .iter()
            .map(|(p, b)| (p, b))
            .eq(tests.iter().map(|t| (&t.path, &t.bridge)))
    });
    if let Some(old) = matching.filter(|old| old.source.ptr_eq(&source)) {
        return Ok((
            Publication {
                verified: old.verified.clone(),
                retained_checks: revision.ir().functions.len(),
                reused_types: true,
                reused_foreign: true,
                copied_functions: 0,
            },
            Reuse::Image,
        ));
    }
    // Uniqueness depends on every candidate, including functions that
    // weren't bridges. A renamed non-bridge can introduce a duplicate.
    let ir = revision.ir();
    let retained = matching.filter(|old| {
        revision.patch_since(&old.source).is_some_and(|patch| {
            patch
                .replaced()
                .all(|(i, prior)| prior.is_some_and(|f| f.name == ir.functions[i].name))
        })
    });
    let indices = match retained {
        Some(old) => old.indices.clone(),
        None => super::bridge_indices(tests, ir.functions.iter().map(|f| f.name.as_str()))?,
    };
    let reuse = if retained.is_some() {
        Reuse::BridgeSlots
    } else {
        Reuse::None
    };
    // Always recheck the report shape, even for stable names.
    let exports = super::report_exports_at(ir, tests, &indices)?;
    // A retained runner pins its published program. Release it before
    // the publisher tries to patch that allocation in place.
    #[cfg(feature = "jitter")]
    if previous.is_some() {
        resources
            .retire()
            .map_err(|e| backend_error(format!("retiring Jitter image: {e:#}")))?;
    }
    let publication = VerifiedProgram::publish_revision(
        revision,
        exports,
        previous.take().map(|p| p.verified),
        threads,
    )
    .map_err(backend_error)?;
    *previous = Some(Reports {
        source,
        indices,
        bridges: tests
            .iter()
            .map(|t| (t.path.clone(), t.bridge.clone()))
            .collect(),
        verified: publication.verified.clone(),
    });
    Ok((publication, reuse))
}
