//! Repeated test requests with fixed compiler options. Each request still
//! goes through normal package resolution, diagnostics and launch checks.
use super::{HarnessOptions, Options, Test, Timings, backend_error, publish_reports};
use crate::pipeline::{self, Chapter13, Metadata, Result};
use proverb_codegen::VerifiedProgram;
use proverb_core::chapter13::check::FillingSession;
use proverb_elab::from_typed::FactSearch;
use proverb_erase::chapter13::{LiveSession, Revision};
use proverb_sysroot::Library;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::{Arc, Weak};

pub(super) fn serve(options: &Options, flags: &HarnessOptions) -> ExitCode {
    let library = match crate::sysroot::load(options.target.pointer_width.bits()) {
        Ok(lib) => lib,
        Err(err) => {
            pipeline::render_failure(&err, options);
            return ExitCode::FAILURE;
        }
    };
    let mut live = Session {
        flags,
        library: &library,
        targets: BTreeMap::new(),
    };
    let mut last = ExitCode::SUCCESS;
    for (i, line) in io::stdin().lines().enumerate() {
        match line.as_deref() {
            Ok("run") => {}
            Ok(_) => {
                eprintln!("error: send one `run` line per test request or close standard input");
                return ExitCode::from(2);
            }
            Err(e) => {
                eprintln!("error: cannot read the next test request: {e}");
                return ExitCode::FAILURE;
            }
        }
        let mut timings = Timings::new();
        let result = super::run(options, flags, &mut timings, Some(&mut live));
        let success = matches!(result, Ok(true));
        last = super::finish(options, &timings, result);
        let mut event = serde_json::json!({
            "event": "revision-complete", "revision": i + 1, "success": success,
        });
        if options.timings {
            event["stages"] = timings.stages.into();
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
    targets: BTreeMap<Key, Target<'lib>>,
}

impl<'lib> Session<'lib> {
    pub(super) fn retain<'a>(&mut self, configs: impl Iterator<Item = &'a Options>) {
        let active: BTreeSet<_> = configs.map(Key::from).collect();
        self.targets.retain(|key, _| active.contains(key));
    }

    pub(super) fn target(&mut self, options: &Options) -> &mut Target<'lib> {
        let make = || Target {
            frontend: Default::default(),
            library: self.library,
            live: LiveSession::with_search(FactSearch, self.library.kernel.as_deref()),
            published: None,
        };
        let state = self.targets.entry(options.into()).or_insert_with(make);
        // Worker forks seal a store layer. Bound lookup depth and avoid
        // retaining obsolete terms indefinitely in a long-running process.
        if state
            .frontend
            .terms
            .as_ref()
            .is_some_and(|s| s.lineage().len() >= 64)
        {
            *state = make();
        }
        state
    }
}

pub(super) struct Target<'lib> {
    pub(super) frontend: crate::pipeline::FrontendSession,
    library: &'lib Library,
    live: LiveSession<FillingSession<'lib, FactSearch>>,
    published: Option<Published>,
}

struct Published {
    source: Weak<proverb_erase::Program>,
    bridges: Vec<(String, String)>,
    verified: VerifiedProgram,
}

impl Target<'_> {
    pub(super) fn check(
        &mut self,
        input: &mut Chapter13,
        loaded: &Metadata,
        options: &Options,
        timings: &mut Timings,
        validate: impl FnOnce(&proverb_core::chapter13::Program) -> Result<()>,
    ) -> Result<VerifiedProgram> {
        // Return the store even when admission rejects the revision.
        self.frontend.terms = Some(std::mem::take(&mut input.store));
        let st = self.frontend.terms.as_mut().unwrap();
        let source = &input.source;
        let program = &mut input.program;
        let mut bodies = program.bodies.len() + program.erased_fns.len();
        let schedule = proverb_work::Schedule {
            threads: options.threads,
            requests: source.requests.as_ref(),
        };
        let mut identities = proverb_core::intern::FxMap::default();
        if schedule.requests.is_some() {
            identities.extend(
                source
                    .origins
                    .iter()
                    .filter_map(|o| Some((o.name.as_str(), o.identity?))),
            );
        }
        let plan = proverb_core::chapter13::check::BodySchedule {
            schedule,
            identity: &|name| identities.get(name).copied(),
        };
        let admitted = timings
            .measure("chapter13-check", || {
                self.live.check_and_fill(st, program, plan)
            })
            .map_err(|e| crate::build::chapter13_rejection(source, loaded, options, &e))?;
        if let Some(requests) = &source.requests {
            timings.stages.push(serde_json::json!({
                "stage": "priority-dispatch", "ms": 0.0, "jobs": requests.dispatched()
            }));
        }
        if self.library.kernel.is_some() {
            bodies -= self.library.program.bodies.len() + self.library.program.erased_fns.len();
        }
        timings.reuse(
            "checked-body",
            admitted.retained_checks,
            bodies - admitted.retained_checks,
        );
        crate::build::chapter13_warnings(source, loaded, options, admitted.checked())?;
        validate(admitted.checked().program())?;
        let revision = timings
            .measure("test-erase", || {
                admitted.erase(options.target, options.specialization(), options.threads)
            })
            .map_err(|e| backend_error(e.to_string()))?;
        timings.reuse(
            "erased-instance",
            revision.retained_instances,
            revision.lowered_instances,
        );
        let (verified, hit) = timings.measure("test-verify-interface", || {
            publish(
                &mut self.published,
                &revision,
                &loaded.tests,
                options.threads,
            )
        })?;
        timings.reuse("verified-interface", usize::from(hit), usize::from(!hit));
        Ok(verified)
    }
}

fn publish(
    previous: &mut Option<Published>,
    revision: &Revision<'_>,
    tests: &[Test],
    threads: usize,
) -> Result<(VerifiedProgram, bool)> {
    // Publication changes linkage. Reuse only if both the immutable
    // linked input and the entire mapping of declared reports match.
    let source = Arc::downgrade(revision.ir());
    if let Some(old) = previous.as_ref()
        && old.source.ptr_eq(&source)
        && old
            .bridges
            .iter()
            .map(|(p, b)| (p, b))
            .eq(tests.iter().map(|t| (&t.path, &t.bridge)))
    {
        return Ok((old.verified.clone(), true));
    }
    let verified = if tests.is_empty() {
        VerifiedProgram::for_revision(revision, None, threads).map_err(backend_error)?
    } else {
        let mut ir = (**revision.ir()).clone();
        publish_reports(&mut ir, tests)?;
        VerifiedProgram::new(ir, threads).map_err(backend_error)?
    };
    *previous = Some(Published {
        source,
        bridges: tests
            .iter()
            .map(|t| (t.path.clone(), t.bridge.clone()))
            .collect(),
        verified: verified.clone(),
    });
    Ok((verified, false))
}
