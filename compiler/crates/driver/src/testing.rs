//! Checked unit test discovery and a process-per-test C harness.

use crate::build::{Scratch, backend_error, cranelift_objects};
use crate::build_options::{Backend, Mode, Options};
use crate::manifest::Resolution;
use crate::package_graph::PackageGraph;
use crate::pipeline::{self, Failure, Loaded, PackageInput, Result};
use crate::timings::Timings;
use proverb_resolve::{PackageId, Resolved};
use proverb_syntax::{Kind, Node, Span, parse_module};
use proverb_types::Checked;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
#[path = "testing_artifacts.rs"]
mod artifacts;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use std::{fmt::Write, fs, thread};

#[derive(serde::Serialize, serde::Deserialize)]
pub struct Test {
    pub name: String,
    bridge: String,
    ignored: bool,
}

pub struct ReportWrapper {
    declaration: u32,
    test_name: String,
    name: String,
    span: Span,
}

pub type ReportWrappers = Vec<Vec<ReportWrapper>>;

// Check calls to private tests in their own modules through the normal source
// and core passes. No source identifier can refer to a generated wrapper.
pub fn add_report_wrappers(
    input: &mut proverb_resolve::organization::OrganizedCrate,
) -> Result<ReportWrappers> {
    let prefix = "proverb_test_bridge_";
    let mut used = std::collections::HashSet::new();
    for ((_, text), parsed) in input.source.files.iter().zip(&input.parsed) {
        for token in parsed.tree.all().filter(|node| node.kind() == Kind::Ident) {
            let name = token.text(text);
            if name.starts_with(prefix) {
                used.insert(name.to_owned());
            }
        }
    }
    let mut index = 0;
    let mut wrappers = Vec::new();
    for ((_, text), parsed) in input.source.files.iter_mut().zip(&mut input.parsed) {
        let mut module_wrappers = Vec::new();
        let mut suffix = String::new();
        for item in parsed.tree.root().children() {
            if item.kind() != Kind::FnItem
                || !has_attr(item, text, "test")
                || item.child(Kind::Block).is_none()
                || item.child(Kind::Extern).is_some()
                || item.child(Kind::Needs).is_some()
                || item.child(Kind::Gives).is_some()
            {
                continue;
            }
            let Some(name) = item.child(Kind::Ident) else {
                continue;
            };
            let test_name = name.text(text);
            let name = loop {
                let candidate = format!("{prefix}{index}");
                index += 1;
                if !used.contains(&candidate) {
                    break candidate;
                }
            };
            let start = text.len() + suffix.len();
            writeln!(
                suffix,
                "\npub extern fn {name}() -> ::std::test::NumericReport {{ ::std::test::__encode_report(::std::test::Termination::report(self::{test_name}())) }}"
            ).unwrap();
            let end = text.len() + suffix.len();
            module_wrappers.push(ReportWrapper {
                declaration: item.index(),
                test_name: test_name.into(),
                name,
                span: Span::new(start as u32, end as u32),
            });
        }
        if !suffix.is_empty() && parsed.diags.is_empty() {
            let generated = parse_module(&suffix);
            if let Some(diagnostic) = generated.diags.first() {
                return Err(backend_error(format!(
                    "compiler bug: invalid generated test report wrapper: {}",
                    diagnostic.message
                )));
            }
            parsed.tree.append_items(&generated.tree, text.len() as u32);
            text.push_str(&suffix);
        }
        wrappers.push(module_wrappers);
    }
    Ok(wrappers)
}

pub fn wrapper_failure(
    wrappers: &ReportWrappers,
    resolved: &Resolved,
    file: usize,
    diagnostic: &proverb_syntax::Diagnostic,
) -> Option<Failure> {
    let start = diagnostic.primary.span.start;
    let wrapper = wrappers
        .get(file)?
        .iter()
        .find(|wrapper| (wrapper.span.start..wrapper.span.end).contains(&start))?;
    let file = &resolved.world.files[file];
    let mut failure = Failure::new(
        904,
        format!(
            "cannot register test `{}` with std::test::Termination",
            wrapper.test_name
        ),
        format!(
            "Use an ordinary, non-generic test with no arguments and a concrete result implementing std::test::Termination. {}",
            diagnostic.message
        ),
    );
    failure.file = Some(file.path.clone().into());
    Some(failure)
}

fn has_attr(item: Node<'_>, text: &str, name: &str) -> bool {
    item.children().any(|child| {
        child.kind() == Kind::Attr
            && child
                .child(Kind::Ident)
                .is_some_and(|n| n.text(text) == name)
    })
}

/// Registration reads the selected headers. Wrapper checking separately
/// establishes the nominal return conversion on every changed program.
pub fn discovery_key(resolved: &Resolved, wrappers: &ReportWrappers) -> [u8; 32] {
    use crate::cache::encode;
    let mut key = blake3::Hasher::new();
    let world = &resolved.world;
    for (i, file) in world.files.iter().enumerate() {
        if world.module(file.module).package != PackageId(0) {
            continue;
        }
        for item in file
            .parsed
            .tree
            .root()
            .children()
            .filter(|item| has_attr(*item, &file.text, "test"))
        {
            let bridge = wrappers[i]
                .iter()
                .find(|wrapper| wrapper.declaration == item.index());
            encode(
                &mut key,
                &(
                    &world.module(file.module).path,
                    item.kind().name(),
                    item.child(Kind::Block).is_some(),
                    bridge.map(|w| &w.name),
                ),
            );
            for child in item.children().filter(|child| child.kind() != Kind::Block) {
                encode(&mut key, &(child.kind().name(), child.text(&file.text)));
            }
        }
    }
    *key.finalize().as_bytes()
}

pub fn discover(
    resolved: &Resolved,
    checked: &Checked,
    wrappers: &ReportWrappers,
) -> Result<Vec<Test>> {
    let world = &resolved.world;
    let mut tests = Vec::new();
    for (file_id, file) in world
        .files
        .iter()
        .enumerate()
        .filter(|(_, f)| world.module(f.module).package == PackageId(0))
    {
        for node in file
            .parsed
            .tree
            .all()
            .filter(|n| has_attr(*n, &file.text, "test"))
        {
            let fail = |detail| {
                let mut error = Failure::new(
                    904,
                    detail,
                    "Use a module-level ordinary function with no parameters, generic parameters or caller obligations.",
                );
                error.file = Some(file.path.clone().into());
                error
            };
            let item = world
                .module(file.module)
                .names
                .values()
                .flatten()
                .find(|id| {
                    let item = world.item(**id);
                    item.node == node.index() && std::ptr::eq(world.file(item.file), file)
                });
            let Some(id) = item else {
                return Err(fail("#[test] requires a named module-level function"));
            };
            let Some(id) = checked.sigs.fn_of_item.get(id) else {
                return Err(fail("#[test] requires a named module-level function"));
            };
            let signature = &checked.sigs.fns[id.0 as usize];
            if signature.logic
                || node.child(Kind::Extern).is_some()
                || !signature.params.is_empty()
                || !signature.generics.is_empty()
                || node.child(Kind::Block).is_none()
                || node.child(Kind::Needs).is_some()
                || node.child(Kind::Gives).is_some()
            {
                return Err(fail(
                    "#[test] requires an ordinary function without arguments, generics or contracts",
                ));
            }
            let report = wrappers[file_id]
                .iter()
                .find(|wrapper| wrapper.declaration == node.index())
                .ok_or_else(|| fail("test does not have a checked report conversion"))?;
            let prefix = world.module(file.module).path[1..].join("::");
            let name = if prefix.is_empty() {
                signature.name.clone()
            } else {
                format!("{prefix}::{}", signature.name)
            };
            tests.push(Test {
                name,
                bridge: report.name.clone(),
                ignored: has_attr(node, &file.text, "ignore"),
            });
        }
    }
    tests.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(tests)
}

#[derive(Default)]
struct HarnessOptions {
    filter: Option<String>,
    exact: bool,
    list: bool,
    no_run: bool,
    no_fail_fast: bool,
    ignored: bool,
    include_ignored: bool,
    require_match: bool,
    jobs: Option<usize>,
    timeout: Option<Duration>,
}

impl HarnessOptions {
    fn matches(&self, test: &Test) -> bool {
        (self.include_ignored || self.ignored == test.ignored)
            && self.filter.as_ref().is_none_or(|filter| {
                if self.exact {
                    *filter == test.name
                } else {
                    test.name.contains(filter)
                }
            })
    }
}

const HELP: &str = "usage: proverb test [--manifest-path PATH] [--lib | --bin NAME | --test NAME] [FILTER] [--no-run]\n\
    \x20      [-p NAME | --workspace] [--features NAMES] [--no-default-features]\n\
    \x20      [-- --exact --list --ignored --include-ignored --require-match --test-threads N --timeout D]\n";

fn arguments(args: &[String]) -> std::result::Result<(Options, HarnessOptions), String> {
    let mut flags = HarnessOptions::default();
    let mut build = Vec::new();
    let mut integration = None;
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--" => break,
            "--no-run" => flags.no_run = true,
            "--no-fail-fast" => flags.no_fail_fast = true,
            "--test" => {
                integration = Some(args.next().ok_or("--test needs a target name")?.clone())
            }
            "--lib"
            | "--no-default-features"
            | "--workspace"
            | "--timings"
            | "--locked"
            | "--offline"
            | "--frozen" => build.push(arg.clone()),
            "-j" | "--jobs" => {
                build.push("--threads".into());
                build.push(args.next().ok_or("--jobs needs a count")?.clone());
            }
            "--bin" | "--manifest-path" | "--cfg" | "--profile" | "--features" | "-p"
            | "--package" => {
                build.push(arg.clone());
                build.push(
                    args.next()
                        .ok_or_else(|| format!("{arg} needs a value"))?
                        .clone(),
                );
            }
            option if option.starts_with("--features=") || option.starts_with("--package=") => {
                build.push(arg.clone())
            }
            name if !name.starts_with('-') && flags.filter.is_none() => {
                flags.filter = Some(name.into())
            }
            _ => return Err(format!("unsupported test option {arg:?}")),
        }
    }
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--exact" => flags.exact = true,
            "--list" => flags.list = true,
            "--ignored" => flags.ignored = true,
            "--include-ignored" => flags.include_ignored = true,
            "--require-match" => flags.require_match = true,
            "--test-threads" | "--test-jobs" => {
                flags.jobs = Some(
                    args.next()
                        .and_then(|n| n.parse().ok())
                        .filter(|n| *n > 0)
                        .ok_or("test concurrency needs a positive count")?,
                );
            }
            "--timeout" => {
                let value = args.next().ok_or("--timeout needs a duration")?;
                let seconds: u64 = value
                    .strip_suffix('s')
                    .unwrap_or(value)
                    .parse()
                    .map_err(|_| "--timeout needs a number of seconds")?;
                if seconds == 0 {
                    return Err("--timeout must be positive".into());
                }
                flags.timeout = Some(Duration::from_secs(seconds));
            }
            _ => return Err(format!("unknown test harness option {arg:?}")),
        }
    }
    if flags.ignored && flags.include_ignored {
        return Err("use only one of --ignored and --include-ignored".into());
    }
    let mut options = Options::parse(Mode::Check, &build)?;
    if integration.is_some() && (options.lib || options.bin.is_some()) {
        return Err("select one target with --lib, --bin or --test".into());
    }
    options.integration = integration;
    Ok((options, flags))
}

pub fn command(args: &[String]) -> ExitCode {
    if args.iter().any(|a| a == "--help" || a == "-h") {
        print!("{HELP}");
        return ExitCode::SUCCESS;
    }
    let (options, flags) = match arguments(args) {
        Ok(parsed) => parsed,
        Err(e) => {
            eprintln!("error: {e}\n{HELP}");
            return ExitCode::from(2);
        }
    };
    let mut timings = Timings::new();
    let result = run(&options, flags, &mut timings);
    if options.timings {
        let mut report = timings.report(&options, matches!(result, Ok(true)), None);
        report["command"] = "test".into();
        Timings::print(&report);
    }
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(err) => {
            pipeline::render_failure(&err, &options);
            ExitCode::FAILURE
        }
    }
}

fn run(options: &Options, flags: HarnessOptions, timings: &mut Timings) -> Result<bool> {
    let mut inputs = Vec::new();
    let resolution = Resolution::load(options)?.ok_or_else(|| {
        Failure::new(
            903,
            "unit tests need Proverb.toml",
            "Select a manifest package.",
        )
    })?;
    let packages = resolution.select_packages(options)?;
    let mut production = Vec::new();
    let mut targets = Vec::new();
    let mut directories = Vec::new();
    for config in &packages {
        let (directory, normal, tests) = crate::manifest::test_targets(config)?;
        production.extend(normal);
        directories.extend(std::iter::repeat_n(directory, tests.len()));
        targets.extend(tests);
    }
    if production.is_empty() && targets.is_empty() {
        return Err(Failure::new(
            903,
            "no matching test targets in the selected packages",
            "Check the package and target selectors.",
        ));
    }
    // Production and test targets have separate feature unions. Validate both
    // before filtering or launching any target.
    if !production.is_empty() {
        let graph = PackageGraph::load(&production, &resolution)?;
        for (root, config) in production.iter().enumerate() {
            let package = PackageInput {
                resolution: &resolution,
                graph: &graph,
                root,
            };
            let loaded = pipeline::load(config, timings, &mut inputs, Some(package))?;
            check(&loaded, config, timings)?;
        }
    }
    let mut plans = Vec::new();
    if !targets.is_empty() {
        let graph = PackageGraph::load(&targets, &resolution)?;
        for (root, (config, directory)) in targets.into_iter().zip(directories).enumerate() {
            let package = PackageInput {
                resolution: &resolution,
                graph: &graph,
                root,
            };
            let loaded = pipeline::load(&config, timings, &mut inputs, Some(package))?;
            plans.push((loaded, config, directory));
        }
    }
    let mut checked = Vec::with_capacity(plans.len());
    for (loaded, config, _) in &plans {
        checked.push(check(loaded, config, timings)?);
    }
    let count = plans
        .iter()
        .map(|(loaded, _, _)| loaded.tests.iter().filter(|t| flags.matches(t)).count())
        .sum::<usize>();
    if count == 0 {
        if flags.require_match {
            return Err(Failure::new(
                904,
                "no tests match the selection",
                "Check the package, target and name filter.",
            ));
        }
        println!("running 0 tests");
        return Ok(true);
    }
    let mut results = true;
    for ((loaded, config, directory), checked) in plans.iter().zip(checked) {
        let tests: Vec<_> = loaded
            .tests
            .iter()
            .enumerate()
            .filter_map(|(i, test)| flags.matches(test).then_some(i))
            .collect();
        if flags.list {
            for test in &tests {
                println!("{}: test", loaded.tests[*test].name);
            }
            continue;
        }
        if tests.is_empty() {
            continue;
        }
        results &= run_target(loaded, &checked, &tests, directory, config, &flags, timings)?;
        if !results && !flags.no_fail_fast {
            break;
        }
    }
    Ok(results)
}

fn check<'p>(
    loaded: &'p Loaded,
    options: &Options,
    timings: &mut Timings,
) -> Result<proverb_erase::Checked<'p>> {
    loaded
        .checked(&loaded.program, options.threads, timings)
        .map_err(|e| {
            loaded
                .report_index_obligation(&e.message, options.json)
                .or_else(|| loaded.report_missing_scalar(&e.message, options.json))
                .unwrap_or_else(|| {
                    if e.kind == proverb_erase::ErrorKind::Rejected {
                        Failure::new(
                            900,
                            e.to_string(),
                            "The checked-core boundary rejected this program.",
                        )
                    } else {
                        backend_error(e.to_string())
                    }
                })
        })
}

fn run_target(
    loaded: &Loaded,
    checked: &proverb_erase::Checked<'_>,
    tests: &[usize],
    directory: &Path,
    options: &Options,
    flags: &HarnessOptions,
    timings: &mut Timings,
) -> Result<bool> {
    let scratch = Scratch::new(&directory.join("target/test/harness"))?;
    struct Cleanup<'a>(&'a Path);
    impl Drop for Cleanup<'_> {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(self.0);
        }
    }
    let _cleanup = Cleanup(&scratch.path);
    let (executable, entries) = build(loaded, checked, tests, options, &scratch, timings)?;
    if flags.no_run {
        println!("built test executable for {} selected tests", tests.len());
        return Ok(true);
    }

    let jobs = flags
        .jobs
        .unwrap_or_else(|| thread::available_parallelism().map_or(1, usize::from));
    let timeout = flags.timeout.unwrap_or(Duration::from_secs(60));
    let next = AtomicUsize::new(0);
    let (mut results, children) = timings.measure("test-children", || {
        thread::scope(|scope| {
            let mut workers = vec![];
            for _ in 0..jobs.min(tests.len()) {
                workers.push(scope.spawn(|| {
                    let mut out = Vec::new();
                    let mut timings = ChildTimings::default();
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= tests.len() {
                            break;
                        }
                        let id = tests[i];
                        let entry = entries
                            .binary_search(&id)
                            .expect("runner contains selected test");
                        out.push((
                            id,
                            child(
                                &executable,
                                entry,
                                id,
                                &scratch.path,
                                directory,
                                timeout,
                                &mut timings,
                            ),
                        ));
                    }
                    (out, timings)
                }));
            }
            let mut results = Vec::new();
            let mut timings = ChildTimings::default();
            for worker in workers {
                let (outcomes, worker) = worker.join().expect("test worker panicked");
                results.extend(outcomes);
                timings.startup += worker.startup;
                timings.execution += worker.execution;
            }
            (results, timings)
        })
    });
    timings.work("test-startup-work", children.startup.as_secs_f64() * 1000.0);
    timings.work(
        "test-execution-work",
        children.execution.as_secs_f64() * 1000.0,
    );
    results.sort_by_key(|(i, _)| *i);
    let mut ok = true;
    for (i, outcome) in results {
        let name = &loaded.tests[i].name;
        match outcome {
            Ok(None) => println!("test {name} ... ok"),
            Ok(Some(reason)) => {
                ok = false;
                println!("test {name} ... FAILED ({reason})");
                for stream in ["stdout", "stderr"] {
                    if let Err(error) =
                        show_capture(&capture_path(&scratch.path, i, stream), stream)
                    {
                        pipeline::render_failure(&error, options);
                    }
                }
            }
            Err(mut error) => {
                ok = false;
                error.message = format!("test `{name}`: {}", error.message);
                pipeline::render_failure(&error, options);
            }
        }
    }
    Ok(ok)
}

fn build(
    loaded: &Loaded,
    checked: &proverb_erase::Checked<'_>,
    tests: &[usize],
    options: &Options,
    scratch: &Scratch,
    timings: &mut Timings,
) -> Result<(PathBuf, Vec<usize>)> {
    let artifacts = artifacts::TestArtifacts::new(loaded.cache.as_ref(), options.release);
    let native = proverb_backend_cranelift::NativeOptions {
        optimize: options.release,
        retain_ir: false,
    };
    let source_key = loaded.frontend_key.and_then(|key| {
        let mut hash = blake3::Hasher::new();
        hash.update(&key);
        hash.update(options.backend.name().as_bytes());
        if options.backend == Backend::Cranelift {
            hash.update(
                proverb_backend_cranelift::object_context(&native)
                    .ok()?
                    .as_bytes(),
            );
        }
        Some(*hash.finalize().as_bytes())
    });
    if let Some(cached) = artifacts.reuse_runner(source_key, tests, scratch, timings)? {
        return Ok(cached);
    }
    let ir = timings
        .measure("test-erase", || {
            proverb_erase::erase(checked, options.threads)
        })
        .map_err(|e| backend_error(e.to_string()))?;
    let mut bindings = proverb_codegen::Options::model_memory();
    bindings.threads = options.threads;
    let wanted: std::collections::BTreeSet<_> = tests
        .iter()
        .map(|&i| loaded.tests[i].bridge.as_str())
        .collect();
    let bridges: std::collections::BTreeSet<_> = loaded
        .tests
        .iter()
        .map(|test| test.bridge.as_str())
        .collect();
    let roots: Vec<_> = ir
        .functions
        .iter()
        .enumerate()
        .filter_map(|(id, f)| {
            if let proverb_erase::Linkage::Export(symbol) = &f.linkage
                && (!bridges.contains(symbol.as_str()) || wanted.contains(symbol.as_str()))
            {
                Some(id)
            } else {
                None
            }
        })
        .collect();
    let prepared = timings
        .measure("test-native-prepare", || {
            proverb_codegen::Prepared::for_roots(&ir, &bindings, &roots)
        })
        .map_err(backend_error)?;
    let launcher = format!("{REPORT_ABI}{LAUNCHER}");
    let mut objects = vec![artifacts.compile("test-launcher", &launcher, scratch, timings)?];
    let mut source = if options.backend == Backend::Cranelift {
        objects.extend(cranelift_objects(
            &prepared, &native, None, loaded, scratch, timings,
        )?);
        REPORT_ABI.to_owned()
    } else {
        timings
            .measure("test-codegen-c", || {
                proverb_backend_c::emit_prepared(&prepared)
            })
            .map_err(backend_error)?
    };
    source.push_str("\n#include <stddef.h>\n");
    for &id in tests {
        writeln!(
            source,
            "extern NumericReport {}(void);",
            loaded.tests[id].bridge
        )
        .unwrap();
    }
    writeln!(source, "const size_t pv_test_count = {};", tests.len()).unwrap();
    source.push_str("NumericReport (*const pv_test_entries[])(void) = {\n");
    for &id in tests {
        writeln!(source, "  {},", loaded.tests[id].bridge).unwrap();
    }
    source.push_str("};\n");
    objects.push(artifacts.compile("test-table", &source, scratch, timings)?);
    let executable = artifacts.link(&objects, source_key, tests, scratch, timings)?;
    Ok((executable, tests.to_vec()))
}

const REPORT_ABI: &str = r#"#include <stdint.h>
typedef struct NumericReport {
  uint32_t failed;
  uint32_t code;
} NumericReport;
"#;

const LAUNCHER: &str = concat!(
    "#include <stdio.h>\n",
    "#include <stdlib.h>\n",
    r#"extern const size_t pv_test_count;
extern NumericReport (*const pv_test_entries[])(void);
int main(int argc, char **argv) {
  if (argc != 3) return 2;
  unsigned long index = strtoul(argv[1], NULL, 10);
  if (index >= pv_test_count) return 2;
  NumericReport outcome = pv_test_entries[index]();
  unsigned char bytes[5];
  size_t len;
  if (outcome.failed == 0) {
    bytes[0] = 'P';
    bytes[1] = '\n';
    len = 2;
  } else if (outcome.failed == 1) {
    uint32_t code = outcome.code;
    bytes[0] = 'F';
    for (size_t i = 0; i < 4; ++i) bytes[i + 1] = (unsigned char)(code >> (8 * i));
    len = 5;
  } else return 2;
  FILE *out = fopen(argv[2], "wb");
  if (!out) return 2;
  size_t written = fwrite(bytes, 1, len, out);
  int closed = fclose(out);
  return written == len && closed == 0 ? 0 : 2;
}
"#,
);

fn decode_frame(frame: &[u8]) -> std::result::Result<(), String> {
    match frame {
        b"P\n" => Ok(()),
        [b'F', a, b, c, d] => Err(format!(
            "error code {}",
            u32::from_le_bytes([*a, *b, *c, *d])
        )),
        _ => Err("missing or malformed test outcome".into()),
    }
}

fn capture_path(scratch: &Path, id: usize, stream: &str) -> PathBuf {
    scratch.join(format!("{stream}-{id}"))
}

fn show_capture(path: &Path, stream: &str) -> Result<()> {
    const LIMIT: usize = 8192;
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|file| file.take((LIMIT + 1) as u64).read_to_end(&mut bytes))
        .map_err(|e| Failure::io(path, e))?;
    if !bytes.is_empty() {
        let truncated = bytes.len() > LIMIT;
        bytes.truncate(LIMIT);
        println!("  {stream}:\n{}", String::from_utf8_lossy(&bytes));
        if truncated {
            println!("  [{stream} truncated]");
        }
    }
    Ok(())
}

// A failed test has a reason. An infrastructure error is a command diagnostic.
#[derive(Default)]
struct ChildTimings {
    startup: Duration,
    execution: Duration,
}

fn child(
    executable: &Path,
    selection: usize,
    id: usize,
    scratch: &Path,
    directory: &Path,
    timeout: Duration,
    timings: &mut ChildTimings,
) -> Result<Option<String>> {
    let report = scratch.join(format!("result-{id}"));
    let stdout = capture_path(scratch, id, "stdout");
    let stderr = capture_path(scratch, id, "stderr");
    let out = fs::File::create(&stdout).map_err(|e| Failure::io(&stdout, e))?;
    let err = fs::File::create(&stderr).map_err(|e| Failure::io(&stderr, e))?;
    let start = Instant::now();
    let mut child = Command::new(executable)
        .arg(selection.to_string())
        .arg(&report)
        .current_dir(directory)
        .stdin(Stdio::null())
        .stdout(out)
        .stderr(err)
        .spawn()
        .map_err(|e| {
            Failure::new(
                903,
                format!("cannot start test executable {}: {e}", executable.display()),
                "Check whether the test executable is available and runnable.",
            )
        })?;
    timings.startup += start.elapsed();
    let execution = Instant::now();
    let status = loop {
        let since_spawn = execution.elapsed();
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) => {}
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                timings.execution += since_spawn;
                return Err(Failure::new(
                    903,
                    format!(
                        "cannot wait for test executable {}: {e}",
                        executable.display()
                    ),
                    "Check whether the test process can be monitored.",
                ));
            }
        }
        if start.elapsed() >= timeout {
            let _ = child.kill();
            let _ = child.wait();
            timings.execution += since_spawn;
            return Ok(Some("timeout".into()));
        }
        thread::sleep(Duration::from_millis(5));
    };
    timings.execution += execution.elapsed();
    if !status.success() {
        return Ok(Some(status.to_string()));
    }
    let mut frame = Vec::new();
    let read = fs::File::open(report).and_then(|f| f.take(6).read_to_end(&mut frame));
    if read.is_err() {
        return Ok(Some("missing or malformed test outcome".into()));
    }
    Ok(decode_frame(&frame).err())
}
