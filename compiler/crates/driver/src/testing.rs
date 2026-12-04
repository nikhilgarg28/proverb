//! Checked unit test discovery and a process-per-test C harness.

use crate::build::{Scratch, backend_error, tool};
use crate::build_options::{Mode, Options};
use crate::manifest::Resolution;
use crate::package_graph::PackageGraph;
use crate::pipeline::{self, Failure, Loaded, PackageInput, Result};
use crate::timings::Timings;
use proverb_resolve::{PackageId, Resolved};
use proverb_syntax::{Kind, Node};
use proverb_types::Checked;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use std::{fmt::Write, fs, thread};

pub struct Test {
    pub name: String,
    core_name: String,
    ignored: bool,
}

fn has_attr(item: Node<'_>, text: &str, name: &str) -> bool {
    item.children().any(|child| {
        child.kind() == Kind::Attr
            && child
                .child(Kind::Ident)
                .is_some_and(|n| n.text(text) == name)
    })
}

pub fn discover(resolved: &Resolved, checked: &Checked) -> Result<Vec<Test>> {
    let world = &resolved.world;
    let root = world.packages[0].root;
    let mut tests = Vec::new();
    for file in world
        .files
        .iter()
        .filter(|f| world.module(f.module).package == PackageId(0))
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
            if !matches!(checked.sigs.interner.global_kind(signature.ret), proverb_types::Kind::Tuple(list)
                if checked.sigs.interner.global_list(list).is_empty())
            {
                return Err(fail(
                    "the current harness supports only unit-returning tests",
                ));
            }
            let prefix = world.module(file.module).path[1..].join("::");
            let name = if prefix.is_empty() {
                signature.name.clone()
            } else {
                format!("{prefix}::{}", signature.name)
            };
            let core_name = if file.module == root {
                name.clone()
            } else {
                format!("{}::{name}", world.packages[0].name)
            };
            tests.push(Test {
                name,
                core_name,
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
            "--lib" | "--no-default-features" | "--workspace" => build.push(arg.clone()),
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
    match run(&options, flags) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(err) => {
            pipeline::render_failure(&err, &options);
            ExitCode::FAILURE
        }
    }
}

fn run(options: &Options, flags: HarnessOptions) -> Result<bool> {
    let mut inputs = Vec::new();
    let mut timings = Timings::new();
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
        let graph = PackageGraph::load(&production)?;
        for (root, config) in production.iter().enumerate() {
            let package = PackageInput {
                resolution: &resolution,
                graph: &graph,
                root,
            };
            pipeline::load(config, &mut timings, &mut inputs, Some(package))?;
        }
    }
    let mut plans = Vec::new();
    if !targets.is_empty() {
        let graph = PackageGraph::load(&targets)?;
        for (root, (config, directory)) in targets.into_iter().zip(directories).enumerate() {
            let package = PackageInput {
                resolution: &resolution,
                graph: &graph,
                root,
            };
            let loaded = pipeline::load(&config, &mut timings, &mut inputs, Some(package))?;
            plans.push((loaded, config, directory));
        }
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
    for (loaded, config, directory) in plans {
        let tests: Vec<_> = loaded.tests.iter().filter(|t| flags.matches(t)).collect();
        if flags.list {
            for test in &tests {
                println!("{}: test", test.name);
            }
            continue;
        }
        if tests.is_empty() {
            continue;
        }
        results &= run_target(&loaded, &tests, &directory, &config, &flags)?;
        if !results && !flags.no_fail_fast {
            break;
        }
    }
    Ok(results)
}

fn run_target(
    loaded: &Loaded,
    tests: &[&Test],
    directory: &Path,
    options: &Options,
    flags: &HarnessOptions,
) -> Result<bool> {
    let scratch = Scratch::new(&directory.join("target/test/harness"))?;
    struct Cleanup<'a>(&'a Path);
    impl Drop for Cleanup<'_> {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(self.0);
        }
    }
    let _cleanup = Cleanup(&scratch.path);
    let executable = build(loaded, tests, options, &scratch)?;
    if flags.no_run {
        println!("built test executable for {} selected tests", tests.len());
        return Ok(true);
    }

    let jobs = flags
        .jobs
        .unwrap_or_else(|| thread::available_parallelism().map_or(1, usize::from));
    let timeout = flags.timeout.unwrap_or(Duration::from_secs(60));
    let next = AtomicUsize::new(0);
    let mut results = thread::scope(|scope| {
        let mut workers = vec![];
        for _ in 0..jobs.min(tests.len()) {
            workers.push(scope.spawn(|| {
                let mut out = Vec::new();
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= tests.len() {
                        break;
                    }
                    out.push((i, child(&executable, i, &scratch.path, directory, timeout)));
                }
                out
            }));
        }
        workers
            .into_iter()
            .flat_map(|w| w.join().expect("test worker panicked"))
            .collect::<Vec<_>>()
    });
    results.sort_by_key(|(i, _)| *i);
    let mut ok = true;
    for (i, outcome) in results {
        match outcome {
            Ok(()) => println!("test {} ... ok", tests[i].name),
            Err(reason) => {
                ok = false;
                println!("test {} ... FAILED ({reason})", tests[i].name);
            }
        }
    }
    Ok(ok)
}

fn build(
    loaded: &Loaded,
    tests: &[&Test],
    options: &Options,
    scratch: &Scratch,
) -> Result<PathBuf> {
    let checked =
        proverb_erase::Checked::new(&loaded.program).map_err(|e| backend_error(e.to_string()))?;
    let ir = proverb_erase::erase(&checked, options.threads)
        .map_err(|e| backend_error(e.to_string()))?;
    let bindings = proverb_codegen::Options::model_memory();
    let prepared = proverb_codegen::Prepared::new(&ir, &bindings).map_err(backend_error)?;
    let mut c = proverb_backend_c::emit_prepared(&prepared).map_err(backend_error)?;
    c.push_str(
        "\n#include <stdio.h>\n#include <stdlib.h>\n\
        int main(int argc, char **argv) {\n\
          if (argc != 3) return 2;\n\
          switch (strtoul(argv[1], NULL, 10)) {\n",
    );
    for (which, test) in tests.iter().enumerate() {
        let id = ir
            .functions
            .iter()
            .position(|f| {
                f.name == test.core_name
                    && f.body.is_some()
                    && f.params.is_empty()
                    && ir.types[f.result.0] == proverb_erase::Type::Unit
            })
            .ok_or_else(|| backend_error(format!("missing checked unit test `{}`", test.name)))?;
        writeln!(
            c,
            "  case {which}: {}(); break;",
            proverb_backend_c::c_function(id)
        )
        .unwrap();
    }
    c.push_str(
        "  default: return 2;\n  }\n\
        FILE *out = fopen(argv[2], \"wb\");\n\
        if (!out) return 2;\n\
        if (fwrite(\"P\\n\", 1, 2, out) != 2) return 2;\n\
        return fclose(out) == 0 ? 0 : 2;\n}\n",
    );
    let source = scratch.write("harness.c", c)?;
    let executable = scratch.path.join(if cfg!(windows) {
        "harness.exe"
    } else {
        "harness"
    });
    let cc = std::env::var_os("CC").unwrap_or_else(|| "cc".into());
    tool(
        Command::new(cc)
            .arg("-std=c11")
            .arg(&source)
            .arg("-o")
            .arg(&executable),
        "test harness compilation",
    )?;
    Ok(executable)
}

fn child(
    executable: &Path,
    id: usize,
    scratch: &Path,
    directory: &Path,
    timeout: Duration,
) -> std::result::Result<(), String> {
    let report = scratch.join(format!("result-{id}"));
    let output = scratch.join(format!("output-{id}"));
    let file = fs::File::create(&output).map_err(|e| e.to_string())?;
    let err = file.try_clone().map_err(|e| e.to_string())?;
    let start = Instant::now();
    let mut child = Command::new(executable)
        .arg(id.to_string())
        .arg(&report)
        .current_dir(directory)
        .stdin(Stdio::null())
        .stdout(file)
        .stderr(err)
        .spawn()
        .map_err(|e| e.to_string())?;
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) => {}
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(e.to_string());
            }
        }
        if start.elapsed() >= timeout {
            let _ = child.kill();
            let _ = child.wait();
            return Err("timeout".into());
        }
        thread::sleep(Duration::from_millis(5));
    };
    if !status.success() {
        let mut text = Vec::new();
        if let Ok(file) = fs::File::open(output) {
            let _ = file.take(8192).read_to_end(&mut text);
        }
        return Err(format!("{status} {}", String::from_utf8_lossy(&text)));
    }
    let mut frame = Vec::new();
    let read = fs::File::open(report).and_then(|f| f.take(3).read_to_end(&mut frame));
    if read.is_err() || frame != b"P\n" {
        return Err("missing or malformed test outcome".into());
    }
    Ok(())
}
