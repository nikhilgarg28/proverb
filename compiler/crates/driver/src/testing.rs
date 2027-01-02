//! Checked unit test discovery and a process-per-test C harness.

use crate::build::{Scratch, backend_error, cranelift_objects};
use crate::build_options::{Backend, Mode, Options};
use crate::exit::ExitCode;
use crate::manifest::Resolution;
use crate::package_graph::PackageGraph;
use crate::pipeline::additions;
use crate::pipeline::{self, Failure, Metadata, PackageInput, Result};
use crate::timings::Timings;
use proverb_core::chapter13::check::FunctionPositions;
use proverb_core::generics::instances::Instances;
use proverb_erase::chapter13::{Checked13, Erasure, LibraryInstances, assertions};
use proverb_resolve::Resolved;
use proverb_resolve::organization::FileInput;
use proverb_syntax::{Kind, Node, Span, parse_module};
use proverb_types::Checked;
use std::io::Read;

/// The help for an entry that takes roots otherwise than `fn.entry.roots`
/// allows.
pub(crate) const ROOTS_HELP: &str =
    "List each required root once by value in `needs`. Construct other resources in the test.";
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;
#[path = "testing_artifacts.rs"]
mod artifacts;
#[path = "testing_projection.rs"]
mod projection;
#[path = "testing_session.rs"]
mod requests;
use crate::session::{Key, Session};
pub(crate) use projection::verify_projection;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use std::{fmt::Write, fs, thread};

#[derive(Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Test {
    pub name: String,
    bridge: String,
    #[serde(default)]
    pub(crate) path: String,
    ignored: bool,
}

#[derive(Clone, PartialEq, Eq)]
pub struct ReportWrapper {
    declaration: u32,
    test_name: String,
    report_start: u32,
    name: String,
    span: Span,
}

impl ReportWrapper {
    // Callback expansion can move both the test and its generated bridge.
    pub(crate) fn remap(&mut self, indices: &[u32], translate: &dyn Fn(u32) -> u32) {
        self.declaration = indices[self.declaration as usize];
        self.report_start = translate(self.report_start);
        self.span = Span::new(translate(self.span.start), translate(self.span.end));
    }

    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    /// The node of the test, and a position in its generated caller.
    pub(crate) fn sites(&self) -> (u32, u32) {
        (self.declaration, self.report_start)
    }

    /// The same bridge where the test is another node and the generated
    /// caller stands `by` bytes further on.
    pub(crate) fn placed(&self, declaration: u32, by: i64) -> Self {
        let moved = |at: u32| (i64::from(at) + by) as u32;
        Self {
            declaration,
            report_start: moved(self.report_start),
            span: Span::new(moved(self.span.start), moved(self.span.end)),
            ..self.clone()
        }
    }

    pub(super) fn project(
        &mut self,
        edit: proverb_syntax::tree::TokenEdit,
        body: Option<proverb_syntax::tree::BodyEdit>,
    ) {
        if let Some(body) = body {
            self.declaration = body.index(self.declaration);
        }
        let relative = self.report_start - self.span.start;
        self.span = edit.span(self.span);
        self.report_start = self.span.start + relative;
    }
}

/// The bridges of one file. Its tree says where they are.
pub type FileWrappers = Arc<Vec<ReportWrapper>>;

/// Checked test bridges belong to the selected crate, which can be std
/// itself when the only client is the process harness.
#[derive(Clone, Default)]
pub struct ReportWrappers {
    pub standard: bool,
    pub files: Arc<Vec<FileWrappers>>,
}

impl ReportWrappers {
    fn package(&self, world: &proverb_resolve::World) -> proverb_resolve::PackageId {
        if self.standard {
            world.std.expect("test --std loaded the standard library")
        } else {
            world.root_package()
        }
    }

    /// The wrappers of the world's file `file`: none unless it is a file of
    /// the package being compiled, whose files follow the standard library's.
    fn by_file<'a>(
        &'a self,
        world: &proverb_resolve::World,
    ) -> impl Fn(usize) -> Option<&'a [ReportWrapper]> {
        let root = self.package(world);
        let own = |f: &proverb_resolve::File| world.module(f.module).package == root;
        let first = world.files.iter().position(own);
        let last = world.files.iter().rposition(own);
        move |file| {
            let place = file.checked_sub(first?)?;
            (Some(file) <= last).then(|| self.files.get(place).map_or(&[][..], |file| file))
        }
    }
}

pub(crate) const BRIDGE_PREFIX: &str = "proverb_test_bridge_";

// Check calls to private tests in their own modules through the normal source
// and core passes. No source identifier can refer to a generated wrapper.
pub fn add_report_wrappers(
    package: &str,
    files: &mut [Arc<FileInput>],
) -> Result<Vec<FileWrappers>> {
    let mut used = std::collections::HashSet::new();
    for file in &*files {
        let tokens = file.parsed.tree.all();
        for token in tokens.filter(|node| node.kind() == Kind::Ident) {
            let name = token.text(&file.text);
            if name.starts_with(BRIDGE_PREFIX) {
                used.insert(name.to_owned());
            }
        }
    }
    let files = files.iter_mut().map(|file| {
        let file = Arc::make_mut(file);
        let module = (package, &file.module.logical_path[..]);
        add_file_wrappers(module, &mut file.text, &mut file.parsed, &mut used).map(Arc::new)
    });
    files.collect()
}

/// Add the wrappers of the tests in one file after its source. The file is
/// that of this module in this package, and none of their names is `used`.
pub(crate) fn add_file_wrappers(
    (package, module): (&str, &[String]),
    text: &mut proverb_syntax::SourceText,
    parsed: &mut proverb_syntax::Parsed,
    used: &mut std::collections::HashSet<String>,
) -> Result<Vec<ReportWrapper>> {
    let mut wrappers = Vec::new();
    let mut suffix = String::new();
    for item in parsed.tree.root().children() {
        if item.kind() != Kind::FnItem
            || !has_attr(item, text, "test")
            || item.child(Kind::Block).is_none()
            || item.child(Kind::Extern).is_some()
            || item.child(Kind::Gives).is_some()
        {
            continue;
        }
        let Some(name) = item.child(Kind::Ident) else {
            continue;
        };
        let test_name = name.text(text);
        // Inserting a test elsewhere must not rename existing bridges.
        let mut hash = blake3::Hasher::new();
        crate::cache::encode(&mut hash, &(package, module, test_name));
        let mut name = format!("{BRIDGE_PREFIX}{}", hash.finalize().to_hex());
        while !used.insert(name.clone()) {
            name.push('_');
        }
        // Every bridge is an ordinary source caller. Only the checked
        // report interface gets an external name in report_exports.
        let needs = item.child(Kind::Needs).map_or("", |n| n.text(text));
        // A test may name the thread it runs on, `t` of `&Current<t>`, and
        // its bridge passes that on.
        let (generics, thread) = item
            .child(Kind::Generics)
            .map_or_else(Default::default, |n| {
                let names = n.children().filter_map(|p| p.child(Kind::Ident));
                let names: Vec<_> = names.map(|name| name.text(text)).collect();
                (n.text(text), format!("<{}>", names.join(", ")))
            });
        let start = text.len() + suffix.len();
        write!(
            suffix,
            "\npub fn {name}{generics}() -> ::std::test::NumericReport {needs} {{ ::std::test::__encode_report("
        ).unwrap();
        let report_start = (text.len() + suffix.len()) as u32;
        writeln!(
            suffix,
            "::std::test::Termination::report(self::{test_name}{thread}())) }}"
        )
        .unwrap();
        let end = text.len() + suffix.len();
        wrappers.push(ReportWrapper {
            declaration: item.index(),
            report_start,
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
        text.append_generated(&suffix);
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
    let wrapper = wrappers.by_file(&resolved.world)(file)?
        .iter()
        .find(|wrapper| (wrapper.span.start..wrapper.span.end).contains(&start))?;
    let file = &resolved.world.files[file];
    let mut failure = Failure::new(
        904,
        // Only the synthesized report call requires Termination. The
        // test itself can fail a generic requirement at a different span.
        if start == wrapper.report_start
            && diagnostic.code == proverb_types::codes::GENERIC_REQUIREMENT
        {
            format!(
                "test result does not implement std::test::Termination for `{}`",
                wrapper.test_name
            )
        } else {
            format!(
                "cannot register test `{}` with std::test::Termination",
                wrapper.test_name
            )
        },
        format!(
            "Use an ordinary, non-generic test with no arguments and a concrete result implementing std::test::Termination. {}",
            diagnostic.message
        ),
    );
    failure.file = Some(file.path.clone().into());
    Some(failure)
}

/// `#[test(ignore)]` or `#[test(ignore = "reason")]` (`test.selection`).
fn ignored_test(item: Node<'_>, text: &proverb_syntax::SourceText) -> bool {
    item.children()
        .filter(|child| child.kind() == Kind::Attr)
        .filter(|attr| {
            attr.child(Kind::Ident)
                .is_some_and(|n| n.text(text) == "test")
        })
        .any(|attr| {
            attr.children()
                .filter(|t| t.kind() == Kind::Ident)
                .any(|t| t.text(text) == "ignore")
        })
}

pub(crate) fn has_attr(item: Node<'_>, text: &proverb_syntax::SourceText, name: &str) -> bool {
    item.children().any(|child| {
        child.kind() == Kind::Attr
            && child
                .child(Kind::Ident)
                .is_some_and(|n| n.text(text) == name)
    })
}

/// The declarations with the attribute `test`, in order.
fn marked<'a>(file: &'a proverb_resolve::File) -> impl Iterator<Item = Node<'a>> {
    let tree = &file.parsed.tree;
    let mark = |n: &Node<'_>| {
        n.kind() == Kind::Attr
            && (n.child(Kind::Ident)).is_some_and(|n| n.text(&file.text) == "test")
    };
    let mut last = None;
    // The attributes of a declaration are among its first parts, so its
    // node is a few steps back.
    let owners = tree.all().filter(mark).filter_map(Node::parent);
    owners.filter(move |n| last.replace(n.index()) != Some(n.index()))
}

/// The tests of a program, in the order of their names, and what requests
/// find out about all of them. A session keeps the same list as long as it has
/// the same tests, so that a request need not go over it.
#[derive(Default)]
pub(crate) struct TestList {
    tests: Vec<Test>,
    matching: std::sync::Mutex<Option<(Selection, Arc<[usize]>)>>,
    roots: std::sync::Mutex<Option<Roots>>,
}

/// The functions that a runner of some of the tests can reach the program by.
struct Roots {
    exports: std::sync::Arc<[usize]>,
    tests: Vec<usize>,
    functions: std::sync::Arc<[usize]>,
}

impl std::ops::Deref for TestList {
    type Target = [Test];
    fn deref(&self) -> &[Test] {
        &self.tests
    }
}

impl TestList {
    /// Whether these are the same tests. A session that verifies its work
    /// finds them again in every revision.
    pub(crate) fn same(self: &std::sync::Arc<Self>, other: &std::sync::Arc<Self>) -> bool {
        std::sync::Arc::ptr_eq(self, other) || self.tests == other.tests
    }

    /// The positions of the tests that a selection has.
    fn matching(&self, selection: &Selection) -> Arc<[usize]> {
        let mut last = self.matching.lock().unwrap();
        if let Some((_, matching)) = last.as_ref().filter(|(known, _)| known == selection) {
            return matching.clone();
        }
        let tests = self.iter().enumerate();
        let matching = tests.filter_map(|(i, test)| selection.matches(test).then_some(i));
        let matching: Arc<[usize]> = matching.collect();
        *last = Some((selection.clone(), matching.clone()));
        matching
    }

    /// The positions of the tests that a command runs, or only builds.
    pub(crate) fn wanted(&self, flags: &HarnessOptions) -> Arc<[usize]> {
        if flags.list {
            return Arc::default();
        }
        let matching = self.matching(&flags.selection);
        let skipped = |i: &usize| flags.skip_ignored(&self[*i]);
        if !matching.iter().any(skipped) {
            return matching;
        }
        let wanted = matching.iter().copied().filter(|i| !skipped(i));
        wanted.collect()
    }

    /// Every function that `program` exports, but the report bridges of the
    /// tests that are not in `selected`.
    fn roots(
        &self,
        program: &proverb_codegen::VerifiedProgram,
        selected: &[usize],
    ) -> std::sync::Arc<[usize]> {
        let exports = program.exported_slots();
        let mut last = self.roots.lock().unwrap();
        // A patched program keeps this allocation only while it exports the
        // same functions, and it is given new names only for other tests.
        if let Some(last) = last.as_ref()
            && std::sync::Arc::ptr_eq(&last.exports, exports)
            && last.tests == selected
        {
            return last.functions.clone();
        }
        type Names<'a> = std::collections::BTreeSet<&'a str>;
        let wanted: Names<'_> = (selected.iter()).map(|&i| &*self[i].bridge).collect();
        let bridges: Names<'_> = self.iter().map(|test| &*test.bridge).collect();
        let functions = program.exported_functions();
        let functions = functions
            .filter(|(_, symbol)| !bridges.contains(symbol) || wanted.contains(symbol))
            .map(|(id, _)| id);
        let functions: std::sync::Arc<[usize]> = functions.collect();
        *last = Some(Roots {
            exports: exports.clone(),
            tests: selected.to_vec(),
            functions: functions.clone(),
        });
        functions
    }
}

/// The tests of a program, of all its files or of those that are other ones
/// than in the last revision.
pub(crate) fn discover(
    resolved: &Resolved,
    checked: &Checked,
    wrappers: &ReportWrappers,
    session: &mut Tests,
) -> Result<bool> {
    let world = &resolved.world;
    let wrappers = wrappers.by_file(world);
    let changed = session
        .files
        .update(resolved, |id, file| match wrappers(id) {
            Some(wrappers) => discover_in(resolved, checked, wrappers, id, file),
            None => Ok(vec![]),
        })?;
    if changed {
        let mut all: Vec<_> = session.files.values().flatten().cloned().collect();
        all.sort_by(|a, b| a.name.cmp(&b.name));
        session.all = std::sync::Arc::new(TestList {
            tests: all,
            ..TestList::default()
        });
    }
    Ok(changed)
}

/// The tests that a session knows, of each file and in the order of the
/// names.
#[derive(Default)]
pub(crate) struct Tests {
    files: pipeline::PerFile<Vec<Test>>,
    pub all: std::sync::Arc<TestList>,
}

fn discover_in(
    resolved: &Resolved,
    checked: &Checked,
    wrappers: &[ReportWrapper],
    file_id: usize,
    file: &proverb_resolve::File,
) -> Result<Vec<Test>> {
    let module = resolved.world.module(file.module);
    let mut tests = Vec::new();
    for node in marked(file) {
        let fail = |detail| {
            let mut error = Failure::new(
                904,
                detail,
                "Use a module-level ordinary function with no parameters, generic parameters or caller obligations.",
            );
            error.file = Some(file.path.clone().into());
            error
        };
        let name = node.child(Kind::Ident).map(|n| n.text(&file.text));
        let ids = name.and_then(|name| module.names.get(name));
        let item = ids.into_iter().flatten().find(|&&id| {
            let item = resolved.world.item(id);
            item.node == node.index() && item.file.0 as usize == file_id
        });
        let Some(id) = item.and_then(|id| checked.sigs.fn_of_item.get(id)) else {
            return Err(fail("a test must be a module-level function"));
        };
        let signature = &checked.sigs.fns[id.0 as usize];
        // The session addresses the declarations of its files.
        let own = |w: &&ReportWrapper| file.parsed.tree.address(w.declaration) == node.index();
        let report = wrappers.iter().find(own);
        if signature.logic
            || node.child(Kind::Extern).is_some()
            || !signature.params.is_empty()
            || !(signature.generics.is_empty()
                || pipeline::takes_thread(resolved, checked, signature))
            || node.child(Kind::Block).is_none()
            || (node.child(Kind::Needs).is_some() && report.is_none())
            || node.child(Kind::Gives).is_some()
        {
            return Err(fail(
                "#[test] requires an ordinary function without arguments, generics or contracts",
            ));
        }
        let report =
            report.ok_or_else(|| fail("test does not have a checked report conversion"))?;
        tests.push(Test {
            name: test_name(&module.path, &signature.name),
            bridge: report.name.clone(),
            path: format!("{}::{}", module.path.join("::"), report.name),
            ignored: ignored_test(node, &file.text),
        });
    }
    Ok(tests)
}

fn test_name(module: &[String], name: &str) -> String {
    let prefix = module[1..].join("::");
    if prefix.is_empty() {
        name.to_owned()
    } else {
        format!("{prefix}::{name}")
    }
}

/// Which tests to run, by their names and marks.
#[derive(Clone, Default, PartialEq)]
pub(crate) struct Selection {
    filters: Vec<String>,
    skips: Vec<String>,
    exact: bool,
    ignored: bool,
}

#[derive(Default)]
pub(crate) struct HarnessOptions {
    session: bool,
    selection: Selection,
    list: bool,
    no_run: bool,
    no_fail_fast: bool,
    include_ignored: bool,
    require_match: bool,
    jobs: Option<usize>,
    timeout: Option<Duration>,
    json: bool,
    nocapture: bool,
    show_output: bool,
}

impl Selection {
    fn matches(&self, test: &Test) -> bool {
        (!self.ignored || test.ignored) && self.matches_name(&test.name)
    }

    fn matches_name(&self, name: &str) -> bool {
        let matches_name = |filter: &String| {
            if self.exact {
                filter == name
            } else {
                name.contains(filter)
            }
        };
        (self.filters.is_empty() || self.filters.iter().any(matches_name))
            && !self.skips.iter().any(matches_name)
    }
}

impl HarnessOptions {
    fn skip_ignored(&self, test: &Test) -> bool {
        test.ignored && !self.selection.ignored && !self.include_ignored && !self.no_run
    }

    fn summary(&self, target: &Options, passed: usize, failed: usize, ignored: usize) {
        self.event(
            "summary",
            target,
            serde_json::json!({
                "passed": passed, "failed": failed, "ignored": ignored, "success": failed == 0,
            }),
        );
    }

    fn event(&self, event: &str, options: &Options, mut fields: serde_json::Value) {
        fields["event"] = event.into();
        fields["manifest"] = options
            .manifest
            .as_deref()
            .map(Path::display)
            .map(|path| path.to_string())
            .into();
        let (kind, name) = if let Some(test) = &options.integration {
            ("test", Some(test))
        } else if let Some(bin) = &options.bin {
            ("bin", Some(bin))
        } else {
            ("lib", None)
        };
        fields["target"] = serde_json::json!({ "kind": kind, "name": name });
        println!("{fields}");
    }
}

const HELP: &str = "usage: proverb test [CARGO OPTIONS] [FILTER ...] [-- HARNESS OPTIONS]
\
  --std                         test the checkout’s std/lib.prvb
  -p NAME | --workspace         select packages
\
  --lib | --bin NAME | --test NAME
\
  --features NAMES | --no-default-features
\
  --manifest-path PATH          select a manifest
\
  --json                        emit compiler diagnostics and test events as JSON
  --session                     repeat Chapter 13 tests on each run line from stdin (JSON events)
  --release                     use the release profile
  --cache | --no-cache          go on from earlier commands, or do everything again
                                (default: --cache, and --no-cache with --release)
  --jit | --aot                 compile the tests into memory, or write an executable
                                (default: --jit where it works, and --aot with --release)
\
  --no-run | --no-fail-fast
\
After --: [FILTER ...] --exact --skip FILTER --list --ignored --include-ignored
\
  --show-output --nocapture --format pretty|json --require-match
\
  --test-threads N --timeout D

After the results it checks the library without its tests, and the code that no
chosen test reaches, as `check` does.
";

fn arguments(args: &[String]) -> std::result::Result<(Options, HarnessOptions), String> {
    let mut flags = HarnessOptions::default();
    let mut build = Vec::new();
    let mut integration = None;
    let mut standard = false;
    let args: Vec<_> = args
        .iter()
        .flat_map(|arg| {
            if arg.starts_with("--")
                && let Some((flag, value)) = arg.split_once('=')
            {
                return vec![flag.to_owned(), value.to_owned()];
            }
            vec![arg.clone()]
        })
        .collect();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--" => break,
            "--std" => standard = true,
            "--no-run" => flags.no_run = true,
            "--session" => flags.session = true,
            "--release" => build.extend(["--profile".into(), "release".into()]),
            "--no-fail-fast" => flags.no_fail_fast = true,
            "--test" => {
                integration = Some(args.next().ok_or("--test needs a target name")?.clone())
            }
            "--verify-incremental"
            | "--cache"
            | "--no-cache"
            | "--jit"
            | "--aot"
            | "--json"
            | "--lib"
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
            name if !name.starts_with('-') => flags.selection.filters.push(name.into()),
            _ => return Err(format!("unsupported test option {arg:?}")),
        }
    }
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--exact" => flags.selection.exact = true,
            "--skip" => flags
                .selection
                .skips
                .push(args.next().ok_or("--skip needs a filter")?.clone()),
            "--show-output" => flags.show_output = true,
            "--nocapture" | "--no-capture" => flags.nocapture = true,
            "--format" => match args.next().map(String::as_str) {
                Some("json") => flags.json = true,
                Some("pretty") => flags.json = false,
                _ => return Err("--format needs pretty or json".into()),
            },
            "--list" => flags.list = true,
            "--ignored" => flags.selection.ignored = true,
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
            name if !name.starts_with('-') => flags.selection.filters.push(name.into()),
            _ => return Err(format!("unknown test harness option {arg:?}")),
        }
    }
    if flags.session {
        // Any other word on the cache comes later, and is wrong here.
        build.insert(0, "--cache".into());
    }
    let mut options = Options::parse(Mode::Test, &build)?;
    if flags.session && !options.cache {
        return Err("--session goes on from its earlier requests; leave out --no-cache".into());
    }
    if flags.session || options.json {
        flags.json = true;
        options.json = true;
    }
    if flags.selection.ignored && flags.include_ignored {
        return Err("use only one of --ignored and --include-ignored".into());
    }
    if flags.nocapture && (flags.json || flags.show_output) {
        return Err("--nocapture cannot be combined with JSON or --show-output".into());
    }
    if integration.is_some() && (options.lib || options.bin.is_some()) {
        return Err("select one target with --lib, --bin or --test".into());
    }
    if standard {
        if flags.session
            || integration.is_some()
            || options.lib
            || options.bin.is_some()
            || options.manifest.is_some()
            || options.workspace
            || !options.packages.is_empty()
            || !options.cfg.is_empty()
            || !options.features.is_empty()
            || !options.default_features
        {
            return Err("--std selects the standard library alone and cannot take package, feature, cfg or session options".into());
        }
        let cwd = std::env::current_dir().map_err(|e| e.to_string())?;
        let root = cwd
            .ancestors()
            .map(|dir| dir.join("std"))
            .find(|dir| dir.join("lib.prvb").is_file())
            .ok_or("test --std needs a checkout containing std/lib.prvb")?;
        options.standard = Some(root);
        options.lib = true;
        options.test_build = true;
    }
    options.integration = integration;
    Ok((options, flags))
}

pub fn command(args: &[String], main_ns: Option<u64>, session: &mut Session) -> ExitCode {
    if args.iter().any(|a| a == "--help" || a == "-h") {
        print!("{HELP}");
        return ExitCode::SUCCESS;
    }
    let (mut options, flags) = match arguments(args) {
        Ok(parsed) => parsed,
        Err(e) => {
            eprintln!("error: {e}\n{HELP}");
            return ExitCode::from(2);
        }
    };
    if session.ahead {
        if options.afresh() || flags.session {
            return ExitCode::SUCCESS;
        }
        options.ahead = true;
    }
    if flags.session {
        return requests::serve(&options, &flags, main_ns, session);
    }
    let mut timings = Timings::new();
    let result = session.serve(&options, |live| run(&options, &flags, &mut timings, live));
    finish(&options, &timings, result)
}

fn finish(options: &Options, timings: &Timings, result: Result<bool>) -> ExitCode {
    if options.timings {
        let mut report = timings.report(options, matches!(result, Ok(true)), None);
        report["command"] = "test".into();
        Timings::print(&report);
    }
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(err) => {
            pipeline::render_failure(&err, options);
            ExitCode::FAILURE
        }
    }
}

/// Loads the targets of one command.
struct Loader<'a> {
    resolution: &'a Resolution,
    flags: &'a HarnessOptions,
    inputs: pipeline::SourcePaths,
    /// Shared only across adjacent loads. A live target keeps its own
    /// successful graph inputs even if a sibling has different generics.
    instances: Option<Instances>,
    /// The packages that the targets with tests are built from, each the
    /// root of the unit at its place.
    tested: Option<PackageGraph>,
}

impl Loader<'_> {
    fn load(
        &mut self,
        (graph, root): (&PackageGraph, usize),
        options: &Options,
        timings: &mut Timings,
        live: Option<&mut Session>,
    ) -> Result<Target> {
        let package = PackageInput {
            resolution: self.resolution,
            graph,
            root,
        };
        // the sizes of generic Rust types may change with each edit, and a live
        // target keeps those that it has
        let key = (!package.generic_rust()).then(|| Key::new(options, &package));
        let live = live.zip(key.as_ref());
        let loaded = pipeline::load_in(
            options,
            timings,
            &mut self.inputs,
            Some(package),
            live.map(|(session, key)| (Some(self.flags), &mut session.target(key).frontend)),
            self.instances.as_mut(),
            pipeline::Consumer::TestRunner,
        )?;
        Ok(Target::new(loaded, key, options.clone()))
    }

    /// Load the targets with their tests, each to run in its directory.
    fn tests(
        &mut self,
        targets: Vec<(Options, PathBuf)>,
        timings: &mut Timings,
        mut live: Option<&mut Session>,
    ) -> Result<Vec<Pending>> {
        if targets.is_empty() {
            return Ok(vec![]);
        }
        let (configs, directories): (Vec<_>, Vec<_>) = targets.into_iter().unzip();
        let graph = PackageGraph::load(&configs, self.resolution)?;
        timings.mark("test-graph");
        let mut pending = vec![];
        for (root, (config, directory)) in configs.iter().zip(directories).enumerate() {
            let live = live.as_deref_mut();
            let target = self.load((&graph, root), config, timings, live)?;
            timings.mark("test-load");
            pending.push(Pending { target, directory });
        }
        self.tested = Some(graph);
        Ok(pending)
    }

    /// Whether the check of a library with its tests was also that of the
    /// library without them, the unit `root` of `graph`: the tests only add
    /// to it. A dump, an audit and a build that keeps nothing check both.
    fn is_checked(
        &mut self,
        (graph, root): (&PackageGraph, usize),
        options: &Options,
        tests: &[Pending],
        timings: &mut Timings,
        live: Option<&mut Session>,
    ) -> Result<bool> {
        let (Some(session), Some(tested)) = (live, &self.tested) else {
            return Ok(false);
        };
        let unit = &graph.units[root];
        if !unit.library
            || options.verify_incremental
            || options.types
            || options.trust_report.is_some()
        {
            return Ok(false);
        }
        let same = |at: &usize| {
            let other = &tested.units[*at];
            other.library && (&other.manifest, &other.root) == (&unit.manifest, &unit.root)
        };
        let Some(at) = (0..tests.len()).find(same) else {
            return Ok(false);
        };
        let Some(build) = &tests[at].target.loaded.metadata.additions else {
            return Ok(false);
        };
        if !additions::same_packages(&tested.reachable(at), &graph.reachable(root)) {
            return Ok(false);
        }
        let package = PackageInput {
            resolution: self.resolution,
            graph,
            root,
        };
        let key = Key::new(options, &package);
        let state = &mut session.target(&key).frontend;
        let inputs = &mut self.inputs;
        // Both builds of a library that a restart can restore a part of
        // select the same files, and only tests set them apart.
        let restored = tests[at].target.loaded.metadata.restored_declarations;
        let files = (restored.is_none())
            .then(|| pipeline::selected_files(options, package, state, timings, inputs));
        let files = files.transpose()?;
        let kept = &mut state.additions;
        let compare = || build.only_adds_to(files.as_ref(), kept, options.threads);
        let found = timings.measure("test-additions", compare);
        timings.reuse("compared-files", kept.compared.0, kept.compared.1);
        let Some(unused) = found else {
            return Ok(false);
        };
        build.report(&unused, kept, options)?;
        Ok(true)
    }

    /// Load and check the targets as others use them, without their tests,
    /// but for those that `tests` have covered.
    fn production(
        &mut self,
        configs: &[Options],
        tests: &[Pending],
        timings: &mut Timings,
        mut live: Option<&mut Session>,
    ) -> Result<Vec<Target>> {
        if configs.is_empty() {
            return Ok(vec![]);
        }
        let graph = PackageGraph::load(configs, self.resolution)?;
        timings.mark("production-graph");
        let mut checked = vec![];
        for (root, config) in configs.iter().enumerate() {
            let package = (&graph, root);
            let known = self.is_checked(package, config, tests, timings, live.as_deref_mut())?;
            timings.reuse("library-check", usize::from(known), usize::from(!known));
            if known {
                continue;
            }
            let mut target = self.load(package, config, timings, live.as_deref_mut())?;
            timings.mark("production-load");
            let live = live.as_deref_mut();
            check(&mut target, config, timings, live, None, self.flags)?;
            timings.mark("production-check");
            checked.push(target);
        }
        Ok(checked)
    }
}

fn run(
    options: &Options,
    flags: &HarnessOptions,
    timings: &mut Timings,
    live: Option<&mut Session>,
) -> Result<bool> {
    pipeline::once(|| run_targets(options, flags, timings, live))
}

fn run_targets(
    options: &Options,
    flags: &HarnessOptions,
    timings: &mut Timings,
    mut live: Option<&mut Session>,
) -> Result<bool> {
    if let Some(directory) = &options.standard {
        let complete = pipeline::Consumer::Complete;
        let loaded = pipeline::load(options, timings, &mut Default::default(), None, complete)?;
        let pending = Pending {
            target: Target::new(loaded, None, options.clone()),
            directory: directory.parent().unwrap().to_owned(),
        };
        return run_loaded(vec![pending], flags, timings, None, None, |_, _, _| {
            Ok(vec![])
        });
    }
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
    for config in &packages {
        let (directory, normal, tests) = crate::manifest::test_targets(config)?;
        production.extend(normal);
        targets.extend(tests.into_iter().map(|test| (test, directory.clone())));
    }
    if production.is_empty() && targets.is_empty() {
        return Err(Failure::new(
            903,
            "no matching test targets in the selected packages",
            "Check the package and target selectors.",
        ));
    }
    let pinned = (live.as_deref()).is_some_and(|session| session.modules.pinned());
    if pinned && (production.len() != 1 || targets.len() != 1) {
        return Err(Failure::new(
            903,
            "saved edits require one production and test target",
            "Select one library.",
        ));
    }
    timings.mark("manifest");
    let mut loader = Loader {
        resolution: &resolution,
        flags,
        inputs: Default::default(),
        instances: (production.len() + targets.len() > 1).then(Default::default),
        tested: None,
    };
    let pending = loader.tests(targets, timings, live.as_deref_mut())?;
    let library = (live.is_none() && pending.len() > 1).then(std::cell::OnceCell::new);
    // Production and test targets have separate feature unions, so each is
    // checked for itself. What is wrong with the library is mostly wrong with
    // its tests too, so these come first, and their results do not wait.
    run_loaded(
        pending,
        flags,
        timings,
        live,
        library,
        |tests, timings, live| loader.production(&production, tests, timings, live),
    )
}

/// A target that is loaded.
struct Target {
    loaded: pipeline::Loaded,
    /// `None` outside a package.
    key: Option<Key>,
    options: Options,
    /// where its functions are, once it is checked
    functions: Option<FunctionPositions>,
}

impl Target {
    fn new(loaded: pipeline::Loaded, key: Option<Key>, options: Options) -> Self {
        Self {
            loaded,
            key,
            options,
            functions: None,
        }
    }
}

/// A target with tests to run.
struct Pending {
    target: Target,
    /// where its tests run
    directory: PathBuf,
}

/// Check these targets and run their tests. Then check the targets of
/// `production`, and translate the code of all that no test reaches: a test
/// run says what is wrong wherever it is, but not before its results. If the
/// tests leave a core free, both go on at once.
fn run_loaded(
    mut pending: Vec<Pending>,
    flags: &HarnessOptions,
    timings: &mut Timings,
    mut live: Option<&mut Session>,
    library: Option<std::cell::OnceCell<LibraryInstances>>,
    production: impl FnOnce(&[Pending], &mut Timings, Option<&mut Session>) -> Result<Vec<Target>>,
) -> Result<bool> {
    let mut programs = Vec::with_capacity(pending.len());
    for Pending { target, .. } in &mut pending {
        let options = target.options.clone();
        let live = live.as_deref_mut();
        let library = library.as_ref();
        programs.push(check(target, &options, timings, live, library, flags)?);
        timings.mark("test-check");
    }
    drop(library);
    let pending = &pending[..];
    #[cfg(jit)]
    let (jitter, keep) = match &live {
        Some(session) => (session.jitter.clone(), true),
        None => (Arc::default(), false),
    };
    let tests = |timings: &mut Timings| {
        run_checked(
            pending,
            programs,
            flags,
            timings,
            #[cfg(jit)]
            (&jitter, keep),
        )
    };
    let rest = |timings: &mut Timings| -> Result<()> {
        let checked = production(pending, timings, live.as_deref_mut())?;
        if !flags.list {
            let tested = pending.iter().map(|pending| &pending.target);
            let alone = checked.is_empty();
            for target in checked.iter().chain(tested) {
                check_rest(target, alone, timings, live.as_deref_mut())?;
            }
            timings.mark("rest");
        }
        Ok(())
    };
    let selected = |pending: &Pending| {
        let tests = &pending.target.loaded.metadata.tests;
        tests.matching(&flags.selection).len()
    };
    let count: usize = pending.iter().map(selected).sum();
    // The parts of a request that is timed on the wall clock follow each other.
    if flags.list || count >= proverb_work::workers(0) || timings.wall.is_some() {
        let passed = tests(timings)?;
        rest(timings)?;
        return Ok(passed);
    }
    let (passed, (rest, messages)) = thread::scope(|scope| {
        let tests = move || {
            let mut timings = Timings::new();
            (tests(&mut timings), timings.stages)
        };
        let tests = thread::Builder::new()
            .stack_size(1 << 30)
            .spawn_scoped(scope, tests)
            .expect("a thread for the tests");
        let rest = pipeline::held(|| rest(timings));
        let (passed, stages) = tests
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        timings.stages.extend(stages);
        (passed, rest)
    });
    let passed = passed?;
    messages.print();
    rest?;
    Ok(passed)
}

fn run_checked(
    pending: &[Pending],
    programs: Vec<proverb_codegen::VerifiedProgram>,
    flags: &HarnessOptions,
    timings: &mut Timings,
    #[cfg(jit)] jitter: (&crate::jit::Resources, bool),
) -> Result<bool> {
    let count = pending
        .iter()
        .map(|pending| &pending.target.loaded.metadata.tests)
        .map(|tests| tests.matching(&flags.selection).len())
        .sum::<usize>();
    if count == 0 {
        if flags.require_match {
            return Err(Failure::new(
                904,
                "no tests match the selection",
                "Check the package, target and name filter.",
            ));
        }
        if !flags.no_run {
            if flags.json {
                println!(
                    "{}",
                    serde_json::json!({ "event": "summary", "selected": 0, "success": true })
                );
            } else {
                println!("running 0 tests");
            }
            return Ok(true);
        }
    }
    let mut results = true;
    for (pending, checked) in pending.iter().zip(&programs) {
        let target = &pending.target;
        let (loaded, config) = (&target.loaded.metadata, &target.options);
        let selected = &loaded.tests.matching(&flags.selection)[..];
        if flags.list {
            for &test in selected {
                let test = &loaded.tests[test];
                if flags.json {
                    flags.event(
                        "discovered",
                        config,
                        serde_json::json!({
                            "name": test.name, "ignored": test.ignored,
                        }),
                    );
                } else {
                    println!("{}: test", test.name);
                }
            }
            continue;
        }
        let mut tests = Vec::with_capacity(selected.len());
        let mut ignored = 0;
        for &id in selected {
            let test = &loaded.tests[id];
            if flags.skip_ignored(test) {
                ignored += 1;
                if flags.json {
                    flags.event(
                        "finished",
                        config,
                        serde_json::json!({
                            "name": test.name, "status": "ignored",
                        }),
                    );
                } else {
                    println!("test {} ... ignored", test.name);
                }
            } else {
                tests.push(id);
            }
        }
        if tests.is_empty() && !flags.no_run {
            if flags.json && ignored > 0 {
                flags.summary(config, 0, 0, ignored);
            }
            continue;
        }
        results &= run_target(
            pending,
            checked,
            (&tests, ignored),
            flags,
            timings,
            #[cfg(jit)]
            jitter,
        )?;
        if !results && !flags.no_fail_fast {
            break;
        }
    }
    Ok(results)
}

/// The functions of an elaborated program that the launcher enters it by.
pub(crate) struct Bridges {
    tests: std::sync::Arc<TestList>,
    fns: proverb_core::chapter13::Signatures,
    /// By test.
    at: Vec<usize>,
    slots: std::collections::BTreeSet<usize>,
    /// Those that the last command wanted.
    roots: Option<(Arc<[usize]>, proverb_erase::chapter13::Roots)>,
}

impl Bridges {
    /// Find them, and refuse one whose signature the launcher cannot call.
    pub(crate) fn new(
        tests: &std::sync::Arc<TestList>,
        fns: &proverb_core::chapter13::Signatures,
        at: impl Fn(&str) -> Option<usize>,
    ) -> Result<Self> {
        let all: Vec<_> = tests.iter().collect();
        let slots = bridge_slots(&all, at, fns.names().map(String::as_str))?;
        for (test, &i) in tests.iter().zip(&slots) {
            proverb_codegen::validate_entry_roots(&fns[i].1, &format!("test `{}`", test.name))
                .map_err(|message| Failure::new(904, message, ROOTS_HELP))?;
        }
        Ok(Self {
            tests: tests.clone(),
            fns: fns.clone(),
            slots: slots.iter().copied().collect(),
            at: slots,
            roots: None,
        })
    }

    /// Where the runner of these tests enters the program.
    pub(crate) fn roots(
        &mut self,
        wanted: &Arc<[usize]>,
        checked: &Checked13<'_>,
    ) -> std::result::Result<proverb_erase::chapter13::Roots, proverb_erase::Error> {
        if let Some((_, roots)) = self.roots.as_ref().filter(|(last, _)| last == wanted) {
            return Ok(roots.clone());
        }
        let names = wanted.iter().map(|&i| self.fns[self.at[i]].0.as_str());
        let roots = checked.roots(names)?;
        self.roots = Some((wanted.clone(), roots.clone()));
        Ok(roots)
    }

    /// Whether they are the ones of another revision too. A test gets a host
    /// entry, or loses it, only when its bridge has another signature.
    pub(crate) fn follow(
        &mut self,
        tests: &std::sync::Arc<TestList>,
        fns: &proverb_core::chapter13::Signatures,
    ) -> bool {
        let same = self.tests.same(tests)
            && !(fns.changed_positions(&self.fns).iter()).any(|i| self.slots.contains(i));
        if same {
            self.fns = fns.clone();
        }
        same
    }

    /// Filling in proofs must leave their signatures alone.
    pub(crate) fn unchanged(&self, filled: &proverb_core::chapter13::Program) -> Result<()> {
        let changed = filled.fns.changed_positions(&self.fns);
        if changed.iter().any(|i| self.slots.contains(i)) {
            return Err(backend_error(
                "test bridge signature changed during proof filling".into(),
            ));
        }
        Ok(())
    }
}

/// The function the launcher calls for each test: its host entry, or its
/// report bridge where that takes no roots. A session says where it keeps the
/// functions that it knows (`at`). Without that, look through all their names.
pub(crate) fn bridge_slots<'a>(
    tests: &[&Test],
    at: impl Fn(&str) -> Option<usize>,
    names: impl Iterator<Item = &'a str>,
) -> Result<Vec<usize>> {
    let mut entry = String::new();
    let mut slot = |t: &&Test| {
        entry.clone_from(&t.path);
        entry.push_str(proverb_elab::entry::TEST_ENTRY);
        at(&entry).or_else(|| at(&t.path))
    };
    let known: Option<_> = tests.iter().map(&mut slot).collect();
    known.map_or_else(|| bridge_indices(tests, names), Ok)
}

// Resolve exactly once per stage in test order. The index stays proportional
// to the test count, even with a large library and a single test.
fn bridge_indices<'a>(tests: &[&Test], names: impl Iterator<Item = &'a str>) -> Result<Vec<usize>> {
    if tests.is_empty() {
        return Ok(Vec::new());
    }
    let mut wanted: std::collections::HashMap<_, _> =
        tests.iter().map(|t| (t.path.as_str(), [None; 2])).collect();
    for (i, name) in names.enumerate() {
        let entry = name.strip_suffix(proverb_elab::entry::TEST_ENTRY);
        if let Some(slots) = wanted.get_mut(entry.unwrap_or(name))
            && slots[usize::from(entry.is_some())].replace(i).is_some()
        {
            return Err(backend_error(format!(
                "duplicate checked test bridge {name}"
            )));
        }
    }
    tests
        .iter()
        .map(|t| {
            let [bridge, entry] = wanted.remove(t.path.as_str()).unwrap_or_default();
            entry
                .or(bridge)
                .ok_or_else(|| backend_error(format!("missing checked test bridge for {}", t.name)))
        })
        .collect()
}

// The source wrapper has passed the same checks as the test. Publish only
// that exact definition, after checking the two words our launcher reads.
fn report_exports(
    ir: &proverb_erase::Program,
    tests: &[&Test],
) -> Result<proverb_codegen::Exports> {
    let indices = bridge_indices(tests, ir.functions.iter().map(|f| f.name.as_str()))?;
    report_exports_at(ir, tests, &indices)
}

pub(crate) fn report_exports_at(
    ir: &proverb_erase::Program,
    tests: &[&Test],
    indices: &[usize],
) -> Result<proverb_codegen::Exports> {
    use proverb_erase::Type;
    let mut exports = proverb_codegen::Exports::default();
    assert_eq!(tests.len(), indices.len());
    for (test, &i) in tests.iter().zip(indices) {
        let invalid = || backend_error(format!("invalid checked report bridge for {}", test.name));
        let f = &ir.functions[i];
        if f.body.is_none() || !f.params.is_empty() {
            return Err(invalid());
        }
        let Type::Struct(record) = ir.types[f.result.0] else {
            return Err(invalid());
        };
        let d = &ir.structs[record];
        if !d.copy
            || !d.discard
            || d.has_erased_fields
            || !d
                .fields
                .iter()
                .map(|x| (x.name.as_str(), &ir.types[x.ty.0]))
                .eq([("failed", &Type::U32), ("code", &Type::U32)])
        {
            return Err(invalid());
        }
        exports.structs.insert(record, "NumericReport".into());
        exports.functions.insert(i, test.bridge.clone());
    }
    Ok(exports)
}

pub(crate) fn publish_reports(ir: &mut proverb_erase::Program, tests: &[&Test]) -> Result<()> {
    report_exports(ir, tests)?.apply(ir).map_err(backend_error)
}

/// A test whose report bridge takes roots is run as `main` is (RFC 0080
/// D7): the launcher calls an entry that has std's `start` grant the roots
/// to the bridge. A test may take roots only once each, by value
/// (`fn.entry.roots`).
pub(crate) fn host_entry(
    functions: &proverb_elab::entry::Functions<'_>,
    test: &Test,
    grants: &proverb_elab::entry::Grants<'_>,
) -> Result<Option<proverb_elab::entry::Entry>> {
    use proverb_elab::entry::{TEST_ENTRY, host_entry};
    let entry = host_entry(functions, &test.path, grants, true).map_err(|roots| {
        let message = roots.message(&format!("test `{}`", test.name));
        Failure::new(904, message, ROOTS_HELP)
    })?;
    Ok(entry.map(|(sig, body)| (format!("{}{TEST_ENTRY}", test.path), sig, body)))
}

/// Whether a function with this path can be a test's report bridge.
pub(crate) fn is_bridge(path: &str) -> bool {
    let name = path.rsplit("::").next().unwrap_or(path);
    name.starts_with(BRIDGE_PREFIX)
}

fn check(
    target: &mut Target,
    options: &Options,
    timings: &mut Timings,
    live: Option<&mut Session>,
    batch: Option<&std::cell::OnceCell<LibraryInstances>>,
    flags: &HarnessOptions,
) -> Result<proverb_codegen::VerifiedProgram> {
    let pipeline::Loaded {
        core: input,
        metadata: loaded,
        ..
    } = &mut target.loaded;
    // Diagnose invalid declarations before the generated call can
    // fail (e.g. trying to forward the same root twice). The bridge
    // is still checked normally before we publish any entry.
    if let Some((session, key)) = live.zip(target.key.as_ref()) {
        let state = session.target(key);
        let headers = Some(&*state.headers);
        crate::build::check_headers(&input.source, loaded, options, timings, None, headers)?;
        let wanted = crate::session::Wanted::Tests(flags);
        let (verified, functions) = state.check(input, loaded, options, timings, wanted)?;
        target.functions = Some(functions);
        return Ok(verified);
    }
    crate::build::check_headers(&input.source, loaded, options, timings, None, None)?;
    let mut bridges = Bridges::new(&loaded.tests, &input.program.fns, |_| None)?;
    let checked = crate::build::check_chapter13(
        &input.source,
        loaded,
        options,
        timings,
        &mut input.store,
        &mut input.program,
    )?;
    bridges.unchanged(checked.program())?;
    let policy = options.erasure();
    let batch = batch.filter(|_| !loaded.generic_rust());
    let library = batch.and_then(|slot| {
        let kernel = input.source.library_kernel.as_ref()?;
        Some(slot.get_or_init(|| LibraryInstances::new(kernel.clone(), options.target, policy)))
    });
    let wanted = loaded.tests.wanted(flags);
    let tests: Vec<_> = wanted.iter().map(|&i| &loaded.tests[i]).collect();
    let fail = |e| crate::build::unsupported(e, &input.source, loaded, options.json);
    let roots = bridges.roots(&wanted, &checked).map_err(fail)?;
    let fresh = |threads| {
        let erase = |rust: Option<&_>| {
            Erasure::new(&checked, options.target, policy)?
                .with_rust(rust)
                .collect_roots(&roots, threads)
        };
        loaded.erase(erase, fail, true)
    };
    let erased = timings.measure("erase", || match library {
        Some(cache) => {
            let threads = options.threads;
            let found = cache.collect(&checked, Some(&roots), options.target, policy, threads);
            found.map_err(fail)
        }
        None => fresh(options.threads).map(|ir| (ir, 0)),
    });
    if options.verify_incremental && library.is_some() {
        let reference = timings.measure("verify-erasure", || fresh(1));
        if erased.as_ref().ok().map(|(ir, _)| ir) != reference.as_ref().ok() {
            return Err(Failure::mismatch("runtime program"));
        }
    }
    let (mut ir, hits) = erased?;
    timings.reuse("erased-instance", hits, ir.functions.len() - hits);
    publish_reports(&mut ir, &tests)?;
    if options.verify_incremental && !loaded.generic_rust() {
        verify_projection(&checked, &ir, &tests, &roots, options, timings)?;
    }
    target.functions = Some(checked.functions().clone());
    timings
        .measure("verify-interface", || {
            proverb_codegen::VerifiedProgram::new(ir, options.threads)
        })
        .map_err(backend_error)
}

/// Translate what the tests that were asked for do not reach. Only after
/// that can future requests reuse what is known of a target. `alone` says
/// that no other target of the request was checked than those with tests.
fn check_rest(
    target: &Target,
    alone: bool,
    timings: &mut Timings,
    live: Option<&mut Session>,
) -> Result<()> {
    let functions = target.functions.clone().expect("a target that is checked");
    let (input, loaded) = (&target.loaded.core, &target.loaded.metadata);
    let options = &target.options;
    let publish = || {
        let cache = loaded.cache.as_ref();
        cache.and_then(|cache| cache.publish_components())
    };
    if let Some((session, key)) = live.zip(target.key.as_ref()) {
        let state = session.target(key);
        state.check_rest(input, loaded, options, functions, timings)?;
        let id = publish();
        state
            .frontend
            .modules
            .published(id, options.test_build && !alone);
        return Ok(());
    }
    let checked = Checked13::again(&input.store, &input.program, functions);
    let rest = timings.measure("erase-rest", || {
        let erase = |rust: Option<&_>| {
            Erasure::new(&checked, options.target, options.erasure())?
                .with_rust(rust)
                .beside(input.source.library_kernel.as_deref())
                .collect(options.threads)
        };
        let fail = |e| crate::build::unsupported(e, &input.source, loaded, options.json);
        loaded.erase(erase, fail, false)
    })?;
    proverb_codegen::VerifiedProgram::new(rest, options.threads).map_err(backend_error)?;
    publish();
    Ok(())
}

#[derive(serde::Serialize)]
struct Assertion<'a> {
    file: &'a str,
    line: usize,
    column: usize,
    expression: &'a str,
}

/// Only failed assertions need source. Resolve the entire batch in one
/// pass, so a reused native image can still report an edited line or
/// changed whitespace. Skip ambiguous or unavailable origins.
fn assertion_locations<'a>(
    loaded: &'a Metadata,
    program: &proverb_core::chapter13::Program,
    failed: impl Iterator<Item = u64>,
) -> std::collections::HashMap<u64, Assertion<'a>> {
    use proverb_core::chapter13::{self as c, lookup::declared};
    use std::collections::{HashMap, HashSet};
    let wanted: HashSet<_> = failed.collect();
    if wanted.is_empty() {
        return HashMap::new();
    }
    let mut locations = HashMap::new();
    let mut seen = HashSet::new();
    let mut files = HashMap::new();
    for (i, owner) in program.bodies.names().enumerate() {
        let Some(origin) = declared(&loaded.origins, owner) else {
            continue;
        };
        let body = program.bodies.read(i);
        c::erase::statements(&body, |stmt, path| {
            let c::Stmt::Assign {
                p: c::Place::Loc { x },
                ..
            } = stmt
            else {
                return;
            };
            if !matches!(c::erase::target(stmt).map(|f| &f.callee), Some(c::Callee::Fn { g }) if g == assertions::ASSERT)
            {
                return;
            }
            let site = assertions::site(owner, x);
            if !wanted.contains(&site) {
                return;
            }
            if !seen.insert(site) {
                locations.remove(&site);
                return;
            }
            let Some(node) = origin.origins.value_at(path) else {
                return;
            };
            let file = &loaded.files[origin.file as usize];
            let span = file.span_of(node.0);
            let file: &proverb_resolve::File = file;
            let source = files.entry(origin.file).or_insert_with(|| file.source());
            let (line, column) = source.line_col(span.start);
            if let Some(expression) = file.text.get(span.start as usize..span.end as usize) {
                locations.insert(
                    site,
                    Assertion {
                        file: &file.path,
                        line,
                        column,
                        expression,
                    },
                );
            }
        });
    }
    locations
}

fn run_target(
    pending: &Pending,
    checked: &proverb_codegen::VerifiedProgram,
    (tests, ignored): (&[usize], usize),
    flags: &HarnessOptions,
    timings: &mut Timings,
    #[cfg(jit)] (jitter, keep): (&crate::jit::Resources, bool),
) -> Result<bool> {
    let target = &pending.target;
    let (loaded, options) = (&target.loaded.metadata, &target.options);
    if options.ahead && (!options.jit || flags.no_run) {
        return Ok(true);
    }
    let directory = &*pending.directory;
    let target = match &options.manifest {
        Some(manifest) => crate::manifest::target_root(manifest)?,
        None => directory.join("target"),
    };
    let scratch = Scratch::new(&target.join("test/harness"))?;
    struct Cleanup<'a>(&'a Path);
    impl Drop for Cleanup<'_> {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(self.0);
        }
    }
    let _cleanup = Cleanup(&scratch.path);
    timings.mark("selection");
    let runner = build(
        loaded,
        checked,
        tests,
        options,
        &scratch,
        timings,
        #[cfg(jit)]
        (options.jit && !flags.no_run).then_some(jitter),
    )?;
    #[cfg(jit)]
    if options.ahead {
        if let Runner::Jitter(image) = runner {
            image.finish(keep.then_some(jitter), timings);
        }
        return Ok(true);
    }
    if flags.no_run {
        if flags.json {
            flags.event(
                "built",
                options,
                serde_json::json!({ "selected": tests.len() }),
            );
        } else {
            println!("built test executable for {} selected tests", tests.len());
        }
        return Ok(true);
    }

    let jobs = flags.jobs.unwrap_or_else(|| proverb_work::workers(0));
    let timeout = flags.timeout.unwrap_or(Duration::from_secs(60));
    #[cfg(jit)]
    let test_names = &loaded.tests;
    let next = AtomicUsize::new(0);
    timings.mark("runner-ready");
    let (mut results, children) = timings.measure("test-children", || {
        thread::scope(|scope| {
            let mut workers = vec![];
            for _ in 0..jobs.min(tests.len()) {
                workers.push(scope.spawn(|| {
                    let mut out = Vec::new();
                    let mut timings = ChildTimings::default();
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        if i >= tests.len() || crate::abandoned() {
                            break;
                        }
                        let id = tests[i];
                        let start = Instant::now();
                        let outcome = match &runner {
                            #[cfg(jit)]
                            Runner::Jitter(image) => {
                                let result = match image.run(&test_names[id].bridge, timeout) {
                                    Ok(code) => Ok(code.map(TestFailure::Code)),
                                    Err(e) if e.is::<jitter::isolate::TestTimeout>() => {
                                        Ok(Some(TestFailure::Process("timeout".into())))
                                    }
                                    Err(e) => match e.downcast::<jitter::isolate::TestAbort>() {
                                        Ok(abort) => guest_abort(abort, flags.nocapture),
                                        Err(e) => Err(backend_error(format!("Jitter test: {e:#}"))),
                                    },
                                };
                                timings.execution += start.elapsed();
                                result
                            }
                            Runner::Aot((executable, entries)) => {
                                let entry = entries
                                    .binary_search(&id)
                                    .expect("runner contains selected test");
                                child(
                                    executable,
                                    entry,
                                    id,
                                    &scratch.path,
                                    directory,
                                    (timeout, flags.nocapture),
                                    &mut timings,
                                )
                            }
                        };
                        out.push((id, outcome, start.elapsed()));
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
    timings.mark("children");
    timings.work("test-startup-work", children.startup.as_secs_f64() * 1000.0);
    timings.work(
        "test-execution-work",
        children.execution.as_secs_f64() * 1000.0,
    );
    let captured = match runner {
        Runner::Aot(_) => !flags.nocapture,
        #[cfg(jit)]
        Runner::Jitter(image) => {
            image.finish(keep.then_some(jitter), timings);
            false // isolated diagnostics arrive with the outcome
        }
    };
    timings.mark("runner-finish");
    if crate::abandoned() {
        return Ok(false);
    }
    results.sort_by_key(|(i, _, _)| *i);
    let assertions = assertion_locations(
        loaded,
        &pending.target.loaded.core.program,
        results
            .iter()
            .filter_map(|(_, outcome, _)| outcome.as_ref().ok()?.as_ref()?.site()),
    );
    let mut failures = 0;
    for (i, outcome, duration) in results {
        let name = &loaded.tests[i].name;
        let assertion = outcome
            .as_ref()
            .ok()
            .and_then(|r| r.as_ref())
            .and_then(TestFailure::site)
            .and_then(|site| assertions.get(&site));
        let (status, failure) = match &outcome {
            Ok(None) => ("ok", None),
            Ok(Some(reason)) => ("failed", Some(reason.message())),
            Err(error) => ("error", Some(error.message.clone())),
        };
        if failure.is_some() {
            failures += 1;
        }
        let captures = if !captured && !flags.nocapture {
            match &outcome {
                #[cfg(jit)]
                Ok(Some(TestFailure::Abort(_, message))) => Some((
                    Capture::default(),
                    Capture {
                        text: (*message).into(),
                        truncated: false,
                    },
                )),
                _ if flags.json => Some((Capture::default(), Capture::default())),
                _ => None,
            }
        } else if captured && (flags.json || flags.show_output || failure.is_some()) {
            let read = |stream| capture(&capture_path(&scratch.path, i, stream));
            match (read("stdout"), read("stderr")) {
                (Ok(stdout), Ok(stderr)) => Some((stdout, stderr)),
                _ if outcome.is_err() => None,
                (Err(error), _) | (_, Err(error)) => return Err(error),
            }
        } else {
            None
        };
        if flags.json {
            let code = match &outcome {
                Ok(Some(TestFailure::Code(code))) => Some(*code),
                _ => None,
            };
            let mut event = serde_json::json!({
                "name": name, "status": status, "duration_seconds": duration.as_secs_f64(),
                "diagnostic": failure, "code": code,
                "stdout": captures.as_ref().map(|(out, _)| out),
                "stderr": captures.as_ref().map(|(_, err)| err),
            });
            if let Some(assertion) = assertion {
                event["assertion"] = serde_json::json!(assertion);
            }
            flags.event("finished", options, event);
            timings.mark("report");
        } else {
            match outcome {
                Ok(None) => println!("test {name} ... ok"),
                Ok(Some(reason)) => println!("test {name} ... FAILED ({})", reason.message()),
                Err(mut error) => {
                    error.message = format!("test `{name}`: {}", error.message);
                    pipeline::render_failure(&error, options);
                }
            }
            if let Some(a) = assertion {
                eprintln!(
                    "{}:{}:{}: assertion failed: {}",
                    a.file, a.line, a.column, a.expression
                );
            }
            if let Some((stdout, stderr)) = captures {
                stdout.show("stdout");
                stderr.show("stderr");
            }
        }
    }
    let ok = failures == 0;
    if flags.json {
        flags.summary(options, tests.len() - failures, failures, ignored);
    }
    Ok(ok)
}

enum Runner {
    Aot((PathBuf, Vec<usize>)),
    #[cfg(jit)]
    Jitter(Box<crate::jit::Runner>),
}

fn build(
    loaded: &Metadata,
    checked: &proverb_codegen::VerifiedProgram,
    tests: &[usize],
    options: &Options,
    scratch: &Scratch,
    timings: &mut Timings,
    #[cfg(jit)] jitter: Option<&crate::jit::Resources>,
) -> Result<Runner> {
    let link_arguments = loaded.link_arguments();
    let artifacts =
        artifacts::TestArtifacts::new(loaded.cache.as_ref(), options.release, &link_arguments);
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
    #[cfg(jit)]
    let jitter = jitter.filter(|_| options.backend == Backend::Cranelift);
    #[cfg(jit)]
    let use_jitter = jitter.is_some();
    #[cfg(not(jit))]
    let use_jitter = false;
    // What an earlier command linked is not what `--jit` asks for.
    if !use_jitter
        && let Some(cached) = artifacts.reuse_runner(source_key, tests, scratch, timings)?
    {
        timings.mark("aot-reuse");
        return Ok(Runner::Aot(cached));
    }
    timings.stages.push(serde_json::json!({
        "stage":"runner-lookup", "ms":0.0, "toolchain_probed":artifacts.probed_toolchain(),
    }));
    timings.mark("runner-lookup");
    let interface = checked.interface();
    let bindings = crate::build::bindings(interface.program(), loaded, options);
    let roots = loaded.tests.roots(checked, tests);
    let prepared = timings
        .measure("test-native-prepare", || {
            proverb_codegen::Prepared::for_roots(interface, &bindings, &roots)
        })
        .map_err(|error| crate::build::preparation_error(error, loaded, options))?;
    timings.mark("runtime-closure");
    let reused = prepared.reused_selection();
    timings.reuse("runtime-closure", usize::from(reused), usize::from(!reused));
    #[cfg(jit)]
    if let Some(resources) = jitter {
        let wanted: std::collections::BTreeSet<_> = tests
            .iter()
            .map(|&i| loaded.tests[i].bridge.as_str())
            .collect();
        let started = std::time::Instant::now();
        let resources = (resources, loaded.cache.as_ref().and_then(|c| c.database()));
        let result =
            crate::jit::Runner::prepare(resources, checked, &prepared, &wanted, &native, timings);
        timings.add("jitter-prepare", started.elapsed().as_secs_f64() * 1000.);
        if let Some(image) =
            result.map_err(|e| backend_error(format!("preparing Jitter image: {e:#}")))?
        {
            return Ok(Runner::Jitter(image.into()));
        }
        timings.add("jitter-fallback", 0.);
    }
    let launcher = format!("{REPORT_ABI}{LAUNCHER}");
    let mut objects = vec![artifacts.compile("test-launcher", &launcher, scratch, timings)?];
    if options.backend == Backend::Cranelift {
        objects.extend(cranelift_objects(
            &prepared, &native, None, loaded, scratch, timings,
        )?);
        let entries: Vec<_> = tests
            .iter()
            .map(|&id| loaded.tests[id].bridge.as_str())
            .collect();
        let table = timings
            .measure("test-table", || {
                proverb_backend_cranelift::emit_address_table(
                    &native,
                    "pv_test_entries",
                    "pv_test_count",
                    &entries,
                )
            })
            .map_err(backend_error)?;
        objects.push(scratch.write("test-table.o", table)?);
    } else {
        let mut source = timings
            .measure("test-codegen-c", || {
                proverb_backend_c::emit_prepared(&prepared)
            })
            .map_err(backend_error)?;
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
        if tests.is_empty() {
            // No report bridge means code generation can omit the report type.
            // The table still has the same type as the declaration in the launcher.
            source.push_str("struct NumericReport;\n");
            source.push_str("struct NumericReport (*const pv_test_entries[])(void) = {\n  NULL,\n");
        } else {
            source.push_str("NumericReport (*const pv_test_entries[])(void) = {\n");
        }
        for &id in tests {
            writeln!(source, "  {},", loaded.tests[id].bridge).unwrap();
        }
        source.push_str("};\n");
        objects.push(artifacts.compile("test-table", &source, scratch, timings)?);
    }
    timings.mark("aot-objects");
    let executable = artifacts.link(&objects, source_key, tests, scratch, timings)?;
    timings.mark("aot-link");
    Ok(Runner::Aot((executable, tests.to_vec())))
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
// Diagnostic only. A passing result must come from a normal exit and
// the ordinary Report frame. The assertion still calls abort.
static const char *report_path;
void pv_test_assertion(uint64_t site) {
  FILE *out = fopen(report_path, "wb");
  if (!out) return;
  unsigned char bytes[9] = {'A'};
  for (size_t i = 0; i < 8; ++i) bytes[i + 1] = (unsigned char)(site >> (8 * i));
  fwrite(bytes, 1, sizeof bytes, out);
  fclose(out);
}
int main(int argc, char **argv) {
  if (argc != 3) return 2;
  unsigned long index = strtoul(argv[1], NULL, 10);
  if (index >= pv_test_count) return 2;
  report_path = argv[2];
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

#[derive(Debug)]
enum TestFailure {
    #[cfg(jit)]
    Abort(jitter::isolate::TestAbort, &'static str),
    Code(u32),
    Assertion(u64, String),
    Process(String),
}

#[cfg(jit)]
fn guest_abort(abort: jitter::isolate::TestAbort, nocapture: bool) -> Result<Option<TestFailure>> {
    let message = proverb_backend_cranelift::abort_message(if assertions::is_site(abort.0) {
        4
    } else {
        abort.0
    })
    .ok_or_else(|| backend_error(format!("unknown Jitter abort message {}", abort.0)))?;
    if nocapture {
        eprint!("{message}");
    }
    Ok(Some(TestFailure::Abort(abort, message)))
}

impl TestFailure {
    fn site(&self) -> Option<u64> {
        match self {
            Self::Assertion(site, _) => Some(*site),
            #[cfg(jit)]
            Self::Abort(abort, _) if assertions::is_site(abort.0) => Some(abort.0),
            _ => None,
        }
    }

    fn message(&self) -> String {
        match self {
            #[cfg(jit)]
            Self::Abort(reason, _) => reason.to_string(),
            Self::Code(code) => format!("error code {code}"),
            Self::Process(reason) | Self::Assertion(_, reason) => reason.clone(),
        }
    }
}

fn decode_frame(frame: &[u8]) -> Option<TestFailure> {
    match frame {
        b"P\n" => None,
        [b'F', a, b, c, d] => Some(TestFailure::Code(u32::from_le_bytes([*a, *b, *c, *d]))),
        _ => Some(TestFailure::Process(
            "missing or malformed test outcome".into(),
        )),
    }
}

fn capture_path(scratch: &Path, id: usize, stream: &str) -> PathBuf {
    scratch.join(format!("{stream}-{id}"))
}

#[derive(serde::Serialize, Default)]
struct Capture {
    text: String,
    truncated: bool,
}

impl Capture {
    fn show(&self, stream: &str) {
        if !self.text.is_empty() {
            println!("  {stream}:\n{}", self.text);
        }
        if self.truncated {
            println!("  [{stream} truncated]");
        }
    }
}

fn capture(path: &Path) -> Result<Capture> {
    const LIMIT: usize = 8192;
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|file| file.take((LIMIT + 1) as u64).read_to_end(&mut bytes))
        .map_err(|e| Failure::io(path, e))?;
    let truncated = bytes.len() > LIMIT;
    bytes.truncate(LIMIT);
    Ok(Capture {
        text: String::from_utf8_lossy(&bytes).into_owned(),
        truncated,
    })
}

// A failed test has a reason. An infrastructure error is a command diagnostic.
#[derive(Default)]
struct ChildTimings {
    startup: Duration,
    execution: Duration,
}

// A pidfd becomes readable on exit without taking ownership of the
// status. Always go back through Child::try_wait, including after a
// signal or timeout, so one path decides the result and reaps the child.
#[cfg(target_os = "linux")]
fn exit_notification(child: &std::process::Child, remaining: Duration) -> bool {
    use rustix::event::{PollFd, PollFlags, poll};
    use rustix::process::{Pid, PidfdFlags, pidfd_open};

    let Ok(timeout) = remaining.try_into() else {
        return false;
    };
    let Ok(fd) = pidfd_open(Pid::from_child(child), PidfdFlags::empty()) else {
        return false;
    };
    let mut fds = [PollFd::new(&fd, PollFlags::IN)];
    match poll(&mut fds, Some(&timeout)) {
        Ok(0) | Err(rustix::io::Errno::INTR) => true,
        Ok(_) => fds[0].revents().contains(PollFlags::IN),
        Err(_) => false,
    }
}

#[cfg(all(test, target_os = "linux"))]
#[test]
fn child_notification_leaves_status_for_the_runner() {
    let mut child = Command::new("cat").stdin(Stdio::piped()).spawn().unwrap();
    let supported = exit_notification(&child, Duration::ZERO);
    assert!(child.try_wait().unwrap().is_none());
    drop(child.stdin.take());
    if supported {
        assert!(exit_notification(&child, Duration::from_secs(5)));
        assert!(child.try_wait().unwrap().unwrap().success());
    } else {
        assert!(child.wait().unwrap().success());
    }
}

fn child(
    executable: &Path,
    selection: usize,
    id: usize,
    scratch: &Path,
    directory: &Path,
    (timeout, nocapture): (Duration, bool),
    timings: &mut ChildTimings,
) -> Result<Option<TestFailure>> {
    let report = scratch.join(format!("result-{id}"));
    let stream = |stream| {
        if nocapture {
            return Ok(Stdio::inherit());
        }
        let path = capture_path(scratch, id, stream);
        fs::File::create(&path)
            .map(Stdio::from)
            .map_err(|error| Failure::io(&path, error))
    };
    let out = stream("stdout")?;
    let err = stream("stderr")?;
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
        let remaining = timeout.saturating_sub(start.elapsed());
        if remaining.is_zero() {
            let _ = child.kill();
            let _ = child.wait();
            timings.execution += since_spawn;
            return Ok(Some(TestFailure::Process("timeout".into())));
        }
        #[cfg(target_os = "linux")]
        if exit_notification(&child, remaining) {
            continue;
        }
        // Older kernels and hosts where pidfds are unavailable.
        thread::sleep(remaining.min(Duration::from_millis(5)));
    };
    timings.execution += execution.elapsed();
    let mut frame = Vec::new();
    let read = fs::File::open(report).and_then(|f| f.take(10).read_to_end(&mut frame));
    if !status.success() {
        if read.is_ok()
            && let [b'A', bytes @ ..] = frame.as_slice()
            && let Ok(bytes) = bytes.try_into()
        {
            let site = u64::from_le_bytes(bytes);
            if assertions::is_site(site) {
                return Ok(Some(TestFailure::Assertion(site, status.to_string())));
            }
        }
        return Ok(Some(TestFailure::Process(status.to_string())));
    }
    if read.is_err() {
        return Ok(decode_frame(&[]));
    }
    Ok(decode_frame(&frame))
}
