//! Checked unit test discovery and a process-per-test C harness.

use crate::build::{Scratch, backend_error, cranelift_objects};
use crate::build_options::{Backend, Mode, Options};
use crate::manifest::Resolution;
use crate::package_graph::PackageGraph;
use crate::pipeline::{self, Chapter13, Failure, Metadata, PackageInput, Result};
use crate::timings::Timings;
use proverb_core::generics::instances::Instances;
use proverb_erase::chapter13::{Erasure, LibraryInstances, assertions};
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
use std::process::{Command, ExitCode, Stdio};
use std::sync::Arc;
#[path = "testing_artifacts.rs"]
mod artifacts;
#[path = "testing_projection.rs"]
mod projection;
#[path = "testing_session.rs"]
mod session;
use projection::verify_projection;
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
        let start = text.len() + suffix.len();
        write!(
            suffix,
            "\npub fn {name}() -> ::std::test::NumericReport {needs} {{ ::std::test::__encode_report("
        ).unwrap();
        let report_start = (text.len() + suffix.len()) as u32;
        writeln!(
            suffix,
            "::std::test::Termination::report(self::{test_name}())) }}"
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

fn has_attr(item: Node<'_>, text: &proverb_syntax::SourceText, name: &str) -> bool {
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
    matching: std::sync::OnceLock<Vec<usize>>,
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
    fn same(self: &std::sync::Arc<Self>, other: &std::sync::Arc<Self>) -> bool {
        std::sync::Arc::ptr_eq(self, other) || self.tests == other.tests
    }

    /// The positions of the tests that the options select. They are the same
    /// for all requests of a process.
    fn matching(&self, flags: &HarnessOptions) -> &[usize] {
        self.matching.get_or_init(|| {
            let tests = self.iter().enumerate();
            let selected = tests.filter_map(|(i, test)| flags.matches(test).then_some(i));
            selected.collect()
        })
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
    let changed = session.files.update(world, |id, file| match wrappers(id) {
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
            || !signature.generics.is_empty()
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

#[derive(Default)]
pub(crate) struct HarnessOptions {
    session: bool,
    #[cfg(feature = "jitter")]
    jitter: bool,
    #[cfg(feature = "jitter")]
    resources: crate::jit::Resources,
    filters: Vec<String>,
    skips: Vec<String>,
    exact: bool,
    list: bool,
    no_run: bool,
    no_fail_fast: bool,
    ignored: bool,
    include_ignored: bool,
    require_match: bool,
    jobs: Option<usize>,
    timeout: Option<Duration>,
    json: bool,
    nocapture: bool,
    show_output: bool,
}

impl HarnessOptions {
    fn matches(&self, test: &Test) -> bool {
        (!self.ignored || test.ignored) && self.matches_name(&test.name)
    }

    fn skip_ignored(&self, test: &Test) -> bool {
        test.ignored && !self.ignored && !self.include_ignored && !self.no_run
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

    /// A filter can request bodies before discovery validates the test
    /// registrations. It cannot remove any declarations from admission.
    pub(crate) fn launch_roots(
        &self,
        wrappers: &ReportWrappers,
        world: &proverb_resolve::World,
        known: &mut pipeline::PerFile<Vec<u32>>,
    ) -> Vec<(proverb_resolve::FileId, u32)> {
        if self.filters.is_empty() || wrappers.files.is_empty() || self.no_run {
            return vec![];
        }
        let wrappers = wrappers.by_file(world);
        let updated = known.update(world, |i, file| {
            let module = world.module(file.module);
            let file_id = proverb_resolve::FileId(i as u32);
            let mut roots = Vec::new();
            let mut name = String::new();
            for wrapper in wrappers(i).unwrap_or_default() {
                name.clear();
                for part in &module.path[1..] {
                    name.push_str(part);
                    name.push_str("::");
                }
                name.push_str(&wrapper.test_name);
                if !self.matches_name(&name) {
                    continue;
                }
                roots.push(file.parsed.tree.address(wrapper.declaration));
                // Execution enters through the generated report function.
                // Give it its own ticket under its actual declaration key.
                if let Some(bridge) = module.names.get(&wrapper.name).and_then(|ids| {
                    ids.iter()
                        .map(|id| world.item(*id))
                        .find(|item| item.file == file_id)
                }) {
                    roots.push(bridge.node);
                }
            }
            Ok::<_, std::convert::Infallible>(roots)
        });
        let Ok(_) = updated;
        let mut roots = Vec::new();
        for (i, nodes) in known.values().enumerate() {
            let file = proverb_resolve::FileId(i as u32);
            roots.extend(nodes.iter().map(|&node| (file, node)));
        }
        roots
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
\
  --no-run | --no-fail-fast
\
After --: [FILTER ...] --exact --skip FILTER --list --ignored --include-ignored
\
  --show-output --nocapture --format pretty|json --require-match
\
  --test-threads N --timeout D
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
            #[cfg(feature = "jitter")]
            "--jitter" => {
                flags.jitter = true;
                build.extend(["--backend".into(), "cranelift".into()]);
            }
            "--verify-incremental"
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
            name if !name.starts_with('-') => flags.filters.push(name.into()),
            _ => return Err(format!("unsupported test option {arg:?}")),
        }
    }
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--exact" => flags.exact = true,
            "--skip" => flags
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
            name if !name.starts_with('-') => flags.filters.push(name.into()),
            _ => return Err(format!("unknown test harness option {arg:?}")),
        }
    }
    let mut options = Options::parse(Mode::Check, &build)?;
    if flags.session || options.json {
        flags.json = true;
        options.json = true;
    }
    if flags.ignored && flags.include_ignored {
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

pub fn command(args: &[String], main_ns: Option<u64>) -> ExitCode {
    if args.iter().any(|a| a == "--help" || a == "-h") {
        print!("{HELP}");
        #[cfg(feature = "jitter")]
        println!(
            "  --jitter                      use Chapter 13 and lazy Cranelift for supported tests"
        );
        return ExitCode::SUCCESS;
    }
    let (options, flags) = match arguments(args) {
        Ok(parsed) => parsed,
        Err(e) => {
            eprintln!("error: {e}\n{HELP}");
            return ExitCode::from(2);
        }
    };
    if flags.session {
        return session::serve(&options, &flags, main_ns);
    }
    let mut timings = Timings::new();
    let result = run(&options, &flags, &mut timings, None);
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

/// The test frontend needs production's portable type candidates and
/// archive pages, but no result from verification. Split the job budget
/// until both lanes finish. Only production can publish during this window.
fn overlap(
    production: &Options,
    target: &Options,
    timings: &mut Timings,
    verify: impl FnOnce(&Options, &mut Timings) -> Result<()>,
    load: impl FnOnce(&Options, &mut Timings) -> Result<pipeline::Loaded> + Send,
) -> Result<Option<pipeline::Loaded>> {
    let workers = proverb_work::workers(production.threads);
    let mut test = target.clone();
    test.threads = workers / 2;
    let mut prod = production.clone();
    prod.threads = workers - test.threads;
    let mut work = timings.sibling();
    thread::scope(|scope| {
        let worker = thread::Builder::new()
            .stack_size(8 << 20)
            .spawn_scoped(scope, move || {
                work.mark("start");
                let outcome = pipeline::Diagnostics::collect(|| load(&test, &mut work));
                work.mark("test-load");
                (outcome, work)
            });
        let Ok(worker) = worker else {
            verify(production, timings)?;
            return Ok(None);
        };
        let production = verify(&prod, timings);
        let ((outcome, diagnostics), work) = worker.join().expect("test frontend panicked");
        production?;
        timings.join_sibling(work);
        diagnostics.publish();
        outcome.map(Some)
    })
}

fn run(
    options: &Options,
    flags: &HarnessOptions,
    timings: &mut Timings,
    mut live: Option<&mut session::Session<'_>>,
) -> Result<bool> {
    let mut inputs = Vec::new();
    if let Some(directory) = &options.standard {
        let loaded = pipeline::load(
            options,
            timings,
            &mut inputs,
            None,
            pipeline::Consumer::Complete,
        )?;
        return run_loaded(
            vec![(
                loaded,
                options.clone(),
                directory.parent().unwrap().to_owned(),
            )],
            flags,
            timings,
            None,
            None,
        );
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
    if let Some(session) = live.as_deref_mut() {
        if session.modules.pinned() && (production.len() != 1 || targets.len() != 1) {
            return Err(Failure::new(
                903,
                "saved edits require one production and test target",
                "Select one library.",
            ));
        }
        session.retain(production.iter().chain(&targets));
    }
    // Share only across adjacent loads. A live target keeps the instances
    // of its own last revision instead.
    let multiple = production.len() + targets.len() > 1;
    let mut instances = multiple.then(Instances::default);
    let library = (live.is_none() && multiple).then(std::cell::OnceCell::new);
    timings.mark("manifest");
    let mut sibling = None;
    if !production.is_empty() {
        let graph = PackageGraph::load(&production, &resolution)?;
        timings.mark("production-graph");
        for (root, config) in production.iter().enumerate() {
            let package = PackageInput {
                resolution: &resolution,
                graph: &graph,
                root,
            };
            let mut loaded = load(
                config,
                timings,
                &mut inputs,
                package,
                live.as_deref_mut(),
                instances.as_mut(),
            )?;
            timings.mark("production-load");
            // Only a first, pinned revision has one immutable source and
            // exactly one sibling. Keep ordinary, serial and audit paths intact.
            let fork = live
                .as_deref_mut()
                .filter(|s| {
                    s.modules.pinned()
                        && proverb_work::workers(config.threads) > 1
                        && !config.verify_incremental
                        && !config.types
                        && !config.core
                        && config.trust_report.is_none()
                        && std::env::var_os("PROVERB_WIDE_READS").is_none()
                })
                .map(|s| s.take_frontend(&targets[0]));
            let mut verify = |options: &Options, timings: &mut Timings| {
                check(
                    &mut loaded.core,
                    &loaded.metadata,
                    options,
                    timings,
                    live.as_deref_mut(),
                    library.as_ref(),
                    flags,
                )?;
                timings.mark("production-check");
                Ok::<_, Failure>(())
            };
            if let Some(mut frontend) = fork {
                let target = &targets[0];
                let result = overlap(config, target, timings, verify, |test, work| {
                    let graph = PackageGraph::load(std::slice::from_ref(test), &resolution)?;
                    work.mark("test-graph");
                    pipeline::load_in(
                        test,
                        work,
                        &mut inputs,
                        Some(PackageInput {
                            resolution: &resolution,
                            graph: &graph,
                            root: 0,
                        }),
                        Some((flags, &mut frontend)),
                        instances.as_mut(),
                        pipeline::Consumer::TestRunner,
                    )
                });
                let session = live.as_deref_mut().unwrap();
                if result.is_err() {
                    // A rejected speculative request cannot seed a later edit.
                    session.modules.finish(true);
                } else {
                    session.target(target).frontend = frontend;
                }
                sibling = result?;
            } else {
                verify(config, timings)?;
            }
        }
    }
    let mut pending = Vec::new();
    if let Some(loaded) = sibling {
        pending.push((loaded, targets.pop().unwrap(), directories.pop().unwrap()));
    } else if !targets.is_empty() {
        let graph = PackageGraph::load(&targets, &resolution)?;
        timings.mark("test-graph");
        for (root, (config, directory)) in targets.into_iter().zip(directories).enumerate() {
            let package = PackageInput {
                resolution: &resolution,
                graph: &graph,
                root,
            };
            let loaded = load(
                &config,
                timings,
                &mut inputs,
                package,
                live.as_deref_mut(),
                instances.as_mut(),
            )?;
            timings.mark("test-load");
            pending.push((loaded, config, directory));
        }
    }
    drop(instances);
    run_loaded(pending, flags, timings, live, library)
}

fn run_loaded(
    mut pending: Vec<(pipeline::Loaded, Options, PathBuf)>,
    flags: &HarnessOptions,
    timings: &mut Timings,
    mut live: Option<&mut session::Session<'_>>,
    library: Option<std::cell::OnceCell<LibraryInstances>>,
) -> Result<bool> {
    let mut plans = Vec::with_capacity(pending.len());
    for (loaded, config, directory) in &mut pending {
        let checked = check(
            &mut loaded.core,
            &loaded.metadata,
            config,
            timings,
            live.as_deref_mut(),
            library.as_ref(),
            flags,
        )?;
        timings.mark("test-check");
        plans.push((&*loaded, &*config, &*directory, checked));
    }
    drop(library);
    let count = plans
        .iter()
        .map(|(loaded, _, _, _)| loaded.metadata.tests.matching(flags).len())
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
    for (loaded, config, directory, checked) in plans {
        let program = &loaded.core.program;
        let loaded = &loaded.metadata;
        let selected = loaded.tests.matching(flags);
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
            (loaded, program),
            &checked,
            (&tests, ignored),
            directory,
            config,
            flags,
            timings,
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
    slots: std::collections::BTreeSet<usize>,
}

impl Bridges {
    /// Find them, and refuse one whose signature the launcher cannot call.
    fn new(
        tests: &std::sync::Arc<TestList>,
        fns: &proverb_core::chapter13::Signatures,
        at: impl Fn(&str) -> Option<usize>,
    ) -> Result<Self> {
        let slots = bridge_slots(tests, at, fns.names().map(String::as_str))?;
        for (test, &i) in tests.iter().zip(&slots) {
            proverb_codegen::validate_entry_roots(&fns[i].1, &format!("test `{}`", test.name))
                .map_err(|message| Failure::new(904, message, ROOTS_HELP))?;
        }
        Ok(Self {
            tests: tests.clone(),
            fns: fns.clone(),
            slots: slots.into_iter().collect(),
        })
    }

    /// Whether they are the ones of another revision too. A test gets a host
    /// entry, or loses it, only when its bridge has another signature.
    fn follow(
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
    fn unchanged(&self, filled: &proverb_core::chapter13::Program) -> Result<()> {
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
fn bridge_slots<'a>(
    tests: &[Test],
    at: impl Fn(&str) -> Option<usize>,
    names: impl Iterator<Item = &'a str>,
) -> Result<Vec<usize>> {
    let mut entry = String::new();
    let mut slot = |t: &Test| {
        entry.clone_from(&t.path);
        entry.push_str(proverb_elab::entry::TEST_ENTRY);
        at(&entry).or_else(|| at(&t.path))
    };
    let known: Option<_> = tests.iter().map(&mut slot).collect();
    known.map_or_else(|| bridge_indices(tests, names), Ok)
}

// Resolve exactly once per stage in test order. The index stays proportional
// to the test count, even with a large library and a single test.
fn bridge_indices<'a>(tests: &[Test], names: impl Iterator<Item = &'a str>) -> Result<Vec<usize>> {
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
fn report_exports(ir: &proverb_erase::Program, tests: &[Test]) -> Result<proverb_codegen::Exports> {
    let indices = bridge_indices(tests, ir.functions.iter().map(|f| f.name.as_str()))?;
    report_exports_at(ir, tests, &indices)
}

fn report_exports_at(
    ir: &proverb_erase::Program,
    tests: &[Test],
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

fn publish_reports(ir: &mut proverb_erase::Program, tests: &[Test]) -> Result<()> {
    report_exports(ir, tests)?.apply(ir).map_err(backend_error)
}

fn load(
    options: &Options,
    timings: &mut Timings,
    inputs: &mut Vec<PathBuf>,
    package: PackageInput<'_>,
    live: Option<&mut session::Session<'_>>,
    batch: Option<&mut Instances>,
) -> Result<pipeline::Loaded> {
    pipeline::load_in(
        options,
        timings,
        inputs,
        Some(package),
        live.map(|session| (session.flags, &mut session.target(options).frontend)),
        batch,
        pipeline::Consumer::TestRunner,
    )
}

/// A test whose report bridge takes roots is run as `main` is (RFC 0080
/// D7): the launcher calls an entry that has std's `start` grant the roots
/// to the bridge. A test may take roots only once each, by value
/// (`fn.entry.roots`).
pub(crate) fn host_entry(
    functions: &proverb_elab::entry::Functions<'_>,
    test: &Test,
    start: &str,
) -> Result<Option<proverb_elab::entry::Entry>> {
    use proverb_elab::entry::{TEST_ENTRY, host_entry};
    let entry = host_entry(functions, &test.path, start, true).map_err(|roots| {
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
    input: &mut Chapter13,
    loaded: &Metadata,
    options: &Options,
    timings: &mut Timings,
    live: Option<&mut session::Session<'_>>,
    batch: Option<&std::cell::OnceCell<LibraryInstances>>,
    flags: &HarnessOptions,
) -> Result<proverb_codegen::VerifiedProgram> {
    crate::build::check_headers(&input.source, loaded, options, timings, None)?;
    // Diagnose invalid declarations before the generated call can
    // fail (e.g. trying to forward the same root twice). The bridge
    // is still checked normally before we publish any entry.
    // Both consumers must finish checking, erasure and interface
    // validation before future requests can reuse disconnected components.
    if let Some(session) = live {
        let state = session.target(options);
        let verified = state.check(input, loaded, options, timings, flags)?;
        let id = loaded
            .cache
            .as_ref()
            .and_then(|cache| cache.publish_components());
        state.frontend.modules.published(id, options.test_build);
        return Ok(verified);
    }
    let bridges = Bridges::new(&loaded.tests, &input.program.fns, |_| None)?;
    let checked = crate::build::check_chapter13(
        &input.source,
        loaded,
        options,
        timings,
        &mut input.store,
        &mut input.program,
    )?;
    bridges.unchanged(checked.program())?;
    let policy = options.test_erasure();
    let library = batch.and_then(|slot| {
        let kernel = input.source.library_kernel.as_ref()?;
        Some(slot.get_or_init(|| LibraryInstances::new(kernel.clone(), options.target, policy)))
    });
    let fresh = |threads| {
        Erasure::new(&checked, options.target, policy)?
            .beside(input.source.library_kernel.as_deref())
            .collect(threads)
    };
    let erased = timings.measure("test-erase", || match library {
        Some(cache) => cache.collect(&checked, true, options.target, policy, options.threads),
        None => fresh(options.threads).map(|ir| (ir, 0)),
    });
    if options.verify_incremental && library.is_some() {
        let reference = timings.measure("verify-erasure", || fresh(1));
        if erased.as_ref().map(|(ir, _)| ir) != reference.as_ref() {
            return Err(Failure::mismatch("runtime program"));
        }
    }
    let (mut ir, hits) = erased.map_err(|e| backend_error(e.to_string()))?;
    timings.reuse("erased-instance", hits, ir.functions.len() - hits);
    publish_reports(&mut ir, &loaded.tests)?;
    if options.verify_incremental {
        verify_projection(&checked, &ir, &loaded.tests, flags, options, timings)?;
    }
    timings
        .measure("test-verify-interface", || {
            proverb_codegen::VerifiedProgram::new(ir, options.threads)
        })
        .map_err(backend_error)
        .inspect(|_| {
            if let Some(cache) = &loaded.cache {
                cache.publish_components();
            }
        })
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
        let (_, body) = &program.bodies[i];
        c::erase::statements(body, |stmt, path| {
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
    (loaded, program): (&Metadata, &proverb_core::chapter13::Program),
    checked: &proverb_codegen::VerifiedProgram,
    (tests, ignored): (&[usize], usize),
    directory: &Path,
    options: &Options,
    flags: &HarnessOptions,
    timings: &mut Timings,
) -> Result<bool> {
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
    let runner = build(loaded, checked, tests, options, flags, &scratch, timings)?;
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

    let jobs = flags
        .jobs
        .unwrap_or_else(|| thread::available_parallelism().map_or(1, usize::from));
    let timeout = flags.timeout.unwrap_or(Duration::from_secs(60));
    #[cfg(feature = "jitter")]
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
                        if i >= tests.len() {
                            break;
                        }
                        let id = tests[i];
                        let start = Instant::now();
                        let outcome = match &runner {
                            #[cfg(feature = "jitter")]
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
        #[cfg(feature = "jitter")]
        Runner::Jitter(image) => {
            image.finish(flags.session.then_some(&flags.resources), timings);
            false // isolated diagnostics arrive with the outcome
        }
    };
    timings.mark("runner-finish");
    results.sort_by_key(|(i, _, _)| *i);
    let assertions = assertion_locations(
        loaded,
        program,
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
                #[cfg(feature = "jitter")]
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
    #[cfg(feature = "jitter")]
    Jitter(crate::jit::Runner),
}

fn build(
    loaded: &Metadata,
    checked: &proverb_codegen::VerifiedProgram,
    tests: &[usize],
    options: &Options,
    _flags: &HarnessOptions,
    scratch: &Scratch,
    timings: &mut Timings,
) -> Result<Runner> {
    let artifacts = artifacts::TestArtifacts::new(
        loaded.cache.as_ref(),
        options.release,
        &loaded.link_arguments,
    );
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
    #[cfg(feature = "jitter")]
    let use_jitter = _flags.jitter && !_flags.no_run && options.backend == Backend::Cranelift;
    #[cfg(not(feature = "jitter"))]
    let use_jitter = false;
    // A previously linked suite normally wins. In differential mode it
    // would silently turn a Jitter comparison into two AOT executions.
    if !(use_jitter && options.verify_incremental)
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
    let bindings = crate::build::bindings(loaded, options);
    let roots = loaded.tests.roots(checked, tests);
    let prepared = timings
        .measure("test-native-prepare", || {
            proverb_codegen::Prepared::for_roots(interface, &bindings, &roots)
        })
        .map_err(|error| crate::build::preparation_error(error, loaded, options))?;
    timings.mark("runtime-closure");
    let reused = prepared.reused_selection();
    timings.reuse("runtime-closure", usize::from(reused), usize::from(!reused));
    #[cfg(feature = "jitter")]
    if use_jitter {
        let wanted: std::collections::BTreeSet<_> = tests
            .iter()
            .map(|&i| loaded.tests[i].bridge.as_str())
            .collect();
        let started = std::time::Instant::now();
        let result = crate::jit::Runner::prepare(
            &_flags.resources,
            checked,
            &prepared,
            &wanted,
            &native,
            timings,
        );
        timings.add("jitter-prepare", started.elapsed().as_secs_f64() * 1000.);
        if let Some(image) =
            result.map_err(|e| backend_error(format!("preparing Jitter image: {e:#}")))?
        {
            return Ok(Runner::Jitter(image));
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
    #[cfg(feature = "jitter")]
    Abort(jitter::isolate::TestAbort, &'static str),
    Code(u32),
    Assertion(u64, String),
    Process(String),
}

#[cfg(feature = "jitter")]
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
            #[cfg(feature = "jitter")]
            Self::Abort(abort, _) if assertions::is_site(abort.0) => Some(abort.0),
            _ => None,
        }
    }

    fn message(&self) -> String {
        match self {
            #[cfg(feature = "jitter")]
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
