mod callbacks;
mod selection;
use crate::{build_options::Options, timings::Timings};
use proverb_syntax::{Code, Diagnostic, Span};
use std::path::{Path, PathBuf};

pub struct Failure {
    pub code: u16,
    pub message: String,
    pub help: String,
    pub file: Option<PathBuf>,
    pub reported: bool,
}
impl Failure {
    pub fn new(code: u16, message: impl Into<String>, help: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            help: help.into(),
            file: None,
            reported: false,
        }
    }
    pub fn mismatch(stage: &str) -> Self {
        Self::new(
            906,
            format!("the incremental {stage} differs from a fresh check"),
            "This is a compiler bug. Please report the program and the sequence of edits.",
        )
    }
    pub fn io(path: &Path, error: impl std::fmt::Display) -> Self {
        let mut f = Self::new(
            903,
            format!("cannot access {}: {error}", path.display()),
            "Check the path and filesystem permissions.",
        );
        f.file = Some(path.into());
        f
    }
    pub(crate) fn reported() -> Self {
        let mut f = Self::new(0, "", "");
        f.reported = true;
        f
    }
}
pub type Result<T> = std::result::Result<T, Failure>;
/// Keep a live snapshot until diagnostics finish. A one-shot build can
/// drop its resolution tables immediately and keep only the files.
pub enum SourceFile {
    Owned(Box<proverb_resolve::package::File>),
    Live(std::sync::Arc<proverb_resolve::Resolved>, usize),
}

impl std::ops::Deref for SourceFile {
    type Target = proverb_resolve::package::File;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Owned(file) => file,
            Self::Live(snapshot, index) => &snapshot.world.files[*index],
        }
    }
}

impl SourceFile {
    pub fn trust_reason(&self, node: u32) -> Option<String> {
        use proverb_syntax::Kind;
        let note = self
            .parsed
            .tree
            .node(node)
            .child(Kind::TrustedNote)?
            .child(Kind::Str)?;
        proverb_syntax::lex::string_value(note.text(&self.text))
    }

    pub fn source(&self) -> (&proverb_syntax::Tree, &str) {
        (&self.parsed.tree, &self.text)
    }

    pub fn span_of(&self, node: u32) -> proverb_syntax::Span {
        self.parsed.tree.node(node).span()
    }
}
pub struct Location {
    pub name: String,
    pub file: usize,
    identifier: u32,
}
/// All fields depend on declaration names, syntax nodes and the
/// generated adapter mapping. Statement origins and warnings stay local
/// to the current revision.
#[derive(Default)]
pub struct DeclarationIndex {
    pub locations: Vec<Location>,
    pub scheduling:
        std::sync::OnceLock<proverb_core::intern::FxMap<String, proverb_types::identity::Identity>>,
}
pub struct Chapter13 {
    pub target: proverb_target::Target,
    /// The program's private layer over the sealed library.
    pub store: proverb_store::terms::Store,
    /// The program after the toolchain's checked standard library (and
    /// the prelude).
    pub program: proverb_core::chapter13::Program,
    pub source: Chapter13Source,
}
#[derive(Default)]
pub struct Chapter13Source {
    /// Trusted declarations in the checked prefix have no body origins
    /// in this program. Keep their locations only for an inventory.
    pub trust_origins: std::collections::HashMap<String, (u32, u32)>,
    pub unbound_import: Option<(usize, Span)>,
    /// Each C header with the import blocks' declarations to check
    /// against it (`trust.import.check`).
    pub headers: Vec<proverb_c_headers::Probe>,
    /// Each imported function's program path and C name.
    pub imports: Vec<(String, String)>,
    pub foreign: proverb_erase::chapter13::Foreign,
    pub requests: Option<proverb_work::Requests>,
    /// The library's logical declarations, admitted once.
    pub library_kernel: Option<std::sync::Arc<proverb_core::chapter13::kernel::LibraryKernel>>,
    /// Where each function's statements come from in the source.
    pub origins: proverb_core::layered::LayeredVec<proverb_elab::from_typed::FnOrigins>,
    /// The name of the root package's `main`, when it has one.
    pub main: Option<String>,
    /// The name of std's `start`, which grants the roots to an entry.
    pub start: Option<String>,
    /// The root package's own `main`, which `main` above calls when the
    /// host calls a host entry: the function the roots are granted to.
    pub granted: Option<String>,
}
pub struct Loaded {
    pub core: Chapter13,
    pub metadata: Metadata,
}
/// Source locations, test registration and artifact context remain
/// available while checking mutates the program and its term store.
pub struct Metadata {
    pub restored_declarations: Option<usize>,
    pending_std: PendingStd,
    pub files: Vec<SourceFile>,
    pub declarations: std::sync::Arc<DeclarationIndex>,
    pub tests: Vec<crate::testing::Test>,
    pub inputs: Vec<PathBuf>,
    pub cache: Option<crate::cache::TargetCache>,
    pub frontend_key: Option<[u8; 32]>,
}
/// Only a missing runtime binding needs a pending declaration's span.
/// Live sessions already retain the resolution snapshot. One-shot builds
/// instead release the tables before codegen and keep just the locations.
#[derive(Default)]
enum PendingStd {
    #[default]
    None,
    Owned(std::collections::HashMap<String, (usize, Span)>),
    Live(
        std::sync::Arc<proverb_resolve::Resolved>,
        std::sync::Arc<proverb_types::items::Sigs>,
    ),
}

fn pending_declarations<'a>(
    resolved: &'a proverb_resolve::Resolved,
    sigs: &'a proverb_types::items::Sigs,
) -> impl Iterator<Item = (String, (usize, Span))> + 'a {
    sigs.fns.iter().enumerate().filter_map(move |(i, f)| {
        let file = resolved.world.file(f.file);
        (resolved.world.in_std(file.module)
            && file
                .parsed
                .tree
                .node(f.node)
                .child(proverb_syntax::Kind::Block)
                .is_some_and(proverb_resolve::to_come))
        .then(|| {
            (
                proverb_types::typed_out::fn_path(resolved, sigs, proverb_types::FnId(i as u32)),
                (f.file.0 as usize, f.name_span),
            )
        })
    })
}

impl Metadata {
    pub(super) fn pending_location(&self, path: &str) -> Option<(usize, Span)> {
        match &self.pending_std {
            PendingStd::None => None,
            PendingStd::Owned(index) => index.get(path).copied(),
            PendingStd::Live(resolved, sigs) => pending_declarations(resolved, sigs)
                .filter_map(|(name, location)| (name == path).then_some(location))
                .last(),
        }
    }
}

impl From<proverb_elab::diagnostics::Failure> for Failure {
    fn from(error: proverb_elab::diagnostics::Failure) -> Self {
        Failure::new(error.code, error.message, error.help)
    }
}

impl Metadata {
    /// Report a Chapter 13 failure at a statement or, for a declaration
    /// error, at the function itself. Fall back to the input file when
    /// the function has no source origin.
    pub fn report_chapter13(
        &self,
        source: &Chapter13Source,
        function: Option<&str>,
        path: Option<&[u32]>,
        failure: Failure,
        json: bool,
    ) -> Failure {
        let Some(f) = function.and_then(|name| source.origins.iter().find(|o| o.name == name))
        else {
            return failure;
        };
        let file = &self.files[f.file as usize];
        // The statement's own node where the origins map it, else the
        // function's declaration.
        let node = path.and_then(|p| f.origins.node_at(p)).unwrap_or(f.decl);
        let at = file.parsed.tree.node(node.0);
        let d =
            proverb_elab::diagnostics::Failure::new(failure.code, failure.message, failure.help)
                .at(at, &file.text);
        diagnostic(file, &d, json);
        Failure::reported()
    }
}

// The test frontend can finish before production verification. Only its
// coordinator renders diagnostics. Keep them private until production accepts.
#[derive(Default)]
pub(super) struct Diagnostics(Vec<(bool, String)>);
thread_local! {
    static PENDING: std::cell::RefCell<Option<Diagnostics>> = const { std::cell::RefCell::new(None) };
}
impl Diagnostics {
    pub(super) fn collect<T>(f: impl FnOnce() -> T) -> (T, Self) {
        assert!(PENDING.replace(Some(Self::default())).is_none());
        (f(), PENDING.take().unwrap())
    }
    pub(super) fn publish(self) {
        for (json, message) in self.0 {
            emit(json, message);
        }
    }
}

pub(super) fn emit(json: bool, message: String) {
    PENDING.with_borrow_mut(|pending| {
        if let Some(lines) = pending {
            lines.0.push((json, message));
        } else if json {
            println!("{message}");
        } else {
            eprintln!("{message}");
        }
    });
}

pub fn diagnostic(file: &SourceFile, d: &Diagnostic, json: bool) {
    let source = file
        .text
        .diagnostic_source(&file.path, file.expansion.as_ref());
    if json {
        emit(true, proverb_syntax::render_json(&source, d));
    } else {
        emit(false, proverb_syntax::render_text(&source, d));
    }
}
pub(crate) fn report_source(
    resolved: &proverb_resolve::Resolved,
    file: usize,
    d: &Diagnostic,
    json: bool,
) {
    let f = &resolved.world.files[file];
    let source = f.source();
    if json {
        emit(true, proverb_syntax::render_json(&source, d));
    } else {
        emit(false, proverb_syntax::render_text(&source, d));
    }
}
/// Declaration-only products. Body checking and erasure still receive
/// the current program even when its package interface is unchanged.
#[derive(Clone)]
struct PackageInterface {
    unbound_import: Option<(usize, Span)>,
    headers: Vec<proverb_c_headers::Probe>,
    imports: Vec<(String, String)>,
    foreign: proverb_erase::chapter13::Foreign,
    main: Option<String>,
    start: Option<String>,
}

struct InterfaceRevision {
    target: proverb_target::Target,
    version: proverb_types::ExportVersion,
    interface: PackageInterface,
}

fn package_interface(
    resolved: &proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
    options: &Options,
) -> Result<PackageInterface> {
    let unbound_import = referenced_import(resolved);
    let (headers, errors) = proverb_c_headers::probes(resolved, &checked.sigs, options.target.c);
    if !errors.is_empty() {
        for (file, d) in errors {
            report_source(resolved, file, &d, options.json);
        }
        return Err(Failure::reported());
    }
    let imports = proverb_c_headers::imports(resolved, &checked.sigs);
    let foreign = foreign_interface(resolved, &checked.sigs, options.json)?;
    let main = root_main(resolved, checked)
        .map(|(id, _)| proverb_types::typed_out::fn_path(resolved, &checked.sigs, id));
    // std's grant of the roots to the entry (`fn.entry.roots`)
    let start = resolved
        .world
        .lang_item("start")
        .and_then(|item| checked.sigs.fn_of_item.get(&item))
        .map(|&id| proverb_types::typed_out::fn_path(resolved, &checked.sigs, id));
    Ok(PackageInterface {
        unbound_import,
        headers,
        imports,
        foreign,
        main,
        start,
    })
}

/// Checking an imported signature and its callers does not require a
/// runtime binding. Keep the declaration site for consumers of executable
/// code. Unused imports still count towards dependency trust.
fn referenced_import(resolved: &proverb_resolve::Resolved) -> Option<(usize, Span)> {
    if resolved
        .files
        .iter()
        .all(|f| f.trusted_c_imports.is_empty())
    {
        return None;
    }
    resolved
        .files
        .iter()
        .flat_map(|file| &file.uses)
        .find_map(|use_| {
            let proverb_resolve::Def::Item(id) = use_.def else {
                return None;
            };
            let item = resolved.world.item(id);
            let file = item.file.0 as usize;
            resolved.files[file]
                .trusted_c_imports
                .contains(&item.node)
                .then_some((file, item.name_span))
        })
}

fn foreign_interface(
    resolved: &proverb_resolve::Resolved,
    sigs: &proverb_types::Sigs,
    json: bool,
) -> Result<proverb_erase::chapter13::Foreign> {
    use proverb_elab::from_source::{ForeignDecl, foreign_declarations};
    let mut out = proverb_erase::chapter13::Foreign::default();
    foreign_declarations(resolved, sigs, |decl| match decl {
        ForeignDecl::Function(path, name) => {
            out.functions.insert(path, name);
        }
        ForeignDecl::Struct(path, name) => out.structs.push((path, name)),
        ForeignDecl::Alias(name, ty) => out.aliases.push((name, ty)),
    })
    .map_err(|error| {
        let (file, diagnostic) = *error;
        report_source(resolved, file.0 as usize, &diagnostic, json);
        Failure::reported()
    })?;
    Ok(out)
}

/// The root package's `main` function, with its item.
fn root_main<'r>(
    resolved: &'r proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
) -> Option<(proverb_types::FnId, &'r proverb_resolve::Item)> {
    let root = resolved.world.packages[resolved.world.root_package().0 as usize].root;
    let (id, item) = resolved.world.items.iter().enumerate().find(|(_, i)| {
        i.module == root && i.name == "main" && i.kind == proverb_resolve::ItemKind::Fn
    })?;
    let id = *checked
        .sigs
        .fn_of_item
        .get(&proverb_resolve::ItemId(id as u32))?;
    Some((id, item))
}

fn source_entry(
    resolved: &proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
    options: &Options,
) -> Result<()> {
    if !options.needs_entry() {
        return Ok(());
    }
    use proverb_syntax::Kind as K;
    // Core entry selection diagnoses absence.
    let Some((id, item)) = root_main(resolved, checked) else {
        return Ok(());
    };
    let f = &checked.sigs.fns[id.0 as usize];
    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
    let error = if f.logic || decl.child(K::Extern).is_some() {
        Some((
            f.name_span,
            "executable main must be an ordinary function with a checked body",
        ))
    } else if !f.params.is_empty() || !f.generics.is_empty() {
        Some((
            f.name_span,
            "executable main must have no arguments or generic parameters",
        ))
    } else if !match checked.sigs.interner.global_kind(f.ret) {
        proverb_types::Kind::Int(proverb_types::IntTy::U32) => true,
        proverb_types::Kind::Tuple(list) => checked.sigs.interner.global_list(list).is_empty(),
        _ => false,
    } {
        Some((f.name_span, "executable main must return unit or u32"))
    } else {
        [K::Needs, K::Gives].into_iter().find_map(|k| {
            decl.child(k).and_then(|c| {
                if c.child(K::Elided).is_some() {
                    Some((c.span(), "executable main contracts cannot contain `..`"))
                } else if k == K::Needs
                    && c.children()
                        .any(|n| n.kind() == K::ContractItem && n.child(K::ProofType).is_some())
                {
                    // EntrySource13 checks the resolved root identities, modes
                    // and uniqueness. The legacy launcher supplies no roots.
                    Some((c.span(), "an entry may need only root permissions"))
                } else {
                    None
                }
            })
        })
    };
    // `fn.entry.roots`: each root by value, at most once
    let error = error.or_else(|| {
        let entries: Vec<_> = f
            .needs
            .iter()
            .filter_map(|slot| Some((slot.span, f.contract_tys.get(slot.permission?)?)))
            .collect();
        entries.iter().enumerate().find_map(|(i, (span, entry))| {
            if entry.mode != proverb_types::items::Mode::Val {
                Some((*span, "an entry takes its roots by value"))
            } else if entries[..i].iter().any(|(_, e)| e.ty == entry.ty) {
                Some((*span, "an entry may list each root once"))
            } else {
                None
            }
        })
    });
    if let Some((span, message)) = error {
        let d = Diagnostic::new(Code(902),message,span,"the host calls this function without arguments or logical obligations")
            .help("Use an ordinary main returning unit or u32 and establish required facts inside its checked body.");
        report_source(resolved, item.file.0 as usize, &d, options.json);
        return Err(Failure::reported());
    }
    Ok(())
}
pub struct PackageInput<'a> {
    pub resolution: &'a crate::manifest::Resolution,
    pub graph: &'a crate::package_graph::PackageGraph,
    pub root: usize,
}

// A small restored dependency closure has only a handful of jobs per
// pass. Stay on the current lane instead of spawning a new pool for
// each pass. This does not change package concurrency or runner jobs.
pub(crate) fn projection_threads(requested: usize, restored: Option<usize>) -> usize {
    if matches!(restored, Some(0..=8)) {
        1
    } else {
        requested
    }
}

#[test]
fn only_small_projections_collapse_pass_pools() {
    for requested in [0, 1, 2, 16] {
        assert_eq!(projection_threads(requested, None), requested);
        assert_eq!(projection_threads(requested, Some(8)), 1);
        assert_eq!(projection_threads(requested, Some(9)), requested);
    }
}

struct ManifestSources {
    restored_declarations: Option<usize>,
    sources: Vec<proverb_resolve::PackageSource>,
    parsed: Vec<proverb_syntax::Parsed>,
    organization: Vec<Option<proverb_resolve::organization::ModuleInput>>,
    inputs: Vec<PathBuf>,
    report_wrappers: crate::testing::ReportWrappers,
}

/// Raw parses have no target configuration, ordinals or generated wrappers.
/// During a pinned edit the test frontend consults the source archive while
/// production publishes its base. Never hold this lock across a worker join.
/// Keep only the most recent text per path visited in the current request.
#[derive(Default, Clone)]
pub(super) struct ModuleParses(std::sync::Arc<std::sync::Mutex<ModuleInputs>>);
#[derive(Default)]
struct ModuleInputs {
    archives: Vec<(
        std::sync::Arc<crate::restart::archive::Archive>,
        Vec<proverb_syntax::SourceText>,
    )>,
    pinned: Option<std::sync::Arc<SourceEdit>>,
    base: Option<String>,
    modules: std::collections::BTreeMap<PathBuf, RawModule>,
    // Set only for the current request. The next plain run reloads disk.
    edit: Option<(PathBuf, proverb_syntax::SourceText)>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SourceEdit {
    pub base: usize,
    snapshot: Option<String>,
    pub path: PathBuf,
    pub start: usize,
    pub end: usize,
    pub text: String,
}

struct RawModule {
    partial: bool,
    text: proverb_syntax::SourceText,
    parsed: proverb_syntax::Parsed,
    used: bool,
}
impl ModuleParses {
    pub(super) fn measure(&self, timings: &mut Timings) {
        for (archive, sources) in self.0.lock().unwrap().archives.drain(..) {
            timings.stages.push(serde_json::json!({"stage":"snapshot-source","ms":0.0,"read_bytes":archive.bytes_read(),"total_bytes":archive.len,"flattened":sources.iter().filter(|s|s.physical_loaded()).count()}));
        }
    }
    pub(super) fn pinned(&self) -> bool {
        self.0.lock().unwrap().pinned.is_some()
    }
    pub(super) fn published(&self, id: Option<String>, test: bool) {
        let mut state = self.0.lock().unwrap();
        if !test || state.base == id {
            state.base = id;
        } else {
            state.base = None;
        }
    }
    pub(super) fn snapshot(&self) -> Option<String> {
        self.0.lock().unwrap().base.clone()
    }
    pub(super) fn replace(&self, mut edit: SourceEdit) -> Option<()> {
        let path = edit.path.canonicalize().ok()?;
        let mut state = self.0.lock().unwrap();
        if let Some(id) = &edit.snapshot {
            if edit.base != 0 || blake3::Hash::from_hex(id).is_err() {
                return None;
            }
            edit.path = path;
            state.pinned = Some(std::sync::Arc::new(edit));
            return Some(());
        }
        let old = state.modules.get(&path)?;
        let next = if old.partial {
            let text = old.text.physical()?;
            let parsed = proverb_syntax::parse_direct_captures(text);
            proverb_syntax::SourceText::from(text).splice(
                &parsed.tree,
                edit.start..edit.end,
                &edit.text,
            )?
        } else {
            old.text
                .splice(&old.parsed.tree, edit.start..edit.end, &edit.text)?
        };
        state.edit = Some((path, next));
        Some(())
    }

    fn source(&self, file: &Path) -> std::io::Result<proverb_syntax::SourceText> {
        let state = self.0.lock().unwrap();
        if let Some((path, text)) = &state.edit
            && file == path
        {
            return Ok(text.clone());
        }
        if let Some(raw) = state.modules.get(file)
            && raw.used
        {
            return Ok(raw.text.clone());
        }
        let now = std::fs::read_to_string(file)?;
        Ok(match state.modules.get(file) {
            Some(old) if !old.partial => old.text.reread(&old.parsed.tree, now),
            _ => now.into(),
        })
    }

    pub(super) fn finish(&self, discard: bool) {
        let mut state = self.0.lock().unwrap();
        state.edit = None;
        state.base = None;
        state.pinned = None;
        state
            .modules
            .retain(|_, module| !discard && std::mem::take(&mut module.used));
    }
    fn read(
        &self,
        root: &Path,
        file: &Path,
        text: &proverb_syntax::SourceText,
        splices: &mut usize,
    ) -> (proverb_syntax::Parsed, bool) {
        let mut state = self.0.lock().unwrap();
        let modules = &mut state.modules;
        let mut old = modules.get_mut(file).filter(|m| !m.partial);
        if let Some(previous) = &mut old
            && (previous.text.same(text)
                || (text.change_since(&previous.text).is_none() && previous.text == *text))
        {
            previous.used = true;
            return (previous.parsed.clone(), true);
        }
        let (parsed, hit) = match old.and_then(|m| {
            if text.change_since(&m.text).is_some() {
                proverb_syntax::reparse_revision(&m.text, &m.parsed, text)
            } else {
                proverb_syntax::reparse_module(&m.text, &m.parsed, text)
            }
        }) {
            Some(parsed) => {
                *splices += 1;
                (parsed, false)
            }
            None => crate::cache::parse(root, file, text),
        };
        if parsed.diags.is_empty() {
            modules.insert(
                file.to_owned(),
                RawModule {
                    partial: false,
                    text: text.to_owned(),
                    parsed: parsed.clone(),
                    used: true,
                },
            );
        }
        (parsed, hit)
    }
}

#[derive(Default)]
struct RootSource {
    projection: proverb_resolve::organization::RootProjection,
    metadata: Option<RootMetadata>,
}

struct RootMetadata {
    siblings: Vec<(
        proverb_resolve::organization::ModuleInput,
        proverb_syntax::SourceText,
    )>,
    layout: proverb_syntax::Tree,
    name: String,
    trusted: Option<crate::dependency_trust::Declaration>,
    reports: Option<Reports>,
}

struct Reports {
    reserved: bool,
    suffix: String,
    tree: proverb_syntax::Tree,
    wrappers: crate::testing::ReportWrappers,
}

impl RootMetadata {
    fn advance(
        &mut self,
        layout: &proverb_syntax::Tree,
        text: &proverb_syntax::SourceText,
    ) -> bool {
        if self.layout.shares_layout(layout) {
            return true;
        }
        let body = layout.body_since(&self.layout);
        let Some(edit) = layout
            .edit_since(&self.layout)
            .or_else(|| body.map(|b| b.bytes()))
        else {
            return false;
        };
        if let Some(reports) = &mut self.reports {
            let projected = if body.is_some() {
                if reports.reserved
                    || text
                        .slice(edit.old().start as usize..edit.end() as usize)
                        .is_none_or(|s| s.contains(crate::testing::BRIDGE_PREFIX))
                {
                    return false;
                }
                layout.project_body(&self.layout, &reports.tree)
            } else {
                reports.tree.project_edit(edit)
            };
            let Some(tree) = projected else { return false };
            reports.tree = tree;
            for wrapper in reports.wrappers.files.iter_mut().flatten() {
                wrapper.project(edit, body);
            }
        }
        self.layout = layout.clone();
        true
    }
}

impl RootSource {
    /// On a reused physical root only expressions inside a function can have
    /// changed. A different package name still changes bridge identities.
    fn metadata(
        &mut self,
        input: &mut proverb_resolve::organization::OrganizedCrate,
        tests: bool,
        wrappers: &mut crate::testing::ReportWrappers,
    ) -> Result<Option<crate::dependency_trust::Declaration>> {
        if self.projection.reused()
            && let Some(meta) = &mut self.metadata
            && meta.name == input.source.name
            && meta.siblings.len() + 1 == input.modules.len()
            && meta.siblings.iter().enumerate().all(|(i, (module, text))| {
                module == &input.modules[i + 1] && text == &input.source.files[i + 1].1
            })
            && tests == meta.reports.is_some()
            && meta.advance(&input.parsed[0].tree, &input.source.files[0].1)
        {
            if let Some(reports) = &meta.reports {
                input.source.files[0].1.append_generated(&reports.suffix);
                input.parsed[0].tree = reports.tree.clone();
                wrappers.clone_from(&reports.wrappers);
            }
            return Ok(meta.trusted.clone());
        }
        let trusted = crate::dependency_trust::Declaration::first(input);
        self.metadata = None;
        let candidate = (!input.parsed.is_empty()
            && input.parsed.iter().all(|p| p.diags.is_empty()))
        .then(|| (input.parsed[0].tree.clone(), input.source.files[0].1.len()));
        if tests {
            *wrappers = crate::testing::add_report_wrappers(input)?;
        }
        // Sibling tests can add generated suffixes of their own. Only
        // reuse the root bridge when the other files need no rewriting.
        if let Some((layout, len)) = candidate
            && (!tests || wrappers.files.iter().skip(1).all(Vec::is_empty))
        {
            let siblings = input
                .modules
                .iter()
                .zip(&input.source.files)
                .skip(1)
                .map(|(module, (_, text))| (module.clone(), text.clone()))
                .collect();
            self.metadata = Some(RootMetadata {
                siblings,
                layout,
                name: input.source.name.clone(),
                trusted: trusted.clone(),
                reports: tests.then(|| Reports {
                    reserved: input.source.files.iter().enumerate().any(|(i, (_, text))| {
                        let bytes = if i == 0 {
                            &text.as_str()[..len]
                        } else {
                            text.as_str()
                        };
                        bytes.contains(crate::testing::BRIDGE_PREFIX)
                    }),
                    suffix: input.source.files[0].1.as_str()[len..].to_owned(),
                    tree: input.parsed[0].tree.clone(),
                    wrappers: wrappers.clone(),
                }),
            });
        }
        Ok(trusted)
    }
}

fn read_manifest_sources(
    mut cache: Option<(&mut crate::cache::TargetCache, &str)>,
    mut live: Option<&mut FrontendSession>,
    options: &Options,
    package: &PackageInput<'_>,
    graph: &crate::package_graph::Reachable<'_>,
    timings: &mut Timings,
    protected: &mut Vec<PathBuf>,
) -> Result<ManifestSources> {
    let mut organization = Vec::new();
    let mut parsed = Vec::new();
    let mut sources = Vec::new();
    let mut report_wrappers = crate::testing::ReportWrappers::default();
    let mut inputs: Vec<_> = package.resolution.inputs.iter().cloned().collect();
    protected.extend(inputs.iter().cloned());
    let pinned = live
        .as_ref()
        .and_then(|s| s.modules.0.lock().unwrap().pinned.clone());
    let mut restored_declarations = None;
    let mut projections = 0;
    let mut external = (0, 0);
    if let Some(state) = &mut live {
        state.roots.resize_with(graph.units.len(), Default::default);
    }
    let mut splices = 0;
    let mut mismatch = false;
    let mut parse_reused = 0;
    let mut parse_recomputed = 0;
    let mut trusted = Vec::with_capacity(graph.units.len());
    for (index, selected) in graph.units.iter().enumerate() {
        let dir = selected
            .manifest
            .parent()
            .expect("absolute manifest has a parent");
        // Scripts carry an embedded manifest and must always come from disk.
        let script = crate::manifest::is_script(&selected.manifest);
        let raw = live.as_ref().filter(|_| !script).map(|s| s.modules.clone());
        let mut root = live
            .as_deref_mut()
            .filter(|_| !script)
            .map(|s| &mut s.roots[index]);
        let restart = cache
            .take()
            .filter(|_| {
                graph.units.len() == 1
                    && selected.library
                    && !options.verify_incremental
                    && !options.types
                    && !options.core
                    && options.trust_report.is_none()
                    && !script
                    && root.as_ref().is_none_or(|r| r.metadata.is_none())
            })
            .and_then(|(c, consumer)| Some((c.component_key(options, consumer)?, c)));
        let sibling = raw.as_ref().and_then(|r| {
            r.0.lock()
                .unwrap()
                .archives
                .first()
                .map(|(archive, _)| archive.clone())
        });
        let mut work = None;
        let mut builder = crate::restart::Builder::default();
        let mut crate_input = timings
            .measure("load-modules", || {
                if let Some((key, cache)) = &restart
                    && let Some(record) = cache.components(*key,pinned.as_ref().and_then(|e|e.snapshot.as_deref()),sibling.as_ref())
                    && let Some(slice) = crate::restart::restore(record.clone(),pinned.as_deref(), |path| {
                        if !path.starts_with(dir) {
                            return None;
                        }
                        raw.as_ref()
                            .map_or_else(
                                || std::fs::read_to_string(path).map(Into::into),
                                |raw| raw.source(path),
                            )
                            .ok()
                    })
                {
                    // Re-run normal package boundary, module visibility and
                    // topology checks against the exact revisions we compared.
                    let mut fresh = proverb_resolve::organization::RootProjection::default();
                    let mut order=slice.order.iter();
                    let projected = fresh.read_with(
                        dir,
                        &selected.root,
                        &selected.name,
                        &selected.configuration,
                        |path| {
                            if order.next().map(PathBuf::as_path)!=Some(path){
                               return Err(std::io::ErrorKind::InvalidData.into())
                            }
                            slice
                                .files
                                .get(path)
                                .map(|(text, _)| text.clone())
                                .ok_or(std::io::ErrorKind::NotFound.into())
                        },
                        |path, _| slice.files[path].1.clone(),
                    );
                    if let Ok(input) = projected
                        && input.modules.len() == slice.files.len()
                    {
                        work = Some((slice.omitted, slice.restored, record.clone(), slice.lookups,slice.name_probes,slice.available,slice.decoded));
                        if let Some(raw) = &raw {
                            let mut state = raw.0.lock().unwrap();
                            if pinned.is_some() {
                                state.archives.push((record,slice.files.values().map(|(t,_)|t.clone()).collect()));
                            }
                            for (path, (text, parsed)) in slice.files {
                                state.modules.insert(
                                    path,
                                    RawModule {
                                        partial: true,
                                        used: true,
                                        text,
                                        parsed,
                                    },
                                );
                            }
                        }
                        return Ok(input);
                    }
                }
                if pinned.is_some(){
                    return Err(std::io::Error::other("saved source revision unavailable or edit outside one supported body, start with a complete run"))
                }
                let parse = |file: &Path, text: &proverb_syntax::SourceText| {
                    let root = &package.resolution.cache_root;
                    let (parsed, hit) = if let Some(raw) = &raw {
                        let pair = raw.read(root, file, text, &mut splices);
                        if options.verify_incremental && pair.0.diags.is_empty() {
                            mismatch |= pair.0.encode_clean()
                                != proverb_syntax::parse_direct_captures(text).encode_clean();
                        }
                        pair
                    } else {
                        crate::cache::parse(root, file, text)
                    };
                    if restart.is_some() {
                        builder
                            .0
                            .push((file.to_owned(), (text.clone(), parsed.clone())));
                    }
                    parse_reused += usize::from(hit);
                    parse_recomputed += usize::from(!hit);
                    parsed
                };
                if script {
                    proverb_resolve::organization::read_script_with_parser(
                        &selected.manifest,
                        &selected.name,
                        &selected.configuration,
                        parse,
                    )
                } else if let Some(state) = &mut root {
                    let mut fresh = proverb_resolve::organization::RootProjection::default();
                    let projection = if options.verify_incremental {
                        &mut fresh
                    } else {
                        &mut state.projection
                    };
                    let input = projection.read_with(
                        dir,
                        &selected.root,
                        &selected.name,
                        &selected.configuration,
                        |path| raw.as_ref().unwrap().source(path),
                        parse,
                    );
                    let (hits, misses) = projection.external_work();
                    external.0 += hits;
                    external.1 += misses;
                    input
                } else {
                    proverb_resolve::organization::read_crate_with_parser(
                        dir,
                        &selected.root,
                        &selected.name,
                        &selected.configuration,
                        parse,
                    )
                }
            })
            .map_err(|e| Failure::io(&dir.join(&selected.root), e))?;
        if let Some((omitted, restored, record, lookups, name_probes, available, decoded)) = work {
            if let Some((_, cache)) = restart {
                cache.project_library = record.closed_library;
                if root.is_some() {
                    restored_declarations = Some(restored);
                }
            }
            timings
                .stages
                .push(serde_json::json!({"stage":"checked-components","ms":0.0,
                "omitted":omitted,"restored":restored,"pass_threads":projection_threads(options.threads,restored_declarations),"record_bytes":record.bytes_read(),"shared_bytes":record.shared_bytes(),"paged":pinned.is_some(),"interface_lookups":lookups,"name_probes":name_probes,"modules":crate_input.modules.len(),"available_modules":available,"module_records":decoded}));
        } else if let Some((key, cache)) = restart
            && builder.0.len() == crate_input.modules.len()
        {
            cache.component_builder = Some(crate::restart::Plan {
                key,
                builder,
                parents: crate_input.modules.iter().map(|m| m.declared_in).collect(),
            });
        }
        let tests = index == 0 && options.test_build;
        if let Some(state) = root.filter(|_| !options.verify_incremental) {
            projections += usize::from(state.projection.reused());
            trusted.push(state.metadata(&mut crate_input, tests, &mut report_wrappers)?);
        } else {
            trusted.push(crate::dependency_trust::Declaration::first(&crate_input));
            if tests {
                report_wrappers = crate::testing::add_report_wrappers(&mut crate_input)?;
            }
        }
        if index != 0 {
            // Aliases govern user lookup. The index keeps same-named local
            // instances distinct for generated names within this build.
            crate_input.source.name = format!("{}#{}", crate_input.source.name, index);
        }
        inputs.extend(
            crate_input
                .modules
                .iter()
                .map(|module| module.physical_path.clone()),
        );
        inputs.extend(selected.workspace_manifest.iter().cloned());
        inputs.push(selected.manifest.clone());
        organization.extend(crate_input.modules.into_iter().map(Some));
        parsed.extend(crate_input.parsed);
        sources.push(crate_input.source);
    }
    if mismatch {
        return Err(Failure::mismatch("module parse"));
    }
    if live.is_some() {
        timings.reuse(
            "root-projections",
            projections,
            graph.units.len() - projections,
        );
        timings.reuse("external-projections", external.0, external.1);
        timings.reuse("module-revisions", parse_reused, splices);
    }
    timings.reuse("parse-files", parse_reused, parse_recomputed);
    timings.measure("dependency-trust", || {
        crate::dependency_trust::check(graph, package.resolution, &trusted)
    })?;

    protected.extend(inputs.iter().cloned());
    Ok(ManifestSources {
        restored_declarations,
        sources,
        parsed,
        organization,
        inputs,
        report_wrappers,
    })
}

/// Add the standard library before the packages: the compiler's own, or
/// the source directory that `--std` names, and before it the compiler's
/// foundation crate. Loaded first, its ids are the
/// same in every program (`proverb_resolve::with_std_for_target`).
fn add_manifest_std(
    options: &Options,
    sources: &mut Vec<proverb_resolve::PackageSource>,
    parsed: &mut Vec<proverb_syntax::Parsed>,
    organization: &mut Vec<Option<proverb_resolve::organization::ModuleInput>>,
) -> Result<()> {
    let standard = match &options.standard {
        Some(directory) => proverb_resolve::organized_standard_at(directory, options.target)
            .map_err(|e| Failure::io(directory, e))?,
        None => proverb_resolve::organized_standard(options.target),
    };
    prepend_libraries(standard, sources, parsed, organization);
    Ok(())
}

fn prepend_libraries(
    standard: proverb_resolve::organization::OrganizedCrate,
    sources: &mut Vec<proverb_resolve::PackageSource>,
    parsed: &mut Vec<proverb_syntax::Parsed>,
    organization: &mut Vec<Option<proverb_resolve::organization::ModuleInput>>,
) {
    organization.splice(0..0, standard.modules.into_iter().map(Some));
    parsed.splice(0..0, standard.parsed);
    sources.insert(0, standard.source);
    // the crate below it, first of all (RFC 0082)
    let foundation = proverb_resolve::organized_foundation();
    organization.splice(0..0, foundation.modules.into_iter().map(Some));
    parsed.splice(0..0, foundation.parsed);
    sources.insert(0, foundation.source);
}

/// Inspect a replacement library without a client crate.
pub(crate) fn standard_only(
    options: &Options,
) -> Result<(proverb_resolve::Resolved, Vec<PathBuf>)> {
    load_standard(options, &mut Default::default())
}

fn load_standard(
    options: &Options,
    wrappers: &mut crate::testing::ReportWrappers,
) -> Result<(proverb_resolve::Resolved, Vec<PathBuf>)> {
    if !options.default_source_path || options.standard.is_none() {
        return Err(Failure::new(
            1,
            "missing package",
            "select a package or single .prvb file",
        ));
    }
    let (mut sources, mut parsed, mut modules) = (Vec::new(), Vec::new(), Vec::new());
    let directory = options.standard.as_ref().unwrap();
    let mut library =
        proverb_resolve::configured_standard_at(directory, options.target, options.test_build)
            .map_err(|e| Failure::io(directory, e))?;
    if options.test_build {
        *wrappers = crate::testing::add_report_wrappers(&mut library)?;
        // The process harness has no Proverb files. Keep std in its normal
        // library role for declaration admission and Core elaboration.
        sources.push(proverb_resolve::PackageSource {
            layout: Default::default(),
            name: "proverb_test_harness".into(),
            standard: false,
            shown_under: String::new(),
            files: Vec::new(),
        });
    }
    prepend_libraries(library, &mut sources, &mut parsed, &mut modules);
    let inputs = sources
        .iter()
        .filter(|p| p.name == "std")
        .flat_map(|p| {
            p.files
                .iter()
                .map(|(f, _)| PathBuf::from(&p.shown_under).join(f))
        })
        .collect();
    Ok((
        proverb_resolve::resolve_organized(sources, parsed, modules, Vec::new(), options.threads),
        inputs,
    ))
}

/// The shipped library's prefix for packages with manifests, unless
/// `--std` names another library.
fn manifest_prefix(
    options: &Options,
    timings: &mut Timings,
) -> Option<std::sync::Arc<proverb_sysroot::Prefix>> {
    options
        .standard
        .is_none()
        .then(|| timings.measure("std-prefix", || proverb_sysroot::prefix(options.target)))
}

/// Complete source inputs of the ordinary resolver.
#[derive(Clone)]
struct ResolverInputs {
    sources: Vec<proverb_resolve::PackageSource>,
    parsed: Vec<proverb_syntax::Parsed>,
    organization: Vec<Option<proverb_resolve::organization::ModuleInput>>,
    edges: Vec<proverb_resolve::CrateEdges>,
}

impl ResolverInputs {
    /// Whether every file, module and edge is the one `other` has. An
    /// unedited file normally shares its text and tree with the last request.
    fn same(&self, other: &Self) -> bool {
        use proverb_resolve::package::Layout;
        self.sources.len() == other.sources.len()
            && self.parsed.len() == other.parsed.len()
            && self.edges == other.edges
            && self.organization == other.organization
            && self.sources.iter().zip(&other.sources).all(|(a, b)| {
                matches!((&a.layout, &b.layout), (Layout::Root, Layout::Root))
                    && a.name == b.name
                    && a.standard == b.standard
                    && a.shown_under == b.shown_under
                    && a.files == b.files
            })
            && self.parsed.iter().zip(&other.parsed).all(|(a, b)| {
                a.tree.same_layout(&b.tree)
                    && a.ordinals == b.ordinals
                    && a.diags.is_empty()
                    && b.diags.is_empty()
            })
    }

    /// Resolve after the library's `prefix`, or with a library already
    /// among the sources.
    fn resolve(
        self,
        prefix: Option<&proverb_sysroot::Prefix>,
        threads: usize,
    ) -> proverb_resolve::Resolved {
        match prefix {
            Some(prefix) => proverb_resolve::resolve_organized_beside(
                &prefix.resolved,
                self.sources,
                self.parsed,
                self.organization,
                self.edges,
                threads,
            ),
            None => proverb_resolve::resolve_organized(
                self.sources,
                self.parsed,
                self.organization,
                self.edges,
                threads,
            ),
        }
    }
}

enum Expanded {
    /// No callback literal is left to expand. The inputs are not resolved.
    Ready(ResolverInputs),
    /// A callback is invalid. The diagnostics are in this resolution.
    Rejected(Box<proverb_resolve::Resolved>),
}

/// The last expansion of a session's target. Expansion resolves and checks
/// the whole package to infer callback signatures, and it writes new trees.
/// A target whose files did not change gets its earlier trees back, which
/// every later stage then recognizes as unchanged.
#[derive(Default)]
struct ExpansionSession(Option<Expansion>);

struct Expansion {
    from: ResolverInputs,
    from_wrappers: Vec<Vec<crate::testing::ReportWrapper>>,
    to: ResolverInputs,
    to_wrappers: Vec<Vec<crate::testing::ReportWrapper>>,
}

impl ExpansionSession {
    /// Expand beside the shipped library, or repeat the last expansion.
    fn expand(
        &mut self,
        options: &Options,
        prefix: &proverb_sysroot::Prefix,
        inputs: ResolverInputs,
        wrappers: &mut Vec<Vec<crate::testing::ReportWrapper>>,
        timings: &mut Timings,
    ) -> Result<Expanded> {
        if !requires_expansion(&inputs.parsed) {
            self.0 = None;
            return Ok(Expanded::Ready(inputs));
        }
        let last = self
            .0
            .take()
            .filter(|last| last.from_wrappers == *wrappers && last.from.same(&inputs));
        timings.reuse(
            "callback-expansion",
            usize::from(last.is_some()),
            usize::from(last.is_none()),
        );
        if let Some(last) = last {
            if options.verify_incremental {
                let mut fresh = wrappers.clone();
                let Expanded::Ready(expanded) =
                    expand_callbacks(options, Some(prefix), inputs, &mut fresh)?
                else {
                    return Err(Failure::mismatch("callback expansion"));
                };
                let texts = |inputs: &ResolverInputs| {
                    let files = inputs.sources.iter().flat_map(|s| &s.files);
                    files.map(|(_, text)| text.clone()).collect::<Vec<_>>()
                };
                if fresh != last.to_wrappers || texts(&expanded) != texts(&last.to) {
                    return Err(Failure::mismatch("callback expansion"));
                }
            }
            wrappers.clone_from(&last.to_wrappers);
            let inputs = last.to.clone();
            self.0 = Some(last);
            return Ok(Expanded::Ready(inputs));
        }
        let (from, from_wrappers) = (inputs.clone(), wrappers.clone());
        let expanded = expand_callbacks(options, Some(prefix), inputs, wrappers)?;
        if let Expanded::Ready(to) = &expanded {
            self.0 = Some(Expansion {
                from,
                from_wrappers,
                to: to.clone(),
                to_wrappers: wrappers.clone(),
            });
        }
        Ok(expanded)
    }
}

fn requires_expansion(parsed: &[proverb_syntax::Parsed]) -> bool {
    parsed.iter().any(|p| p.tree.has_callbacks())
}

/// Lower callback literals of packages with manifests to ordinary items,
/// after adding the library that `--std` names where there is no `prefix`.
fn expand_callbacks(
    options: &Options,
    prefix: Option<&proverb_sysroot::Prefix>,
    mut inputs: ResolverInputs,
    wrappers: &mut [Vec<crate::testing::ReportWrapper>],
) -> Result<Expanded> {
    let clients = inputs.parsed.len();
    let packages = inputs.sources.len();
    if prefix.is_none() {
        add_manifest_std(
            options,
            &mut inputs.sources,
            &mut inputs.parsed,
            &mut inputs.organization,
        )?;
    }
    // Infer contextual callback signatures from ordinary calls. This pass
    // never admits code. Resolve and check the expanded package as usual.
    // An earlier callback may determine the input of a later one through
    // an associated output. Bindings and closure-typed parameters acquire
    // their call signatures before the literals become concrete records.
    let first = inputs.parsed.len() - clients;
    let first_package = inputs.sources.len() - packages;
    while requires_expansion(&inputs.parsed[first..]) {
        let mut provisional = inputs.clone().resolve(prefix, options.threads);
        if provisional.errors() != 0 {
            break;
        }
        let checked = match prefix {
            Some(prefix) => proverb_types::check_beside_prefix(
                &prefix.types,
                &provisional,
                options.threads,
                true,
                options.target,
            ),
            None => {
                proverb_types::check_for_target(&provisional, options.threads, true, options.target)
            }
        };

        let start = provisional.world.files.len() - clients;
        let immediate = callbacks::diagnostics::validate(&mut provisional, &checked, start);
        if provisional.errors() != 0 {
            return Ok(Expanded::Rejected(Box::new(provisional)));
        }
        if !callbacks::lower(
            &provisional,
            &checked,
            &mut inputs.sources[first_package..],
            &mut inputs.parsed[first..],
            wrappers,
            immediate,
        ) {
            break;
        }
    }
    Ok(Expanded::Ready(inputs))
}

pub fn resolve_manifest(
    options: &Options,
    package: PackageInput<'_>,
) -> Result<proverb_resolve::Resolved> {
    let graph = package.graph.reachable(package.root);
    let mut timings = Timings::new();
    let ManifestSources {
        sources,
        parsed,
        organization,
        ..
    } = read_manifest_sources(
        None,
        None,
        options,
        &package,
        &graph,
        &mut timings,
        &mut Vec::new(),
    )?;
    let prefix = manifest_prefix(options, &mut timings);
    let inputs = ResolverInputs {
        sources,
        parsed,
        organization,
        edges: graph.edges,
    };
    Ok(
        match expand_callbacks(options, prefix.as_deref(), inputs, &mut [])? {
            Expanded::Ready(inputs) => inputs.resolve(prefix.as_deref(), options.threads),
            Expanded::Rejected(resolved) => *resolved,
        },
    )
}

pub fn load(
    options: &Options,
    timings: &mut Timings,
    protected: &mut Vec<PathBuf>,
    package: Option<PackageInput<'_>>,
    consumer: Consumer,
) -> Result<Loaded> {
    load_in(options, timings, protected, package, None, None, consumer)
}

#[derive(Default)]
pub struct FrontendSession {
    validation: proverb_types::typed_out::DeclarationSession,
    pub(super) modules: ModuleParses,
    roots: Vec<RootSource>,
    selected: Vec<selection::SelectedFile>,
    interface: Option<InterfaceRevision>,
    discovery: Option<(proverb_resolve::DeclarationEpoch, Vec<crate::testing::Test>)>,
    declarations: Option<(
        proverb_types::ExportVersion,
        std::sync::Arc<DeclarationIndex>,
    )>,
    expansion: ExpansionSession,
    resolution: proverb_resolve::ResolutionSession,
    growth: Option<proverb_core::generics::chapter13::GrowthSession>,
    // TypedDecl owns its local terms. The cache rechecks the target
    // context, numbered namespace and dependencies even after a reset.
    pub(super) bodies: crate::cache::SessionBodies,
    pub(super) terms: Option<proverb_store::terms::Store>,
    elaboration: proverb_elab::from_typed::ElaborationCache,
}

pub enum Consumer {
    Complete,
    Check,
    TestRunner,
}

/// Retain the target's store across elaborations. Transfer it with the
/// resulting program only after the complete frontend succeeds. If a
/// later target fails while this one is pending, the empty slot forces
/// a fresh store (and invalidates the old session through its lineage).
pub fn load_in(
    options: &Options,
    timings: &mut Timings,
    protected: &mut Vec<PathBuf>,
    package: Option<PackageInput<'_>>,
    mut session: Option<(&crate::testing::HarnessOptions, &mut FrontendSession)>,
    sibling: Option<&mut proverb_core::generics::chapter13::GrowthSession>,
    consumer: Consumer,
) -> Result<Loaded> {
    if options.core {
        let path = &options.paths[0];
        let text = timings
            .measure("read-input", || std::fs::read_to_string(path))
            .map_err(|e| Failure::io(path, e))?;
        let core = timings.measure("parse-core", || crate::core_io::read(&text))?;
        return Ok(Loaded {
            core,
            metadata: Metadata {
                restored_declarations: None,
                pending_std: Default::default(),
                files: vec![],
                declarations: Default::default(),
                tests: vec![],
                inputs: vec![path.clone()],
                cache: None,
                frontend_key: None,
            },
        });
    }
    let mut report_wrappers = crate::testing::ReportWrappers::default();
    let mut cache = None;
    let mut restored_declarations = None;
    let mut pass_threads = options.threads;
    let mut frontend_key = None;
    let mut cacheable_sources = false;
    let mut independent = None;
    // the shipped library resolved and its signatures, once per process,
    // that a program loaded beside it starts from; not for a library that
    // `--std` names
    let mut prefix = None;
    let (resolved, inputs) = if let Some(package) = package {
        let graph = package.graph.reachable(package.root);
        // The cache keys on the compiler, whose standard library `--std`
        // replaces, so a build with `--std` is not cached.
        if options.standard.is_none() {
            cache = timings.measure("cache-context", || {
                crate::cache::TargetCache::new(
                    package.resolution,
                    &graph.units,
                    &graph.edges,
                    options,
                )
            });
        }
        let ManifestSources {
            sources,
            parsed,
            organization,
            inputs,
            restored_declarations: restored,
            report_wrappers: wrappers,
        } = read_manifest_sources(
            // Consumers requiring full output (including core dumps)
            // must not observe a projected program.
            cache.as_mut().and_then(|c| match consumer {
                Consumer::Complete => None,
                Consumer::Check => Some((c, "check")),
                Consumer::TestRunner => Some((c, "test")),
            }),
            session.as_mut().map(|(_, s)| &mut **s),
            options,
            &package,
            &graph,
            timings,
            protected,
        )?;
        restored_declarations = restored;
        pass_threads = projection_threads(options.threads, restored);
        report_wrappers = wrappers;
        cacheable_sources =
            cache.is_some() && !options.types && parsed.iter().all(|p| p.diags.is_empty());
        // Only a test target can consume a linked runner.
        if cacheable_sources && options.test_build {
            let (key, hits, reads) = timings.measure("selected-source-key", || {
                let mut scratch = Vec::new();
                let selected = session
                    .as_mut()
                    .map_or(&mut scratch, |(_, state)| &mut state.selected);
                selected_source_key(&sources, &parsed, &organization, selected)
            });
            timings.reuse("selected-source-groups", hits, reads);
            frontend_key = Some(key);
        }
        prefix = manifest_prefix(options, timings);
        let inputs_before = ResolverInputs {
            sources,
            parsed,
            organization,
            edges: graph.edges,
        };
        let start = std::time::Instant::now();
        let mut ready = match (session.as_mut(), prefix.as_deref()) {
            (Some((_, state)), Some(std)) => state.expansion.expand(
                options,
                std,
                inputs_before,
                &mut report_wrappers.files,
                timings,
            ),
            (_, prefix) => {
                expand_callbacks(options, prefix, inputs_before, &mut report_wrappers.files)
            }
        }?;
        timings.add("expand-callbacks", start.elapsed().as_secs_f64() * 1000.0);
        // Callback expansion is the last structural rewrite.
        if session.is_some()
            && cacheable_sources
            && let Expanded::Ready(inputs) = &mut ready
        {
            timings.measure("function-addresses", || {
                for (index, module) in inputs.parsed.iter_mut().enumerate() {
                    module.tree.address_functions();
                    for wrapper in report_wrappers.files.get_mut(index).into_iter().flatten() {
                        wrapper.address(&module.tree);
                    }
                }
            });
        }
        let resolved = match (ready, session.as_mut(), prefix.as_deref()) {
            // The rejected signatures were already resolved. The session
            // keeps the last clean revision for the next request.
            (Expanded::Rejected(resolved), ..) => std::sync::Arc::from(resolved),
            (Expanded::Ready(inputs), Some((_, state)), Some(std)) => {
                if options.verify_incremental {
                    independent = Some(
                        timings
                            .measure("verify-resolution", || inputs.clone().resolve(Some(std), 1)),
                    );
                }
                let (resolved, reused) = timings.measure("resolve", || {
                    state.resolution.resolve(
                        &std.resolved,
                        inputs.sources,
                        inputs.parsed,
                        inputs.organization,
                        inputs.edges,
                        pass_threads,
                    )
                });
                timings.reuse(
                    "resolved-environment",
                    usize::from(reused),
                    usize::from(!reused),
                );
                if let Some(check) = &independent
                    && reused
                    && (check.errors() != 0
                        || check.warnings() != 0
                        || check.dump() != resolved.dump()
                        || !check
                            .world
                            .items
                            .iter()
                            .map(|item| item.name_span)
                            .eq(resolved.world.items.iter().map(|item| item.name_span)))
                {
                    return Err(Failure::mismatch("resolution"));
                }
                resolved
            }
            (Expanded::Ready(inputs), _, prefix) => std::sync::Arc::new(
                timings.measure("resolve", || inputs.resolve(prefix, options.threads)),
            ),
        };
        (resolved, inputs)
    } else {
        let (resolved, inputs) =
            timings.measure("resolve", || load_standard(options, &mut report_wrappers))?;
        protected.extend(inputs.iter().cloned());
        (std::sync::Arc::new(resolved), inputs)
    };
    for (i, f) in resolved.files.iter().enumerate() {
        for d in &f.diags {
            if !d.is_warning()
                && let Some(failure) =
                    crate::testing::wrapper_failure(&report_wrappers, &resolved, i, d)
            {
                return Err(failure);
            }
            report_source(&resolved, i, d, options.json);
        }
    }
    if resolved.errors() > 0 {
        return Err(Failure::reported());
    }
    let roots = session.as_ref().map_or_else(Vec::new, |(flags, _)| {
        flags.launch_roots(&report_wrappers, &resolved.world)
    });
    let requests = (!roots.is_empty() && prefix.is_some()).then(proverb_work::Requests::default);
    if let (Some(cache), Some((_, state))) = (cache.as_mut(), session.as_mut()) {
        timings.measure("resident-signature-positions", || {
            cache.begin_session(&mut state.bodies, &resolved);
        });
    }
    let export = |prefix: &proverb_types::TypesPrefix, cache| {
        // A one-shot build has no future revision to consume these results.
        let Some((_, state)) = session.as_ref() else {
            let (checked, reuse) = proverb_types::check_for_export(
                prefix,
                &resolved,
                pass_threads,
                options.target,
                cache,
            );
            return (proverb_elab::from_typed::Exported::from(checked), reuse);
        };
        let launch = std::sync::OnceLock::new();
        let stream = proverb_types::ExportRequests {
            priorities: requests.as_ref(),
            indexed: Some(&|ids| {
                let Some(priorities) = &requests else { return };
                let keys = launch.get_or_init(|| {
                    roots
                        .iter()
                        .filter_map(|&(file, node)| ids.of(file, node))
                        .collect::<std::collections::HashSet<_>>()
                });
                for &key in keys {
                    priorities.add(key, proverb_work::Priority::Launch);
                }
            }),
            ready: &|slot, _| {
                let Some(priorities) = &requests else { return };
                let keys = launch.get().expect("roots indexed before typing");
                // Only follow one edge from the original roots. A pull must
                // never depend on which worker happened to finish first.
                if keys.contains(&slot.key) {
                    let mut seen = std::collections::HashSet::new();
                    for key in slot.callees() {
                        if !keys.contains(&key) && seen.insert(key) {
                            priorities.add(key, proverb_work::Priority::Launch);
                        }
                    }
                }
            },
        };
        state.elaboration.export(
            stream,
            prefix,
            &resolved,
            pass_threads,
            options.target,
            cache,
        )
    };
    let checked = if let Some(cache) = cache.as_mut().filter(|_| cacheable_sources) {
        let (checked, reuse) = timings.measure("typecheck", || {
            if let Some(prefix) = &prefix {
                return export(&prefix.types, Some((cache, options.verify_incremental)));
            }
            let (checked, reuse) = proverb_types::check_with_cache(
                &resolved,
                pass_threads,
                options.target,
                cache,
                options.verify_incremental,
                prefix.as_ref().map(|p| &p.types),
            );
            (checked.into(), reuse)
        });
        if std::env::var_os("PROVERB_WIDE_READS").is_some() {
            eprintln!(
                "bodies whose check read the whole program: {}",
                proverb_types::whole_reads()
            );
        }
        if let Some(&file) = reuse.signatures_differ.first() {
            return Err(Failure::new(
                906,
                format!(
                    "the stored signatures of {} differ from those collected afresh",
                    resolved.world.file(file).path
                ),
                "This is a compiler bug: please report it. Removing target/proverb-cache works around it.",
            ));
        }
        if let Some(&id) = reuse.differs.first() {
            let f = &checked.sigs.fns[id.0 as usize];
            return Err(Failure::new(
                906,
                format!(
                    "the stored check of `{}` in {} differs from a fresh check",
                    f.name,
                    resolved.world.file(f.file).path
                ),
                "This is a compiler bug: please report it. Removing target/proverb-cache works around it.",
            ));
        }
        timings.reuse(
            "module-signatures",
            reuse.signatures.reused,
            reuse.signatures.recomputed,
        );
        timings.reuse("typed-body", reuse.bodies.reused, reuse.bodies.recomputed);
        if options.timings {
            let (shared, local) = checked.sigs.identities.item_counts();
            timings.stages.push(serde_json::json!({
                "stage": "identity-items", "ms": 0.0, "shared": shared, "local": local
            }));
        }
        if let (Some(next), Some((_, state))) = (reuse.resident, session.as_mut()) {
            timings.stages.push(serde_json::json!({
                "stage": "resident-bodies", "ms": 0.0, "hits": next.hits,
                "restart_recipes":next.restart_recipes,"restart_loaded":next.restart_loaded,
                "restart_pages":next.restart_pages,"restart_matches":next.restart_matches,"restart_writes":next.restart_writes,
                "retained_bytes": next.bytes, "source_bytes": next.source_bytes(),
                "signature_hits": next.signature_hits,
                "declarations_reused": next.declarations_reused,
                "relocated_exports":next.relocated_exports, "visited":next.visited,"sparse":next.sparse,
            }));
            cache.end_session(&mut state.bodies, next);
        }
        checked
    } else {
        timings.measure("typecheck", || match &prefix {
            Some(prefix) => export(&prefix.types, None).0,
            None => proverb_types::check_for_target(&resolved, pass_threads, true, options.target)
                .into(),
        })
    };
    if checked.exported_functions() != 0 {
        let hits = checked.reused_exports();
        timings.reuse("typed-export", hits, checked.exported_functions() - hits);
    }
    if options.types {
        print!("{}", checked.dump(&resolved));
    }
    for (i, f) in checked.files.iter().enumerate() {
        for d in &f.diags {
            if !d.is_warning()
                && let Some(failure) =
                    crate::testing::wrapper_failure(&report_wrappers, &resolved, i, d)
            {
                return Err(failure);
            }
            report_source(&resolved, i, d, options.json);
        }
    }
    // a warning is stored with the front end's result, so that a run that
    // reuses it reports the warning again (RFC 0050 W1)
    let warnings: Vec<(usize, Diagnostic)> = resolved
        .files
        .iter()
        .zip(checked.files.iter())
        .enumerate()
        .flat_map(|(i, (a, b))| a.diags.iter().chain(&b.diags).map(move |d| (i, d)))
        .filter(|(_, d)| d.is_warning())
        .map(|(i, d)| (i, d.clone()))
        .collect();
    if !warnings.is_empty()
        && let Some(c) = &mut cache
    {
        c.pending_components = None;
    }
    if !warnings.is_empty() && !options.json {
        emit(false, crate::warning_count(warnings.len()));
    }
    if checked.errors() > 0 {
        return Err(Failure::reported());
    }
    if options.deny_warnings && !warnings.is_empty() {
        emit(false, crate::denied_warnings(warnings.len()));
        return Err(Failure::reported());
    }
    if let Some(c) = &mut cache
        && let Some(plan) = c.component_builder.take()
        && warnings.is_empty()
    {
        c.pending_components = timings.measure("snapshot-index", || {
            plan.finish(&resolved, options.test_build)
        });
    }
    // A module without an implementation still requires checking but
    // cannot produce an artifact (mod.spec.complete).
    let incomplete = incomplete_modules(&resolved);
    refuse_incomplete(&incomplete, options, |file, d| {
        report_source(&resolved, file, d, options.json)
    })?;
    {
        let errors =
            if let Some((_, state)) = session.as_mut().filter(|_| !options.verify_incremental) {
                let (errors, reused) = state.validation.check(&resolved, &checked);
                timings.reuse(
                    "declaration-validation",
                    usize::from(reused),
                    usize::from(!reused),
                );
                errors
            } else {
                proverb_types::typed_out::declaration_errors(&resolved, &checked)
            };
        if !errors.is_empty() {
            for (file, d) in errors {
                report_source(&resolved, file.0 as usize, &d, options.json);
            }
            return Err(Failure::reported());
        }
    }
    source_entry(&resolved, &checked, options)?;
    let tests = if options.test_build {
        let mut state = session.as_mut().map(|(_, s)| &mut s.discovery);
        if let Some((epoch, _)) = state.as_deref_mut().and_then(Option::as_mut)
            && resolved
                .body_revision()
                .and_then(|r| r.displacement(epoch))
                .is_some()
        {
            // Discovery stores paths and bridge names, never byte positions.
            *epoch = resolved.declaration_epoch().unwrap().clone();
        }
        if let Some((_, tests)) = state
            .as_deref()
            .and_then(Option::as_ref)
            .filter(|(epoch, _)| {
                !options.verify_incremental
                    && resolved
                        .declaration_epoch()
                        .is_some_and(|current| current.same(epoch))
            })
        {
            timings.reuse("discover-tests", 1, 0);
            tests.clone()
        } else {
            let tests = discover_tests(
                &resolved,
                &checked,
                &report_wrappers,
                cache.as_ref(),
                timings,
            )?;
            if let Some(state) = state {
                *state = resolved
                    .declaration_epoch()
                    .map(|epoch| (epoch.clone(), tests.clone()));
            }
            tests
        }
    } else {
        vec![]
    };
    let executable = options.mode != crate::build_options::Mode::Check || options.test_build;
    let pending_std = if !executable {
        PendingStd::None
    } else if session.is_some() {
        PendingStd::Live(resolved.clone(), checked.sigs.clone())
    } else {
        PendingStd::Owned(timings.measure("pending-declarations", || {
            pending_declarations(&resolved, &checked.sigs).collect()
        }))
    };
    let interface_slot = session.as_mut().map(|(_, state)| &mut state.interface);
    let previous = interface_slot
        .as_deref()
        .and_then(Option::as_ref)
        .filter(|old| {
            old.target == options.target
                && !options.verify_incremental
                && (checked.retains_positions(&old.version)
                    || (old.interface.unbound_import.is_none()
                        // A rebound call may be the first reference to a
                        // trusted import in another file.
                        && resolved.files.iter().all(|f|f.trusted_c_imports.is_empty())
                        && checked.replacements(&old.version).is_some()))
        });
    let reused = previous.is_some();
    let interface = if let Some(old) = previous {
        old.interface.clone()
    } else {
        timings.measure("package-interface", || {
            package_interface(&resolved, &checked, options)
        })?
    };
    if let Some(slot) = interface_slot {
        timings.reuse(
            "interface-revisions",
            usize::from(reused),
            usize::from(!reused),
        );
        // Probes depend on canonicalized directories outside the compiler
        // revision. Always re-read those inputs when headers are present.
        *slot = interface.headers.is_empty().then(|| InterfaceRevision {
            version: checked.export_version(),
            target: options.target,
            interface: interface.clone(),
        });
    }
    let PackageInterface {
        unbound_import,
        headers,
        imports,
        foreign,
        main,
        start,
    } = interface;
    let width = options.target.pointer_width.bits();
    // An override was resolved and type checked together with the
    // user package. Elaborate those same trees, including their bodies.
    // Only the built-in library has a reusable checked prefix.
    let library = if options.standard.is_some() {
        None
    } else {
        Some(timings.measure("std-load", || crate::sysroot::load(options.target))?)
    };
    let mut fresh = None;
    let (terms, mut replay, growth_session, location_cache) = match session {
        Some((_, s)) => (
            &mut s.terms,
            Some(&mut s.elaboration),
            Some(s.growth.get_or_insert_with(|| {
                library
                    .as_ref()
                    .map_or_else(Default::default, |l| l.growth_session())
            })),
            Some(&mut s.declarations),
        ),
        None => (&mut fresh, None, None, None),
    };
    let st = terms.get_or_insert_with(|| {
        library
            .as_ref()
            .map_or_else(proverb_core::chapter13::new_store, |l| l.new_store())
    });
    let mut trust_origins = std::collections::HashMap::new();
    if options.trust_report.is_some() && library.is_some() {
        for (i, f) in checked.sigs.fns.iter().enumerate() {
            let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
            if decl.child(proverb_syntax::Kind::TrustedNote).is_some() {
                let name = proverb_types::typed_out::fn_path(
                    &resolved,
                    &checked.sigs,
                    proverb_types::FnId(i as u32),
                );
                trust_origins.insert(name, (f.file.0, f.node));
            }
        }
    }
    let report_positions = replay.as_ref().map(|_| checked.sigs.fns.position_work());
    let version = checked.export_version();
    let previous = location_cache
        .as_deref()
        .and_then(Option::as_ref)
        .filter(|(parent, _)| checked.replacements(parent).is_some());
    let elaborated = timings.measure("chapter13-frontend", || match &library {
        Some(library) => proverb_elab::from_source::chapter13_revision(
            st,
            &resolved,
            checked,
            &library.env,
            &library.program,
            proverb_work::Schedule {
                threads: pass_threads,
                requests: requests.as_ref(),
            },
            replay.as_deref_mut(),
        ),
        None => proverb_elab::from_source::chapter13_program(st, &resolved, &checked, width)
            .map(|(p, origins)| (p.after(proverb_core::chapter13::prelude()), origins.into())),
    });
    // Rebuild typed trees serially from the resolved package, bypassing
    // both worker exports and the live declaration cache. Intern into the
    // same store so terms, source origins and stops compare exactly.
    if options.verify_incremental
        && replay.is_some()
        && let (Some(prefix), Some(library)) = (&prefix, &library)
    {
        timings.measure("verify-elaboration", || {
            let reference_source = independent.as_ref().unwrap_or(&resolved);
            let fresh = proverb_types::check_with_prefix(
                &prefix.types,
                reference_source,
                1,
                true,
                options.target,
            );
            if fresh.errors() != 0 {
                return Err(Failure::mismatch("type check"));
            }
            let reference = proverb_elab::from_source::chapter13_program_after(
                st,
                reference_source,
                &fresh,
                &library.env,
                &library.program,
            );
            if elaborated != reference.map(|(p, o)| (p, o.into())) {
                return Err(Failure::mismatch("elaboration"));
            }
            Ok(())
        })?;
    }
    let (mut program, origins) = elaborated.map_err(|stop| {
        match proverb_elab::diagnostics::elaboration(&stop, &resolved) {
            Ok((file, d)) => {
                report_source(&resolved, file as usize, &d, options.json);
                Failure::reported()
            }
            Err(failure) => failure.into(),
        }
    })?;
    // When `main` takes roots, the host calls an entry that has `start`
    // grant them (RFC 0080 D7)
    let granted = main.clone();
    let main = match (&main, &start) {
        (Some(m), Some(s)) => {
            match proverb_elab::entry::host_entry(&program, m, s).map_err(|roots| {
                Failure::new(902, roots.message("an entry"), crate::testing::ROOTS_HELP)
            })? {
                Some((sig, body)) => {
                    let entry = proverb_elab::entry::HOST_ENTRY.to_string();
                    program.fns.push((entry.clone(), sig));
                    program.bodies.push((entry.clone(), body));
                    Some(entry)
                }
                None => main,
            }
        }
        _ => main,
    };
    let sparse = replay.as_ref().is_some_and(|cache| cache.sparse());
    if let (Some(cache), Some(_)) = (replay, &library) {
        let (hits, misses) = cache.counts();
        timings.reuse("elaborated-decl", hits, misses);
        timings.stages.push(serde_json::json!({
            "stage": "elaboration-ready", "ms": 0.0, "jobs": cache.streamed(),
            "fresh": cache.early(), "environment_reused": cache.environment_reused(),
            "sparse": cache.sparse(), "visited": if cache.sparse() { misses } else { hits+misses }, "materialized":if cache.sparse(){misses}else{hits+misses}
        }));
    }
    // The language rejects unbounded instantiation even for an
    // unreachable function or a profile using shared bodies.
    let tracked = growth_session.is_some() || sibling.is_some();
    let (growth, reused) = timings.measure("generic-growth", || match (growth_session, sibling) {
        (Some(session), peer) => session.check_with(&program, peer),
        (None, Some(batch)) => batch.check(&program),
        (None, None) => (
            proverb_core::generics::chapter13::growing_call(&program),
            false,
        ),
    });
    if tracked {
        timings.reuse(
            "finite-instantiation",
            usize::from(reused),
            usize::from(!reused),
        );
    }
    if reused
        && options.verify_incremental
        && timings.measure("verify-growth", || {
            proverb_core::generics::chapter13::growing_call(&program).is_some()
        })
    {
        return Err(Failure::mismatch("generic growth"));
    }
    if let Some(growth) = growth {
        let (file, d) = proverb_elab::diagnostics::growth(growth, &origins.to_vec(), &resolved)?;
        report_source(&resolved, file as usize, &d, options.json);
        return Err(Failure::reported());
    }
    if let Some(c) = &cache {
        timings.measure("source-artifacts-write", || c.publish_source_artifacts());
    }
    // Separate the runner namespace even if both pipelines read identical source.
    let frontend_key =
        frontend_key.map(|key| blake3::derive_key("proverb chapter13 runner v2", &key));
    // Use the same source partition for native object reuse as for
    // diagnostics. Generated functions without origins stay together.
    // A node-preserving edit of this exact parent keeps
    // declaration names, file numbers and identifier nodes unchanged.
    let declarations = if let Some((_, locations)) = previous.filter(|_| sparse) {
        locations.clone()
    } else {
        std::sync::Arc::new(DeclarationIndex {
            scheduling: Default::default(),
            locations: origins
                .iter()
                .filter_map(|origin| {
                    let file = origin.file as usize;
                    let declaration = origin.decl.0;
                    let decl = resolved.world.files[file].parsed.tree.node(declaration);
                    Some(Location {
                        name: origin.name.clone(),
                        file,
                        identifier: decl.child(proverb_syntax::Kind::Ident)?.index(),
                    })
                })
                .collect(),
        })
    };
    if let Some(slot) = location_cache {
        *slot = Some((version, declarations.clone()));
    }
    if let Some((translated, bulk)) = report_positions {
        let (regions, packed) = resolved
            .world
            .files
            .iter()
            .map(|f| f.parsed.tree.region_work())
            .fold((0, false), |(a, b), (n, p)| (a + n, b || p));
        let source=resolved.world.files.iter().find_map(|file|file.text.splice_work()).map(|(copied,pieces,flattened)|serde_json::json!({"copied_bytes":copied,"pieces":pieces,"flattened":flattened}));
        timings.stages.push(serde_json::json!({
            "stage":"position-work","ms":0.0,"translated_headers":translated,"translated_names":resolved.world.items.translated(),
            "bulk_headers":bulk,"function_regions":regions,"packed_copy":packed,"source_splice":source
        }));
    }
    Ok(Loaded {
        core: Chapter13 {
            target: options.target,
            store: terms.take().unwrap(),
            program,
            source: Chapter13Source {
                trust_origins,
                unbound_import,
                headers,
                imports,
                foreign,
                requests,
                library_kernel: library.and_then(|l| l.kernel.clone()),
                origins,
                main,
                granted,
                start,
            },
        },
        metadata: Metadata {
            restored_declarations,
            pending_std,
            files: source_files(resolved),
            declarations,
            tests,
            inputs,
            cache,
            frontend_key,
        },
    })
}

fn source_files(resolved: std::sync::Arc<proverb_resolve::Resolved>) -> Vec<SourceFile> {
    match std::sync::Arc::try_unwrap(resolved) {
        Ok(owned) => owned
            .world
            .files
            .into_iter()
            .map(|file| SourceFile::Owned(Box::new(file)))
            .collect(),
        Err(shared) => (0..shared.world.files.len())
            .map(|i| SourceFile::Live(shared.clone(), i))
            .collect(),
    }
}

fn discover_tests(
    resolved: &proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
    wrappers: &crate::testing::ReportWrappers,
    cache: Option<&crate::cache::TargetCache>,
    timings: &mut Timings,
) -> Result<Vec<crate::testing::Test>> {
    let Some(cache) = cache else {
        return crate::testing::discover(resolved, checked, wrappers);
    };
    let key = crate::testing::discovery_key(resolved, wrappers);
    let previous: Option<([u8; 32], Vec<crate::testing::Test>)> = cache.read("tests.json");
    if let Some((previous_key, tests)) = previous
        && previous_key == key
    {
        timings.reuse("discover-tests", 1, 0);
        return Ok(tests);
    }
    let tests = timings.measure("discover-tests", || {
        crate::testing::discover(resolved, checked, wrappers)
    })?;
    cache.write("tests.json", &(key, &tests));
    timings.reuse("discover-tests", 0, 1);
    Ok(tests)
}

/// The refusal for each module with no implementation, by the index of its
/// file (`mod.spec.complete`).
fn incomplete_modules(resolved: &proverb_resolve::Resolved) -> Vec<(usize, Diagnostic)> {
    resolved
        .incomplete_modules()
        .into_iter()
        .map(|(file, at, name)| {
            let d = Diagnostic::new(
                proverb_resolve::codes::INCOMPLETE_CRATE,
                format!("the module `{name}` has no implementation"),
                at,
                "a spec with open items",
            )
            .note("a crate with a module that has no implementation is checked, and is not built, tested, run or used as a dependency")
            .help(format!("write `impl mod {name}`, or check the crate with `proverb check`"));
            (file.0 as usize, d)
        })
        .collect()
}

/// Refuse to build, test or run a crate with a module that has no
/// implementation; checking it succeeds.
fn refuse_incomplete(
    incomplete: &[(usize, Diagnostic)],
    options: &Options,
    mut report: impl FnMut(usize, &Diagnostic),
) -> Result<()> {
    if incomplete.is_empty()
        || options.mode == crate::build_options::Mode::Check && !options.test_build
    {
        return Ok(());
    }
    for (file, d) in incomplete {
        report(*file, d);
    }
    Err(Failure::reported())
}

fn selected_source_key(
    sources: &[proverb_resolve::PackageSource],
    parsed: &[proverb_syntax::Parsed],
    modules: &[Option<proverb_resolve::organization::ModuleInput>],
    selected: &mut Vec<selection::SelectedFile>,
) -> ([u8; 32], usize, usize) {
    use crate::cache::encode;
    let mut hash = blake3::Hasher::new();
    selected.resize_with(parsed.len(), Default::default);
    let (mut hits, mut reads) = (0, 0);
    let mut files = parsed.iter().zip(modules).zip(selected);
    for source in sources {
        encode(
            &mut hash,
            &(&source.name, &source.shown_under, source.files.len()),
        );
        for (path, text) in &source.files {
            let ((parsed, module), groups) =
                files.next().expect("module input has a selected tree");
            let module = module
                .as_ref()
                .expect("manifest source has a module identity");
            encode(
                &mut hash,
                &(
                    path,
                    &module.logical_path,
                    module.physical_path.as_os_str().as_encoded_bytes(),
                    format_args!("{:?}", module.visibility).to_string(),
                ),
            );
            let work = groups.update(&parsed.tree, text, &mut hash);
            reads += work;
            hits += groups.len() - work;
        }
    }
    (*hash.finalize().as_bytes(), hits, reads)
}

impl Metadata {
    pub fn render(&self, failure: &Failure, options: &Options) {
        if failure.reported {
            return;
        }
        let location = self
            .declarations
            .locations
            .iter()
            .find(|l| failure.message.contains(&format!("{}:", l.name)))
            .or_else(|| {
                (failure.code == 902)
                    .then(|| {
                        self.declarations
                            .locations
                            .iter()
                            .find(|l| l.name == "main")
                    })
                    .flatten()
            });
        if let Some(l) = location {
            let d = Diagnostic::new(
                Code(failure.code),
                &failure.message,
                self.files[l.file].span_of(l.identifier),
                "in this declaration",
            )
            .help(&failure.help);
            diagnostic(&self.files[l.file], &d, options.json);
        } else {
            render_failure(failure, options);
        }
    }
}
pub fn render_failure(f: &Failure, options: &Options) {
    if f.reported {
        return;
    }
    let path = f
        .file
        .as_deref()
        .or(options.manifest.as_deref())
        .or_else(|| options.paths.first().map(PathBuf::as_path))
        .unwrap_or_else(|| Path::new("Proverb.toml"));
    if options.json {
        println!(
            "{}",
            serde_json::json!({"code":format!("P{:04}",f.code),"file":path.display().to_string(),"message":f.message,"help":f.help})
        );
    } else {
        eprintln!(
            "error[P{:04}]: {}\n  --> {}\nhelp: {}",
            f.code,
            f.message,
            path.display(),
            f.help
        );
    }
}

#[cfg(test)]
mod foreign_tests;
