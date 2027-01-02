pub(crate) mod additions;
mod callbacks;
mod crates;
mod disk;
mod expansion;
mod per_file;
mod promises;
mod reports;
mod selection;
mod sources;
mod spelled;
use crate::{build_options::Options, timings::Timings};
pub(crate) use callbacks::is_generated;
use crates::{BridgedCrate, LiveCrate};
use expansion::{Expanded, ExpansionSession, Live, Outcome, Trace, expand_callbacks, expand_once};
pub(crate) use per_file::PerFile;
use proverb_c_headers::Concern;
use proverb_core::chapter13::lookup::declared;
use proverb_core::generics::instances::{self, Instances};
use proverb_elab::from_typed::FnOrigins;
use proverb_resolve::organization::{CrateSession, FileInput, FileSystem, Rows, Sources, Work};
use proverb_resolve::{Inputs, ModuleId, package::File};
use proverb_syntax::{Code, Diagnostic, Span};
pub(crate) use reports::{Reports, emit, held, once, report};
use sources::PackageFiles;
pub(crate) use sources::{ModuleParses, SourceEdit};
use std::borrow::Borrow;
use std::path::{Path, PathBuf};
use std::sync::Arc;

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
    /// Shown now, about what `options` select.
    pub(crate) fn rendered(mut self, options: &Options) -> Self {
        render_failure(&self, options);
        self.reported = true;
        self
    }
}
pub type Result<T> = std::result::Result<T, Failure>;
/// Keep a live snapshot until diagnostics finish. A one-shot build can
/// drop its resolution tables immediately and keep only the files.
pub enum SourceFile {
    Owned(Box<File>),
    Live(std::sync::Arc<proverb_resolve::Resolved>, usize),
}

impl std::ops::Deref for SourceFile {
    type Target = File;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Owned(file) => file,
            Self::Live(snapshot, index) => &snapshot.world.files[*index],
        }
    }
}

impl Borrow<File> for SourceFile {
    fn borrow(&self) -> &File {
        self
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

    pub fn span_of(&self, node: u32) -> proverb_syntax::Span {
        self.parsed.tree.node(node).span()
    }
}
/// Where the statements of each function come from.
type Origins = proverb_core::layered::LayeredVec<FnOrigins>;

pub struct Chapter13 {
    pub target: proverb_target::Target,
    /// The program's private layer over the sealed library.
    pub store: proverb_store::terms::Store,
    /// The program after the toolchain's checked standard library (and
    /// the prelude).
    pub program: proverb_core::chapter13::Program,
    /// Its logic as elaboration admitted it, for the checker to start from.
    pub logic: Option<proverb_core::proof_kernel::CheckedLogicEnv>,
    pub source: Chapter13Source,
}
/// A defined `extern fn`, which C may call by its name or its address.
pub struct ForeignEntry {
    pub path: String,
    /// The name that C has for it, if it is exported.
    pub symbol: Option<String>,
    pub file: u32,
    pub node: u32,
    /// The names of its parameters, a receiver first.
    pub params: Vec<String>,
    pub promises: Vec<proverb_erase::Promise>,
}
#[derive(Default)]
pub struct Chapter13Source {
    pub derive_sites: proverb_types::items::DeriveSites,
    /// Trusted declarations in the checked prefix have no body origins
    /// in this program. Keep their locations only for an inventory.
    pub trust_origins: std::collections::HashMap<String, (u32, u32)>,
    /// Every defined `extern fn` with what C promises when it calls it, for a
    /// trust report.
    pub entries: Vec<ForeignEntry>,
    /// Each C header with the import blocks' declarations to check
    /// against it (`trust.import.check`).
    pub headers: Vec<proverb_c_headers::Probe>,
    pub foreign: proverb_erase::chapter13::Foreign,
    /// The library's logical declarations, admitted once.
    pub library_kernel: Option<std::sync::Arc<proverb_core::chapter13::kernel::LibraryKernel>>,
    /// Where each function's statements come from in the source.
    pub origins: Origins,
    /// The name of the root package's `main`, when it has one.
    pub main: Option<String>,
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
    pub c_sources: proverb_backend_c::Sources,
    /// Those of the program's functions.
    pub origins: Origins,
    pub tests: std::sync::Arc<crate::testing::TestList>,
    pub inputs: SourcePaths,
    /// Each imported function's program path and C name.
    pub imports: Vec<(String, String)>,
    /// Linker arguments for the native libraries that the packages name.
    link_arguments: Vec<String>,
    /// The bridge to its Rust crates, if it uses any.
    pub rust: Option<std::sync::Arc<crate::rust_bridge::Bridge>>,
    pub cache: Option<crate::cache::TargetCache>,
    pub frontend_key: Option<[u8; 32]>,
    /// What tells whether the target without its tests needs its own check.
    pub(crate) additions: Option<additions::TestBuild>,
    /// The check of the instances the program needs, if it still runs.
    growth: Growth,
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
    sigs.fns.numbered().filter_map(move |(id, f)| {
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
                proverb_types::typed_out::fn_path(resolved, sigs, id),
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

/// The first check of a session's program for functions that are needed at
/// endless types. It runs beside the check of the bodies, which must not
/// report anything, nor count as passed, before this one is settled.
#[derive(Default)]
struct Growth(std::sync::Mutex<Option<Following>>);

struct Following {
    found: std::thread::JoinHandle<instances::Checked>,
    origins: Origins,
    resolved: std::sync::Arc<proverb_resolve::Resolved>,
}

/// What a session keeps of these checks. A check that runs holds the lock.
type KeptInstances = std::sync::Arc<std::sync::Mutex<Instances>>;

impl Growth {
    fn start(
        kept: &KeptInstances,
        program: &proverb_core::chapter13::Program,
        library: instances::Library,
        origins: &Origins,
        resolved: &std::sync::Arc<proverb_resolve::Resolved>,
    ) -> Self {
        let (kept, program) = (kept.clone(), program.clone());
        let check = move || kept.lock().unwrap().check(&program, library);
        Self(std::sync::Mutex::new(Some(Following {
            found: std::thread::spawn(check),
            origins: origins.clone(),
            resolved: resolved.clone(),
        })))
    }
}

/// Refuse a program that needs a function at endless types.
fn refuse_growth(
    found: &instances::Checked,
    origins: &Origins,
    resolved: &proverb_resolve::Resolved,
    json: bool,
) -> Result<()> {
    let Some(found) = &found.rejected else {
        return Ok(());
    };
    let (file, d) = proverb_elab::diagnostics::rejected(found, &origins.to_vec(), resolved)?;
    report(&resolved.world.files, [(file as usize, &d)], json);
    Err(Failure::reported())
}

impl Metadata {
    /// Wait for the check of the instances that the program needs.
    pub(crate) fn settle_growth(&self, timings: &mut Timings, json: bool) -> Result<()> {
        let Some(running) = self.growth.0.lock().unwrap().take() else {
            return Ok(());
        };
        let found = timings.measure("generic-growth", || running.found.join());
        let found = found.unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        timings.reuse("finite-instantiation", found.reused, found.followed);
        refuse_growth(&found, &running.origins, &running.resolved, json)
    }
}

impl From<proverb_elab::diagnostics::Failure> for Failure {
    fn from(error: proverb_elab::diagnostics::Failure) -> Self {
        Failure::new(error.code, error.message, error.help)
    }
}

impl Metadata {
    /// Linker arguments for everything that isn't Proverb code.
    pub fn link_arguments(&self) -> Vec<String> {
        let mut all = self.link_arguments.clone();
        all.extend(
            self.rust
                .iter()
                .flat_map(|bridge| bridge.linked().arguments),
        );
        all
    }

    /// Whether it uses generic Rust code.
    pub fn generic_rust(&self) -> bool {
        let made = self.rust.as_ref().and_then(|bridge| bridge.made().ok()?);
        made.is_some_and(|made| made.generic.is_some())
    }

    /// Erases the program with what it uses of Rust
    /// ([`crate::rust_bridge::Bridge::settle`]), to run it or only to check it.
    pub fn erase<E>(
        &self,
        mut erase: impl FnMut(
            Option<&proverb_erase::Rust>,
        ) -> std::result::Result<proverb_erase::Program, E>,
        fail: impl Fn(E) -> Failure,
        runs: bool,
    ) -> Result<proverb_erase::Program> {
        match &self.rust {
            Some(bridge) => {
                // what the package of the bridge is called in this program
                let end = "::generic::nothing";
                let mut names = self.imports.iter().map(|(path, _)| path);
                let package = names.find_map(|path| path.strip_suffix(end));
                bridge.settle(package.unwrap_or("rust"), erase, fail, runs)
            }
            None => erase(None).map_err(fail),
        }
    }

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
        let Some(f) = function.and_then(|name| declared(&source.origins, name)) else {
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
        report(&self.files, [(f.file as usize, &d)], json);
        Failure::reported()
    }
}

/// Declaration-only products. Body checking and erasure still receive
/// the current program even when its package interface is unchanged.
#[derive(Clone)]
struct PackageInterface {
    headers: Vec<proverb_c_headers::Probe>,
    imports: Vec<(String, String)>,
    foreign: proverb_erase::chapter13::Foreign,
    main: Option<String>,
    start: Option<proverb_elab::entry::Start>,
}

struct InterfaceRevision {
    target: proverb_target::Target,
    version: proverb_types::ExportVersion,
    interface: PackageInterface,
}

fn package_interface(
    resolved: &proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
    concerns: &mut PerFile<Concern>,
    options: &Options,
) -> Result<PackageInterface> {
    let world = &resolved.world;
    concerns.update(resolved, |i, file| {
        let library = world.beside_std(proverb_resolve::FileId(i as u32));
        Ok::<_, Failure>(match library {
            true => Concern::default(),
            false => {
                let mut concern = Concern::of(file);
                // Rust's types say that the text and the slices are valid
                concern.lends = proverb_resolve::made_for_rust(&file.path);
                concern
            }
        })
    })?;
    let concerns: Vec<_> = concerns.values().collect();
    let sigs = &checked.sigs;
    let (headers, errors) = proverb_c_headers::probes(resolved, sigs, options.target.c, &concerns);
    if !errors.is_empty() {
        let errors = errors.iter().map(|(file, d)| (*file, d));
        report(&resolved.world.files, errors, options.json);
        return Err(Failure::reported());
    }
    let imports = proverb_c_headers::imports(resolved, sigs, &concerns);
    let foreign: Vec<_> = concerns.iter().map(|concern| concern.any()).collect();
    let foreign = foreign_interface(resolved, sigs, &foreign, options.json)?;
    let main = root_main(resolved, checked)
        .map(|(id, _)| proverb_types::typed_out::fn_path(resolved, &checked.sigs, id));
    // std's grant of the roots to the entry (`fn.entry.roots`)
    let start = proverb_elab::entry::Start::new(resolved, &checked.sigs);
    Ok(PackageInterface {
        headers,
        imports,
        foreign,
        main,
        start,
    })
}

/// What C calls a plain value (`foreign.value`), or the pointer that a `Foreign`
/// or a `Box` holds (`foreign.own.cross`). An `option` crosses as the pointer in
/// it, and any other as a struct (`foreign.result`).
fn c_value(
    sigs: &proverb_types::Sigs,
    names: &proverb_types::ViewNames<'_>,
    option: Option<proverb_resolve::ItemId>,
    ty: proverb_types::Ty,
) -> proverb_erase::CType {
    use proverb_erase::CType;
    use proverb_types::{IntTy, Kind};
    if let Some(of) = names.as_struct(ty) {
        let members = of
            .members
            .iter()
            .map(|(name, ty)| (name.to_string(), c_value(sigs, names, option, *ty)))
            .collect();
        return CType::Result(Box::new(proverb_erase::CResult {
            name: of.name,
            members,
        }));
    }
    if let Some(name) = names.tag(ty) {
        return CType::Tag(name.into());
    }
    match sigs.interner.global_kind(ty) {
        Kind::Int(IntTy::Usize | IntTy::Isize) => CType::Size,
        Kind::Std(proverb_types::Std::Ptr, to) => {
            match c_value(sigs, names, option, sigs.interner.global_list(to)[0]) {
                // C sees a `void *` where the target has no C type
                CType::Plain | CType::Result(_) => CType::Plain,
                of => CType::Pointer(Box::new(of)),
            }
        }
        Kind::Adt(id, held) if Some(id) == option => {
            c_value(sigs, names, option, sigs.interner.global_list(held)[0])
        }
        Kind::Adt(id, object) if Some(id) == sigs.foreign_adt || Some(id) == sigs.box_adt => {
            match sigs
                .interner
                .global_kind(sigs.interner.global_list(object)[0])
            {
                Kind::Adt(id, _) if let Some(d) = sigs.adts.get(&id).filter(|d| !d.foreign) => {
                    CType::Pointer(Box::new(CType::Object(d.name.clone())))
                }
                _ => CType::Plain,
            }
        }
        Kind::FnPtr(..) => CType::Function(
            spelled::Spelled {
                sigs,
                names,
                option,
            }
            .function(ty),
        ),
        _ => CType::Plain,
    }
}

/// How C declares an exported function, with the names of its source
/// (`foreign.names`).
fn export_signature(
    sigs: &proverb_types::Sigs,
    names: &proverb_types::ViewNames<'_>,
    option: Option<proverb_resolve::ItemId>,
    f: &proverb_types::FnSig,
    promises: Vec<proverb_erase::Promise>,
) -> proverb_erase::ExportSignature {
    use proverb_erase::{CType, ExportParam, ExportResult, ExportSignature, Mode};
    use proverb_types::Kind;
    let of = |mode, ty| match sigs.interner.global_kind(ty) {
        _ if mode == proverb_types::Mode::Val => c_value(sigs, names, option, ty),
        Kind::Str => CType::Text,
        _ if names.c_text(ty) => CType::Text,
        Kind::Slice(element) => c_value(sigs, names, option, element),
        Kind::Adt(id, _) => match sigs.adts.get(&id) {
            Some(d) if !d.foreign => CType::Object(d.name.clone()),
            _ => c_value(sigs, names, option, ty),
        },
        _ => c_value(sigs, names, option, ty),
    };
    let receiver = f.receiver.map(|(mode, _)| ExportParam {
        name: "self".into(),
        of: f
            .owner
            .map_or(CType::Plain, |i| of(mode, sigs.impls[i.0 as usize].self_ty)),
    });
    let params = f.params.iter().map(|p| ExportParam {
        name: p.name.clone(),
        of: of(p.mode, p.ty),
    });
    ExportSignature {
        params: receiver.into_iter().chain(params).collect(),
        result: ExportResult {
            mode: match f.ret_mode {
                proverb_types::Mode::Val => Mode::Value,
                proverb_types::Mode::Shr => Mode::Shared,
                proverb_types::Mode::Mut => Mode::Mutable,
            },
            of: of(f.ret_mode, f.ret),
            view: names.result(f),
        },
        promises,
    }
}

fn foreign_interface(
    resolved: &proverb_resolve::Resolved,
    sigs: &proverb_types::Sigs,
    foreign: &[bool],
    json: bool,
) -> Result<proverb_erase::chapter13::Foreign> {
    use proverb_elab::from_source::{ForeignDecl, foreign_declarations};
    let mut out = proverb_erase::chapter13::Foreign::default();
    let names = proverb_types::ViewNames::new(resolved, sigs);
    let option = resolved.world.lang_item("option");
    let promises = promises::Promises {
        resolved,
        sigs,
        names: &names,
    };
    foreign_declarations(resolved, sigs, foreign, |decl| match decl {
        ForeignDecl::Function(path, name, f) => {
            let signature = export_signature(sigs, &names, option, f, promises.of(f));
            out.header.functions.insert(name.clone(), signature);
            out.functions.insert(path, name);
        }
        ForeignDecl::Type(path, name, d) => {
            let payloads = d.variants.iter().flat_map(|v| &v.payload);
            let fields = d.fields.iter().map(|f| &f.ty).chain(payloads);
            let fields = fields
                .map(|ty| c_value(sigs, &names, option, *ty))
                .collect();
            out.header.fields.insert(path.clone(), fields);
            out.structs.push((path, name));
        }
        ForeignDecl::Alias(name, ty, target) => {
            let of = c_value(sigs, &names, option, target);
            out.header.aliases.insert(name.to_string(), of);
            out.aliases.push((name, ty));
        }
    })
    .map_err(|error| {
        let (file, diagnostic) = *error;
        let at = file.0 as usize;
        report(&resolved.world.files, [(at, &diagnostic)], json);
        Failure::reported()
    })?;
    Ok(out)
}

/// Where each item stands, however the items are numbered.
fn item_places(resolved: &proverb_resolve::Resolved) -> Vec<(u32, u32, proverb_syntax::Span)> {
    let items = resolved.world.items.iter();
    let mut places: Vec<_> = items
        .map(|(_, item)| (item.file.0, item.node, item.name_span))
        .collect();
    places.sort_unstable_by_key(|&(file, node, _)| (file, node));
    places
}

/// The root package's `main` function, with its item.
fn root_main<'r>(
    resolved: &'r proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
) -> Option<(proverb_types::FnId, &'r proverb_resolve::Item)> {
    let world = &resolved.world;
    let root = world.packages[world.root_package().0 as usize].root;
    let ids = world.module(root).names.get("main")?;
    let mut items = ids.iter().map(|&id| (id, world.item(id)));
    // One that is imported stands in another module.
    let (id, item) =
        items.find(|(_, i)| i.module == root && i.kind == proverb_resolve::ItemKind::Fn)?;
    let id = *checked.sigs.fn_of_item.get(&id)?;
    Some((id, item))
}

/// Whether an entry of `needs` is for `Suspend`, which the thread of `main`
/// or of a test lends it with `&mut` (`fn.entry.roots`).
fn is_suspend(
    resolved: &proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
    entry: &proverb_types::items::RecordEntry,
) -> bool {
    let suspend = resolved.world.lang_item("suspend");
    matches!(
        checked.sigs.interner.global_kind(entry.ty),
        proverb_types::Kind::Adt(id, _) if Some(id) == suspend
    )
}

/// Whether an entry of `needs` is `&Current<..>` (`thread.current`).
fn is_current(
    resolved: &proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
    entry: &proverb_types::items::RecordEntry,
) -> bool {
    let current = resolved.world.lang_item("current");
    entry.mode == proverb_types::items::Mode::Shr
        && matches!(
            checked.sigs.interner.global_kind(entry.ty),
            proverb_types::Kind::Adt(id, _) if Some(id) == current
        )
}

/// Whether the parameters of `f`, which the host calls, are the one that
/// names the thread it runs on: `<t: ThreadId>` with `needs(&Current<t>)`
/// (`thread.current`).
pub(crate) fn takes_thread(
    resolved: &proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
    f: &proverb_types::FnSig,
) -> bool {
    let interner = &checked.sigs.interner;
    let own = |entry: &&proverb_types::items::RecordEntry| {
        let proverb_types::Kind::Adt(_, args) = interner.global_kind(entry.ty) else {
            return false;
        };
        let of =
            |&ty: &proverb_types::Ty| interner.global_kind(ty) == proverb_types::Kind::Param(0);
        is_current(resolved, checked, entry) && interner.global_list(args).iter().all(of)
    };
    f.generics.len() == 1 && f.contract_tys.iter().filter(own).count() == 1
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
    } else if !f.params.is_empty() || !(f.generics.is_empty() || takes_thread(resolved, checked, f))
    {
        Some((
            f.name_span,
            "executable main must have no arguments, and no parameters but the thread it runs on",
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
                    // CheckedMain checks the resolved root identities, modes
                    // and uniqueness. The legacy launcher supplies no roots.
                    Some((
                        c.span(),
                        "an entry may need only root permissions, `&mut Suspend` and `&Current<t>`",
                    ))
                } else {
                    None
                }
            })
        })
    };
    // `fn.entry.roots`: each root by value, at most once
    let error = error.or_else(|| {
        use proverb_types::items::Mode;
        let entries: Vec<_> = f
            .needs
            .iter()
            .filter_map(|slot| Some((slot.span, f.contract_tys.get(slot.permission?)?)))
            .collect();
        entries.iter().enumerate().find_map(|(i, (span, entry))| {
            if is_current(resolved, checked, entry) {
                return None;
            }
            let again = entries[..i].iter().any(|(_, e)| e.ty == entry.ty);
            let message = match (is_suspend(resolved, checked, entry), entry.mode) {
                (true, Mode::Mut) if again => "an entry may list `&mut Suspend` once",
                (true, Mode::Mut) => return None,
                (true, _) => "an entry takes `Suspend` with `&mut`",
                (false, Mode::Val) if again => "an entry may list each root once",
                (false, Mode::Val) => return None,
                (false, _) => "an entry takes its roots by value",
            };
            Some((*span, message))
        })
    });
    if let Some((span, message)) = error {
        let d = Diagnostic::new(Code(902),message,span,"the host calls this function without arguments or logical obligations")
            .help("Use an ordinary main returning unit or u32 and establish required facts inside its checked body.");
        let at = item.file.0 as usize;
        report(&resolved.world.files, [(at, &d)], options.json);
        return Err(Failure::reported());
    }
    Ok(())
}
pub struct PackageInput<'a> {
    pub resolution: &'a crate::manifest::Resolution,
    pub graph: &'a crate::package_graph::PackageGraph,
    pub root: usize,
}

impl PackageInput<'_> {
    /// Whether the program names generic Rust code.
    pub fn generic_rust(&self) -> bool {
        let units = &self.graph.reachable(self.root).units;
        let bridge = (self.resolution.rust.as_ref())
            .filter(|_| units.iter().any(|unit| !unit.rust.is_empty()));
        // loading the program reports what is wrong
        let made = bridge.and_then(|bridge| bridge.made().ok().flatten());
        made.is_some_and(|made| made.generic.is_some())
    }
}

/// Fail if a file is not a program, with only what is wrong in the text. The
/// modules that such a file declares are not loaded, so that names which
/// other files take from it would be reported as missing.
fn report_syntax(inputs: &Inputs, options: &Options) -> Result<()> {
    let is_broken = |file: &&Arc<FileInput>| file.parsed.diags.iter().any(|d| !d.is_warning());
    let broken = inputs.files.iter().filter(is_broken);
    let shown = |file: &Arc<FileInput>| File {
        module: ModuleId(0),
        path: file.path.clone(),
        text: file.text.clone(),
        parsed: file.parsed.clone(),
        expansion: None,
        expanded_derives: Box::default(),
    };
    let broken: Vec<_> = broken.map(shown).collect();
    if broken.is_empty() {
        return Ok(());
    }
    let files = broken.iter().enumerate();
    let diagnostics = files.flat_map(|(i, file)| file.parsed.diags.iter().map(move |d| (i, d)));
    Reports::default().print(&broken, diagnostics, options.json);
    Err(Failure::reported())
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

/// The files that a program was read from, which no output may replace.
#[derive(Default)]
pub struct SourcePaths {
    paths: Vec<PathBuf>,
    /// The files of whole crates. Each edit has them, and only a build that
    /// writes an output goes through them.
    files: Vec<Rows>,
}

impl SourcePaths {
    fn extend(&mut self, more: &Self) {
        self.paths.extend_from_slice(&more.paths);
        self.files.extend_from_slice(&more.files);
    }

    pub fn iter(&self) -> impl Iterator<Item = &Path> {
        let files = self.files.iter().flat_map(|files| &**files);
        let files = files.map(|file| &*file.module.physical_path);
        self.paths.iter().map(|path| &**path).chain(files)
    }
}

impl FromIterator<PathBuf> for SourcePaths {
    fn from_iter<T: IntoIterator<Item = PathBuf>>(paths: T) -> Self {
        Self {
            paths: paths.into_iter().collect(),
            files: Vec::new(),
        }
    }
}

struct ManifestSources {
    restored_declarations: Option<usize>,
    crates: Inputs,
    inputs: SourcePaths,
    report_wrappers: crate::testing::ReportWrappers,
    /// The files of the root package as they were selected.
    source: Rows,
}

/// The files of a crate that a restart restored a part of. The package is
/// checked again as it is on disk, against the revisions that were compared.
struct Restored<'a> {
    order: std::slice::Iter<'a, PathBuf>,
    files: &'a crate::restart::Files,
}

impl Sources for Restored<'_> {
    fn canonical(&mut self, path: &Path) -> std::io::Result<PathBuf> {
        path.canonicalize()
    }
    fn exists(&mut self, path: &Path) -> std::io::Result<bool> {
        path.try_exists()
    }
    fn read(&mut self, file: &Path) -> std::io::Result<proverb_syntax::SourceText> {
        if self.order.next().map(PathBuf::as_path) != Some(file) {
            return Err(std::io::ErrorKind::InvalidData.into());
        }
        let text = self.files.get(file).map(|(text, _)| text.clone());
        text.ok_or(std::io::ErrorKind::NotFound.into())
    }
    fn parse(&mut self, file: &Path, _: &proverb_syntax::SourceText) -> proverb_syntax::Parsed {
        self.files[file].1.clone()
    }
}

fn read_manifest_sources(
    mut cache: Option<(&mut crate::cache::TargetCache, &str)>,
    mut live: Option<&mut FrontendSession>,
    options: &Options,
    package: &PackageInput<'_>,
    graph: &crate::package_graph::Reachable<'_>,
    timings: &mut Timings,
    protected: &mut SourcePaths,
) -> Result<ManifestSources> {
    let mut crates = Inputs {
        edges: graph.edges.clone(),
        ..Default::default()
    };
    let mut report_wrappers = crate::testing::ReportWrappers::default();
    let mut source = Rows::default();
    let mut inputs = SourcePaths::from_iter(package.resolution.inputs.iter().cloned());
    protected.extend(&inputs);
    let pinned = live.as_ref().and_then(|s| s.modules.pin());
    let mut restored_declarations = None;
    let mut projections = 0;
    let mut external = (0, 0);
    if let Some(state) = &mut live {
        state
            .crates
            .resize_with(graph.units.len(), Default::default);
    }
    let mut splices = 0;
    let mut mismatch = false;
    let mut stale = false;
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
            .map(|s| &mut s.crates[index]);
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
                    && root.as_ref().is_none_or(|r| r.is_new())
            })
            .and_then(|(c, consumer)| Some((c.component_key(options, consumer)?, c)));
        let mut work = None;
        let mut loaded = None::<Work>;
        let parsed_before = parse_recomputed;
        let reused_before = parse_reused;
        let mut builder = crate::restart::Builder::default();
        let files = timings
            .measure("load-modules", || {
                if let Some((key, cache)) = &restart
                    && let Some(record) = cache.components(*key,pinned.as_ref().and_then(|e|e.snapshot.as_deref()))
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
                    let mut restored = Restored { order: slice.order.iter(), files: &slice.files };
                    let loaded = CrateSession::default().load(
                        dir,
                        &selected.root,
                        &selected.configuration,
                        &mut restored,
                        1,
                    );
                    if let Ok(files) = loaded
                        && files.len() == slice.files.len()
                    {
                        work = Some((slice.omitted, slice.restored, record.clone(), slice.lookups,slice.name_probes,slice.available,slice.decoded));
                        if let Some(raw) = &raw {
                            raw.restored(record, slice.files);
                        }
                        return Ok(files);
                    }
                }
                if pinned.is_some(){
                    return Err(std::io::Error::other("saved source revision unavailable or edit outside one supported body, start with a complete run"))
                }
                let parse = |file: &Path, text: &proverb_syntax::SourceText| {
                    let (parsed, hit) = if let Some(raw) = &raw {
                        let pair = raw.read(file, text, &mut splices);
                        if options.verify_incremental && pair.0.diags.is_empty() {
                            mismatch |= pair.0.encode_clean()
                                != proverb_syntax::parse_direct_captures(text).encode_clean();
                        }
                        pair
                    } else {
                        (proverb_syntax::parse_direct_captures(text), false)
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
                    let loaded = proverb_resolve::organization::read_script_with_parser(
                        &selected.manifest,
                        &selected.name,
                        &selected.configuration,
                        parse,
                    );
                    return loaded.map(|loaded| loaded.into_rows().1.into());
                }
                let mut fresh = CrateSession::default();
                let mut load = |session: &mut CrateSession, sources: &mut dyn Sources| {
                    let (root, cfg) = (&selected.root, &selected.configuration);
                    let files = session.load(dir, root, cfg, sources, options.threads);
                    // The second load of a verifying session is not counted.
                    loaded.get_or_insert(session.work());
                    files
                };
                let (Some(live), Some(files)) = (&mut root, &raw) else {
                    return load(&mut fresh, &mut FileSystem::new(parse));
                };
                let package = &dir.canonicalize()?;
                files.look(options.threads);
                let sources = &mut PackageFiles { files, package, parse };
                let rows = load(&mut live.session, sources)?;
                if !options.verify_incremental {
                    return Ok(rows);
                }
                // Go on with trees that share nothing with the last revision.
                let again = load(&mut fresh, sources)?;
                stale |= !files.verify() || !same_files(&rows, &again);
                Ok(again)
            })
            .map_err(|e| Failure::io(&dir.join(&selected.root), e))?;
        if let Some((omitted, restored, record, lookups, name_probes, available, decoded)) = work {
            if restart.is_some() && root.is_some() {
                restored_declarations = Some(restored);
            }
            timings
                .stages
                .push(serde_json::json!({"stage":"checked-components","ms":0.0,
                "omitted":omitted,"restored":restored,"pass_threads":projection_threads(options.threads,restored_declarations),"record_bytes":record.bytes_read(),"paged":pinned.is_some(),"interface_lookups":lookups,"name_probes":name_probes,"modules":files.len(),"available_modules":available,"module_records":decoded}));
        } else if let Some((key, cache)) = restart
            && builder.0.len() == files.len()
        {
            cache.component_builder = Some(crate::restart::Plan {
                key,
                builder,
                parents: files.iter().map(|file| file.module.declared_in).collect(),
            });
        }
        if let Some(loaded) = loaded {
            projections += usize::from(loaded.root);
            external.0 += loaded.same;
            external.1 += loaded.changed;
            // Nobody asks again for the tree of a file that is the same.
            let parsed = parse_recomputed - parsed_before;
            parse_reused = reused_before + loaded.files().saturating_sub(parsed);
        }
        let tests = index == 0 && options.test_build;
        let bridged = match root.filter(|_| !options.verify_incremental) {
            Some(live) => live.bridge(&selected.name, files, tests),
            None => BridgedCrate::read(&selected.name, files, tests),
        }?;
        if tests {
            report_wrappers.files = bridged.wrappers;
        }
        if index == 0 {
            source = bridged.source;
        }
        trusted.push(bridged.trusted);
        inputs.files.push(bridged.files.clone());
        inputs
            .paths
            .extend(selected.workspace_manifest.iter().cloned());
        inputs.paths.push(selected.manifest.clone());
        // Aliases govern user lookup. The index keeps same-named local
        // instances distinct for generated names within this build.
        let name = match index {
            0 => selected.name.clone(),
            index => format!("{}#{index}", selected.name),
        };
        crates.push(name, bridged.files);
    }
    if stale {
        return Err(Failure::mismatch("module tree"));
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

    protected.extend(&inputs);
    Ok(ManifestSources {
        restored_declarations,
        crates,
        inputs,
        report_wrappers,
        source,
    })
}

/// The files of a root package as a build of it selects them.
pub(crate) fn selected_files(
    options: &Options,
    package: PackageInput<'_>,
    state: &mut FrontendSession,
    timings: &mut Timings,
    protected: &mut SourcePaths,
) -> Result<Rows> {
    let graph = package.graph.reachable(package.root);
    let state = Some(state);
    let read = read_manifest_sources(None, state, options, &package, &graph, timings, protected)?;
    Ok(read.source)
}

/// Whether both loads of a crate found the same.
fn same_files(a: &Rows, b: &Rows) -> bool {
    let same = |(a, b): (&Arc<FileInput>, &Arc<FileInput>)| {
        (&a.path, &a.text) == (&b.path, &b.text)
            && a.module == b.module
            && a.parsed.diags == b.parsed.diags
            && a.parsed.ordinals == b.parsed.ordinals
            && a.parsed.tree.same_layout(&b.parsed.tree)
    };
    a.len() == b.len() && a.iter().zip(&**b).all(same)
}

/// Add the standard library before the packages: the compiler's own, or
/// the source directory that `--std` names, and before it the compiler's
/// foundation crate. Loaded first, its ids are the
/// same in every program (`proverb_resolve::with_std_for_target`).
fn add_manifest_std(options: &Options, crates: &mut Inputs) -> Result<()> {
    let standard = match &options.standard {
        Some(directory) => proverb_resolve::organized_standard_at(directory, options.target)
            .map_err(|e| Failure::io(directory, e))?,
        None => proverb_resolve::organized_standard(options.target),
    };
    crates.prepend(standard.into_rows());
    // the crate below it, first of all (RFC 0082)
    crates.prepend(proverb_resolve::organized_foundation_for(options.target).into_rows());
    Ok(())
}

/// Inspect a replacement library without a client crate.
pub(crate) fn standard_only(options: &Options) -> Result<(proverb_resolve::Resolved, SourcePaths)> {
    load_standard(options, &mut Default::default())
}

fn load_standard(
    options: &Options,
    wrappers: &mut crate::testing::ReportWrappers,
) -> Result<(proverb_resolve::Resolved, SourcePaths)> {
    if !options.default_source_path || options.standard.is_none() {
        return Err(Failure::new(
            1,
            "missing package",
            "select a package or single .prvb file",
        ));
    }
    let mut crates = Inputs::default();
    let directory = options.standard.as_ref().unwrap();
    let (library, mut files) =
        proverb_resolve::configured_standard_at(directory, options.target, options.test_build)
            .map_err(|e| Failure::io(directory, e))?
            .into_rows();
    if options.test_build {
        wrappers.standard = true;
        wrappers.files = crate::testing::add_report_wrappers(&library.name, &mut files)?.into();
        // The process harness has no Proverb files. Keep std in its normal
        // library role for declaration admission and Core elaboration.
        crates.push("proverb_test_harness".into(), Rows::default());
    }
    let under = PathBuf::from(&library.shown_under);
    let inputs = files.iter().map(|file| under.join(&file.path)).collect();
    crates.prepend((library, files));
    crates.prepend(proverb_resolve::organized_foundation_for(options.target).into_rows());
    Ok((crates.resolve(None, options.threads), inputs))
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

fn resolve_client(
    inputs: proverb_resolve::Inputs,
    std: Option<&proverb_sysroot::Prefix>,
    threads: usize,
) -> proverb_resolve::Resolved {
    if let Some(prefix) = std
        && let Some(resolved) = proverb_elab::macro_code::resolve_records(
            &prefix.resolved,
            &prefix.types,
            &inputs,
            threads,
        )
    {
        return resolved;
    }
    inputs.resolve(std.map(|p| &p.resolved), threads)
}

/// Until generated type headers participate in a session's declaration
/// delta, rebuild the written index and publish a complete fresh batch.
fn resolve_live_client(
    session: &mut proverb_resolve::ResolutionSession,
    inputs: proverb_resolve::Inputs,
    std: &proverb_sysroot::Prefix,
    threads: usize,
) -> (std::sync::Arc<proverb_resolve::Resolved>, bool) {
    if let Some(resolved) =
        proverb_elab::macro_code::resolve_records(&std.resolved, &std.types, &inputs, threads)
    {
        *session = Default::default();
        return (std::sync::Arc::new(resolved), false);
    }
    session.resolve(&std.resolved, inputs, threads)
}

pub fn resolve_manifest(
    options: &Options,
    package: PackageInput<'_>,
) -> Result<proverb_resolve::Resolved> {
    let graph = package.graph.reachable(package.root);
    let mut timings = Timings::new();
    let ManifestSources { crates, .. } = read_manifest_sources(
        None,
        None,
        options,
        &package,
        &graph,
        &mut timings,
        &mut SourcePaths::default(),
    )?;
    let prefix = manifest_prefix(options, &mut timings);
    Ok(
        match expand_callbacks(
            options,
            prefix.as_deref(),
            crates,
            &mut [],
            &mut Trace::default(),
        )? {
            Expanded::Ready(inputs) => resolve_client(inputs, prefix.as_deref(), options.threads),
            Expanded::Rejected(resolved) => *resolved,
            Expanded::Resolved(_) => unreachable!("there is no session"),
        },
    )
}

pub fn load(
    options: &Options,
    timings: &mut Timings,
    protected: &mut SourcePaths,
    package: Option<PackageInput<'_>>,
    consumer: Consumer,
) -> Result<Loaded> {
    load_in(options, timings, protected, package, None, None, consumer)
}

#[derive(Default)]
pub struct FrontendSession {
    validation: proverb_types::typed_out::DeclarationSession,
    pub(super) modules: ModuleParses,
    crates: Vec<LiveCrate>,
    selected: Vec<selection::SelectedFile>,
    interface: Option<InterfaceRevision>,
    discovery: crate::testing::Tests,
    /// The tests that the filters select, and their bridges.
    /// Of name resolution and of type checking.
    reports: [Reports; 2],
    /// The files with a declaration that C can see or that is C's.
    foreign: PerFile<Concern>,
    expansion: ExpansionSession,
    resolution: proverb_resolve::ResolutionSession,
    instances: KeptInstances,
    // TypedDecl owns its local terms. The cache rechecks the target
    // context, numbered namespace and dependencies even after a reset.
    pub(super) bodies: crate::cache::SessionBodies,
    pub(crate) terms: Option<proverb_store::terms::Store>,
    elaboration: proverb_elab::from_typed::ElaborationCache,
    /// Of a target without its tests: how the build with them compares.
    pub(crate) additions: additions::Kept,
}

impl FrontendSession {
    pub(crate) fn new(modules: ModuleParses, bodies: crate::cache::SessionBodies) -> Self {
        Self {
            modules,
            bodies,
            ..Self::default()
        }
    }

    /// Get type checking ready for an edit that changes declarations.
    pub(crate) fn prepare_types(&mut self) {
        self.bodies.prepare(0);
    }

    /// Get elaboration ready for one.
    pub(crate) fn prepare_elaboration(&mut self) {
        self.elaboration.prepare();
    }

    /// The position of a function of the program that was loaded last.
    pub(super) fn position(
        &self,
        program: &proverb_core::chapter13::Program,
        name: &str,
    ) -> Option<usize> {
        self.elaboration.position(program, name)
    }
}

/// The functions of a program that the host calls: `main`, and the report
/// bridge of each test. In place of one that takes roots it calls an entry
/// that has std's `start` grant them (RFC 0080 D7). A parameter that is no
/// root gets none: validation reports the function itself.
struct HostCalls<'a> {
    main: Option<&'a str>,
    grants: Option<proverb_elab::entry::Grants<'a>>,
    tests: &'a [crate::testing::Test],
    by_path: std::cell::OnceCell<std::collections::HashMap<&'a str, &'a crate::testing::Test>>,
}

impl HostCalls<'_> {
    fn entry(
        &self,
        functions: &proverb_elab::entry::Functions<'_>,
        name: &str,
    ) -> Result<Option<proverb_elab::entry::Entry>> {
        use proverb_elab::entry::{HOST_ENTRY, host_entry};
        let Some(grants) = &self.grants else {
            return Ok(None);
        };
        if self.main == Some(name) {
            let entry = host_entry(functions, name, grants, false).map_err(|roots| {
                Failure::new(902, roots.message("an entry"), crate::testing::ROOTS_HELP)
            })?;
            return Ok(entry.map(|(sig, body)| (HOST_ENTRY.to_owned(), sig, body)));
        }
        if !crate::testing::is_bridge(name) {
            return Ok(None);
        }
        let index = || self.tests.iter().map(|t| (t.path.as_str(), t)).collect();
        match self.by_path.get_or_init(index).get(name) {
            Some(test) => crate::testing::host_entry(functions, test, grants),
            None => Ok(None),
        }
    }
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
/// Without a session, `batch` holds the instances that the targets loaded
/// before this one need.
pub fn load_in(
    options: &Options,
    timings: &mut Timings,
    protected: &mut SourcePaths,
    package: Option<PackageInput<'_>>,
    mut session: Option<(
        Option<&crate::testing::HarnessOptions>,
        &mut FrontendSession,
    )>,
    batch: Option<&mut Instances>,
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
                c_sources: Default::default(),
                origins: Default::default(),
                tests: Default::default(),
                inputs: SourcePaths::from_iter([path.clone()]),
                imports: vec![],
                link_arguments: vec![],
                rust: None,
                cache: None,
                frontend_key: None,
                additions: None,
                growth: Default::default(),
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
    // what is wrong with callbacks, beside the names
    let mut rejected = Vec::new();
    // the shipped library resolved and its signatures, once per process,
    // that a program loaded beside it starts from; not for a library that
    // `--std` names
    let mut prefix = None;
    // the root package as it was selected, and how many files all have
    let mut added_from = None;
    let mut link_arguments = vec![];
    let mut rust = None;
    let (resolved, inputs) = if let Some(package) = package {
        let graph = package.graph.reachable(package.root);
        link_arguments = crate::native::link_arguments(&graph.units)?;
        if graph.units.iter().any(|unit| !unit.rust.is_empty())
            && let Some(bridge) = &package.resolution.rust
            && bridge.made()?.is_some()
        {
            rust = Some(bridge.clone());
        }
        // The cache keys on the compiler, whose standard library `--std`
        // replaces, so a build with `--std` is not cached.
        if options.standard.is_none() && options.cache {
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
            crates,
            inputs,
            restored_declarations: restored,
            report_wrappers: wrappers,
            source,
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
        report_syntax(&crates, options)?;
        restored_declarations = restored;
        pass_threads = projection_threads(options.threads, restored);
        report_wrappers = wrappers;
        added_from = Some((source, crates.files.len()));
        cacheable_sources = cache.is_some()
            && !options.types
            && crates.files.iter().all(|f| f.parsed.diags.is_empty());
        // Only a test target can consume a linked runner.
        if cacheable_sources && options.test_build {
            let (key, hits, reads) = timings.measure("selected-source-key", || {
                let mut scratch = Vec::new();
                let selected = session
                    .as_mut()
                    .map_or(&mut scratch, |(_, state)| &mut state.selected);
                selected_source_key(&crates, selected)
            });
            timings.reuse("selected-source-groups", hits, reads);
            frontend_key = Some(key);
        }
        prefix = manifest_prefix(options, timings);
        let start = std::time::Instant::now();
        let wrappers = &mut report_wrappers.files;
        let ready = match (session.as_mut(), prefix.as_deref(), cache.as_ref()) {
            (Some((_, state)), Some(std), Some(cache)) => {
                let live = Live {
                    resolution: &mut state.resolution,
                    bodies: cache.resident(&mut state.bodies),
                    cache: Some(cache),
                    target: options.target,
                    threads: pass_threads,
                };
                (state.expansion).expand(options, std, live, crates, wrappers, timings)
            }
            (_, prefix, _) => expand_once(options, prefix, crates, wrappers),
        }?;
        let spent = match &ready {
            Expanded::Resolved(outcome) => outcome.spent,
            _ => Default::default(),
        };
        let expanding = start.elapsed().saturating_sub(spent);
        timings.add("expand-callbacks", expanding.as_secs_f64() * 1000.0);
        let (resolved, reused) = match (ready, session.as_mut(), prefix.as_deref()) {
            // The rejected signatures were already resolved. The session
            // keeps the last clean revision for the next request.
            (Expanded::Rejected(resolved), ..) => (std::sync::Arc::from(resolved), false),
            (Expanded::Resolved(outcome), ..) => {
                let Outcome {
                    resolved,
                    reports,
                    reused,
                    spent,
                } = outcome;
                timings.add("resolve", spent.as_secs_f64() * 1000.0);
                timings.reuse(
                    "resolved-environment",
                    usize::from(reused),
                    usize::from(!reused),
                );
                rejected = reports;
                (resolved, reused)
            }
            (Expanded::Ready(inputs), Some((_, state)), Some(std)) => {
                let again = options.verify_incremental.then(|| inputs.clone());
                let (resolved, reused) = timings.measure("resolve", || {
                    resolve_live_client(&mut state.resolution, inputs, std, pass_threads)
                });
                if let Some(mut inputs) = again {
                    state.resolution.address(&mut inputs);
                    let fresh = || resolve_client(inputs, Some(std), 1);
                    independent = Some(timings.measure("verify-resolution", fresh));
                }
                timings.reuse(
                    "resolved-environment",
                    usize::from(reused),
                    usize::from(!reused),
                );
                if let Some(check) = &independent
                    && reused
                    && (check.dump() != resolved.dump()
                        || !(check.files.iter().map(|f| &f.diags))
                            .eq(resolved.files.iter().map(|f| &f.diags))
                        || item_places(check) != item_places(&resolved))
                {
                    return Err(Failure::mismatch("resolution"));
                }
                (resolved, reused)
            }
            (Expanded::Ready(inputs), _, prefix) => (
                std::sync::Arc::new(timings.measure("resolve", || {
                    resolve_client(inputs, prefix, options.threads)
                })),
                false,
            ),
        };

        // Resolution already accounts for the time. A retained world
        // carries its construction counts, not work for this request.
        if !reused && (options.timings || options.timings_json.is_some()) {
            let work = resolved.world.function_inputs;
            if work.requests != 0 {
                timings.stages.push(serde_json::json!({
                    "stage": "function-inputs", "ms": 0.0,
                    "requests": work.requests, "signatures": work.signatures,
                    "files_scanned": work.files_scanned, "items_visited": work.items_visited,
                }));
            }
        }
        (resolved, inputs)
    } else {
        let (resolved, inputs) =
            timings.measure("resolve", || load_standard(options, &mut report_wrappers))?;
        protected.extend(&inputs);
        (std::sync::Arc::new(resolved), inputs)
    };
    // A mistake in the call that registers a test ends the report.
    let mut scratch = <[Reports; 2]>::default();
    let report_files = |reports: &mut Reports, files: &mut dyn Iterator<Item = &[Diagnostic]>| {
        let mut failure = None;
        let diagnostics = files
            .enumerate()
            .flat_map(|(file, ds)| ds.iter().map(move |d| (file, d)));
        let before = diagnostics.take_while(|(file, d)| {
            if !d.is_warning() {
                failure = crate::testing::wrapper_failure(&report_wrappers, &resolved, *file, d);
            }
            failure.is_none()
        });
        let warnings = reports.print(&resolved.world.files, before, options.json);
        failure.map_or(Ok(warnings), Err)
    };
    let kept = session.as_mut().filter(|_| !options.verify_incremental);
    let [names, _] = kept.map_or(&mut scratch, |(_, state)| &mut state.reports);
    let of_names = || resolved.files.iter().map(|f| &f.diags[..]);
    let mut warnings = if rejected.is_empty() {
        report_files(names, &mut of_names())?
    } else {
        let mut files: Vec<_> = of_names().map(<[_]>::to_vec).collect();
        for (file, d) in rejected.drain(..) {
            files[file.0 as usize].push(d);
        }
        report_files(names, &mut files.iter().map(|ds| &ds[..]))?;
        return Err(Failure::reported());
    };
    if resolved.errors() > 0 {
        crate::report_exposed_impls(&resolved, options.json);
        return Err(Failure::reported());
    }
    if let (Some(cache), Some((_, state))) = (cache.as_mut(), session.as_mut()) {
        timings.measure("resident-signature-positions", || {
            cache.begin_session(&mut state.bodies, &resolved, pass_threads);
        });
    }
    let export = |prefix: &proverb_types::TypesPrefix, cache| {
        // A one-shot build has no future revision to consume these results.
        let Some((_, state)) = session.as_ref() else {
            let (checked, reuse) = proverb_elab::macro_code::BACKEND.check_for_export(
                prefix,
                &resolved,
                pass_threads,
                options.target,
                cache,
            );
            return (proverb_elab::from_typed::Exported::from(checked), reuse);
        };
        state
            .elaboration
            .export(prefix, &resolved, pass_threads, options.target, cache)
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
        let work = reuse.macros;
        if (options.timings || options.timings_json.is_some())
            && work != proverb_types::MacroWork::default()
        {
            // Counters only. The typecheck timer already covers this work.
            timings.stages.push(serde_json::json!({
                "stage": "macro-work", "ms": 0.0,
                "private_bodies": work.private_bodies,
                "local_executable_hits": work.local_executable_hits,
                "evaluations": work.evaluations,
                "placements": work.placements,
                "placed_functions": work.placed_functions,
            }));
        }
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
    let kept = session.as_mut().filter(|_| !options.verify_incremental);
    let [_, types] = kept.map_or(&mut scratch, |(_, state)| &mut state.reports);
    warnings += report_files(types, &mut checked.files.iter().map(|f| &f.diags[..]))?;
    // a warning is stored with the front end's result, so that a run that
    // reuses it reports the warning again (RFC 0050 W1)
    if warnings.all > 0
        && let Some(c) = &mut cache
    {
        c.pending_components = None;
    }
    if warnings.new > 0 && !options.json {
        emit(false, crate::warning_count(warnings.new));
    }
    if checked.errors() > 0 {
        return Err(Failure::reported());
    }
    if options.deny_warnings && warnings.all > 0 {
        emit(false, crate::denied_warnings(warnings.all));
        return Err(Failure::reported());
    }
    if let Some(c) = &mut cache
        && let Some(plan) = c.component_builder.take()
        && warnings.all == 0
    {
        c.pending_components = timings.measure("snapshot-index", || {
            plan.finish(&resolved, options.test_build)
        });
    }
    // A module without an implementation still requires checking but
    // cannot produce an artifact (mod.spec.complete).
    let incomplete = incomplete_modules(&resolved);
    refuse_incomplete(&incomplete, options, |file, d| {
        report(&resolved.world.files, [(file, d)], options.json);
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
            let errors = errors.iter().map(|(file, d)| (file.0 as usize, d));
            report(&resolved.world.files, errors, options.json);
            return Err(Failure::reported());
        }
    }
    source_entry(&resolved, &checked, options)?;
    let additions = match (&session, added_from, proverb_types::MadeCalls::of(&checked)) {
        (Some((_, state)), Some((source, files)), Some(calls)) if options.test_build => {
            Some(additions::TestBuild {
                resolved: resolved.clone(),
                files,
                source,
                places: state.expansion.places(),
                calls,
            })
        }
        _ => None,
    };
    let tests = if options.test_build {
        let mut fresh = Default::default();
        let known = match &mut session {
            Some((_, state)) if !options.verify_incremental => &mut state.discovery,
            _ => &mut fresh,
        };
        let changed = timings.measure("discover-tests", || {
            crate::testing::discover(&resolved, &checked, &report_wrappers, known)
        })?;
        timings.reuse(
            "discover-tests",
            usize::from(!changed),
            usize::from(changed),
        );
        known.all.clone()
    } else {
        Default::default()
    };
    let executable = !options.only_checks();
    let pending_std = if !executable {
        PendingStd::None
    } else if session.is_some() {
        PendingStd::Live(resolved.clone(), checked.sigs.clone())
    } else {
        PendingStd::Owned(timings.measure("pending-declarations", || {
            pending_declarations(&resolved, &checked.sigs).collect()
        }))
    };
    let (interface_slot, foreign) = match session.as_mut() {
        Some((_, state)) => (Some(&mut state.interface), Some(&mut state.foreign)),
        None => (None, None),
    };
    let previous = interface_slot
        .as_deref()
        .and_then(Option::as_ref)
        .filter(|old| {
            old.target == options.target
                && !options.verify_incremental
                && checked.follows(&old.version)
        });
    let reused = previous.is_some();
    let interface = if let Some(old) = previous {
        old.interface.clone()
    } else {
        timings.measure("package-interface", || {
            let mut fresh = Default::default();
            let foreign = foreign.filter(|_| !options.verify_incremental);
            let foreign = foreign.unwrap_or(&mut fresh);
            package_interface(&resolved, &checked, foreign, options)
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
        headers,
        imports,
        foreign,
        main,
        start,
    } = interface;
    // An override was resolved and type checked together with the
    // user package. Elaborate those same trees, including their bodies.
    // Only the built-in library has a reusable checked prefix.
    let library = if options.standard.is_some() {
        None
    } else {
        Some(timings.measure("std-load", || crate::sysroot::load(options.target))?)
    };
    let mut fresh = None;
    let (terms, mut replay, kept) = match session {
        Some((_, s)) => (&mut s.terms, Some(&mut s.elaboration), Some(&s.instances)),
        None => (&mut fresh, None, None),
    };
    let st = terms.get_or_insert_with(|| {
        library
            .as_ref()
            .map_or_else(proverb_core::chapter13::new_store, |l| l.new_store())
    });
    let entries = match options.trust_report {
        Some(_) => promises::entries(&resolved, &checked.sigs),
        None => vec![],
    };
    let mut trust_origins = std::collections::HashMap::new();
    if options.trust_report.is_some() && library.is_some() {
        for (id, f) in checked.sigs.fns.numbered() {
            let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
            if decl.child(proverb_syntax::Kind::TrustedNote).is_some() {
                let name = proverb_types::typed_out::fn_path(&resolved, &checked.sigs, id);
                trust_origins.insert(name, (f.file.0, f.node));
            }
        }
    }
    let report_positions = replay.as_ref().map(|_| checked.sigs.fns.position_work());
    // When `main` or a test takes roots, the host calls an entry that has
    // `start` grant them (RFC 0080 D7).
    let mut invalid_entry = None;
    let calls = HostCalls {
        main: main.as_deref(),
        grants: start.as_ref().map(|start| start.grants(st)),
        tests: &tests,
        by_path: Default::default(),
    };
    let mut host = |functions: &proverb_elab::entry::Functions<'_>, name: &str| {
        calls.entry(functions, name).map_err(|failure| {
            invalid_entry.get_or_insert(failure);
            proverb_elab::entry::Refused
        })
    };
    let derive_sites = checked.sigs.diagnostic_sites(&resolved);
    use proverb_elab::from_source::{OverrideError, chapter13_override};
    let elaborated = timings.measure("chapter13-frontend", || match &library {
        Some(library) => proverb_elab::from_source::chapter13_revision(
            st,
            &resolved,
            checked,
            &library.env,
            library.base(),
            pass_threads,
            replay.as_deref_mut(),
            &mut host,
        )
        .map_err(OverrideError::Source),
        None => chapter13_override(st, &resolved, &checked).map(|(mut p, origins)| {
            let _ = proverb_elab::entry::add(&mut p, 0, &mut host);
            (p, origins.into(), None)
        }),
    });
    let elaborated = match elaborated {
        Ok(p) => Ok(p),
        Err(OverrideError::Source(stop)) => Err(stop),
        Err(OverrideError::Check(error, origins)) => {
            let (file, diagnostic) = proverb_elab::diagnostics::rejection_with_derives(
                &error,
                &origins,
                &resolved.world.files,
                &derive_sites,
            )?;
            let at = [(file as usize, &diagnostic)];
            report(&resolved.world.files, at, options.json);
            return Err(Failure::reported());
        }
    };
    // Rebuild typed trees serially from the resolved package, bypassing
    // both worker exports and the live declaration cache. Intern into the
    // same store so terms, source origins and stops compare exactly.
    if options.verify_incremental
        && replay.is_some()
        && let (Some(prefix), Some(library)) = (&prefix, &library)
    {
        timings.measure("verify-elaboration", || {
            let reference_source = independent.as_ref().unwrap_or(&resolved);
            let fresh = proverb_types::check_with_prefix_using(
                &prefix.types,
                reference_source,
                1,
                true,
                options.target,
                Some(proverb_elab::macro_code::prepare),
            );
            if fresh.errors() != 0 {
                return Err(Failure::mismatch("type check"));
            }
            let mut reference = proverb_elab::from_source::chapter13_program_after(
                st,
                reference_source,
                &fresh,
                &library.env,
                &library.program,
            );
            // The session chose the order of the functions, never what
            // each of them is.
            if let (Ok((program, origins)), Some(live)) = (&mut reference, replay.as_deref_mut()) {
                let _ = proverb_elab::entry::add(program, library.program.fns.len(), &mut host);
                live.place(&library.program, program, origins);
            }
            let same = match (&elaborated, &reference) {
                (Ok((p, o, _)), Ok((q, r))) => p == q && o.iter().eq(r),
                (Err(a), Err(b)) => a == b,
                _ => false,
            };
            if !same {
                return Err(Failure::mismatch("elaboration"));
            }
            Ok(())
        })?;
    }
    let (program, mut origins, logic) = elaborated.map_err(|stop| {
        match proverb_elab::diagnostics::elaboration_with_derives(&stop, &resolved, &derive_sites) {
            Ok((file, d)) => {
                report(&resolved.world.files, [(file as usize, &d)], options.json);
                Failure::reported()
            }
            Err(failure) => failure.into(),
        }
    })?;
    if let Some(failure) = invalid_entry {
        return Err(failure);
    }
    origins.share_clients();
    let granted = main.clone();
    let main = main.map(|main| {
        let entry = proverb_elab::entry::HOST_ENTRY;
        let replaced = program.fns.names().any(|name| name == entry);
        if replaced { entry.to_owned() } else { main }
    });
    if let (Some(cache), Some(_)) = (replay, &library) {
        let (hits, misses) = cache.counts();
        timings.reuse("elaborated-decl", hits, misses);
        timings.stages.push(serde_json::json!({
            "stage": "elaboration-ready", "ms": 0.0, "jobs": cache.streamed(),
            "fresh": cache.early(), "environment_reused": cache.environment_reused(),
            "sparse": cache.sparse(), "visited": if cache.sparse() { misses } else { hits+misses }, "materialized":if cache.sparse(){misses}else{hits+misses}
        }));
    }
    // The language rejects a program that needs a function at endless
    // types, even if nothing calls it or a profile shares its body.
    let followed = match &library {
        Some(_) => instances::Library::Checked,
        None => instances::Library::Follow,
    };
    let beside = kept.filter(|kept| {
        proverb_work::workers(pass_threads) > 1
            && !options.verify_incremental
            && kept.lock().unwrap().is_empty()
    });
    let growth = if let Some(kept) = beside {
        Growth::start(kept, &program, followed, &origins, &resolved)
    } else {
        let mut held = kept.map(|kept| kept.lock().unwrap());
        let instances = held.as_deref_mut().or(batch);
        let tracked = instances.is_some();
        let found = timings.measure("generic-growth", || match instances {
            Some(kept) => kept.check(&program, followed),
            None => Instances::default().check(&program, followed),
        });
        if tracked {
            timings.reuse("finite-instantiation", found.reused, found.followed);
        }
        if found.kept
            && options.verify_incremental
            && timings.measure("verify-growth", || {
                let fresh = Instances::default().check(&program, followed);
                fresh.rejected.is_some()
            })
        {
            return Err(Failure::mismatch("generic growth"));
        }
        refuse_growth(&found, &origins, &resolved, options.json)?;
        Growth::default()
    };
    if let Some(c) = &cache {
        timings.measure("source-artifacts-write", || c.publish_source_artifacts());
    }
    // Separate the runner namespace even if both pipelines read identical source.
    let frontend_key =
        frontend_key.map(|key| blake3::derive_key("proverb chapter13 runner v2", &key));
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
    let c_sources = if options.emit == crate::build_options::Emit::C && !options.ahead {
        timings.measure("c-source-docs", || {
            use proverb_source_print::{Comments, Documentation, containing_module};
            let world = &resolved.world;
            let modules: std::collections::BTreeMap<_, _> = world
                .modules
                .iter()
                .map(|module| (module.path.join("::"), &module.path))
                .collect();
            let mut sources = proverb_backend_c::Sources::default();
            let mut written_comments = std::collections::HashMap::new();
            for origin in origins.iter() {
                let file = &world.files[origin.file as usize];
                let module = containing_module(&origin.name, |parent| modules.get(parent).copied())
                    .unwrap_or(&world.module(file.module).path)
                    .clone();
                let comments = written_comments
                    .entry(origin.file)
                    .or_insert_with(|| Comments::of(&file.text));
                let docs = Documentation::of(
                    file.parsed.tree.node(origin.decl.0),
                    &file.text,
                    comments.as_ref(),
                );
                sources.declarations.insert(
                    origin.name.clone(),
                    proverb_backend_c::Source { module, docs },
                );
            }
            sources.modules = modules.into_values().cloned().collect();
            sources
        })
    } else {
        Default::default()
    };
    Ok(Loaded {
        core: Chapter13 {
            target: options.target,
            store: terms.take().unwrap(),
            program,
            logic,
            source: Chapter13Source {
                derive_sites,
                trust_origins,
                entries,
                headers,
                foreign,
                library_kernel: library.and_then(|l| l.kernel.clone()),
                origins: origins.clone(),
                main,
                granted,
            },
        },
        metadata: Metadata {
            restored_declarations,
            pending_std,
            files: source_files(resolved),
            c_sources,
            origins,
            tests,
            inputs,
            imports,
            link_arguments,
            rust,
            cache,
            frontend_key,
            additions,
            growth,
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
    if incomplete.is_empty() || options.only_checks() {
        return Ok(());
    }
    for (file, d) in incomplete {
        report(*file, d);
    }
    Err(Failure::reported())
}

/// What every selected file says, by its groups of declarations, and how
/// many groups are the same and were read. Live and one-shot builds find
/// the same key.
fn selected_source_key(
    crates: &Inputs,
    selected: &mut Vec<selection::SelectedFile>,
) -> ([u8; 32], usize, usize) {
    use crate::cache::encode;
    let mut hash = blake3::Hasher::new();
    selected.resize_with(crates.files.len(), Default::default);
    let (mut hits, mut reads) = (0, 0);
    let mut files = crates.files.iter().zip(selected);
    for input in &crates.crates {
        encode(&mut hash, &(&input.name, &input.shown_under, input.files));
        for (file, selected) in files.by_ref().take(input.files) {
            let (key, work) = selected.update(file);
            hash.update(key.as_bytes());
            reads += work;
            hits += selected.len() - work;
        }
    }
    (*hash.finalize().as_bytes(), hits, reads)
}

impl Metadata {
    pub fn render(&self, failure: &Failure, options: &Options) {
        if failure.reported {
            return;
        }
        let named = |o: &&FnOrigins| failure.message.contains(&format!("{}:", o.name));
        let named = self.origins.iter().filter(named);
        let main = declared(&self.origins, "main").filter(|_| failure.code == 902);
        let location = named.chain(main).find_map(|origin| {
            let file = origin.file as usize;
            let decl = self.files[file].parsed.tree.node(origin.decl.0);
            Some((file, decl.child(proverb_syntax::Kind::Ident)?.span()))
        });
        if let Some((file, span)) = location {
            let d = Diagnostic::new(
                Code(failure.code),
                &failure.message,
                span,
                "in this declaration",
            )
            .help(&failure.help);
            report(&self.files, [(file, &d)], options.json);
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
