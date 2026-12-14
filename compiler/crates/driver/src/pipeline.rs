use crate::{build_options::Options, timings::Timings};
use proverb_syntax::{Code, Diagnostic, Source, Span};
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
pub struct SourceFile {
    pub path: String,
    pub text: String,
    tree: proverb_syntax::Tree,
}
impl SourceFile {
    pub fn trust_reason(&self, node: u32) -> Option<String> {
        use proverb_syntax::Kind;
        let note = self
            .tree
            .node(node)
            .child(Kind::TrustedNote)?
            .child(Kind::Str)?;
        proverb_syntax::lex::string_value(note.text(&self.text))
    }

    /// Where the node `node` of the file is.
    pub fn span_of(&self, node: u32) -> proverb_syntax::Span {
        self.tree.node(node).span()
    }
}
pub struct Location {
    pub name: String,
    pub file: usize,
    pub span: Span,
    declaration: u32,
}
/// The Core a loaded package compiles from.
pub enum Core {
    /// The old Core, from the old elaboration.
    Legacy(Box<proverb_core::Program>),
    /// A chapter 13 program (`--chapter13`).
    Chapter13(Box<Chapter13>),
}
pub struct Chapter13 {
    /// The program's private layer over the sealed library.
    pub store: proverb_store::terms::Store,
    /// The program after the toolchain's checked standard library (and
    /// the prelude).
    pub program: proverb_core::chapter13::Program,
    pub source: Chapter13Source,
}
pub struct Chapter13Source {
    /// Trusted declarations in the checked prefix have no body origins
    /// in this program. Keep their locations only for an inventory.
    pub trust_origins: std::collections::HashMap<String, (u32, u32)>,
    pub unbound_import: Option<(usize, Span)>,
    pub foreign: proverb_erase::chapter13::Foreign,
    pub requests: Option<proverb_work::Requests>,
    /// The library's logical declarations, admitted once.
    pub library_kernel: Option<std::sync::Arc<proverb_core::chapter13::kernel::LibraryKernel>>,
    /// Where each function's statements come from in the source.
    pub origins: Vec<proverb_elab::from_typed::FnOrigins>,
    /// The name of the root package's `main`, when it has one.
    pub main: Option<String>,
}
pub struct Loaded {
    pub core: Core,
    pub metadata: Metadata,
}
/// Source locations, test registration and artifact context remain
/// available while checking mutates the program and its term store.
pub struct Metadata {
    pub files: Vec<SourceFile>,
    pub locations: Vec<Location>,
    pub tests: Vec<crate::testing::Test>,
    pub inputs: Vec<PathBuf>,
    pub cache: Option<crate::cache::TargetCache>,
    pub frontend_key: Option<[u8; 32]>,
}
pub(crate) fn report_source_error(
    file: &SourceFile,
    error: &proverb_elab::from_typed::SourceError,
    node: u32,
    json: bool,
) -> Failure {
    let at = file.tree.node(node);
    let message = error.message.render(at.text(&file.text));
    let d = Diagnostic::new(Code(error.code), message, at.span(), "here").help(error.help.clone());
    diagnostic(file, &d, json);
    Failure::reported()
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
        let at = file.tree.node(node.0);
        let message = match (failure.code, at.kind()) {
            (312, proverb_syntax::Kind::ProveExpr) => at
                .child(proverb_syntax::Kind::ParenExpr)
                .map(|goal| format!("cannot prove `{}`", goal.text(&file.text)))
                .unwrap_or(failure.message),
            (312, proverb_syntax::Kind::CallExpr | proverb_syntax::Kind::MethodCall) => {
                "cannot prove the condition required by this call".to_string()
            }
            _ => failure.message,
        };
        let d = Diagnostic::new(Code(failure.code), message, at.span(), "here").help(failure.help);
        diagnostic(file, &d, json);
        Failure::reported()
    }

    pub fn report_index_obligation(&self, error: &str, json: bool) -> Option<Failure> {
        let name = proverb_elab::index_obligation_function(error)?;
        self.report_obligation(name, json, proverb_elab::index_obligation)
    }

    pub fn report_missing_scalar(&self, error: &str, json: bool) -> Option<Failure> {
        let name = proverb_elab::unproved_character_function(error)?;
        self.report_obligation(name, json, proverb_elab::character_proof_diagnostic)
    }

    fn report_obligation(
        &self,
        name: &str,
        json: bool,
        locate: fn(proverb_syntax::Node<'_>, &str) -> Option<proverb_syntax::Diagnostic>,
    ) -> Option<Failure> {
        let location = self
            .locations
            .iter()
            .find(|location| location.name == name)?;
        let file = &self.files[location.file];
        let declaration = file.tree.node(location.declaration);
        diagnostic(file, &locate(declaration, &file.text)?, json);
        Some(Failure::reported())
    }
}

pub fn diagnostic(file: &SourceFile, d: &Diagnostic, json: bool) {
    let source = Source::new(&file.path, &file.text);
    if json {
        println!("{}", proverb_syntax::render_json(&source, d));
    } else {
        eprintln!("{}", proverb_syntax::render_text(&source, d));
    }
}
pub(crate) fn report_source(
    resolved: &proverb_resolve::Resolved,
    file: usize,
    d: &Diagnostic,
    json: bool,
) {
    let f = &resolved.world.files[file];
    let source = Source::new(&f.path, &f.text);
    if json {
        println!("{}", proverb_syntax::render_json(&source, d));
    } else {
        eprintln!("{}", proverb_syntax::render_text(&source, d));
    }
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

/// Keep publication outside Core. Type checking already establishes the
/// permitted C value shapes. Diagnose backend limitations at the declaring
/// source, including unused layouts and transparent aliases.
fn foreign_interface(
    resolved: &proverb_resolve::Resolved,
    sigs: &proverb_types::Sigs,
    json: bool,
) -> Result<proverb_erase::chapter13::Foreign> {
    use proverb_core::chapter13::Ty;
    use proverb_resolve::{ItemId, ItemKind, Vis};
    use proverb_types::{IntTy, Kind, typed_out::item_path};
    let mut out = proverb_erase::chapter13::Foreign::default();
    let kind = |ty| sigs.interner.global_kind(ty);
    for (n, item) in resolved.world.items.iter().enumerate() {
        if resolved.world.in_std(item.module) {
            continue;
        }
        let id = ItemId(n as u32);
        let public = item.vis == Vis::Public;
        let unsupported = |at, label| {
            let d = Diagnostic::new(
                proverb_elab::codes::NOT_YET,
                "the compiler cannot translate the floating-point C ABI yet",
                at,
                label,
            );
            report_source(resolved, item.file.0 as usize, &d, json);
            Failure::reported()
        };
        match item.kind {
            ItemKind::Fn => {
                let decl = resolved.world.file(item.file).parsed.tree.node(item.node);
                if decl.child(proverb_syntax::Kind::Extern).is_none() {
                    continue;
                }
                let Some(fid) = sigs.fn_of_item.get(&id) else {
                    continue;
                };
                let f = &sigs.fns[fid.0 as usize];
                if std::iter::once(f.ret)
                    .chain(f.params.iter().map(|p| p.ty))
                    .any(|ty| matches!(kind(ty), Kind::Float(_)))
                {
                    return Err(unsupported(item.name_span, "extern signature"));
                }
                if public {
                    out.functions
                        .insert(item_path(resolved, id), item.name.clone());
                }
            }
            ItemKind::Struct => {
                let Some(adt) = sigs.adts.get(&id).filter(|a| a.foreign) else {
                    continue;
                };
                if let Some(f) = adt
                    .fields
                    .iter()
                    .find(|f| matches!(kind(f.ty), Kind::Float(_)))
                {
                    return Err(unsupported(
                        f.span,
                        "this field uses a float in an extern layout",
                    ));
                }
                out.structs
                    .push((item_path(resolved, id), public.then(|| item.name.clone())));
            }
            ItemKind::Type => {
                let Some(ty) = sigs.foreign_aliases.get(&id) else {
                    continue;
                };
                let ty = match kind(*ty) {
                    Kind::Float(_) => {
                        return Err(unsupported(
                            item.name_span,
                            "this extern alias names a float",
                        ));
                    }
                    Kind::Bool => Ty::Bool,
                    Kind::Int(i) => Ty::Int {
                        width: i.bits(sigs.target),
                        signed: i.signed(),
                        size: matches!(i, IntTy::Isize | IntTy::Usize),
                    },
                    Kind::Adt(a, _) => Ty::Named {
                        name: item_path(resolved, a),
                        args: vec![],
                        indices: vec![],
                    },
                    _ => {
                        return Err(Failure::new(
                            900,
                            "unsupported extern alias",
                            "Use a C-compatible type.",
                        ));
                    }
                };
                if public {
                    out.aliases.push((item.name.clone(), ty));
                }
            }
            _ => {}
        }
    }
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
                    && c.children().any(|n| {
                        n.kind() == K::ContractItem
                            && (!options.chapter13 || n.child(K::ProofType).is_some())
                    })
                {
                    // EntrySource13 checks the resolved root identities, modes
                    // and uniqueness. The legacy launcher supplies no roots.
                    Some((
                        c.span(),
                        if options.chapter13 {
                            "an entry may need only root permissions"
                        } else {
                            "executable main must have no logical requirements"
                        },
                    ))
                } else {
                    None
                }
            })
        })
    };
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

struct ManifestSources {
    sources: Vec<proverb_resolve::PackageSource>,
    parsed: Vec<proverb_syntax::Parsed>,
    organization: Vec<Option<proverb_resolve::organization::ModuleInput>>,
    inputs: Vec<PathBuf>,
    report_wrappers: crate::testing::ReportWrappers,
}

fn read_manifest_sources(
    options: &Options,
    package: &PackageInput<'_>,
    graph: &crate::package_graph::Reachable<'_>,
    timings: &mut Timings,
    protected: &mut Vec<PathBuf>,
) -> Result<ManifestSources> {
    let mut organization = Vec::new();
    let mut parsed = Vec::new();
    let mut sources = Vec::new();
    let mut report_wrappers = Vec::new();
    let mut inputs: Vec<_> = package.resolution.inputs.iter().cloned().collect();
    protected.extend(inputs.iter().cloned());
    let mut parse_reused = 0;
    let mut parse_recomputed = 0;
    let mut trusted = Vec::with_capacity(graph.units.len());
    for (index, selected) in graph.units.iter().enumerate() {
        let dir = selected
            .manifest
            .parent()
            .expect("absolute manifest has a parent");
        let mut crate_input = timings
            .measure("load-modules", || {
                let parse = |file: &Path, text: &str| {
                    let (parsed, hit) =
                        crate::cache::parse(&package.resolution.cache_root, file, text);
                    parse_reused += usize::from(hit);
                    parse_recomputed += usize::from(!hit);
                    parsed
                };
                if crate::manifest::is_script(&selected.manifest) {
                    proverb_resolve::organization::read_script_with_parser(
                        &selected.manifest,
                        &selected.name,
                        &selected.configuration,
                        parse,
                    )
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
        trusted.push(crate::dependency_trust::Declaration::first(&crate_input));
        if index == 0 && options.test_build {
            report_wrappers = crate::testing::add_report_wrappers(&mut crate_input)?;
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
    timings.reuse("parse-files", parse_reused, parse_recomputed);
    timings.measure("dependency-trust", || {
        crate::dependency_trust::check(graph, package.resolution, &trusted)
    })?;

    protected.extend(inputs.iter().cloned());
    Ok(ManifestSources {
        sources,
        parsed,
        organization,
        inputs,
        report_wrappers,
    })
}

/// Add the standard library before the packages: the compiler's own, or
/// the source directory that `--std` names. Loaded first, its ids are the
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
    organization.splice(0..0, standard.modules.into_iter().map(Some));
    parsed.splice(0..0, standard.parsed);
    sources.insert(0, standard.source);
    Ok(())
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

/// Resolve packages with manifests: after the library's `prefix`, or with
/// the library that `--std` names loaded first.
fn resolve_manifest_sources(
    options: &Options,
    prefix: Option<&proverb_sysroot::Prefix>,
    mut sources: Vec<proverb_resolve::PackageSource>,
    mut parsed: Vec<proverb_syntax::Parsed>,
    mut organization: Vec<Option<proverb_resolve::organization::ModuleInput>>,
    edges: Vec<proverb_resolve::CrateEdges>,
) -> Result<proverb_resolve::Resolved> {
    Ok(match prefix {
        Some(prefix) => proverb_resolve::resolve_organized_beside(
            &prefix.resolved,
            sources,
            parsed,
            organization,
            edges,
            options.threads,
        ),
        None => {
            add_manifest_std(options, &mut sources, &mut parsed, &mut organization)?;
            proverb_resolve::resolve_organized(
                sources,
                parsed,
                organization,
                edges,
                options.threads,
            )
        }
    })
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
    } = read_manifest_sources(options, &package, &graph, &mut timings, &mut Vec::new())?;
    let prefix = manifest_prefix(options, &mut timings);
    resolve_manifest_sources(
        options,
        prefix.as_deref(),
        sources,
        parsed,
        organization,
        graph.edges,
    )
}

pub fn load(
    options: &Options,
    timings: &mut Timings,
    protected: &mut Vec<PathBuf>,
    package: Option<PackageInput<'_>>,
) -> Result<Loaded> {
    load_in(options, timings, protected, package, None)
}

#[derive(Default)]
pub struct FrontendSession {
    pub(super) terms: Option<proverb_store::terms::Store>,
    elaboration: proverb_elab::from_typed::ElaborationCache,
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
    session: Option<(&crate::testing::HarnessOptions, &mut FrontendSession)>,
) -> Result<Loaded> {
    if options.core {
        let path = &options.paths[0];
        let text = timings
            .measure("read-input", || std::fs::read_to_string(path))
            .map_err(|e| Failure::io(path, e))?;
        let program = timings.measure("parse-core", || -> Result<_> {
            let value: serde_json::Value = serde_json::from_str(&text).map_err(|e| {
                Failure::new(
                    900,
                    format!("invalid core JSON: {e}"),
                    "Supply a core program or exported fixture.",
                )
            })?;
            serde_json::from_value(value.get("program").unwrap_or(&value).clone()).map_err(|e| {
                Failure::new(
                    900,
                    format!("invalid core JSON: {e}"),
                    "Supply a core program or exported fixture.",
                )
            })
        })?;
        return Ok(Loaded {
            core: Core::Legacy(Box::new(program)),
            metadata: Metadata {
                files: vec![],
                locations: vec![],
                tests: vec![],
                inputs: vec![path.clone()],
                cache: None,
                frontend_key: None,
            },
        });
    }
    let mut report_wrappers = Vec::new();
    let mut cache = None;
    let mut frontend_key = None;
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
            mut sources,
            mut parsed,
            mut organization,
            inputs,
            report_wrappers: wrappers,
        } = read_manifest_sources(options, &package, &graph, timings, protected)?;
        report_wrappers = wrappers;
        if cache.is_some() && !options.types && parsed.iter().all(|p| p.diags.is_empty()) {
            frontend_key = Some(timings.measure("selected-source-key", || {
                selected_source_key(&sources, &parsed, &organization)
            }));
        }
        // Only legacy Core has a serialized whole-front-end fast path.
        if !options.chapter13
            && let (Some(key), Some(target_cache)) = (frontend_key, &cache)
        {
            let remembered: Option<Frontend> = timings.measure("frontend-cache-read", || {
                target_cache.read_keyed("frontend.json", key)
            });
            // the stored locations are of the library's files too
            let added = (sources.len(), parsed.len(), organization.len());
            if remembered.is_some() {
                add_manifest_std(options, &mut sources, &mut parsed, &mut organization)?;
            }
            if let Some((program, locations, tests, warnings, incomplete)) = remembered
                && let Some(locations) = source_locations(&sources, &parsed, locations)
            {
                let files: Vec<SourceFile> = sources
                    .into_iter()
                    .flat_map(|source| {
                        source.files.into_iter().map(move |(path, text)| {
                            let path = shown_path(&source.shown_under, path);
                            (path, text)
                        })
                    })
                    .zip(parsed)
                    .map(|((path, text), parsed)| SourceFile {
                        path,
                        text,
                        tree: parsed.tree,
                    })
                    .collect();
                timings.reuse("frontend", 1, 0);
                // a warning is stored with the result it is about, and
                // reported again whenever the result is reused (RFC 0050 W1)
                replay_warnings(&files, &warnings, options)?;
                refuse_incomplete(&incomplete, options, |file, d| {
                    if let Some(f) = files.get(file) {
                        diagnostic(f, d, options.json);
                    }
                })?;
                return Ok(Loaded {
                    core: Core::Legacy(Box::new(program)),
                    metadata: Metadata {
                        files,
                        locations,
                        tests,
                        inputs,
                        cache,
                        frontend_key,
                    },
                });
            }
            timings.reuse("frontend", 0, 1);
            // not reused: the library is the prefix again, or added below
            let std_parts = (
                sources.len() - added.0,
                parsed.len() - added.1,
                organization.len() - added.2,
            );
            sources.drain(..std_parts.0);
            parsed.drain(..std_parts.1);
            organization.drain(..std_parts.2);
        }
        prefix = manifest_prefix(options, timings);
        let resolved = timings.measure("resolve", || {
            resolve_manifest_sources(
                options,
                prefix.as_deref(),
                sources,
                parsed,
                organization,
                graph.edges,
            )
        })?;
        (resolved, inputs)
    } else {
        let sources = timings.measure("read-input", || -> Result<_> {
            let mut sources = Vec::new();
            let mut read = |path: &Path| -> Result<proverb_resolve::PackageSource> {
                let p =
                    proverb_resolve::PackageSource::read(path).map_err(|e| Failure::io(path, e))?;
                protected.extend(
                    p.files
                        .iter()
                        .map(|(f, _)| PathBuf::from(&p.shown_under).join(f)),
                );
                Ok(p)
            };
            for path in &options.paths {
                sources.push(read(path)?);
            }
            if let Some(path) = &options.standard {
                let mut standard = read(path)?;
                standard.name = "std".into();
                standard.standard = true;
                sources.push(standard);
                return Ok(proverb_resolve::with_std_for_target(
                    sources,
                    options.target,
                ));
            }
            Ok(sources)
        })?;
        if options.standard.is_none() {
            prefix =
                Some(timings.measure("std-prefix", || proverb_sysroot::prefix(options.target)));
        }
        let inputs = sources
            .iter()
            .filter(|p| !p.standard || options.standard.is_some())
            .flat_map(|p| {
                p.files
                    .iter()
                    .map(|(f, _)| PathBuf::from(&p.shown_under).join(f))
            })
            .collect();
        let parsed = timings.measure("parse", || {
            proverb_resolve::parse_all(&sources, options.threads)
        });
        let resolved = timings.measure("resolve", || match &prefix {
            Some(prefix) => {
                proverb_resolve::resolve_beside(&prefix.resolved, sources, parsed, options.threads)
            }
            None => proverb_resolve::resolve_parsed(sources, parsed, options.threads),
        });
        (resolved, inputs)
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
    let export = |prefix: &proverb_types::TypesPrefix, cache| {
        // With no subscriber the ordered reducer can compare the same
        // inputs directly, without allocating or populating worker slots.
        let Some((priorities, (_, state))) = requests.as_ref().zip(session.as_ref()) else {
            let (checked, reuse) = proverb_types::check_for_export(
                prefix,
                &resolved,
                options.threads,
                options.target,
                cache,
            );
            return (proverb_elab::from_typed::Exported::from(checked), reuse);
        };
        let stream = proverb_types::ExportRequests {
            priorities,
            indexed: Some(&|ids| {
                for &(file, node) in &roots {
                    if let Some(key) = ids.of(file, node) {
                        priorities.add(key, proverb_work::Priority::Launch);
                    }
                }
            }),
            ready: &|_, _| {},
        };
        state.elaboration.export(
            stream,
            prefix,
            &resolved,
            options.threads,
            options.target,
            cache,
        )
    };
    let checked = if let Some(cache) = cache.as_ref().filter(|_| frontend_key.is_some()) {
        let (checked, reuse) = timings.measure("typecheck", || {
            if options.chapter13
                && let Some(prefix) = &prefix
            {
                return export(&prefix.types, Some((cache, options.verify_incremental)));
            }
            let (checked, reuse) = proverb_types::check_with_cache(
                &resolved,
                options.threads,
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
        checked
    } else {
        timings.measure("typecheck", || match &prefix {
            // the library's bodies are checked too: the stages after this
            // lower some of them from source
            Some(prefix) if options.chapter13 => export(&prefix.types, None).0,
            Some(prefix) => proverb_types::check_with_prefix(
                &prefix.types,
                &resolved,
                options.threads,
                true,
                options.target,
            )
            .into(),
            None => {
                proverb_types::check_for_target(&resolved, options.threads, true, options.target)
                    .into()
            }
        })
    };
    if checked.exported_functions() != 0 {
        timings.reuse("typed-export", 0, checked.exported_functions());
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
        .zip(&checked.files)
        .enumerate()
        .flat_map(|(i, (a, b))| a.diags.iter().chain(&b.diags).map(move |d| (i, d)))
        .filter(|(_, d)| d.is_warning())
        .map(|(i, d)| (i, d.clone()))
        .collect();
    if !warnings.is_empty() && !options.json {
        eprintln!("{}", crate::warning_count(warnings.len()));
    }
    if checked.errors() > 0 {
        return Err(Failure::reported());
    }
    if options.deny_warnings && !warnings.is_empty() {
        eprintln!("{}", crate::denied_warnings(warnings.len()));
        return Err(Failure::reported());
    }
    // a crate with a module that has no implementation is checked, and
    // produces no artifact (`mod.spec.complete`); a reused front end
    // carries the refusal with it
    let incomplete = incomplete_modules(&resolved);
    refuse_incomplete(&incomplete, options, |file, d| {
        report_source(&resolved, file, d, options.json)
    })?;
    if options.chapter13 {
        let errors = proverb_types::typed_out::declaration_errors(&resolved, &checked);
        if !errors.is_empty() {
            for (file, d) in errors {
                report_source(&resolved, file.0 as usize, &d, options.json);
            }
            return Err(Failure::reported());
        }
    }
    source_entry(&resolved, &checked, options)?;
    let tests = if options.test_build {
        discover_tests(
            &resolved,
            &checked,
            &report_wrappers,
            cache.as_ref(),
            timings,
        )?
    } else {
        vec![]
    };
    if options.chapter13 {
        let unbound_import = referenced_import(&resolved);
        let foreign = foreign_interface(&resolved, &checked.sigs, options.json)?;
        let main = root_main(&resolved, &checked)
            .map(|(id, _)| proverb_types::typed_out::fn_path(&resolved, &checked.sigs, id));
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
        let (terms, mut replay) = match session {
            Some((_, s)) => (&mut s.terms, Some(&mut s.elaboration)),
            None => (&mut fresh, None),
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
        let elaborated = timings.measure("chapter13-frontend", || match &library {
            Some(library) => proverb_elab::from_source::chapter13_program_parallel(
                st,
                &resolved,
                checked,
                &library.env,
                &library.program,
                proverb_work::Schedule {
                    threads: options.threads,
                    requests: requests.as_ref(),
                },
                replay.as_deref_mut(),
            ),
            None => proverb_elab::from_source::chapter13_program(st, &resolved, &checked, width)
                .map(|(p, origins)| (p.after(proverb_core::chapter13::prelude()), origins)),
        });
        // Rebuild typed trees serially from the resolved package, bypassing
        // both worker exports and the live declaration cache. Intern into the
        // same store so terms, source origins and stops compare exactly.
        if options.verify_incremental
            && replay.is_some()
            && let (Some(prefix), Some(library)) = (&prefix, &library)
        {
            timings.measure("verify-elaboration", || {
                let fresh = proverb_types::check_with_prefix(
                    &prefix.types,
                    &resolved,
                    1,
                    true,
                    options.target,
                );
                if fresh.errors() != 0 {
                    return Err(Failure::mismatch("type check"));
                }
                let reference = proverb_elab::from_source::chapter13_program_after(
                    st,
                    &resolved,
                    &fresh,
                    &library.env,
                    &library.program,
                );
                if elaborated != reference {
                    return Err(Failure::mismatch("elaboration"));
                }
                Ok(())
            })?;
        }
        let (program, origins) = elaborated.map_err(|stop| {
            if let Some((source_error, node)) = &stop.diagnostic
                && let Some(f) = resolved.world.files.get(source_error.file as usize)
            {
                let file = &SourceFile {
                    path: f.path.clone(),
                    text: f.text.clone(),
                    tree: f.parsed.tree.clone(),
                };
                return report_source_error(file, source_error, node.0, options.json);
            }
            if stop.internal {
                return Failure::new(
                    907,
                    format!("the compiler broke one of its own rules: {}", stop.why),
                    "This is a compiler bug; please report it with the program.",
                );
            }
            Failure::new(
                900,
                format!(
                    "the chapter 13 path cannot compile this program yet: {}",
                    stop.why
                ),
                "Please report this unsupported construct with a small example.",
            )
        })?;
        if let (Some(cache), Some(_)) = (replay, &library) {
            let (hits, misses) = cache.counts();
            timings.reuse("elaborated-decl", hits, misses);
            timings.stages.push(serde_json::json!({
                "stage": "elaboration-ready", "ms": 0.0, "jobs": cache.streamed()
            }));
        }
        // The language rejects unbounded instantiation even for an
        // unreachable function or a profile using shared bodies.
        if let Some(growth) = timings.measure("generic-growth", || {
            proverb_core::generics::chapter13::growing_call(&program)
        }) {
            let message = format!(
                "recursive calls can grow the type argument for `{}` without bound",
                growth.parameter
            );
            let help = "Keep the type argument unchanged on the recursive path, or move the changing part into a value.";
            if let Some(origin) = origins.iter().find(|o| o.name == growth.function) {
                let node = origin.origins.node_at(&growth.path).unwrap_or(origin.decl);
                let span = resolved.world.files[origin.file as usize]
                    .parsed
                    .tree
                    .node(node.0)
                    .span();
                let d = Diagnostic::new(
                    proverb_elab::codes::GROWING_RECURSION,
                    message,
                    span,
                    "this call grows the type on a recursive path",
                )
                .help(help);
                report_source(&resolved, origin.file as usize, &d, options.json);
                return Err(Failure::reported());
            }
            return Err(Failure::new(
                proverb_elab::codes::GROWING_RECURSION.0,
                message,
                help,
            ));
        }
        if let Some(c) = &cache {
            timings.measure("source-artifacts-write", || c.publish_source_artifacts());
        }
        // Separate the runner namespace even if both pipelines read identical source.
        let frontend_key =
            frontend_key.map(|key| blake3::derive_key("proverb chapter13 runner v1", &key));
        // Use the same source partition for native object reuse as for
        // diagnostics. Generated functions without origins stay together.
        let locations = origins
            .iter()
            .filter_map(|origin| {
                let file = origin.file as usize;
                let declaration = origin.decl.0;
                let decl = resolved.world.files[file].parsed.tree.node(declaration);
                Some(Location {
                    name: origin.name.clone(),
                    file,
                    span: decl.child(proverb_syntax::Kind::Ident)?.span(),
                    declaration,
                })
            })
            .collect();
        return Ok(Loaded {
            core: Core::Chapter13(Box::new(Chapter13 {
                store: terms.take().unwrap(),
                program,
                source: Chapter13Source {
                    trust_origins,
                    unbound_import,
                    foreign,
                    requests,
                    library_kernel: library.and_then(|l| l.kernel.clone()),
                    origins,
                    main,
                },
            })),
            metadata: Metadata {
                files: source_files(resolved),
                locations,
                tests,
                inputs,
                cache,
                frontend_key,
            },
        });
    }
    let elaborated = if let Some(cache) = cache.as_ref().filter(|_| frontend_key.is_some()) {
        let (elaborated, reuse) = timings.measure("elaborate", || {
            proverb_elab::elaborate_with_cache(
                &resolved,
                &checked,
                options.threads,
                cache,
                options.verify_incremental,
            )
        });
        if let Some(&id) = reuse.differs.first() {
            let f = &checked.sigs.fns[id.0 as usize];
            return Err(Failure::new(
                906,
                format!(
                    "the stored lowering of `{}` in {} differs from a fresh one",
                    f.name,
                    resolved.world.file(f.file).path
                ),
                "This is a compiler bug: please report it. Removing target/proverb-cache works around it.",
            ));
        }
        timings.reuse("lowered-body", reuse.bodies.reused, reuse.bodies.recomputed);
        timings.reuse(
            "source-proofs",
            reuse.proofs.reused,
            reuse.proofs.recomputed,
        );
        elaborated
    } else {
        timings.measure("elaborate", || {
            proverb_elab::elaborate(&resolved, &checked, options.threads)
        })
    };
    for (file, d) in &elaborated.diags {
        report_source(&resolved, file.0 as usize, d, options.json);
    }
    if !elaborated.diags.is_empty() {
        return Err(Failure::reported());
    }
    if elaborated.has_source_fact_scopes() {
        let mut memo = cache.as_ref().map(|cache| cache.source_memo());
        let error = timings.measure("source-proof-scopes", || {
            proverb_elab::check_core_with_memo(
                &resolved,
                &elaborated,
                options.threads,
                memo.as_mut(),
            )
        });
        if let Some((file, diagnostic)) = error {
            report_source(&resolved, file.0 as usize, &diagnostic, options.json);
            return Err(Failure::reported());
        }
        if let (Some(cache), Some(memo)) = (cache.as_ref(), memo) {
            timings.reuse("scoped-core", memo.reused, memo.checked);
            cache.save_source_memo(memo);
        }
    }
    let locations: Vec<_> = elaborated
        .source_declarations()
        .filter_map(|(name, file, node)| {
            let decl = resolved.world.file(file).parsed.tree.node(node);
            Some(Location {
                name: name.into(),
                file: file.0 as usize,
                span: decl.child(proverb_syntax::Kind::Ident)?.span(),
                declaration: node,
            })
        })
        .collect();
    if let (Some(key), Some(cache)) = (frontend_key, &cache) {
        timings.measure("source-artifacts-write", || {
            cache.publish_source_artifacts()
        });
        let origins: Vec<_> = locations
            .iter()
            .map(|l| (&l.name, l.file, l.declaration))
            .collect();
        timings.measure("frontend-cache-write", || {
            cache.write_keyed(
                "frontend.json",
                key,
                &(&elaborated.program, origins, &tests, &warnings, &incomplete),
            );
        });
    }
    let files = source_files(resolved);
    Ok(Loaded {
        core: Core::Legacy(Box::new(elaborated.program)),
        metadata: Metadata {
            files,
            locations,
            tests,
            inputs,
            cache,
            frontend_key,
        },
    })
}

fn source_files(resolved: proverb_resolve::Resolved) -> Vec<SourceFile> {
    resolved
        .world
        .files
        .into_iter()
        .map(|f| SourceFile {
            path: f.path,
            text: f.text,
            tree: f.parsed.tree,
        })
        .collect()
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

type Frontend = (
    proverb_core::Program,
    Vec<(String, usize, u32)>,
    Vec<crate::testing::Test>,
    Vec<(usize, Diagnostic)>,
    Vec<(usize, Diagnostic)>,
);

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

/// Report the warnings of a reused front end, by the index of their file,
/// as the run that computed it did.
fn replay_warnings(
    files: &[SourceFile],
    warnings: &[(usize, Diagnostic)],
    options: &Options,
) -> Result<()> {
    for (file, d) in warnings {
        let f = files.get(*file).ok_or_else(Failure::reported)?;
        let source = Source::new(&f.path, &f.text);
        if options.json {
            println!("{}", proverb_syntax::render_json(&source, d));
        } else {
            eprintln!("{}", proverb_syntax::render_text(&source, d));
        }
    }
    if !warnings.is_empty() && !options.json {
        eprintln!("{}", crate::warning_count(warnings.len()));
    }
    if options.deny_warnings && !warnings.is_empty() {
        eprintln!("{}", crate::denied_warnings(warnings.len()));
        return Err(Failure::reported());
    }
    Ok(())
}

fn selected_source_key(
    sources: &[proverb_resolve::PackageSource],
    parsed: &[proverb_syntax::Parsed],
    modules: &[Option<proverb_resolve::organization::ModuleInput>],
) -> [u8; 32] {
    use crate::cache::encode;
    let mut hash = blake3::Hasher::new();
    let mut files = parsed.iter().zip(modules);
    for source in sources {
        encode(
            &mut hash,
            &(&source.name, &source.shown_under, source.files.len()),
        );
        for (path, text) in &source.files {
            let (parsed, module) = files.next().expect("module input has a selected tree");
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
            for item in parsed.tree.root().children() {
                // Keep exact text of each selected declaration. Text outside
                // the projection (including excluded sibling bodies) is irrelevant.
                let text = item.text(text).as_bytes();
                hash.update(&[item.kind() as u8]);
                hash.update(&(text.len() as u64).to_le_bytes());
                hash.update(text);
            }
        }
    }
    *hash.finalize().as_bytes()
}

fn shown_path(under: &str, path: String) -> String {
    if under.is_empty() {
        path
    } else {
        format!("{under}/{path}")
    }
}

fn source_locations(
    sources: &[proverb_resolve::PackageSource],
    parsed: &[proverb_syntax::Parsed],
    origins: Vec<(String, usize, u32)>,
) -> Option<Vec<Location>> {
    if sources.iter().map(|s| s.files.len()).sum::<usize>() != parsed.len() {
        return None;
    }
    origins
        .into_iter()
        .map(|(name, file, declaration)| {
            let tree = &parsed.get(file)?.tree;
            if declaration as usize >= tree.len() {
                return None;
            }
            let span = tree
                .node(declaration)
                .child(proverb_syntax::Kind::Ident)?
                .span();
            Some(Location {
                name,
                file,
                span,
                declaration,
            })
        })
        .collect()
}

impl Metadata {
    pub fn checked<'a>(
        &self,
        program: &'a proverb_core::Program,
        threads: usize,
        timings: &mut Timings,
    ) -> std::result::Result<proverb_erase::Checked<'a>, proverb_erase::Error> {
        if let Some(cache) = &self.cache {
            cache.checked(program, threads, timings)
        } else {
            timings.measure("core-check+erase-prepare", || {
                proverb_erase::Checked::new(program)
            })
        }
    }
    pub fn render(&self, failure: &Failure, options: &Options) {
        if failure.reported {
            return;
        }
        let location = self
            .locations
            .iter()
            .find(|l| failure.message.contains(&format!("{}:", l.name)))
            .or_else(|| {
                (failure.code == 902)
                    .then(|| self.locations.iter().find(|l| l.name == "main"))
                    .flatten()
            });
        if let Some(l) = location {
            let d = Diagnostic::new(
                Code(failure.code),
                &failure.message,
                l.span,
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
