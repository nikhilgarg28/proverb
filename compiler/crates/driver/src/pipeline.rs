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
pub struct Location {
    pub name: String,
    pub file: usize,
    pub span: Span,
    declaration: u32,
}
pub struct Loaded {
    pub module_ids: Vec<[u8; 32]>,
    pub program: proverb_core::Program,
    pub files: Vec<SourceFile>,
    pub locations: Vec<Location>,
    pub tests: Vec<crate::testing::Test>,
    pub inputs: Vec<PathBuf>,
    pub cache: Option<crate::cache::TargetCache>,
    pub frontend_key: Option<[u8; 32]>,
}
impl Loaded {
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
fn source_entry(
    resolved: &proverb_resolve::Resolved,
    checked: &proverb_types::Checked,
    options: &Options,
) -> Result<()> {
    if !options.needs_entry() {
        return Ok(());
    }
    use proverb_syntax::Kind as K;
    let root = resolved.world.packages[0].root;
    let main = resolved.world.items.iter().enumerate().find(|(_, i)| {
        i.module == root && i.name == "main" && i.kind == proverb_resolve::ItemKind::Fn
    });
    let Some((id, item)) = main else {
        return Ok(());
    }; // Core entry selection diagnoses absence.
    let Some(&id) = checked
        .sigs
        .fn_of_item
        .get(&proverb_resolve::ItemId(id as u32))
    else {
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
                } else if k == K::Needs && c.children().any(|n| n.kind() == K::ContractItem) {
                    Some((
                        c.span(),
                        "executable main must have no logical requirements",
                    ))
                } else {
                    None
                }
            })
        })
    };
    if let Some((span, message)) = error {
        let d = Diagnostic::new(Code(902),message,span,"the host calls this function without arguments or logical obligations")
            .help("Use an ordinary main with an empty interface; acquire resources and establish facts inside its checked body.");
        report_source(resolved, item.file.0 as usize, &d, options.json);
        return Err(Failure::reported());
    }
    Ok(())
}
#[derive(Clone, Copy)]
pub struct PackageInput<'a> {
    pub resolution: &'a crate::manifest::Resolution,
    pub graph: &'a crate::package_graph::PackageGraph,
    pub root: usize,
}

struct ManifestSources {
    module_ids: Vec<[u8; 32]>,
    sources: Vec<proverb_resolve::PackageSource>,
    parsed: Vec<proverb_syntax::Parsed>,
    organization: Vec<Option<proverb_resolve::organization::ModuleInput>>,
    inputs: Vec<PathBuf>,
    report_wrappers: crate::testing::ReportWrappers,
}

// Routes use the shortest dependency alias path, with lexical tie breaking.
// Graph-local indices and absolute checkout directories stay out of native objects.
fn crate_routes(graph: &crate::package_graph::Reachable<'_>) -> Vec<[u8; 32]> {
    let mut routes = vec![None; graph.units.len()];
    let root = graph.units[0];
    let mut hash = blake3::Hasher::new_derive_key("Proverb artifact crate v1");
    crate::cache::encode(&mut hash, &(&root.name, &root.root, root.library));
    routes[0] = Some(*hash.finalize().as_bytes());
    let mut queue = std::collections::VecDeque::from([0]);
    while let Some(parent) = queue.pop_front() {
        for (alias, (target, _)) in &graph.edges[parent].aliases {
            let id = target.0 as usize;
            if routes[id].is_none() {
                let mut hash = blake3::Hasher::new_derive_key("Proverb dependency route v1");
                hash.update(&routes[parent].unwrap());
                hash.update(alias.as_bytes());
                routes[id] = Some(*hash.finalize().as_bytes());
                queue.push_back(id);
            }
        }
    }
    routes
        .into_iter()
        .map(|r| r.expect("reachable crate"))
        .collect()
}

fn module_identity(route: &[u8; 32], path: &[String]) -> [u8; 32] {
    let mut hash = blake3::Hasher::new_derive_key("Proverb native module v1");
    hash.update(route);
    crate::cache::encode(&mut hash, &path);
    *hash.finalize().as_bytes()
}

fn read_manifest_sources(
    use_cache: bool,
    options: &Options,
    package: &PackageInput<'_>,
    graph: &crate::package_graph::Reachable<'_>,
    timings: &mut Timings,
    protected: &mut Vec<PathBuf>,
) -> Result<ManifestSources> {
    let routes = crate_routes(graph);
    let mut module_ids = Vec::new();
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
                proverb_resolve::organization::read_crate_with_parser(
                    dir,
                    &selected.root,
                    &selected.name,
                    &selected.configuration,
                    |_, text| {
                        if !use_cache {
                            return proverb_syntax::parse_module(text);
                        }
                        let (parsed, hit) =
                            crate::cache::parse(&package.resolution.cache_root, text);
                        parse_reused += usize::from(hit);
                        parse_recomputed += usize::from(!hit);
                        parsed
                    },
                )
            })
            .map_err(|e| Failure::io(&dir.join(&selected.root), e))?;
        trusted.push(crate::dependency_trust::Declaration::first(&crate_input));
        if index == 0 && options.test_build {
            report_wrappers = crate::testing::add_report_wrappers(&mut crate_input)?;
        }
        if index != 0 {
            // Keep named core items and their native symbols stable when an
            // unrelated dependency changes the traversal order.
            crate_input.source.name = format!(
                "{}#{}",
                crate_input.source.name,
                blake3::Hash::from(routes[index])
            );
        }
        inputs.extend(
            crate_input
                .modules
                .iter()
                .map(|module| module.physical_path.clone()),
        );
        inputs.extend(selected.workspace_manifest.iter().cloned());
        inputs.push(selected.manifest.clone());
        module_ids.extend(
            crate_input
                .modules
                .iter()
                .map(|m| module_identity(&routes[index], &m.logical_path)),
        );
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
        module_ids,
        sources,
        parsed,
        organization,
        inputs,
        report_wrappers,
    })
}

fn add_manifest_std(
    options: &Options,
    sources: &mut Vec<proverb_resolve::PackageSource>,
    parsed: &mut Vec<proverb_syntax::Parsed>,
    organization: &mut Vec<Option<proverb_resolve::organization::ModuleInput>>,
) {
    let standard = proverb_resolve::organized_standard(options.target);
    organization.extend(standard.modules.into_iter().map(Some));
    parsed.extend(standard.parsed);
    sources.push(standard.source);
}

pub fn resolve_manifest(
    options: &Options,
    package: PackageInput<'_>,
) -> Result<proverb_resolve::Resolved> {
    check_manifest_std(options)?;
    let graph = package.graph.reachable(package.root);
    let ManifestSources {
        mut sources,
        mut parsed,
        mut organization,
        ..
    } = read_manifest_sources(
        true,
        options,
        &package,
        &graph,
        &mut Timings::new(),
        &mut Vec::new(),
    )?;
    add_manifest_std(options, &mut sources, &mut parsed, &mut organization);
    Ok(proverb_resolve::resolve_organized(
        sources,
        parsed,
        organization,
        graph.edges,
        options.threads,
    ))
}

fn check_manifest_std(options: &Options) -> Result<()> {
    if options.standard.is_some() {
        return Err(Failure::new(
            903,
            "--std is not supported in manifest builds",
            "Use the compiler's standard library or select loose source inputs.",
        ));
    }
    Ok(())
}

pub fn load(
    options: &Options,
    timings: &mut Timings,
    protected: &mut Vec<PathBuf>,
    package: Option<PackageInput<'_>>,
) -> Result<Loaded> {
    let warm = load_impl(options, timings, protected, package, true, None)?;
    if options.verify_incremental && package.is_some() {
        timings.measure("verify-incremental-frontend", || -> Result<()> {
            let oracle = warm.cache.as_ref().map(crate::cache::VerifySource::new);
            let cold = load_impl(
                options,
                &mut Timings::new(),
                &mut Vec::new(),
                package,
                false,
                oracle
                    .as_ref()
                    .map(|c| c as &dyn proverb_types::replay::SourceCache),
            )?;
            if let Some((stage, module, slot)) = oracle.and_then(|c| c.mismatch()) {
                return Err(Failure::new(
                    903,
                    format!("fresh {stage} disagrees with cached module {module}, item {slot}"),
                    "Preserve the cache and report the edit sequence.",
                ));
            }
            if serde_json::to_vec(&warm.program).expect("serialize warm core")
                != serde_json::to_vec(&cold.program).expect("serialize cold core")
            {
                return Err(Failure::new(
                    903,
                    "incremental and fresh core disagree",
                    "Preserve the cache and report the edit sequence.",
                ));
            }
            Ok(())
        })?;
    }
    Ok(warm)
}

fn load_impl(
    options: &Options,
    timings: &mut Timings,
    protected: &mut Vec<PathBuf>,
    package: Option<PackageInput<'_>>,
    use_cache: bool,
    oracle: Option<&dyn proverb_types::replay::SourceCache>,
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
            module_ids: vec![],
            program,
            files: vec![],
            locations: vec![],
            tests: vec![],
            inputs: vec![path.clone()],
            cache: None,
            frontend_key: None,
        });
    }
    let mut report_wrappers = Vec::new();
    let mut cache = None;
    let mut frontend_key = None;
    let mut module_ids = Vec::new();
    let (resolved, inputs) = if let Some(package) = package {
        check_manifest_std(options)?;
        let graph = package.graph.reachable(package.root);
        cache = if use_cache {
            timings.measure("cache-context", || {
                crate::cache::TargetCache::new(
                    package.resolution,
                    &graph.units,
                    &graph.edges,
                    options,
                )
            })
        } else {
            None
        };
        let ManifestSources {
            module_ids: user_module_ids,
            mut sources,
            mut parsed,
            mut organization,
            inputs,
            report_wrappers: wrappers,
        } = read_manifest_sources(use_cache, options, &package, &graph, timings, protected)?;
        report_wrappers = wrappers;
        if cache.is_some() && !options.types && parsed.iter().all(|p| p.diags.is_empty()) {
            frontend_key = Some(timings.measure("selected-source-key", || {
                selected_source_key(&sources, &parsed, &organization)
            }));
        }
        module_ids = user_module_ids;
        let first_std = organization.len();
        add_manifest_std(options, &mut sources, &mut parsed, &mut organization);
        let std_route = blake3::hash(b"Proverb standard library");
        module_ids.extend(
            organization[first_std..]
                .iter()
                .flatten()
                .map(|m| module_identity(std_route.as_bytes(), &m.logical_path)),
        );
        if let (Some(key), Some(target_cache)) = (frontend_key, &cache) {
            let remembered: Option<Frontend> = timings.lookup("frontend-cache-read", || {
                target_cache.read_keyed("frontend.json", key)
            });
            if let Some((program, locations, tests)) = remembered
                && let Some(locations) = source_locations(&sources, &parsed, locations)
            {
                let files = sources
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
                return Ok(Loaded {
                    module_ids,
                    program,
                    files,
                    locations,
                    tests,
                    inputs,
                    cache,
                    frontend_key,
                });
            }
            timings.reuse("frontend", 0, 1);
        }
        let resolved = timings.measure("resolve", || {
            proverb_resolve::resolve_organized(
                sources,
                parsed,
                organization,
                graph.edges,
                options.threads,
            )
        });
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
            }
            Ok(proverb_resolve::with_std_for_target(
                sources,
                options.target,
            ))
        })?;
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
        let resolved = timings.measure("resolve", || {
            proverb_resolve::resolve_parsed(sources, parsed, options.threads)
        });
        (resolved, inputs)
    };
    for (i, f) in resolved.files.iter().enumerate() {
        for d in &f.diags {
            if let Some(failure) =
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
    let source_cache = oracle.or_else(|| {
        cache
            .as_ref()
            .filter(|_| frontend_key.is_some())
            .map(|c| c as &dyn proverb_types::replay::SourceCache)
    });
    let checked = if let Some(cache) = source_cache {
        let (checked, reuse) = timings.measure("typecheck", || {
            proverb_types::check_with_cache(&resolved, options.threads, options.target, cache)
        });
        timings.source_reuse("module-signatures", &reuse.signatures);
        timings.source_reuse("typed-body", &reuse.bodies);
        checked
    } else {
        timings.measure("typecheck", || {
            proverb_types::check_for_target(&resolved, options.threads, true, options.target)
        })
    };
    if options.types {
        print!("{}", checked.dump(&resolved));
    }
    for (i, f) in checked.files.iter().enumerate() {
        for d in &f.diags {
            if let Some(failure) =
                crate::testing::wrapper_failure(&report_wrappers, &resolved, i, d)
            {
                return Err(failure);
            }
            report_source(&resolved, i, d, options.json);
        }
    }
    if checked.errors() > 0 {
        return Err(Failure::reported());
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
    let elaborated = if let Some(cache) = source_cache {
        let (elaborated, reuse) = timings.measure("elaborate", || {
            proverb_elab::elaborate_with_cache(&resolved, &checked, options.threads, cache)
        });
        timings.source_reuse("lowered-body", &reuse.bodies);
        timings.source_reuse("source-proofs", &reuse.proofs);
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
        let mut memo = cache.as_ref().map(|cache| {
            timings.measure("source-receipt-read", || {
                cache.check_memo("source-core-check", frontend_key)
            })
        });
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
            timings.measure("source-receipt-write", || {
                cache.save_check_memo("source-core-check", frontend_key, memo)
            });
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
                &(&elaborated.program, origins, &tests),
            );
        });
    }
    let files = resolved
        .world
        .files
        .into_iter()
        .map(|f| SourceFile {
            path: f.path,
            text: f.text,
            tree: f.parsed.tree,
        })
        .collect();
    Ok(Loaded {
        module_ids,
        program: elaborated.program,
        files,
        locations,
        tests,
        inputs,
        cache,
        frontend_key,
    })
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
    if let Some(tests) = cache.read_keyed("test-discovery", key) {
        timings.reuse("discover-tests", 1, 0);
        return Ok(tests);
    }
    let tests = timings.measure("discover-tests", || {
        crate::testing::discover(resolved, checked, wrappers)
    })?;
    cache.write_keyed("test-discovery", key, &tests);
    timings.reuse("discover-tests", 0, 1);
    Ok(tests)
}

type Frontend = (
    proverb_core::Program,
    Vec<(String, usize, u32)>,
    Vec<crate::testing::Test>,
);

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

impl Loaded {
    pub fn checked<'a>(
        &self,
        program: &'a proverb_core::Program,
        threads: usize,
        verify: bool,
        timings: &mut Timings,
    ) -> std::result::Result<proverb_erase::Checked<'a>, proverb_erase::Error> {
        if let Some(cache) = &self.cache {
            let cached = cache.checked(program, self.frontend_key, threads, timings);
            if verify {
                let fresh = timings.measure("verify-incremental-core", || {
                    proverb_erase::Checked::new(program)
                });
                if cached.as_ref().err() != fresh.as_ref().err() {
                    return Err(proverb_erase::Error {
                        function: None,
                        kind: proverb_erase::ErrorKind::Rejected,
                        message: "incremental and fresh core check disagree".into(),
                    });
                }
            }
            cached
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
