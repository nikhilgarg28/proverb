//! Name resolution: what each name in a package's source refers to.
//!
//! The input is the source of one or more packages. The output says, for
//! every name used, what it names: a declaration of a module, a variant, a
//! module, a local, a standard name; or that it is a member of a type,
//! which only type checking can find. Chapter 16 of the specification is
//! what this implements: modules as directories, four visibilities,
//! imports, and what a signature may mention.
//!
//! Files are parsed in parallel, the tables of declarations are built
//! once, and files are then resolved in parallel against the tables.

pub mod captures;
pub mod codes;
mod comparison_derives;
mod exposure;
mod imports;
pub mod names;
pub mod organization;
pub mod package;
mod resolve;
mod specs;

pub use package::{
    File, FileId, Item, ItemId, ItemKind, Module, ModuleId, PackageId, PackageSource, Vis, World,
    erase_attr, lang_attr,
};
pub use resolve::{Def, Local, LocalKind, Use, to_come};

use proverb_syntax::{Diagnostic, Parsed, Span};
use std::collections::HashSet;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

/// Source nodes for an assumption in its lexically enclosing marked function.
/// These identify source syntax only. Core must still check the proposition
/// and admit the proof at the corresponding point in the checked body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssumptionSite {
    pub expression: u32,
    pub declaration: u32,
    pub marker: u32,
}

/// What resolution found in one file.
#[derive(Default, Clone)]
pub struct FileNames {
    /// Function declaration nodes inside blocks, in source order. Resolution
    /// already visits them; signature collection need not walk bodies again.
    pub local_functions: Vec<u32>,
    pub owned_assumptions: Vec<AssumptionSite>,
    /// Trusted C declarations that still need a supported runtime binding.
    pub trusted_c_imports: Vec<u32>,
    block_traits: Vec<(Span, HashSet<ItemId>)>,
    signature_uses: Vec<exposure::SignatureUse>,
    public_impls: Vec<exposure::Implementation>,
    foreign_methods: Vec<u32>,
    /// each name used, in the order of the text
    pub uses: Vec<Use>,
    /// the file's errors, syntax errors included, in the order of the text
    pub diags: Vec<Diagnostic>,
    /// the names a glob of the module would have supplied, by glob: they
    /// are named in the glob's error
    glob_names: Vec<(usize, String)>,
    /// the module-level import entries the file used, by leaf (U1)
    used_imports: Vec<usize>,
    /// each name found through a module-level import: its token and the
    /// import's leaf (`mod.spec.closed`)
    import_uses: Vec<(u32, usize)>,
    /// the file's block-level trait imports nothing named
    trait_imports: Vec<TraitImport>,
}

/// An import of a trait that no name used (U1): it is used if a method call
/// in its scope goes through the trait, which only type checking knows.
/// Otherwise its warning is reported.
#[derive(Clone)]
pub struct TraitImport {
    pub file: FileId,
    /// the block it is imported in; none for a module-level import, whose
    /// scope is every file of the module
    pub within: Option<Span>,
    pub trait_id: ItemId,
    pub warning: Diagnostic,
}

pub struct Resolved {
    pub world: World,
    /// one per file of `world.files`
    pub files: Vec<FileNames>,
    /// the trait imports no name used, for type checking to judge (U1)
    pub trait_imports: Vec<TraitImport>,
}

/// Run `work(i)` for each `i` below `n` on `threads` threads (0: as many
/// as the machine has) and give the results in order. Later stages share
/// it.
pub fn in_parallel<T: Send>(n: usize, threads: usize, work: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let done: Vec<Mutex<Option<T>>> = (0..n).map(|_| Mutex::new(None)).collect();
    let run = || {
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            if i >= n {
                break;
            }
            *done[i].lock().unwrap_or_else(|p| p.into_inner()) = Some(work(i));
        }
    };
    let threads = match threads {
        0 => std::thread::available_parallelism().map_or(1, |t| t.get()),
        t => t,
    }
    .min(n)
    .max(1);
    std::thread::scope(|scope| {
        for _ in 1..threads {
            scope.spawn(run);
        }
        run();
    });
    done.into_iter()
        .map(|slot| {
            slot.into_inner()
                .unwrap_or_else(|p| p.into_inner())
                .expect("every index was taken")
        })
        .collect()
}

/// Parse every file of the packages, in the order of the sources. A
/// standard crate the compiler was built with is parsed once in a
/// process, and copied after that.
pub fn parse_all(sources: &[PackageSource], threads: usize) -> Vec<Parsed> {
    let texts: Vec<&str> = sources
        .iter()
        .filter(|p| embedded_crate(p, |_| ()).is_none())
        .flat_map(|p| p.files.iter().map(|(_, text)| text.as_str()))
        .collect();
    let mut parsed =
        in_parallel(texts.len(), threads, |i| proverb_syntax::parse(texts[i])).into_iter();
    let mut out = Vec::new();
    for p in sources {
        match embedded_crate(p, |c| c.parsed.clone()) {
            Some(organized) => out.extend(organized),
            None => out.extend(parsed.by_ref().take(p.files.len())),
        }
    }
    out
}

/// What `read` finds of the standard crate the compiler was built with
/// whose files `p` has, organized from its module roots, if it is one.
fn embedded_crate<R>(
    p: &PackageSource,
    read: impl FnOnce(&organization::OrganizedCrate) -> R,
) -> Option<R> {
    let same = |c: &organization::OrganizedCrate| {
        c.source.name == p.name
            && c.source.files.len() == p.files.len()
            && c.source.files.iter().zip(&p.files).all(|(a, b)| a == b)
    };
    if !p.standard {
        return None;
    }
    if p.name == "foundation" {
        return Some(foundation_crate()).filter(|c| same(c)).map(read);
    }
    // a library supplied for a target was taken from `organized_standard`
    let built = standard_variants()
        .lock()
        .expect("no build of the library panics");
    built.iter().map(|(_, c)| c).find(|c| same(c)).map(read)
}

/// Resolve packages whose files `parse_all` has parsed. A standard crate
/// is always loaded from its module roots (`lib.prvb`), whether or not
/// the packages beside it have manifests.
pub fn resolve_parsed(
    sources: Vec<PackageSource>,
    parsed: Vec<Parsed>,
    threads: usize,
) -> Resolved {
    let mut parsed = parsed.into_iter();
    let mut out = (Vec::new(), Vec::new(), Vec::new());
    for source in sources {
        let given: Vec<Parsed> = parsed.by_ref().take(source.files.len()).collect();
        if !source.standard {
            out.2.extend((0..source.files.len()).map(|_| None));
            out.0.push(source);
            out.1.extend(given);
            continue;
        }
        let organized =
            embedded_crate(&source, Clone::clone).unwrap_or_else(|| organize_standard(source));
        out.0.push(organized.source);
        out.1.extend(organized.parsed);
        out.2.extend(organized.modules.into_iter().map(Some));
    }
    let (sources, parsed, organization) = out;
    resolve_world(
        World::with_organizations(sources, parsed, organization),
        threads,
        None,
    )
}

/// A standard crate supplied in place of the shipped one, organized from
/// its module roots. A crate without them cannot be loaded, and loads as
/// its root alone, whose missing file is reported.
fn organize_standard(source: PackageSource) -> organization::OrganizedCrate {
    let PackageSource {
        name,
        mut shown_under,
        mut files,
        ..
    } = source;
    // with_std returns organized display paths, e.g. foundation/lib.prvb.
    // If editing a copy invalidated the embedded cache, recover the package
    // root before loading the same files again. Leave relative inputs alone.
    let root = format!("{name}/lib.prvb");
    if shown_under.is_empty() && files.iter().any(|(path, _)| path == &root) {
        let prefix = format!("{name}/");
        shown_under.clone_from(&name);
        for (path, _) in &mut files {
            if path.starts_with(&prefix) {
                path.drain(..prefix.len());
            }
        }
    }
    organization::read_embedded_standard(&name, shown_under.into(), files, &Default::default())
        .unwrap_or_else(|e| panic!("the standard crate `{name}` has no module roots: {e}"))
}

/// The standard library resolved alone, to start each program from: its
/// modules, files and items keep their ids in every program, since the
/// library is loaded first and resolves the same whatever is beside it.
pub struct StdPrefix {
    resolved: Resolved,
    target: proverb_target::Target,
}

impl StdPrefix {
    /// The shipped library for `target`, resolved from its module roots,
    /// as every package loads it.
    pub fn new(target: proverb_target::Target, threads: usize) -> StdPrefix {
        StdPrefix::organized(target, threads)
    }

    /// The shipped library for `target`, resolved from its module roots
    /// (`organized_standard`).
    pub fn organized(target: proverb_target::Target, threads: usize) -> StdPrefix {
        let foundation = organized_foundation();
        let standard = organized_standard(target);
        let resolved = resolve_organized(
            vec![foundation.source, standard.source],
            foundation
                .parsed
                .into_iter()
                .chain(standard.parsed)
                .collect(),
            foundation
                .modules
                .into_iter()
                .chain(standard.modules)
                .map(Some)
                .collect(),
            Vec::new(),
            threads,
        );
        StdPrefix::alone(resolved, target)
    }

    fn alone(mut resolved: Resolved, target: proverb_target::Target) -> StdPrefix {
        // what is reported of the library only when it is alone: its
        // unused imports (U1), which are not reported beside a program
        for f in &mut resolved.files {
            f.diags.retain(|d| !d.code.is_warning());
        }
        StdPrefix { resolved, target }
    }

    pub fn resolved(&self) -> &Resolved {
        &self.resolved
    }

    /// The target the library was configured for.
    pub fn target(&self) -> proverb_target::Target {
        self.target
    }
}

/// Resolve packages, none of them the standard library, after `std`: the
/// same as resolving them with it, without resolving it again.
pub fn resolve_beside(
    std: &StdPrefix,
    sources: Vec<PackageSource>,
    parsed: Vec<Parsed>,
    threads: usize,
) -> Resolved {
    assert!(
        sources.iter().all(|s| !s.standard),
        "the library is the prefix"
    );
    let mut world = std.resolved.world.clone();
    world.extend(sources, parsed, Vec::new());
    resolve_world(world, threads, Some(&std.resolved))
}

/// `resolve_organized` for packages, none of them the standard library,
/// after `std` (`StdPrefix::organized`): `edges` has an entry for each of
/// `sources`.
pub fn resolve_organized_beside(
    std: &StdPrefix,
    sources: Vec<PackageSource>,
    parsed: Vec<Parsed>,
    organization: Vec<Option<organization::ModuleInput>>,
    edges: Vec<CrateEdges>,
    threads: usize,
) -> Resolved {
    assert!(
        sources.iter().all(|s| !s.standard),
        "the library is the prefix"
    );
    let mut world = std.resolved.world.clone();
    world.extend(sources, parsed, organization);
    world.set_crate_edges(edges);
    resolve_world(world, threads, Some(&std.resolved))
}

/// Direct manifest aliases of a crate. The Boolean carries public exposure
/// authorization for this edge, independently of source visibility.
#[derive(Default, Clone)]
pub struct CrateEdges {
    pub library: bool,
    pub aliases: std::collections::BTreeMap<String, (PackageId, bool)>,
}

/// Resolve module-indexed sources whose configuration was already selected.
pub fn resolve_organized(
    sources: Vec<PackageSource>,
    parsed: Vec<Parsed>,
    organization: Vec<Option<organization::ModuleInput>>,
    edges: Vec<CrateEdges>,
    threads: usize,
) -> Resolved {
    let mut world = World::with_organizations(sources, parsed, organization);
    world.set_crate_edges(edges);
    resolve_world(world, threads, None)
}

fn resolve_world(mut world: World, threads: usize, prefix: Option<&Resolved>) -> Resolved {
    // what the prefix's files and modules already have
    let (done_files, done_modules) =
        prefix.map_or((0, 0), |p| (p.world.files.len(), p.world.modules.len()));
    comparison_derives::expand(&mut world, done_files);
    let import_files = if world.organized_modules.is_empty() {
        Vec::new()
    } else {
        let (imports, files) = imports::ImportIndex::build(&world);
        world.imports = imports;
        files
    };
    let across = resolve::across_files(&world, done_modules);
    let mut files: Vec<FileNames> = in_parallel(world.files.len(), threads, |i| match prefix {
        Some(p) if i < done_files => p.files[i].clone(),
        _ => resolve::file(&world, FileId(i as u32)),
    });
    // the prefix's files have their imports already
    for (output, imports) in files.iter_mut().zip(import_files).skip(done_files) {
        output.uses.extend(imports.uses);
        output.uses.sort_by_key(|use_| use_.at);
        output.diags.extend(imports.diags);
    }
    for (file, d) in across {
        files[file.0 as usize].diags.push(d);
    }
    // each glob is one error, offering the named import of what its
    // module uses from there (`mod.use.glob`)
    for (i, glob) in world.imports.globs.iter().enumerate() {
        let mut used: Vec<String> = Vec::new();
        for &f in &world.module(glob.module).files {
            for (g, name) in &files[f.0 as usize].glob_names {
                if *g == i && !used.contains(name) {
                    used.push(name.clone());
                }
            }
        }
        let used: Vec<&str> = used.iter().map(String::as_str).collect();
        let d = glob.error(&used);
        files[glob.file.0 as usize].diags.push(d);
    }
    exposure::report(&world, &mut files);
    specs::report(&world, &mut files);
    // U1: each module-level entry that nothing used, read or named
    let mut used = std::mem::take(&mut world.imports.read);
    for f in &files {
        for &origin in &f.used_imports {
            used[origin] = true;
        }
    }
    let mut trait_imports = Vec::new();
    let notes = std::mem::take(&mut world.imports.notes);
    for (note, used) in notes.into_iter().zip(used) {
        if let Some(note) = note.filter(|n| !used && !world.beside_std(n.file)) {
            let diags = &mut files[note.file.0 as usize].diags;
            note.report(&world, None, diags, &mut trait_imports);
        }
    }
    for f in &mut files {
        trait_imports.append(&mut f.trait_imports);
    }
    for (names, file) in files.iter_mut().zip(&world.files).skip(done_files) {
        names.diags.extend(file.parsed.diags.iter().cloned());
        names.diags.sort_by_key(|d| d.primary.span.start);
    }
    if let Some(p) = prefix {
        trait_imports.splice(0..0, p.trait_imports.iter().cloned());
    }
    Resolved {
        world,
        files,
        trait_imports,
    }
}

/// The foundation crate (RFC 0082), organized from its module roots.
pub fn organized_foundation() -> organization::OrganizedCrate {
    foundation_crate().clone()
}

fn foundation_crate() -> &'static organization::OrganizedCrate {
    static CRATE: std::sync::OnceLock<organization::OrganizedCrate> = std::sync::OnceLock::new();
    CRATE.get_or_init(|| {
        let files = proverb_std::FOUNDATION_FILES
            .iter()
            .map(|(path, text)| (path.to_string(), text.to_string()))
            .collect();
        organization::read_embedded_standard(
            "foundation",
            "foundation".into(),
            files,
            &Default::default(),
        )
        .expect("the compiler embeds a complete foundation module tree")
    })
}

/// The standard library the compiler was built with, specialized for
/// `target` and organized from its module roots; built once per target in
/// a process.
pub fn organized_standard(target: proverb_target::Target) -> organization::OrganizedCrate {
    let mut built = standard_variants()
        .lock()
        .expect("no build of the library panics");
    if let Some((_, c)) = built.iter().find(|(t, _)| *t == target) {
        return c.clone();
    }
    let mut files: Vec<_> = proverb_std::FILES
        .iter()
        .map(|(path, text)| (path.to_string(), text.to_string()))
        .collect();
    proverb_std::specialize(&mut files, target);
    let organized =
        organization::read_embedded_standard("std", "std".into(), files, &Default::default())
            .expect("the compiler embeds a complete standard module tree");
    built.push((target, organized.clone()));
    organized
}

/// The specializations of the shipped library built so far, by target.
fn standard_variants()
-> &'static std::sync::Mutex<Vec<(proverb_target::Target, organization::OrganizedCrate)>> {
    static BUILT: std::sync::Mutex<Vec<(proverb_target::Target, organization::OrganizedCrate)>> =
        std::sync::Mutex::new(Vec::new());
    &BUILT
}

/// The standard library read from the source directory `directory`, in
/// place of the one the compiler was built with, specialized for `target`.
pub fn organized_standard_at(
    directory: &std::path::Path,
    target: proverb_target::Target,
) -> std::io::Result<organization::OrganizedCrate> {
    fn walk(
        root: &std::path::Path,
        directory: &std::path::Path,
        files: &mut Vec<(String, String)>,
    ) -> std::io::Result<()> {
        for entry in std::fs::read_dir(directory)? {
            let path = entry?.path();
            if path.is_dir() {
                walk(root, &path, files)?;
            } else if path.extension().is_some_and(|e| e == "prvb") {
                let relative = path.strip_prefix(root).expect("walked under the root");
                let relative = relative
                    .components()
                    .map(|part| part.as_os_str().to_string_lossy())
                    .collect::<Vec<_>>()
                    .join("/");
                files.push((relative, std::fs::read_to_string(&path)?));
            }
        }
        Ok(())
    }
    let directory = directory.canonicalize()?;
    let mut files = Vec::new();
    walk(&directory, &directory, &mut files)?;
    files.sort();
    proverb_std::specialize(&mut files, target);
    organization::read_embedded_standard("std", directory, files, &Default::default())
}

/// The standard library the compiler was built with (`mod.std`), for the
/// host: the files its module roots reach, in the order they are loaded.
pub fn standard() -> PackageSource {
    organized_standard(proverb_target::Target::host()).source
}

/// The foundation crate the compiler was built with (RFC 0082): the files
/// its module roots reach, in the order they are loaded.
pub fn foundation() -> PackageSource {
    organized_foundation().source
}

/// Packages, with the standard library after them unless one of them is
/// it: every package is resolved against `std`.
pub fn with_std(sources: Vec<PackageSource>) -> Vec<PackageSource> {
    // A caller may already have selected another target's standard sources.
    // Resolution supplies a missing library; it must not retarget one.
    if sources.iter().any(|s| s.standard) {
        with_foundation(sources)
    } else {
        with_std_for_target(sources, proverb_target::Target::host())
    }
}

/// Packages with `foundation`, the crate below `std` (RFC 0082), added
/// when missing and ordered first: `foundation`, then `std`, then the rest.
fn with_foundation(mut sources: Vec<PackageSource>) -> Vec<PackageSource> {
    if !sources.iter().any(|s| s.standard && s.name == "foundation") {
        sources.insert(0, foundation());
    }
    sources.sort_by_key(|s| (!s.standard, s.name != "foundation"));
    sources
}

pub fn with_std_for_target(
    mut sources: Vec<PackageSource>,
    target: proverb_target::Target,
) -> Vec<PackageSource> {
    // The standard library first: its packages, modules, files and items
    // then have the same ids in every program, whatever is loaded beside
    // it, so what is found of it can be reused.
    let given = sources.iter().any(|s| s.standard && s.name != "foundation");
    if !given {
        sources.insert(0, organized_standard(target).source);
    }
    let mut sources = with_foundation(sources);
    if given {
        for p in sources
            .iter_mut()
            .filter(|p| p.standard && p.name != "foundation")
        {
            proverb_std::specialize(&mut p.files, target);
        }
    }
    sources
}

/// Parse and resolve packages, with the standard library, on every thread
/// the machine has.
pub fn resolve(sources: Vec<PackageSource>) -> Resolved {
    let sources = with_std(sources);
    let parsed = parse_all(&sources, 0);
    resolve_parsed(sources, parsed, 0)
}

impl Resolved {
    /// Explicit trait imports that can affect method lookup inside
    /// `within`. Module imports have no local span.
    pub fn trait_imports(
        &self,
        file: FileId,
        within: Span,
        mut visit: impl FnMut(Option<Span>, &HashSet<ItemId>),
    ) {
        let module = self.world.file(file).module;
        if let Some(traits) = self.world.imports.method_traits.get(&module) {
            visit(None, traits);
        }
        for (block, traits) in &self.files[file.0 as usize].block_traits {
            if block.start <= within.end && within.start <= block.end {
                visit(Some(*block), traits);
            }
        }
    }

    /// The traits a module's own imports bring into scope for methods.
    pub fn module_traits(&self, module: ModuleId) -> Option<&HashSet<ItemId>> {
        self.world.imports.method_traits.get(&module)
    }

    /// Whether `at` is in a spec outside every function body, where
    /// nothing may resolve to what an implementation declares or imports
    /// (`mod.spec.closed`, RFC 0051).
    pub fn in_spec_signature(&self, file: FileId, at: Span) -> bool {
        specs::in_spec_signature(&self.world, file, at)
    }

    /// Whether a member a trait supplies is out of reach of a spec of the
    /// module: the trait is `"declared"` inside an implementation, or
    /// `"imported"` only by imports written inside one (`mod.spec.closed`).
    pub fn implementation_trait(&self, module: ModuleId, trait_id: ItemId) -> Option<&'static str> {
        specs::implementation_trait(&self.world, module, trait_id)
    }

    /// `mod.spec.private` for the `impl` blocks written inside an
    /// implementation and declared by no spec, each given with whether its
    /// implementing type, as type checking reads it, has as its outermost
    /// constructor a type declared inside an implementation.
    pub fn private_impls(&self, blocks: &[(FileId, u32, bool)]) -> Vec<(FileId, Diagnostic)> {
        specs::private_impls(&self.world, &self.files, blocks)
    }

    /// The outermost modules whose spec has an open item and that have no
    /// implementation (`mod.spec.complete`): where each is declared, and its
    /// name. A crate that has one is not built, tested or run.
    pub fn incomplete_modules(&self) -> Vec<(FileId, Span, String)> {
        specs::incomplete_modules(&self.world)
    }

    /// Whether a file is written inside an implementation (`mod.spec`).
    pub fn inside_implementation(&self, file: FileId) -> bool {
        specs::inside_implementation(&self.world, file)
    }

    /// For a field of an open struct of a spec: whether the spec lists it.
    /// `None` for any other struct (`mod.spec.fields`).
    pub fn listed_in_spec(&self, item: ItemId, field: &str) -> Option<bool> {
        let &(file, node) = self.world.spec_declarations.get(&item)?;
        let f = self.world.file(file);
        Some(
            package::fields_of(f.parsed.tree.node(node), &f.text)
                .iter()
                .any(|(name, _)| *name == field),
        )
    }

    pub fn trait_in_scope(&self, file: FileId, at: Span, trait_id: ItemId) -> bool {
        let world = &self.world;
        let module = world.file(file).module;
        !world.organized_modules.contains_key(&module)
            || world.item(trait_id).module == module
            || world
                .prelude
                .values()
                .any(|def| *def == Def::Item(trait_id))
            || world
                .imports
                .method_traits
                .get(&module)
                .is_some_and(|ids| ids.contains(&trait_id))
            || self.files[file.0 as usize]
                .block_traits
                .iter()
                .any(|(block, traits)| {
                    block.start <= at.start && at.end <= block.end && traits.contains(&trait_id)
                })
    }

    /// Every error, as text, in the order of the files.
    pub fn render(&self) -> String {
        let mut out = String::new();
        for (names, file) in self.files.iter().zip(&self.world.files) {
            let source = file.source();
            for d in &names.diags {
                out.push_str(&proverb_syntax::render_text(&source, d));
                out.push('\n');
            }
        }
        out
    }

    /// The errors: diagnostics that reject the program.
    pub fn errors(&self) -> usize {
        self.files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| !d.is_warning())
            .count()
    }

    /// The warnings, which reject nothing.
    pub fn warnings(&self) -> usize {
        self.files
            .iter()
            .flat_map(|f| &f.diags)
            .filter(|d| d.is_warning())
            .count()
    }

    /// Every use and what it names, one to a line: for tests and for
    /// `proverb resolve --names`.
    pub fn dump(&self) -> String {
        let mut out = String::new();
        for (i, (names, file)) in self.files.iter().zip(&self.world.files).enumerate() {
            if self.world.beside_std(FileId(i as u32)) {
                continue;
            }
            let source = file.source();
            out.push_str(&format!("{}:\n", file.path));
            for u in &names.uses {
                let tok = file.parsed.tree.node(u.at);
                let (line, col) = source.line_col(tok.span().start);
                out.push_str(&format!(
                    "  {line}:{col} {} = {}\n",
                    tok.text(&file.text),
                    self.describe(file, u.def)
                ));
            }
        }
        out
    }

    fn describe(&self, file: &File, def: Def) -> String {
        match def {
            Def::Item(id) => {
                let item = self.world.item(id);
                format!(
                    "{} {}::{}",
                    item.kind.noun(),
                    self.world.module(item.module).shown(),
                    item.name
                )
            }
            Def::Variant(id, i) => {
                let item = self.world.item(id);
                format!(
                    "variant {}::{}::{}",
                    self.world.module(item.module).shown(),
                    item.name,
                    item.variants[i as usize].0
                )
            }
            Def::Module(m) => format!("module {}", self.world.module(m).shown()),
            Def::Local(l) => {
                let source = file.source();
                let (line, col) = source.line_col(file.parsed.tree.node(l.decl).span().start);
                format!("{} at {line}:{col}", l.kind.noun())
            }
            Def::Builtin(i) => {
                let (name, module, _) = names::BUILTIN[i as usize];
                format!("built-in std::{module}::{name}")
            }
            Def::SelfType => "the type `Self`".to_string(),
            Def::Planned(i) => {
                let (name, module, _) = names::PLANNED[i as usize];
                format!("planned std::{module}::{name}")
            }
            Def::Member => "a member, for type checking to find".to_string(),
            Def::Unresolved => "?".to_string(),
        }
    }
}
