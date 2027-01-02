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
mod image;
mod inputs;
pub use comparison_derives::compares_numbers;
pub use inputs::{CrateInput, Inputs};
mod uses;
pub use uses::Uses;
mod imports;
pub mod macro_code;
mod module_macros;
pub use module_macros::records;
pub mod names;
pub mod organization;
pub mod package;
pub mod positions;
mod resolve;
mod session;
pub use session::{BodyRevision, DeclarationEpoch, Declarations, Displacement, ResolutionSession};
mod source;
mod specs;

pub use package::{
    File, FileId, Item, ItemId, ItemKind, Module, ModuleId, PackageId, PackageSource, Vis, World,
    erase_attr, generic_for_rust, lang_attr, made_for_rust, open_declaration,
};
/// Later stages share it.
pub use proverb_work::map_items as in_parallel;
pub use resolve::{Def, Local, LocalKind, Use, to_come};

use proverb_syntax::hash::FastSet;
use proverb_syntax::{Diagnostic, Parsed, Span};
use std::sync::OnceLock;

/// Source nodes for an assumption in its lexically enclosing marked function.
/// These identify source syntax only. Core must still check the proposition
/// and admit the proof at the corresponding point in the checked body.
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssumptionSite {
    pub expression: u32,
    pub declaration: u32,
    pub marker: u32,
}

/// What resolution found in one file.
#[derive(serde::Serialize, serde::Deserialize, Default, Clone)]
pub struct FileNames {
    /// Function declaration nodes inside blocks, in source order. Resolution
    /// already visits them; signature collection need not walk bodies again.
    pub local_functions: Vec<u32>,
    /// Top-level `derive impl` blocks. Only these can make a trait
    /// universal. Keep node indices so a reader still records each use.
    pub derive_impls: Vec<u32>,
    /// The constants and statics inside blocks, in source order: what a body
    /// says of them is part of the file's signatures, as for functions.
    pub local_constants: Vec<u32>,
    pub owned_assumptions: Vec<AssumptionSite>,
    /// Trusted C declarations that still need a supported runtime binding.
    pub trusted_c_imports: Vec<u32>,
    block_traits: Vec<(Span, FastSet<ItemId>)>,
    signature_uses: Vec<exposure::SignatureUse>,
    public_impls: Vec<exposure::Implementation>,
    foreign_methods: Vec<u32>,
    /// each name used, in the order of the text
    pub uses: Uses,
    /// the file's errors, syntax errors included, in the order of the text
    pub diags: Vec<Diagnostic>,
    /// the names a glob of the module would have supplied, by glob: they
    /// are named in the glob's error
    glob_names: Vec<(usize, String)>,
    /// the module-level import entries the file used (U1): the node that
    /// used each, and its leaf, in no set order
    used_imports: Vec<(u32, usize)>,
    /// each name found through a module-level import: its token and the
    /// import's leaf (`mod.spec.closed`), in no set order
    import_uses: Vec<(u32, usize)>,
    /// the file's block-level trait imports nothing named
    trait_imports: Vec<TraitImport>,
}

/// An import of a trait that no name used (U1): it is used if a method call
/// in its scope goes through the trait, which only type checking knows.
/// Otherwise its warning is reported.
#[derive(serde::Serialize, serde::Deserialize, Clone)]
pub struct TraitImport {
    pub file: FileId,
    /// the block it is imported in; none for a module-level import, whose
    /// scope is every file of the module
    pub within: Option<Span>,
    pub trait_id: ItemId,
    pub warning: Diagnostic,
}

impl FileNames {
    /// The module-level imports that the file used, each by its number and
    /// with the node that used it, in no set order.
    pub fn used_imports(&self) -> &[(u32, usize)] {
        &self.used_imports
    }
}

pub struct Resolved {
    epoch: Option<DeclarationEpoch>,
    revision: Option<BodyRevision>,
    pub world: World,
    /// one per file of `world.files`
    pub files: Vec<FileNames>,
    /// the trait imports no name used, for type checking to judge (U1)
    pub trait_imports: Vec<TraitImport>,
}

impl Resolved {
    /// The warnings about module-level imports of `files` that a build
    /// without some of their declarations has and this one does not have.
    /// `is_left_out` tells of a node whether it is in one of these. `called`
    /// is given traits, each with a module, and returns those of which the
    /// other declarations call a method in that module.
    pub fn imports_unused_without(
        &self,
        files: &[FileId],
        is_left_out: impl Fn(FileId, u32) -> bool,
        called: impl FnOnce(&FastSet<(ModuleId, ItemId)>) -> FastSet<(ModuleId, ItemId)>,
    ) -> Vec<(FileId, Diagnostic)> {
        let imports = &self.world.imports;
        let (mut left_out, mut others) = (FastSet::default(), FastSet::default());
        for &file in files {
            for &(at, leaf) in &self.files[file.0 as usize].used_imports {
                let uses = if is_left_out(file, at) {
                    &mut left_out
                } else {
                    &mut others
                };
                uses.insert(leaf);
            }
        }
        let named = left_out
            .difference(&others)
            .filter(|&&leaf| imports.watched[leaf]);
        let named = named.filter_map(|&leaf| {
            let place = imports.places[leaf];
            let names = self.files.get(place.0.0 as usize)?;
            let (of_trait, warning) = imports::note(&self.world, &names.uses, place)?;
            Some((place.0, of_trait, warning))
        });
        let traits = self
            .trait_imports
            .iter()
            .filter(|import| import.within.is_none());
        let traits =
            traits.map(|import| (import.file, Some(import.trait_id), import.warning.clone()));
        let mut unused: Vec<_> = named.chain(traits).collect();
        unused.retain(|(file, _, warning)| {
            let tree = &self.world.file(*file).parsed.tree;
            let at = warning.primary.span.start;
            let mut items = tree.root().children();
            let item = items.find(|n| (n.span().start..n.span().end).contains(&at));
            files.contains(file) && item.is_some_and(|item| !is_left_out(*file, item.index()))
        });
        let place = |(file, of_trait, _): &(FileId, Option<ItemId>, _)| {
            Some((self.world.file(*file).module, (*of_trait)?))
        };
        let called = called(&unused.iter().filter_map(place).collect());
        unused.retain(|import| place(import).is_none_or(|place| !called.contains(&place)));
        unused.sort_by_key(|(file, _, warning)| (*file, warning.primary.span.start));
        unused
            .into_iter()
            .map(|(file, _, warning)| (file, warning))
            .collect()
    }

    /// Module import leaves retained and resolved in the last import pass.
    pub fn import_work(&self) -> (usize, usize) {
        let imports = &self.world.imports;
        (
            imports.places.len() - imports.resolved_leaves,
            imports.resolved_leaves,
        )
    }
}

/// Parse every file of the packages, in the order of the sources. The
/// standard library the compiler was built with is parsed once in a
/// process, and copied after that.
pub fn parse_all(sources: &[PackageSource], threads: usize) -> Vec<Parsed> {
    let cached = |p: &PackageSource| match &p.layout {
        package::Layout::Embedded(input, _) if input.source.files == p.files => Some(&input.parsed),
        _ => None,
    };
    let texts: Vec<_> = sources
        .iter()
        .filter(|p| cached(p).is_none())
        .flat_map(|p| {
            let target = match &p.layout {
                package::Layout::Embedded(_, target) => Some(*target),
                _ => None,
            };
            p.files.iter().map(move |(_, text)| (text, target))
        })
        .collect();
    let mut parsed = in_parallel(texts.len(), threads, |i| {
        let (text, target) = texts[i];
        if let Some(target) = target {
            // Reparse an edited embedded library with its original
            // configuration. Otherwise every target variant is visible.
            let cfg = organization::library_configuration(false, target);
            proverb_syntax::configuration::select(
                proverb_syntax::parse_direct_captures(text),
                text,
                &cfg,
            )
        } else {
            proverb_syntax::parse(text)
        }
    })
    .into_iter();
    let mut out = Vec::new();
    for p in sources {
        if let Some(trees) = cached(p) {
            out.extend(trees.iter().cloned());
        } else {
            out.extend(parsed.by_ref().take(p.files.len()));
        }
    }
    out
}

/// Resolve packages whose files `parse_all` has parsed.
pub fn resolve_parsed(
    sources: Vec<PackageSource>,
    parsed: Vec<Parsed>,
    threads: usize,
) -> Resolved {
    resolve_world(World::new(sources, parsed), threads, None, None)
}

/// The standard library resolved alone, to start each program from: its
/// modules, files and items keep their ids in every program, since the
/// library is loaded first and resolves the same whatever is beside it.
pub struct StdPrefix {
    identity: std::sync::Arc<()>,
    resolved: Resolved,
    target: proverb_target::Target,
}

impl StdPrefix {
    pub fn new(target: proverb_target::Target, threads: usize) -> StdPrefix {
        Self::organized(target, threads)
    }

    pub fn organized(target: proverb_target::Target, threads: usize) -> StdPrefix {
        let foundation = organized_foundation_for(target);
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

    /// Resolve a host library with replacement sources, e.g. to exercise
    /// a library change and its clients without changing the embedded std.
    pub fn from_library_sources(foundation: PackageSource, standard: PackageSource) -> StdPrefix {
        assert!(foundation.standard && foundation.name == "foundation");
        assert!(standard.standard && standard.name == "std");
        Self::alone(
            resolve(vec![foundation, standard]),
            proverb_target::Target::host(),
        )
    }

    fn alone(mut resolved: Resolved, target: proverb_target::Target) -> StdPrefix {
        // what is reported of the library only when it is alone: its
        // unused imports (U1), which are not reported beside a program
        for f in &mut resolved.files {
            f.diags.retain(|d| !d.code.is_warning());
        }
        // nor its files' imports of a trait no name used, which type
        // checking would report
        resolved.trait_imports.retain(|t| t.within.is_some());
        StdPrefix {
            identity: std::sync::Arc::new(()),
            resolved,
            target,
        }
    }

    /// Resolved token uses in the checked image and rows materialized
    /// so far, including demand from client resolutions sharing the prefix.
    pub fn use_image_work(&self) -> (usize, usize) {
        self.resolved
            .files
            .iter()
            .map(|f| f.uses.image_work())
            .fold((0, 0), |(n, m), (rows, read)| (n + rows, m + read))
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
    resolve_world(world, threads, Some(&std.resolved), None)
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
    resolve_after(std, sources, parsed, organization, edges, threads, None)
}

/// `resolve_organized_beside`, with each item numbered as `last` numbers it.
fn resolve_after(
    std: &StdPrefix,
    sources: Vec<PackageSource>,
    parsed: Vec<Parsed>,
    organization: Vec<Option<organization::ModuleInput>>,
    edges: Vec<CrateEdges>,
    threads: usize,
    last: Option<&World>,
) -> Resolved {
    assert!(
        sources.iter().all(|s| !s.standard),
        "the library is the prefix"
    );
    let mut world = std.resolved.world.clone();
    world.extend(sources, parsed, organization);
    world.set_crate_edges(edges);
    resolve_world(world, threads, Some(&std.resolved), last)
}

/// Direct manifest aliases of a crate. The Boolean carries public exposure
/// authorization for this edge, independently of source visibility.
#[derive(serde::Serialize, serde::Deserialize, Default, Clone, PartialEq, Eq)]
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
    resolve_world(world, threads, None, None)
}

fn resolve_world(
    world: World,
    threads: usize,
    prefix: Option<&Resolved>,
    last: Option<&World>,
) -> Resolved {
    resolve_using(world, threads, prefix, last, None)
}

fn resolve_using(
    mut world: World,
    threads: usize,
    prefix: Option<&Resolved>,
    last: Option<&World>,
    evaluator: Option<&mut dyn records::Evaluator>,
) -> Resolved {
    // what the prefix's files and modules already have
    let (done_files, done_modules) =
        prefix.map_or((0, 0), |p| (p.world.files.len(), p.world.modules.len()));
    // An organized derive can name an imported trait (including an alias).
    // Resolve the written imports before expansion. The final index below
    // includes the aliases introduced by the derived implementations.
    // Each index extends the one the prefix resolved.
    let previous = std::mem::take(&mut world.imports);
    if !world.organized_modules.is_empty()
        && (world.module_macros
            || world.files[done_files..]
                .iter()
                .any(|f| f.text.contains("derive")))
    {
        world.imports = previous.clone().extend(&world, done_files).0;
    }
    comparison_derives::expand(&mut world, done_files);
    let installing = evaluator.is_some();
    let generated = module_macros::expand(&mut world, done_files, evaluator);
    if installing {
        // The typed pass replays only producers that supplied an actual
        // implementation. Ordinary header-only outputs are complete.
        world.record_inputs.clear();
        for i in done_files..world.files.len() {
            for output in world.attached_implementations(FileId(i as u32)).to_vec() {
                let item = world.item(output.request.entry);
                let key = (item.file, item.node);
                world.record_inputs.insert(key);
            }
        }
    }
    if let Some(last) = last {
        world.number_as(last, prefix.map_or(0, |p| p.world.items.len()));
    }
    world.imports = Default::default();
    let done_leaves = previous.places.len();
    let (import_files, notes) = if world.organized_modules.is_empty() {
        world.imports = previous;
        Default::default()
    } else {
        let (imports, files, notes) = previous.extend(&world, done_files);
        world.imports = imports;
        (files, notes)
    };
    let across = resolve::across_files(&world, done_modules);
    let spaces: Box<_> = (0..world.items.len()).map(|_| OnceLock::new()).collect();
    let mut files: Vec<FileNames> = in_parallel(world.files.len(), threads, |i| match prefix {
        Some(p) if i < done_files => p.files[i].clone(),
        _ => resolve::file(&world, FileId(i as u32), Some(&spaces)),
    });
    for (output, imports) in files.iter_mut().skip(done_files).zip(import_files) {
        let uses = output.uses.edit();
        uses.extend(&imports.uses);
        uses.sort_by_key(|use_| use_.at);
        output.used_imports.extend(imports.used_imports);
        output.diags.extend(imports.diags);
    }
    for (file, d) in across {
        files[file.0 as usize].diags.push(d);
    }
    for (file, d) in generated {
        let diags = &mut files[file.0 as usize].diags;
        // The ordinary pass already reports an unresolved input path.
        // Retain other uses of that name and explain why this one failed.
        if d.code == codes::UNRESOLVED
            && let Some(missing) = diags
                .iter_mut()
                .find(|other| other.code == d.code && other.primary.span == d.primary.span)
        {
            missing.primary.text = d.primary.text;
            missing.secondary.extend(d.secondary);
            missing.related.extend(d.related);
            missing.help.extend(d.help);
            missing.notes.extend(d.notes);
        } else {
            diags.push(d);
        }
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
    specs::report(&world, &mut files, done_files);
    // U1: each module-level entry that nothing used, read or named
    let mut used = vec![false; notes.len()];
    let own = |leaf: usize| leaf.checked_sub(done_leaves);
    for &(_, leaf) in files[done_files..].iter().flat_map(|f| &f.used_imports) {
        if let Some(leaf) = own(leaf) {
            used[leaf] = true;
        }
    }
    let watched = &mut world.imports.watched;
    watched.resize(done_leaves, false);
    watched.extend(notes.iter().map(|note| note.is_some()));
    let mut trait_imports = Vec::new();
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
        epoch: None,
        revision: None,
        world,
        files,
        trait_imports,
    }
}

/// Parse the files of a bundled library in parallel, largest first. The set
/// is fixed, and every file of it belongs to the module tree.
fn parse_embedded(files: &[(String, String)]) -> Vec<Parsed> {
    let mut order: Vec<_> = (0..files.len()).collect();
    order.sort_unstable_by_key(|&i| std::cmp::Reverse(files[i].1.len()));
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get().min(4));
    let mut parsed: Vec<_> = in_parallel(order.len(), workers, |i| {
        proverb_syntax::parse_module(&files[order[i]].1)
    })
    .into_iter()
    .zip(order)
    .collect();
    parsed.sort_unstable_by_key(|&(_, i)| i);
    parsed.into_iter().map(|(parsed, _)| parsed).collect()
}

pub fn organized_foundation() -> organization::OrganizedCrate {
    organized_foundation_for(proverb_target::Target::host())
}

pub fn organized_foundation_for(target: proverb_target::Target) -> organization::OrganizedCrate {
    embedded_foundation(target).clone()
}

fn embedded_foundation(target: proverb_target::Target) -> &'static organization::OrganizedCrate {
    // The order of digits and the extent of a word both follow the target.
    static VARIANTS: [std::sync::OnceLock<organization::OrganizedCrate>; 4] =
        [const { std::sync::OnceLock::new() }; 4];
    let index = usize::from(target.pointer_width == proverb_target::PointerWidth::W64)
        + 2 * usize::from(target.endian == proverb_target::Endian::Big);
    VARIANTS[index].get_or_init(|| {
        let files: Vec<_> = proverb_std::FOUNDATION_FILES
            .iter()
            .map(|(path, text)| (path.to_string(), text.to_string()))
            .collect();
        let parsed = parse_embedded(&files);
        organization::read_embedded_standard(
            "foundation",
            "foundation".into(),
            files,
            parsed,
            &organization::library_configuration(false, target),
        )
        .expect("the compiler embeds a complete foundation module tree")
    })
}

pub fn organized_standard(target: proverb_target::Target) -> organization::OrganizedCrate {
    embedded_standard(target).clone()
}

fn embedded_standard(target: proverb_target::Target) -> &'static organization::OrganizedCrate {
    use proverb_target::{Endian, PointerWidth};
    static VARIANTS: [std::sync::OnceLock<organization::OrganizedCrate>; 16] =
        [const { std::sync::OnceLock::new() }; 16];
    let index = usize::from(target.pointer_width == PointerWidth::W64)
        + 2 * usize::from(target.endian == Endian::Big)
        + 4 * usize::from(target.c.char_signed)
        + 8 * usize::from(target.c.long == proverb_target::CLong::I64);
    VARIANTS[index].get_or_init(|| {
        let mut files: Vec<_> = proverb_std::FILES
            .iter()
            .map(|(path, text)| (path.to_string(), text.to_string()))
            .collect();
        proverb_std::specialize(&mut files, target);
        let parsed = parse_embedded(&files);
        organization::read_embedded_standard(
            "std",
            "std".into(),
            files,
            parsed,
            &organization::library_configuration(false, target),
        )
        .expect("the compiler embeds a complete standard module tree")
    })
}

/// The standard library read from the source directory `directory`, in
/// place of the one the compiler was built with, specialized for `target`.
pub fn organized_standard_at(
    directory: &std::path::Path,
    target: proverb_target::Target,
) -> std::io::Result<organization::OrganizedCrate> {
    configured_standard_at(directory, target, false)
}

/// Select the checkout's std module graph for a normal build or its unit tests.
pub fn configured_standard_at(
    directory: &std::path::Path,
    target: proverb_target::Target,
    test: bool,
) -> std::io::Result<organization::OrganizedCrate> {
    let directory = directory.canonicalize()?;
    let mut library = organization::read_crate(
        &directory,
        std::path::Path::new("lib.prvb"),
        "std",
        &organization::library_configuration(test, target),
    )?;
    library.source.standard = true;
    // Specialize only the exact shipped declarations selected by this root.
    for ((path, text), parsed) in library.source.files.iter_mut().zip(&mut library.parsed) {
        let relative = std::path::Path::new(path)
            .strip_prefix(&directory)
            .expect("the module loader keeps files under the root")
            .to_string_lossy()
            .replace('\\', "/");
        if matches!(relative.as_str(), "prim.prvb" | "ffi.prvb") {
            let mut selected = [(relative, text.to_string())];
            proverb_std::specialize(&mut selected, target);
            let [(_, replacement)] = selected;
            if replacement != text.as_str() {
                *parsed = proverb_syntax::parse_module(&replacement);
                *text = replacement.into();
            }
        }
    }
    Ok(library)
}

fn embedded_source(
    input: &'static organization::OrganizedCrate,
    target: proverb_target::Target,
) -> PackageSource {
    let mut source = input.source.clone();
    source.layout = package::Layout::Embedded(input, target);
    source
}

pub fn standard() -> PackageSource {
    let target = proverb_target::Target::host();
    embedded_source(embedded_standard(target), target)
}

pub fn foundation() -> PackageSource {
    let target = proverb_target::Target::host();
    embedded_source(embedded_foundation(target), target)
}

/// Packages, with the standard library after them unless one of them is
/// it: every package is resolved against `std`.
pub fn with_std(sources: Vec<PackageSource>) -> Vec<PackageSource> {
    // A caller may already have selected another target's standard sources.
    // Resolution supplies a missing library; it must not retarget one.
    if sources.iter().any(|s| s.standard) {
        with_foundation(sources, proverb_target::Target::host())
    } else {
        with_std_for_target(sources, proverb_target::Target::host())
    }
}

/// Packages with `foundation`, the crate below `std` (RFC 0082), added
/// when missing and ordered first: `foundation`, then `std`, then the rest.
fn with_foundation(
    mut sources: Vec<PackageSource>,
    target: proverb_target::Target,
) -> Vec<PackageSource> {
    if !sources.iter().any(|s| s.standard && s.name == "foundation") {
        sources.insert(0, embedded_source(embedded_foundation(target), target));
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
    if !sources.iter().any(|s| s.standard && s.name != "foundation") {
        sources.insert(0, embedded_source(embedded_standard(target), target));
    }
    with_foundation(sources, target)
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
        mut visit: impl FnMut(Option<Span>, &FastSet<ItemId>),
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
    pub fn module_traits(&self, module: ModuleId) -> Option<&FastSet<ItemId>> {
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
        world.item(trait_id).module == module
            || world
                .prelude
                .values()
                .any(|defs| defs.contains(&Some(Def::Item(trait_id))))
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
