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

pub mod codes;
mod exposure;
mod imports;
pub mod names;
pub mod organization;
pub mod package;
mod resolve;

pub use package::{
    File, FileId, Item, ItemId, ItemKind, Module, ModuleId, PackageId, PackageSource, Vis, World,
};
pub use resolve::{Def, Local, LocalKind, Use, to_come};

use proverb_syntax::{Diagnostic, Parsed, Source, Span};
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
#[derive(Default)]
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
}

pub struct Resolved {
    /// how long expanding macro uses took, inside resolution
    pub expansion_time: std::time::Duration,
    pub world: World,
    /// one per file of `world.files`
    pub files: Vec<FileNames>,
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

/// Parse every file of the packages, in the order of the sources. The
/// standard library the compiler was built with is parsed once in a
/// process, and copied after that.
pub fn parse_all(sources: &[PackageSource], threads: usize) -> Vec<Parsed> {
    let built_in = |p: &PackageSource| {
        p.standard
            && p.files.len() == legacy_std_files().count()
            && p.files
                .iter()
                .zip(legacy_std_files())
                .all(|((a, x), (b, y))| a == b && x == y)
    };
    let texts: Vec<&str> = sources
        .iter()
        .filter(|p| !built_in(p))
        .flat_map(|p| p.files.iter().map(|(_, text)| text.as_str()))
        .collect();
    let mut parsed =
        in_parallel(texts.len(), threads, |i| proverb_syntax::parse(texts[i])).into_iter();
    let mut out = Vec::new();
    for p in sources {
        if built_in(p) {
            out.extend(std_parsed().iter().cloned());
        } else {
            out.extend(parsed.by_ref().take(p.files.len()));
        }
    }
    out
}

/// The parse of the standard library the compiler was built with.
fn std_parsed() -> &'static [Parsed] {
    static PARSED: std::sync::OnceLock<Vec<Parsed>> = std::sync::OnceLock::new();
    PARSED.get_or_init(|| {
        legacy_std_files()
            .map(|(_, text)| proverb_syntax::parse(text))
            .collect()
    })
}

/// Resolve packages whose files `parse_all` has parsed.
pub fn resolve_parsed(
    sources: Vec<PackageSource>,
    parsed: Vec<Parsed>,
    threads: usize,
) -> Resolved {
    resolve_parsed_with(
        sources,
        parsed,
        threads,
        &mut proverb_macros::code::NoRunner,
    )
}

/// Resolve packages whose files `parse_all` has parsed; `runner` runs the
/// ordinary code of their macros.
pub fn resolve_parsed_with(
    mut sources: Vec<PackageSource>,
    mut parsed: Vec<Parsed>,
    threads: usize,
    runner: &mut dyn proverb_macros::code::Runner,
) -> Resolved {
    let started = std::time::Instant::now();
    let expanded = expand(&mut sources, &mut parsed, runner);
    let expansion_time = started.elapsed();
    resolve_world(
        World::new(sources, parsed),
        threads,
        expanded,
        expansion_time,
    )
}

/// Direct manifest aliases of a crate. The Boolean carries public exposure
/// authorization for this edge, independently of source visibility.
#[derive(Default)]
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
    resolve_organized_with(
        sources,
        parsed,
        organization,
        edges,
        threads,
        &mut proverb_macros::code::NoRunner,
    )
}

/// `resolve_organized`, with `runner` running the ordinary code of macros.
pub fn resolve_organized_with(
    mut sources: Vec<PackageSource>,
    mut parsed: Vec<Parsed>,
    organization: Vec<Option<organization::ModuleInput>>,
    edges: Vec<CrateEdges>,
    threads: usize,
    runner: &mut dyn proverb_macros::code::Runner,
) -> Resolved {
    let started = std::time::Instant::now();
    let expanded = expand(&mut sources, &mut parsed, runner);
    let expansion_time = started.elapsed();
    let mut world = World::with_organizations(sources, parsed, organization);
    world.crate_edges = edges;
    resolve_world(world, threads, expanded, expansion_time)
}

/// What expansion gave a file, and the names of its package's macros.
type Expanded = Option<(proverb_macros::FileOut, Vec<String>)>;

fn resolve_world(
    mut world: World,
    threads: usize,
    expanded: Vec<Expanded>,
    expansion_time: std::time::Duration,
) -> Resolved {
    let mut failed: Vec<Vec<proverb_syntax::Span>> = Vec::new();
    let mut expansion_diags: Vec<Vec<Diagnostic>> = Vec::new();
    let mut macros: Vec<Vec<String>> = Vec::new();
    for (file, e) in world.files.iter_mut().zip(expanded) {
        match e {
            Some((out, names)) => {
                file.shown = Some(out.shown);
                file.members = out.members;
                failed.push(out.failed);
                expansion_diags.push(out.diags);
                macros.push(names);
            }
            None => {
                failed.push(Vec::new());
                expansion_diags.push(Vec::new());
                macros.push(Vec::new());
            }
        }
    }
    let import_files = if world.organized_modules.is_empty() {
        Vec::new()
    } else {
        let (imports, files) = imports::ImportIndex::build(&world);
        world.imports = imports;
        files
    };
    let across = resolve::across_files(&world);
    let mut files: Vec<FileNames> = in_parallel(world.files.len(), threads, |i| {
        resolve::file(&world, FileId(i as u32))
    });
    for (output, imports) in files.iter_mut().zip(import_files) {
        output.uses.extend(imports.uses);
        output.uses.sort_by_key(|use_| use_.at);
        output.diags.extend(imports.diags);
    }
    for (file, d) in across {
        files[file.0 as usize].diags.push(d);
    }
    exposure::report(&world, &mut files);
    for (i, (names, file)) in files.iter_mut().zip(&world.files).enumerate() {
        names.diags.extend(file.parsed.diags.iter().cloned());
        // what is reported inside a use that failed follows from its error
        let inside = |d: &Diagnostic| {
            failed[i]
                .iter()
                .any(|s| s.start <= d.primary.span.start && d.primary.span.end <= s.end)
        };
        names.diags.retain(|d| !inside(d));
        // a macro named where a value is expected
        for d in &mut names.diags {
            if d.code == codes::UNRESOLVED
                && let Some(name) = d.message.split('`').nth(1)
                && d.message.starts_with("nothing named")
                && macros[i].iter().any(|m| m == name)
            {
                let name = name.to_string();
                *d = Diagnostic::new(
                    proverb_macros::codes::MACRO_NOT_VALUE,
                    format!("`{name}` is a macro and is not a value"),
                    d.primary.span,
                    "a macro is used, not passed or called as a function",
                )
                .note("a macro has no address and is not called at run time")
                .help(format!("use it as `{name}!( .. )`"));
            }
        }
        names.diags.append(&mut expansion_diags[i]);
        names.diags.sort_by_key(|d| d.primary.span.start);
    }
    Resolved {
        expansion_time,
        world,
        files,
    }
}

/// Expand the uses of macros in every package but the standard library's
/// (RFC 0016). The sources and parses of the files whose text changed are
/// replaced by the expanded ones; for each file, what expansion gave and the
/// names of its package's macros.
fn expand(
    sources: &mut [PackageSource],
    parsed: &mut [Parsed],
    runner: &mut dyn proverb_macros::code::Runner,
) -> Vec<Expanded> {
    let mut out = Vec::new();
    let mut at = 0;
    for p in sources.iter_mut() {
        let n = p.files.len();
        if p.standard {
            out.extend((0..n).map(|_| None));
            at += n;
            continue;
        }
        let files: Vec<proverb_macros::FileIn> = p
            .files
            .iter()
            .zip(&parsed[at..at + n])
            .map(|((path, text), parsed)| proverb_macros::FileIn { path, text, parsed })
            .collect();
        let expanded = proverb_macros::expand_package_with(&p.name, &files, runner);
        // a member's struct, named by its package and file, by the file's
        // id instead (`File::members`)
        let ids: std::collections::HashMap<String, usize> = p
            .files
            .iter()
            .enumerate()
            .map(|(i, (path, _))| (format!("{}/{path}", p.name), at + i))
            .collect();
        for (i, f) in expanded.files.into_iter().enumerate() {
            match f {
                Some(mut f) => {
                    for (_, owner) in &mut f.members {
                        if let Some((file, name)) = owner.rsplit_once("::")
                            && let Some(id) = ids.get(file)
                        {
                            *owner = format!("{id}::{name}");
                        }
                    }
                    p.files[i].1 = std::mem::take(&mut f.text);
                    parsed[at + i] = std::mem::replace(&mut f.parsed, proverb_syntax::parse(""));
                    out.push(Some((f, expanded.macros.clone())));
                }
                None => out.push(None),
            }
        }
        at += n;
    }
    out
}

fn legacy_std_files() -> impl Iterator<Item = &'static (&'static str, &'static str)> {
    proverb_std::FILES
        .iter()
        .filter(|(path, _)| !proverb_std::explicit_layout_file(path))
}

pub fn organized_standard(target: proverb_target::Target) -> organization::OrganizedCrate {
    use proverb_target::{Endian, PointerWidth};
    static VARIANTS: [std::sync::OnceLock<organization::OrganizedCrate>; 4] =
        [const { std::sync::OnceLock::new() }; 4];
    let index = usize::from(target.pointer_width == PointerWidth::W64)
        + 2 * usize::from(target.endian == Endian::Big);
    VARIANTS[index]
        .get_or_init(|| {
            let mut files: Vec<_> = proverb_std::FILES
                .iter()
                .map(|(path, text)| (path.to_string(), text.to_string()))
                .collect();
            proverb_std::specialize(&mut files, target);
            organization::read_embedded_standard(files, &Default::default())
                .expect("the compiler embeds a complete standard module tree")
        })
        .clone()
}

/// The standard library the compiler was built with (`mod.std`).
pub fn standard() -> PackageSource {
    PackageSource {
        name: "std".to_string(),
        standard: true,
        shown_under: "std".to_string(),
        files: legacy_std_files()
            .map(|(path, text)| (path.to_string(), text.to_string()))
            .collect(),
    }
}

/// Packages, with the standard library after them unless one of them is
/// it: every package is resolved against `std`.
pub fn with_std(sources: Vec<PackageSource>) -> Vec<PackageSource> {
    // A caller may already have selected another target's standard sources.
    // Resolution supplies a missing library; it must not retarget one.
    if sources.iter().any(|s| s.standard) {
        sources
    } else {
        with_std_for_target(sources, proverb_target::Target::host())
    }
}

pub fn with_std_for_target(
    mut sources: Vec<PackageSource>,
    target: proverb_target::Target,
) -> Vec<PackageSource> {
    if !sources.iter().any(|s| s.standard) {
        sources.push(standard());
    }
    for p in sources.iter_mut().filter(|p| p.standard) {
        if p.files.iter().any(|(path, text)| {
            path == "lib.prvb" && text.starts_with("// Module roots of the standard crate.")
        }) {
            p.files
                .retain(|(path, _)| !proverb_std::explicit_layout_file(path));
        }
        proverb_std::specialize(&mut p.files, target);
    }
    sources
}

/// Parse and resolve packages, with the standard library, on every thread
/// the machine has.
pub fn resolve(sources: Vec<PackageSource>) -> Resolved {
    resolve_with(sources, &mut proverb_macros::code::NoRunner)
}

/// Resolve packages, with `runner` running the ordinary code of their
/// macros.
pub fn resolve_with(
    sources: Vec<PackageSource>,
    runner: &mut dyn proverb_macros::code::Runner,
) -> Resolved {
    let sources = with_std(sources);
    let parsed = parse_all(&sources, 0);
    resolve_parsed_with(sources, parsed, 0, runner)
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

    pub fn errors(&self) -> usize {
        self.files.iter().map(|f| f.diags.len()).sum()
    }

    /// Every use and what it names, one to a line: for tests and for
    /// `proverb resolve --names`.
    pub fn dump(&self) -> String {
        let mut out = String::new();
        for (i, (names, file)) in self.files.iter().zip(&self.world.files).enumerate() {
            if self.world.beside_std(FileId(i as u32)) {
                continue;
            }
            let source = Source::new(&file.path, &file.text);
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
                let source = Source::new(&file.path, &file.text);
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
