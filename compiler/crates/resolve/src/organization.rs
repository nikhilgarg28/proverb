//! Explicit module file discovery, before constructing the resolver world.

use crate::source::{PackageSource, Vis};
use proverb_syntax::configuration::{Configuration, decode_string, select};
use proverb_syntax::hash::FastMap;
use proverb_syntax::tree::TokenEdit;
use proverb_syntax::{Kind, Node, Parsed, SourceText, Span, Tree, parse_module};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, ErrorKind};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

/// The std build script and the resolver must select exactly the same files.
pub fn standard_configuration(test: bool) -> Configuration {
    library_configuration(test, proverb_target::Target::host())
}

/// The build script uses the host only for module discovery. When
/// selecting the declarations in those modules use the requested ABI.
pub(crate) fn library_configuration(test: bool, target: proverb_target::Target) -> Configuration {
    use proverb_syntax::configuration::Atom;
    let mut cfg = Configuration::default();
    let little_endian = target.endian == proverb_target::Endian::Little;
    for width in [32, 64] {
        let atom = Atom::Value("target_pointer_width".into(), width.to_string());
        cfg.declared.insert(atom.clone());
        if target.pointer_width.bits() == width {
            cfg.enabled.insert(atom);
        }
    }
    for order in ["little", "big"] {
        let atom = Atom::Value("target_endian".into(), order.into());
        cfg.declared.insert(atom.clone());
        if (order == "little") == little_endian {
            cfg.enabled.insert(atom);
        }
    }
    let flag = proverb_syntax::configuration::Atom::Flag("test".into());
    cfg.declared.insert(flag.clone());
    if test {
        cfg.enabled.insert(flag);
    }
    cfg
}

/// What `foundation` is configured by: `target_arch` alone, which it has only
/// for an architecture whose asm code a build can have (`asm.arch`). Builds
/// that agree on that share the crate.
pub fn foundation_configuration(asm: Option<proverb_target::AsmArch>) -> Configuration {
    use proverb_syntax::configuration::Atom;
    let arch =
        |arch: proverb_target::AsmArch| Atom::Value("target_arch".into(), arch.name().into());
    let mut cfg = Configuration::default();
    cfg.declared.extend(proverb_target::AsmArch::ALL.map(arch));
    cfg.enabled.extend(asm.map(arch));
    cfg
}

#[derive(Clone, PartialEq, Eq)]
pub struct ModuleInput {
    pub logical_path: Vec<String>,
    pub physical_path: PathBuf,
    pub visibility: Vis,
    /// the entry whose item list declares this module, and the module's
    /// name as written there; none for the root
    pub declared_in: Option<(usize, Span)>,
    /// For one block of a module with a spec (`mod.spec`, RFC 0051): which
    /// block, and where it is declared.
    pub block: Option<SpecBlock>,
}

impl ModuleInput {
    /// Whether both are one module of one tree, wherever its declaration
    /// stands in the declaring file.
    pub fn same_place(&self, other: &Self) -> bool {
        self.logical_path == other.logical_path
            && self.physical_path == other.physical_path
            && self.visibility == other.visibility
            && self.declared_in.map(|(i, _)| i) == other.declared_in.map(|(i, _)| i)
            && self
                .block
                .as_ref()
                .map(|b| (b.kind, b.declared_in, b.unloaded))
                == (other.block.as_ref()).map(|b| (b.kind, b.declared_in, b.unloaded))
    }
}

/// The two blocks of a module with a spec (`mod.spec`).
#[derive(
    serde::Serialize, serde::Deserialize, Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord,
)]
pub enum BlockKind {
    Spec,
    Implementation,
}

/// A `spec mod` or `impl mod` declaration, as the loader found it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecBlock {
    pub kind: BlockKind,
    /// the entry (of `OrganizedCrate::modules`) whose item list declares it
    pub declared_in: usize,
    /// where the declaration writes the module's name
    pub name_at: Span,
    /// Why its items were not loaded: an implementation with no spec, a
    /// second implementation, or one loading the spec's file (`mod.spec`,
    /// `mod.spec.syntax`). Such a block is an entry with no items.
    pub unloaded: Option<Unloaded>,
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unloaded {
    NoSpec,
    SecondImplementation,
    SameFile,
}

/// One module of a crate as it was selected: a file, or a module that is
/// written inside one. A session gives the same one again while nothing of
/// it changes, so that a later stage can tell without looking inside.
#[derive(Clone)]
pub struct FileInput {
    /// where it stands, as a message shows it
    pub path: String,
    pub text: SourceText,
    /// the declarations of the module, without those of other modules
    pub parsed: Parsed,
    pub module: ModuleInput,
}

#[derive(Clone)]
pub struct OrganizedCrate {
    pub source: PackageSource,
    pub parsed: Vec<Parsed>,
    pub modules: Vec<ModuleInput>,
}

impl OrganizedCrate {
    fn of(name: &str, standard: bool, rows: Vec<Arc<FileInput>>) -> Self {
        let mut out = Self {
            source: PackageSource {
                layout: Default::default(),
                name: name.into(),
                standard,
                shown_under: String::new(),
                files: Vec::with_capacity(rows.len()),
            },
            parsed: Vec::with_capacity(rows.len()),
            modules: Vec::with_capacity(rows.len()),
        };
        for row in rows {
            let row = Arc::unwrap_or_clone(row);
            out.source.files.push((row.path, row.text));
            out.parsed.push(row.parsed);
            out.modules.push(row.module);
        }
        out
    }
}

/// Where the loader gets its answers: the file system, texts in memory, or
/// what a session remembers of either.
pub trait Sources {
    /// The path without links, if something stands there.
    fn canonical(&mut self, path: &Path) -> io::Result<PathBuf>;
    fn exists(&mut self, path: &Path) -> io::Result<bool>;
    /// The text of a file, by its path without links. Every question of one
    /// load about a file has the same answer.
    fn read(&mut self, file: &Path) -> io::Result<SourceText>;
    /// The tree of this text of this file. Two texts share nodes only
    /// through the functions of `proverb_syntax` that parse a text again.
    fn parse(&mut self, file: &Path, text: &SourceText) -> Parsed;
    /// The load asks for the texts and the trees of all of these files next,
    /// so whoever can gets them ready on up to `threads` threads.
    fn ahead(&mut self, _files: &[PathBuf], _threads: usize) {}
    /// A number that is another one once `canonical` or `exists` answers
    /// something else than before. None if nobody watches for that.
    fn answers(&mut self) -> Option<u64> {
        None
    }
    /// The revision of all the texts that were read. None if nobody keeps
    /// track of them.
    fn texts(&mut self) -> Option<u64> {
        None
    }
    /// The files whose text may be another one than at the revision
    /// `since`. The load takes all others as they were. None if it has to
    /// ask for each text.
    fn changed(&mut self, _since: u64) -> Option<Vec<PathBuf>> {
        None
    }
}

/// The file system as it is now.
pub struct FileSystem<P> {
    texts: BTreeMap<PathBuf, SourceText>,
    parse: P,
}

impl<P: FnMut(&Path, &SourceText) -> Parsed> FileSystem<P> {
    pub fn new(parse: P) -> Self {
        let texts = BTreeMap::new();
        Self { texts, parse }
    }
}

impl<P: FnMut(&Path, &SourceText) -> Parsed> Sources for FileSystem<P> {
    fn canonical(&mut self, path: &Path) -> io::Result<PathBuf> {
        path.canonicalize()
    }
    fn exists(&mut self, path: &Path) -> io::Result<bool> {
        path.try_exists()
    }
    fn read(&mut self, file: &Path) -> io::Result<SourceText> {
        if let Some(text) = self.texts.get(file) {
            return Ok(text.clone());
        }
        let text = SourceText::from(fs::read_to_string(file)?);
        self.texts.insert(file.to_owned(), text.clone());
        Ok(text)
    }
    fn parse(&mut self, file: &Path, text: &SourceText) -> Parsed {
        (self.parse)(file, text)
    }
}

/// Texts in memory, by their paths.
struct Embedded<P> {
    texts: BTreeMap<PathBuf, String>,
    parse: P,
}

impl<P: FnMut(&Path, &SourceText) -> Parsed> Sources for Embedded<P> {
    fn canonical(&mut self, path: &Path) -> io::Result<PathBuf> {
        let mut canonical = PathBuf::new();
        for component in path.components() {
            match component {
                Component::CurDir => {}
                Component::ParentDir if canonical.pop() => {}
                Component::ParentDir => {
                    return Err(invalid("module file is outside its package"));
                }
                component => canonical.push(component),
            }
        }
        let missing = || format!("no module source at {}", path.display());
        (self.texts.contains_key(&canonical))
            .then_some(canonical)
            .ok_or_else(|| io::Error::new(ErrorKind::NotFound, missing()))
    }
    fn exists(&mut self, path: &Path) -> io::Result<bool> {
        match self.canonical(path) {
            Ok(_) => Ok(true),
            Err(error) if error.kind() == ErrorKind::NotFound => Ok(false),
            Err(error) => Err(error),
        }
    }
    fn read(&mut self, file: &Path) -> io::Result<SourceText> {
        Ok(self.texts[file].clone().into())
    }
    fn parse(&mut self, file: &Path, text: &SourceText) -> Parsed {
        (self.parse)(file, text)
    }
}

/// A module as a file writes it, before any other file is looked at.
#[derive(Clone)]
struct Block {
    /// its declarations, without those of other modules
    parsed: Parsed,
    /// The modules that it declares, in the order they are loaded: plain
    /// modules and specs first, so that an implementation is paired with a
    /// spec written after it.
    declares: Vec<Declared>,
    /// What is wrong with the module, or with the declaration after these.
    error: Option<String>,
}

#[derive(Clone)]
struct Declared {
    name: String,
    name_at: Span,
    visibility: Vis,
    kind: Option<BlockKind>,
    /// what `#[path]` says
    path: Option<PathBuf>,
    /// the module, if its items are written here
    inline: Option<Block>,
}

impl Block {
    /// The module whose items are the children of `items`, in a file whose
    /// selection is `whole`.
    fn of(
        whole: &Parsed,
        items: Node<'_>,
        text: &SourceText,
        file: &Path,
        logical: &[String],
    ) -> Self {
        let top = items.kind() == Kind::File;
        let mut block = Self {
            parsed: Parsed {
                tree: whole.tree.module_items(items),
                diags: if top { whole.diags.clone() } else { vec![] },
                comments: vec![],
                ordinals: whole.ordinals.clone(),
            },
            declares: vec![],
            error: None,
        };
        if whole.diags.is_empty() {
            block.error = block.declare(whole, items, text, file, logical).err();
        }
        block
    }

    fn declare(
        &mut self,
        whole: &Parsed,
        items: Node<'_>,
        text: &SourceText,
        file: &Path,
        logical: &[String],
    ) -> Result<(), String> {
        for modifier in self.parsed.tree.all().filter(|n| n.kind() == Kind::Vis) {
            module_visibility(modifier, text, logical, file)?;
        }
        let declarations = items
            .children()
            .filter(|n| matches!(n.kind(), Kind::ModItem | Kind::SpecModItem))
            .chain(items.children().filter(|n| n.kind() == Kind::ImplModItem));
        for declaration in declarations {
            // the name is the last word before the body or `;`
            let names = declaration.children().filter(|n| n.kind() == Kind::Ident);
            let Some(name) = names.last() else {
                continue;
            };
            let visibility = declaration
                .child(Kind::Vis)
                .map(|modifier| module_visibility(modifier, text, logical, file))
                .transpose()?
                .unwrap_or(Vis::File);
            let path = path_attribute(declaration, text)?;
            let inline = declaration.child(Kind::ItemList).map(|items| {
                let child = child(logical, name.text(text));
                Self::of(whole, items, text, file, &child)
            });
            self.declares.push(Declared {
                name: name.text(text).into(),
                name_at: name.span(),
                visibility,
                kind: match declaration.kind() {
                    Kind::SpecModItem => Some(BlockKind::Spec),
                    Kind::ImplModItem => Some(BlockKind::Implementation),
                    _ => None,
                },
                path,
                inline,
            });
        }
        Ok(())
    }

    /// Whether both declare the same modules from the same files, wherever
    /// the declarations stand. Not for one with an error. Which blocks of a
    /// module with a spec are loaded follows from the declarations of all
    /// files, so it is the same where every file declares the same.
    fn declares_same(&self, other: &Self) -> bool {
        self.error.is_none()
            && other.error.is_none()
            && self.declares.len() == other.declares.len()
            && self.declares.iter().zip(&other.declares).all(|(a, b)| {
                (&a.name, a.kind, a.visibility, &a.path) == (&b.name, b.kind, b.visibility, &b.path)
                    && match (&a.inline, &b.inline) {
                        (Some(a), Some(b)) => a.declares_same(b),
                        (a, b) => a.is_none() && b.is_none(),
                    }
            })
    }
}

fn child(logical: &[String], name: &str) -> Vec<String> {
    let mut path = Vec::with_capacity(logical.len() + 1);
    path.extend_from_slice(logical);
    path.push(name.into());
    path
}

/// A file selected for a configuration.
struct Selection {
    /// with the declarations of modules
    whole: Parsed,
    block: Block,
}

impl Selection {
    fn of(raw: Parsed, text: &SourceText, cfg: &Configuration, file: &Path, at: &[String]) -> Self {
        let mut whole = select(raw, text, cfg);
        whole.comments = vec![];
        let block = Block::of(&whole, whole.tree.root(), text, file, at);
        Self { whole, block }
    }

    /// The selection of `raw`, from this one of `old`, when `raw` is a
    /// revision of `old` inside one function.
    fn follow(&self, old: &Tree, raw: &Tree) -> Option<Self> {
        let mut block = self.block.clone();
        if block.declares.iter().any(|d| d.inline.is_some()) {
            return None;
        }
        let (whole, edit) = follow(old, raw, &self.whole)?;
        block.parsed = if self.whole.tree.shares_layout(&block.parsed.tree) {
            whole.clone()
        } else {
            follow(old, raw, &block.parsed)?.0
        };
        if let Some(edit) = edit {
            for declared in &mut block.declares {
                declared.name_at = edit.span(declared.name_at);
            }
        }
        Some(Self { whole, block })
    }
}

/// `follow` for one tree of a selection, and the edit unless nothing moved.
fn follow(old: &Tree, raw: &Tree, parsed: &Parsed) -> Option<(Parsed, Option<TokenEdit>)> {
    let mut parsed = parsed.clone();
    if old.shares_layout(raw) {
        return Some((parsed, None));
    }
    let (edit, tree) = if let Some(edit) = raw.edit_since(old) {
        (edit, parsed.tree.project_edit(edit))
    } else {
        let body = raw.body_since(old)?;
        (body.bytes(), raw.project_body(old, &parsed.tree))
    };
    parsed.tree = tree?;
    if let Some(ordinals) = &mut parsed.ordinals {
        for (start, _) in Arc::make_mut(ordinals) {
            *start = edit.span(Span::new(*start, *start)).start;
        }
    }
    Some((parsed, Some(edit)))
}

/// A file that a declaration names, or the root.
#[derive(Clone)]
struct Loaded {
    canonical: PathBuf,
    path: PathBuf,
    logical: Vec<String>,
    kind: Option<BlockKind>,
    text: SourceText,
    raw: Tree,
    selection: Arc<Selection>,
    /// The places in the crate of the modules that it writes.
    rows: Vec<usize>,
}

impl Loaded {
    /// This file with another text. Whether the last selection was followed.
    fn revise(
        &self,
        text: SourceText,
        cfg: &Configuration,
        sources: &mut dyn Sources,
    ) -> (Self, bool) {
        let raw = sources.parse(&self.canonical, &text);
        let mut next = Self {
            raw: raw.tree.clone(),
            text,
            ..self.clone()
        };
        let plain = raw.diags.is_empty() && raw.ordinals.is_none();
        let followed = plain.then(|| self.selection.follow(&self.raw, &raw.tree));
        if let Some(selection) = followed.flatten() {
            debug_assert!({
                let fresh = select(raw.clone(), &next.text, cfg);
                let whole = &selection.whole;
                whole.tree.same_layout(&fresh.tree) && whole.ordinals == fresh.ordinals
            });
            next.selection = Arc::new(selection);
            return (next, true);
        }
        let selection = Selection::of(raw, &next.text, cfg, &self.path, &self.logical);
        next.selection = Arc::new(selection);
        (next, false)
    }

    /// Only the root of a single-file package may carry a manifest.
    fn has_manifest(&self) -> bool {
        let items = self.selection.whole.tree.root().children();
        items.into_iter().any(|n| n.kind() == Kind::Frontmatter)
    }

    /// Put its modules in place of those that it had when it declared the
    /// same.
    fn replace(&self, rows: &mut Rows) {
        let mut places = self.rows.iter().copied();
        let rows = Arc::make_mut(rows).as_mut_slice();
        self.replace_block(&self.selection.block, &mut places, rows);
        debug_assert!(places.next().is_none());
    }

    fn replace_block(
        &self,
        block: &Block,
        places: &mut impl Iterator<Item = usize>,
        rows: &mut [Arc<FileInput>],
    ) {
        let at = places.next().expect("a module has a place");
        rows[at] = Arc::new(FileInput {
            path: rows[at].path.clone(),
            text: self.text.clone(),
            parsed: block.parsed.clone(),
            module: rows[at].module.clone(),
        });
        // They stand in the order of their declarations.
        let mut rest = at + 1..rows.len();
        for declared in &block.declares {
            let by_this = |&row: &usize| {
                let by = rows[row].module.declared_in;
                by.is_some_and(|(by, _)| by == at)
            };
            let row = rest.find(by_this).expect("one module for each declaration");
            let declared_in = Some((at, declared.name_at));
            if rows[row].module.declared_in != declared_in {
                let module = &mut Arc::make_mut(&mut rows[row]).module;
                module.declared_in = declared_in;
                if let Some(block) = &mut module.block {
                    block.name_at = declared.name_at;
                }
            }
            let block = rows[row].module.block.as_ref();
            if block.is_some_and(|block| block.unloaded.is_some()) {
                // Its entry has no items, and stands in this file.
                let place = places.next();
                debug_assert_eq!(place, Some(row));
                Arc::make_mut(&mut rows[row]).text = self.text.clone();
            } else if let Some(inline) = &declared.inline {
                self.replace_block(inline, places, rows);
            }
        }
    }
}

/// The last clean revision of a crate, and the files it was loaded from.
struct Last {
    package: PathBuf,
    root: PathBuf,
    configuration: Configuration,
    answers: Option<u64>,
    /// the revision of the texts of `files`
    texts: Option<u64>,
    files: Vec<Loaded>,
    /// Where each file is in `files`. Links can give two modules one file.
    places: FastMap<PathBuf, Vec<usize>>,
    /// Those that had errors at the last load, and are here as before.
    broken: Vec<usize>,
    rows: Rows,
}

/// The modules of a crate. Each comes after the one that declares it.
pub type Rows = Arc<Vec<Arc<FileInput>>>;

/// How the files of the last load came to be.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Work {
    /// The root is the same or was edited inside one function.
    pub root: bool,
    /// The other files that are the same, and those that are not.
    pub same: usize,
    pub changed: usize,
}

impl Work {
    fn count(&mut self, file: &Loaded, same: bool, followed: bool) {
        if file.logical.is_empty() {
            self.root = same || followed;
        } else if same {
            self.same += 1;
        } else {
            self.changed += 1;
        }
    }

    pub fn files(&self) -> usize {
        1 + self.same + self.changed
    }
}

/// A crate that is loaded again and again. While the file system gives the
/// same answers about the paths of its modules, a load looks only at the
/// texts, and replaces the modules of the files whose text is another one.
#[derive(Default)]
pub struct CrateSession {
    last: Option<Last>,
    work: Work,
}

impl CrateSession {
    pub fn work(&self) -> Work {
        self.work
    }

    /// Load the crate in the directory `package` whose root is the file
    /// `root` there.
    pub fn load(
        &mut self,
        package: &Path,
        root: &Path,
        cfg: &Configuration,
        sources: &mut dyn Sources,
        threads: usize,
    ) -> io::Result<Rows> {
        self.work = Work::default();
        let package = package.canonicalize()?;
        let answers = sources.answers();
        let same = |last: &&mut Last| {
            last.package == package && last.root == root && last.configuration == *cfg
        };
        let mut last = self.last.as_mut().filter(same);
        if let Some(last) = &mut last
            && answers.is_some()
            && last.answers == answers
            && let Some((rows, work)) = last.replace(sources)
        {
            self.work = work;
            return Ok(rows);
        }
        let last = last.map(|last| &*last);
        let mut loader = Loader::new(sources, package, cfg, false, last);
        loader.threads = threads;
        loader.root(root)?;
        let Loader {
            package,
            files,
            rows,
            work,
            ..
        } = loader;
        self.work = work;
        let texts = sources.texts();
        let rows = Arc::new(rows);
        // The last revision without errors is the one that the next one is
        // compared with.
        if rows.iter().all(|row| row.parsed.diags.is_empty()) {
            let mut places = FastMap::<_, Vec<_>>::default();
            for (i, file) in files.iter().enumerate() {
                places.entry(file.canonical.clone()).or_default().push(i);
            }
            self.last = Some(Last {
                package,
                root: root.to_owned(),
                configuration: cfg.clone(),
                answers,
                texts,
                places,
                broken: Vec::new(),
                files,
                rows: rows.clone(),
            });
        }
        Ok(rows)
    }
}

impl Last {
    /// The crate with the texts that its files have now. None if it has to
    /// be loaded in full: a file is gone or declares other modules.
    fn replace(&mut self, sources: &mut dyn Sources) -> Option<(Rows, Work)> {
        let mut work = Work::default();
        let mut changed = Vec::new();
        let asked = self.asked(sources);
        if cfg!(debug_assertions) {
            for (i, file) in self.files.iter().enumerate() {
                let same = |text: SourceText| text.same(&file.text);
                let same = sources.read(&file.canonical).is_ok_and(same);
                assert!(same || asked.contains(&i), "{:?}", file.canonical);
            }
        }
        // The root is the first file.
        (work.root, work.same) = (true, self.files.len() - 1);
        work.same -= asked.iter().filter(|&&i| i != 0).count();
        for i in asked {
            let file = &self.files[i];
            let text = sources.read(&file.canonical).ok()?;
            if text.same(&file.text) {
                work.count(file, true, false);
                continue;
            }
            let (next, followed) = file.revise(text, &self.configuration, sources);
            work.count(file, false, followed);
            let [old, new] = [file, &next].map(|file| &file.selection.block);
            if !old.declares_same(new) || next.has_manifest() {
                return None;
            }
            changed.push((i, next));
        }
        // Only what is clean is the last revision for the next load.
        let clean = |(_, file): &(_, Loaded)| file.selection.whole.diags.is_empty();
        let (clean, broken): (Vec<_>, Vec<_>) = changed.into_iter().partition(clean);
        for (i, file) in clean {
            file.replace(&mut self.rows);
            self.files[i] = file;
        }
        let mut rows = self.rows.clone();
        self.broken.clear();
        for (i, file) in broken {
            file.replace(&mut rows);
            self.broken.push(i);
        }
        self.texts = sources.texts();
        Some((rows, work))
    }

    /// The places in `files` of those that may have another text now.
    fn asked(&self, sources: &mut dyn Sources) -> Vec<usize> {
        let changed = self.texts.and_then(|since| sources.changed(since));
        let Some(changed) = changed else {
            return (0..self.files.len()).collect();
        };
        let places = changed.iter().filter_map(|file| self.places.get(file));
        let mut asked: Vec<_> = places.flatten().chain(&self.broken).copied().collect();
        asked.sort_unstable();
        asked.dedup();
        asked
    }
}

struct Loader<'a> {
    sources: &'a mut dyn Sources,
    package: PathBuf,
    configuration: &'a Configuration,
    /// A single-file package (`pkg.script.modules`): its root is the only
    /// file, and the only one that may carry an embedded manifest.
    single_file: bool,
    threads: usize,
    /// The files of the last load by module, for those that are the same.
    last: BTreeMap<(&'a [String], Option<BlockKind>), &'a Loaded>,
    last_rows: &'a [Arc<FileInput>],
    files: Vec<Loaded>,
    rows: Vec<Arc<FileInput>>,
    work: Work,
    /// The files that `look_ahead` came to, by their paths without links.
    /// None for those that it could not read.
    ahead: BTreeMap<PathBuf, Option<Ahead>>,
    ancestors: Vec<PathBuf>,
    /// the directories that were looked at for a nested package
    directories: BTreeSet<PathBuf>,
    definitions: BTreeSet<Vec<String>>,
    /// the loaded blocks of each module with a spec, and the file each
    /// loaded from, if any
    blocks: BTreeMap<Vec<String>, Vec<(BlockKind, Option<PathBuf>)>>,
}

/// A file that a declaration names, or the root.
struct Named {
    canonical: PathBuf,
    path: PathBuf,
    logical: Vec<String>,
    /// Where the files of the modules that it declares are.
    child_dir: PathBuf,
}

/// What `look_ahead` found in a file, under this path and module.
struct Ahead {
    path: PathBuf,
    logical: Vec<String>,
    raw: Tree,
    selection: Selection,
}

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(ErrorKind::InvalidInput, message.into())
}

impl<'a> Loader<'a> {
    fn new(
        sources: &'a mut dyn Sources,
        package: PathBuf,
        configuration: &'a Configuration,
        single_file: bool,
        last: Option<&'a Last>,
    ) -> Self {
        let files = last.map_or(&[][..], |last| &last.files);
        Self {
            sources,
            package,
            configuration,
            single_file,
            threads: 1,
            last: (files.iter())
                .map(|file| ((&file.logical[..], file.kind), file))
                .collect(),
            last_rows: last.map_or(&[], |last| &last.rows),
            files: Vec::with_capacity(files.len()),
            rows: Vec::with_capacity(files.len()),
            work: Work::default(),
            ahead: BTreeMap::new(),
            ancestors: vec![],
            directories: BTreeSet::new(),
            definitions: BTreeSet::new(),
            blocks: BTreeMap::new(),
        }
    }

    fn root(&mut self, root: &Path) -> io::Result<()> {
        let root = self.package.join(root);
        let directory = root
            .parent()
            .ok_or_else(|| invalid("crate root has no parent"))?;
        let canonical = self.canonical(&root)?;
        if self.threads != 1 && self.last.is_empty() && !self.single_file {
            self.look_ahead(Named {
                canonical: canonical.clone(),
                path: root.clone(),
                logical: vec![],
                child_dir: directory.to_owned(),
            });
        }
        let module = ModuleInput {
            logical_path: vec![],
            physical_path: root.clone(),
            visibility: Vis::Public,
            declared_in: None,
            block: None,
        };
        self.file(canonical, directory, module)
    }

    /// Read this file and all that it leads to: at the same time those that
    /// are as many declarations away from it. `file` still goes through them
    /// in order, and reports what cannot be read.
    fn look_ahead(&mut self, root: Named) {
        self.ahead.insert(root.canonical.clone(), None);
        let mut named = vec![root];
        while !named.is_empty() {
            let files: Vec<_> = named.iter().map(|file| file.canonical.clone()).collect();
            self.sources.ahead(&files, self.threads);
            let mut read = Vec::with_capacity(named.len());
            for file in named.drain(..) {
                if let Ok(text) = self.sources.read(&file.canonical) {
                    let raw = self.sources.parse(&file.canonical, &text);
                    read.push((file, text, raw));
                }
            }
            let selections = proverb_work::map_items(read.len(), self.threads, |i| {
                let (file, text, raw) = &read[i];
                let cfg = self.configuration;
                Selection::of(raw.clone(), text, cfg, &file.path, &file.logical)
            });
            for ((file, _, raw), selection) in read.into_iter().zip(selections) {
                let (logical, child_dir) = (&file.logical, &file.child_dir);
                self.named(&file, &selection.block, logical, child_dir, &mut named);
                let ahead = Ahead {
                    path: file.path,
                    logical: file.logical,
                    raw: raw.tree,
                    selection,
                };
                self.ahead.insert(file.canonical, Some(ahead));
            }
        }
    }

    /// The files that a module of `file` declares which nobody declared
    /// before, also in the modules written inside it.
    fn named(
        &mut self,
        file: &Named,
        block: &Block,
        logical: &[String],
        child_dir: &Path,
        named: &mut Vec<Named>,
    ) {
        let top = file.logical == logical;
        for declared in &block.declares {
            let Ok((source, child_dir)) = self.source(&file.path, top, child_dir, declared) else {
                continue;
            };
            let logical = child(logical, &declared.name);
            if let Some(inline) = &declared.inline {
                self.named(file, inline, &logical, &child_dir, named);
            } else if let Some((canonical, path)) = source
                && !self.ahead.contains_key(&canonical)
            {
                self.ahead.insert(canonical.clone(), None);
                named.push(Named {
                    canonical,
                    path,
                    logical,
                    child_dir,
                });
            }
        }
    }

    /// The file at a path without links, which must be inside this package.
    fn canonical(&mut self, file: &Path) -> io::Result<PathBuf> {
        let canonical = self.sources.canonical(file)?;
        let relative = canonical.strip_prefix(&self.package).map_err(|_| {
            invalid(format!(
                "module source is outside its package: {}",
                file.display()
            ))
        })?;
        let directory = relative.parent().expect("a file is in a directory");
        if self.directories.contains(directory) {
            return Ok(canonical);
        }
        let mut ancestor = self.package.clone();
        for part in directory.components() {
            ancestor.push(part);
            if self.sources.exists(&ancestor.join("Proverb.toml"))? {
                return Err(invalid(format!(
                    "module file {} crosses a nested package",
                    file.display()
                )));
            }
        }
        self.directories.insert(directory.to_owned());
        Ok(canonical)
    }

    /// Load the file that writes `module`.
    fn file(
        &mut self,
        canonical: PathBuf,
        child_dir: &Path,
        module: ModuleInput,
    ) -> io::Result<()> {
        let path = module.physical_path.clone();
        if self.ancestors.contains(&canonical) {
            return Err(invalid(format!(
                "recursive module inclusion of {}",
                path.display()
            )));
        }
        let text = self.sources.read(&canonical)?;
        let kind = module.block.as_ref().map(|b| b.kind);
        let last = self.last.get(&(&module.logical_path[..], kind));
        let last = last.filter(|last| last.canonical == canonical && last.path == path);
        let (loaded, same, followed) = match last {
            Some(last) if last.text == text => ((*last).clone(), true, false),
            Some(last) => {
                let (next, followed) = last.revise(text, self.configuration, self.sources);
                (next, false, followed)
            }
            None => {
                let logical = module.logical_path.clone();
                let ahead = self.ahead.get_mut(&canonical).and_then(Option::take);
                let ahead = ahead.filter(|ahead| ahead.path == path && ahead.logical == logical);
                let (raw, selection) = match ahead {
                    Some(ahead) => (ahead.raw, ahead.selection),
                    None => {
                        let raw = self.sources.parse(&canonical, &text);
                        let cfg = self.configuration;
                        let tree = raw.tree.clone();
                        (tree, Selection::of(raw, &text, cfg, &path, &logical))
                    }
                };
                let loaded = Loaded {
                    canonical: canonical.clone(),
                    path,
                    logical,
                    kind,
                    text,
                    raw,
                    selection: Arc::new(selection),
                    rows: vec![],
                };
                (loaded, false, false)
            }
        };
        // One that is the same had none when it was loaded.
        let may_have = self.single_file && loaded.logical.is_empty();
        if !same && !may_have && loaded.has_manifest() {
            return Err(invalid(format!(
                "{}: an embedded manifest is read only at the top of a single-file package; \
                 this file belongs to a package with a Proverb.toml",
                loaded.path.display()
            )));
        }
        self.work.count(&loaded, same, followed);
        let selection = loaded.selection.clone();
        let mut writer = Writer {
            file: self.files.len(),
            last: loaded.rows.clone().into_iter(),
        };
        self.files.push(Loaded {
            rows: vec![],
            ..loaded
        });
        self.ancestors.push(canonical);
        let result = self.module(&mut writer, &selection.block, child_dir, module);
        self.ancestors.pop();
        result
    }

    /// Enter a module that a file writes. Its row is the last one if both
    /// are the same.
    fn enter(
        &mut self,
        writer: &mut Writer,
        module: ModuleInput,
        parsed: Option<&Parsed>,
    ) -> usize {
        let file = &mut self.files[writer.file];
        let last = writer.last.next().map(|at| &self.last_rows[at]);
        let same = |row: &&Arc<FileInput>| {
            row.module == module
                && row.text.same(&file.text)
                && parsed.is_none_or(|parsed| {
                    parsed.diags.is_empty() && row.parsed.tree.shares_layout(&parsed.tree)
                })
        };
        let row = last.filter(same).cloned().unwrap_or_else(|| {
            Arc::new(FileInput {
                path: file.path.display().to_string(),
                text: file.text.clone(),
                parsed: parsed.cloned().unwrap_or_else(|| parse_module("")),
                module,
            })
        });
        let at = self.rows.len();
        file.rows.push(at);
        self.rows.push(row);
        at
    }

    /// Load a module that a file writes, and those that it declares.
    fn module(
        &mut self,
        writer: &mut Writer,
        block: &Block,
        child_dir: &Path,
        module: ModuleInput,
    ) -> io::Result<()> {
        let file = module.physical_path.clone();
        let logical = module.logical_path.clone();
        if logical.len() >= 256 {
            return Err(invalid("module nesting exceeds 255 levels"));
        }
        // the blocks of a module with a spec are paired, and reported, by
        // `mod.spec`; a plain module is declared once
        if module.block.is_none() && !self.definitions.insert(logical.clone()) {
            return Err(invalid(format!(
                "module {} is declared twice",
                logical.join("::")
            )));
        }
        let top = self.files[writer.file].logical == logical;
        let entry = self.enter(writer, module, Some(&block.parsed));
        for declared in &block.declares {
            let name = &declared.name;
            let child = child(&logical, name);
            if self.single_file && (declared.path.is_some() || declared.inline.is_none()) {
                return Err(invalid(format!(
                    "{}: module `{name}` would load another file, but a single-file package \
                     is one file; write `mod {name} {{ .. }}` here, or make it a package with \
                     a Proverb.toml",
                    file.display()
                )));
            }
            let (source, directory) = self.source(&file, top, child_dir, declared)?;
            let block = declared.kind.map(|kind| SpecBlock {
                kind,
                declared_in: entry,
                name_at: declared.name_at,
                unloaded: self.pair(&child, kind, source.as_ref().map(|(at, _)| at)),
            });
            let unloaded = block.as_ref().is_some_and(|b| b.unloaded.is_some());
            let (canonical, physical_path) = match source {
                Some((canonical, source)) if !unloaded => (Some(canonical), source),
                _ => (None, file.clone()),
            };
            let module = ModuleInput {
                logical_path: child,
                physical_path,
                visibility: declared.visibility,
                declared_in: Some((entry, declared.name_at)),
                block,
            };
            if unloaded {
                // An entry with no items, so that its declaration can be
                // reported.
                self.enter(writer, module, None);
            } else if let Some(inline) = &declared.inline {
                self.module(writer, inline, &directory, module)?;
            } else {
                let canonical = canonical.expect("a module has a source");
                self.file(canonical, &directory, module)?;
            }
        }
        match &block.error {
            Some(error) => Err(invalid(error)),
            None => Ok(()),
        }
    }

    /// The file that a declaration names, without links and as it is
    /// written, unless the module is written there, and the directory of
    /// the modules inside it. `top` for a declaration at the top of `file`.
    fn source(
        &mut self,
        file: &Path,
        top: bool,
        child_dir: &Path,
        declared: &Declared,
    ) -> io::Result<(Option<(PathBuf, PathBuf)>, PathBuf)> {
        let inline = declared.inline.is_some();
        let Some(path) = &declared.path else {
            let directory = child_dir.join(&declared.name);
            if inline {
                return Ok((None, directory));
            }
            let source = self.beside(child_dir, &directory, &declared.name)?;
            return Ok((Some((self.canonical(&source)?, source)), directory));
        };
        let base = match top {
            true => file.parent().expect("module file has a parent"),
            false => child_dir,
        };
        let source = base.join(path);
        if inline {
            return Ok((None, source));
        }
        let missing = |error: io::Error| match error.kind() {
            ErrorKind::NotFound => {
                invalid(format!("module path does not exist: {}", source.display()))
            }
            _ => error,
        };
        let canonical = self.canonical(&source).map_err(missing)?;
        let directory = source.parent().expect("module file has a parent");
        let directory = directory.to_owned();
        Ok((Some((canonical, source)), directory))
    }

    /// The one file that `mod name;` stands for.
    fn beside(&mut self, child_dir: &Path, directory: &Path, name: &str) -> io::Result<PathBuf> {
        let flat = child_dir.join(format!("{name}.prvb"));
        let nested = directory.join("mod.prvb");
        let found = (self.sources.exists(&flat)?, self.sources.exists(&nested)?);
        match found {
            (true, false) => Ok(flat),
            (false, true) => Ok(nested),
            (false, false) => Err(invalid(format!(
                "module `{name}` has no source at {} or {}",
                flat.display(),
                nested.display()
            ))),
            (true, true) => Err(invalid(format!(
                "module `{name}` has two sources at {} and {}",
                flat.display(),
                nested.display()
            ))),
        }
    }

    /// Pair a block of a module with a spec with the blocks already loaded
    /// for it, and say why it is not loaded, if it is not (`mod.spec`).
    fn pair(
        &mut self,
        logical: &[String],
        kind: BlockKind,
        loaded: Option<&PathBuf>,
    ) -> Option<Unloaded> {
        let blocks = self.blocks.entry(logical.to_vec()).or_default();
        let unloaded = match kind {
            BlockKind::Spec => None,
            BlockKind::Implementation => {
                let spec = blocks.iter().find(|(k, _)| *k == BlockKind::Spec);
                match spec {
                    None => Some(Unloaded::NoSpec),
                    Some(_) if blocks.iter().any(|(k, _)| *k == BlockKind::Implementation) => {
                        Some(Unloaded::SecondImplementation)
                    }
                    Some((_, spec_file)) if loaded.is_some() && spec_file.as_ref() == loaded => {
                        Some(Unloaded::SameFile)
                    }
                    Some(_) => None,
                }
            }
        };
        if unloaded.is_none() {
            blocks.push((kind, loaded.cloned()));
        }
        unloaded
    }
}

/// The file whose modules are entered, and where the last load had them.
struct Writer {
    file: usize,
    last: std::vec::IntoIter<usize>,
}

fn module_visibility(
    modifier: Node<'_>,
    text: &str,
    logical: &[String],
    file: &Path,
) -> Result<Vis, String> {
    Vis::in_module(modifier, text, logical).ok_or_else(|| {
        format!(
            "{}: visibility restriction must name an ancestor: {}",
            file.display(),
            modifier.text(text)
        )
    })
}

fn path_attribute(item: Node<'_>, text: &SourceText) -> Result<Option<PathBuf>, String> {
    let mut path = None;
    for attr in item.children().filter(|n| n.kind() == Kind::Attr) {
        let parts = attr.children().collect::<Vec<_>>();
        if !parts.first().is_some_and(|n| n.text(text) == "path") {
            continue;
        }
        let [_, eq, value] = parts.as_slice() else {
            return Err("expected #[path = \"file\"]".into());
        };
        if eq.kind() != Kind::Eq || value.kind() != Kind::Str || path.is_some() {
            return Err("expected one path attribute with a string literal".into());
        }
        let value = PathBuf::from(decode_string(value.text(text))?);
        if value.is_absolute() {
            return Err("a module path must be relative".into());
        }
        path = Some(value);
    }
    Ok(path)
}

/// Load the crate once.
fn load(
    package: PathBuf,
    root: &Path,
    name: &str,
    cfg: &Configuration,
    single_file: bool,
    standard: bool,
    sources: &mut dyn Sources,
) -> io::Result<OrganizedCrate> {
    let mut loader = Loader::new(sources, package, cfg, single_file, None);
    loader.root(root)?;
    Ok(OrganizedCrate::of(name, standard, loader.rows))
}

pub fn read_crate(
    package: &Path,
    root: &Path,
    name: &str,
    cfg: &Configuration,
) -> io::Result<OrganizedCrate> {
    read_crate_with_parser(package, root, name, cfg, |_, text| parse_module(text))
}

pub fn read_crate_with_parser(
    package: &Path,
    root: &Path,
    name: &str,
    cfg: &Configuration,
    parse: impl FnMut(&Path, &SourceText) -> Parsed,
) -> io::Result<OrganizedCrate> {
    let mut sources = FileSystem::new(parse);
    let package = package.canonicalize()?;
    load(package, root, name, cfg, false, false, &mut sources)
}

/// Read the one-file crate of a single-file package (`pkg.script`), whose
/// root is `file`. Out-of-line modules are errors.
pub fn read_script_with_parser(
    file: &Path,
    name: &str,
    cfg: &Configuration,
    parse: impl FnMut(&Path, &SourceText) -> Parsed,
) -> io::Result<OrganizedCrate> {
    let file = file.canonicalize()?;
    let (Some(package), Some(root)) = (file.parent(), file.file_name()) else {
        return Err(invalid("a single-file package names a file"));
    };
    let (package, root) = (package.to_owned(), Path::new(root));
    let mut sources = FileSystem::new(parse);
    load(package, root, name, cfg, true, false, &mut sources)
}

/// Read a one-file crate named `name` from `text` alone, as a single-file
/// package (`pkg.script`) whose root holds that text is read: what a
/// build of the organized layout resolves beside the library when no
/// package is on disk (the sysroot's own build of the library).
pub fn read_embedded_script(
    name: &str,
    text: &str,
    cfg: &Configuration,
) -> io::Result<OrganizedCrate> {
    let package = PathBuf::from(name);
    let root = Path::new("main.prvb");
    let mut sources = Embedded {
        texts: BTreeMap::from([(package.join(root), text.to_string())]),
        parse: |_: &Path, text: &SourceText| parse_module(text),
    };
    // read from memory, but not the library
    load(package, root, name, cfg, true, false, &mut sources)
}

/// Read a standard library from its source texts, given by path relative to
/// `package`, the directory they are shown under. `parsed` holds the trees
/// of the sources, in their order: the caller parses them together, and the
/// module traversal here stays the ordinary deterministic one.
pub(crate) fn read_embedded_standard(
    name: &str,
    package: PathBuf,
    texts: Vec<(String, String)>,
    parsed: Vec<Parsed>,
    cfg: &Configuration,
) -> io::Result<OrganizedCrate> {
    let mut ready: BTreeMap<_, _> = texts
        .iter()
        .map(|(path, _)| package.join(path))
        .zip(parsed)
        .collect();
    let mut sources = Embedded {
        texts: texts
            .into_iter()
            .map(|(path, text)| (package.join(path), text))
            .collect(),
        parse: |path: &Path, text: &SourceText| {
            ready.remove(path).unwrap_or_else(|| parse_module(text))
        },
    };
    let root = Path::new("lib.prvb");
    load(package, root, name, cfg, false, true, &mut sources)
}
