//! Explicit module file discovery, before constructing the resolver world.

use crate::source::{PackageSource, Vis};
use proverb_syntax::configuration::{Configuration, decode_string, select};
use proverb_syntax::{Kind, Node, Parsed, Span, parse_module};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

/// The std build script and the resolver must select exactly the same files.
pub fn standard_configuration(test: bool) -> Configuration {
    let mut cfg = Configuration::default();
    let flag = proverb_syntax::configuration::Atom::Flag("test".into());
    cfg.declared.insert(flag.clone());
    if test {
        cfg.enabled.insert(flag);
    }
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
#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, Debug, PartialEq, Eq)]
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

#[derive(Clone)]
pub struct OrganizedCrate {
    pub source: PackageSource,
    pub parsed: Vec<Parsed>,
    pub modules: Vec<ModuleInput>,
}

/// A physical root can reuse its selected syntax. External modules are
/// always rediscovered before reusing the root in a multi-file package. Paths
/// and package boundaries are still checked by Loader::file on every read.
/// A tree from a different configuration is never substituted.
#[derive(Default)]
pub struct RootProjection {
    prior: Option<Projection>,
    leaves: BTreeMap<PathBuf, Leaf>,
    external_hits: usize,
    external_misses: usize,
    reused: bool,
}

// Only clean external files with no selected module declarations.
// Keep exactly one generation. Visibility inside a leaf depends on its
// logical path, while its parent supplies the current declaration span.
struct Leaf {
    logical: Vec<String>,
    text: proverb_syntax::SourceText,
    raw: proverb_syntax::Tree,
    configuration: Configuration,
    parsed: Parsed,
}

struct Projection {
    // Keep declarations for rediscovery even though module_items strips them.
    external: Option<Parsed>,
    raw: proverb_syntax::Tree,
    configuration: Configuration,
    module: ModuleInput,
    parsed: Parsed,
}

/// The selection of `raw`, from the selection `parsed` of `old`, when `raw`
/// is a revision of `old` inside one function.
fn follow(
    old: &proverb_syntax::Tree,
    raw: &proverb_syntax::Tree,
    parsed: &Parsed,
) -> Option<Parsed> {
    let mut parsed = parsed.clone();
    if old.shares_layout(raw) {
        return Some(parsed);
    }
    let (edit, tree) = if let Some(edit) = raw.edit_since(old) {
        (edit, parsed.tree.project_edit(edit))
    } else {
        let body = raw.body_since(old)?;
        (body.bytes(), raw.project_body(old, &parsed.tree))
    };
    parsed.tree = tree?;
    if let Some(ordinals) = &mut parsed.ordinals {
        for (start, _) in std::sync::Arc::make_mut(ordinals) {
            *start = edit.span(Span::new(*start, *start)).start;
        }
    }
    Some(parsed)
}

impl Projection {
    fn advance(&mut self, raw: &proverb_syntax::Tree) -> bool {
        if self.raw.shares_layout(raw) {
            return true;
        }
        let Some(parsed) = follow(&self.raw, raw, &self.parsed) else {
            return false;
        };
        if let Some(items) = &self.external {
            let Some(items) = follow(&self.raw, raw, items) else {
                return false;
            };
            self.external = Some(items);
        }
        self.parsed = parsed;
        self.raw = raw.clone();
        true
    }
}

impl RootProjection {
    /// Reused and recomputed external file projections on the last read.
    pub fn external_work(&self) -> (usize, usize) {
        (self.external_hits, self.external_misses)
    }

    pub fn reused(&self) -> bool {
        self.reused
    }

    /// The parser must pair each raw tree with its exact source. Share
    /// arrays between distinct texts only through syntax::reparse_module,
    /// which preserves them solely for integer expression edits.
    pub fn read(
        &mut self,
        package: &Path,
        root: &Path,
        name: &str,
        cfg: &Configuration,
        mut parse: impl FnMut(&Path, &str) -> Parsed,
    ) -> io::Result<OrganizedCrate> {
        self.read_with(
            package,
            root,
            name,
            cfg,
            |path| fs::read_to_string(path).map(Into::into),
            |path, text| parse(path, text),
        )
    }

    /// Read a request's source snapshot after the ordinary path checks.
    pub fn read_with(
        &mut self,
        package: &Path,
        root: &Path,
        name: &str,
        cfg: &Configuration,
        mut read: impl FnMut(&Path) -> io::Result<proverb_syntax::SourceText>,
        mut parse: impl FnMut(&Path, &proverb_syntax::SourceText) -> Parsed,
    ) -> io::Result<OrganizedCrate> {
        self.reused = false;
        self.external_hits = 0;
        self.external_misses = 0;
        load(
            package.canonicalize()?,
            root,
            name,
            None,
            cfg,
            &mut parse,
            false,
            Some(self),
            Some(&mut read),
        )
    }
}

type SourceReader<'a> = &'a mut dyn FnMut(&Path) -> io::Result<proverb_syntax::SourceText>;

struct Loader<'a> {
    read: Option<SourceReader<'a>>,
    projection: Option<&'a mut RootProjection>,
    prior_leaves: BTreeMap<PathBuf, Leaf>,
    package: PathBuf,
    embedded: Option<BTreeMap<PathBuf, String>>,
    configuration: &'a Configuration,
    out: OrganizedCrate,
    ancestors: Vec<PathBuf>,
    definitions: BTreeSet<Vec<String>>,
    /// the loaded blocks of each module with a spec, and the file each
    /// loaded from, if any
    blocks: BTreeMap<Vec<String>, Vec<(BlockKind, Option<PathBuf>)>>,
    texts: BTreeMap<PathBuf, proverb_syntax::SourceText>,
    parse: &'a mut dyn FnMut(&Path, &proverb_syntax::SourceText) -> Parsed,
    /// the entry declaring the module whose items are loaded next, and the
    /// module's name there
    declaring: Option<(usize, Span)>,
    /// A single-file package (`pkg.script.modules`): its root is the only
    /// file, and the only one that may carry an embedded manifest.
    single_file: bool,
}

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(ErrorKind::InvalidInput, message.into())
}

impl Loader<'_> {
    fn canonical_file(&self, file: &Path) -> io::Result<PathBuf> {
        if let Some(embedded) = &self.embedded {
            let mut canonical = PathBuf::new();
            for component in file.components() {
                match component {
                    std::path::Component::CurDir => {}
                    std::path::Component::ParentDir => {
                        if !canonical.pop() {
                            return Err(invalid("module file is outside its package"));
                        }
                    }
                    component => canonical.push(component),
                }
            }
            if !canonical.starts_with(&self.package) {
                return Err(invalid("module file is outside its package"));
            }
            return embedded
                .contains_key(&canonical)
                .then_some(canonical)
                .ok_or_else(|| {
                    io::Error::new(
                        ErrorKind::NotFound,
                        format!("no module source at {}", file.display()),
                    )
                });
        }
        let canonical = file.canonicalize()?;
        let relative = canonical.strip_prefix(&self.package).map_err(|_| {
            invalid(format!(
                "module source is outside its package: {}",
                file.display()
            ))
        })?;
        let mut ancestor = self.package.clone();
        for part in relative.parent().into_iter().flat_map(Path::components) {
            ancestor.push(part);
            if ancestor.join("Proverb.toml").exists() {
                return Err(invalid(format!(
                    "module file {} crosses a nested package",
                    file.display()
                )));
            }
        }
        Ok(canonical)
    }

    fn file(
        &mut self,
        file: &Path,
        child_dir: &Path,
        logical: Vec<String>,
        visibility: Vis,
        block: Option<SpecBlock>,
    ) -> io::Result<()> {
        let canonical = self.canonical_file(file)?;
        if self.ancestors.contains(&canonical) {
            return Err(invalid(format!(
                "recursive module inclusion of {}",
                file.display()
            )));
        }
        let text = match self.texts.get(&canonical) {
            Some(text) => text.clone(),
            None => {
                let text = match &self.embedded {
                    Some(files) => files[&canonical].clone().into(),
                    None => match &mut self.read {
                        Some(read) => read(&canonical)?,
                        None => fs::read_to_string(&canonical)?.into(),
                    },
                };
                self.texts.insert(canonical.clone(), text.clone());
                text
            }
        };
        let raw = (self.parse)(&canonical, &text);
        let root = logical.is_empty() && self.ancestors.is_empty() && raw.diags.is_empty();
        // Rediscover paths and read the current source before consulting
        // previous selection. A shared layout alone permits token edits.
        let external = !self.ancestors.is_empty() && block.is_none() && self.projection.is_some();
        let cacheable = external && raw.diags.is_empty() && raw.ordinals.is_none();
        if external && let Some(session) = &mut self.projection {
            if cacheable
                && let Some((path, mut old)) = self.prior_leaves.remove_entry(file)
                && old.logical == logical
                && old.configuration == *self.configuration
                && let Some(parsed) = follow(&old.raw, &raw.tree, &old.parsed)
            {
                debug_assert!({
                    let fresh = select(raw.clone(), &text, self.configuration);
                    parsed.tree.same_layout(&fresh.tree) && parsed.ordinals == fresh.ordinals
                });
                if old.text == text {
                    session.external_hits += 1;
                } else {
                    session.external_misses += 1;
                }
                (old.raw, old.text) = (raw.tree, text.clone());
                old.parsed = parsed.clone();
                session.leaves.insert(path, old);
                self.register(&logical, file, &text, visibility, None)?;
                self.out.parsed.push(parsed);
                return Ok(());
            }
            session.external_misses += 1;
        }
        let mut selected = None;
        if root
            && let Some(session) = &mut self.projection
            && let Some(old) = &mut session.prior
            && old.module.physical_path == file
            && old.configuration == *self.configuration
            && old.advance(&raw.tree)
        {
            if let Some(items) = &old.external {
                selected = Some(items.clone());
            } else {
                self.out
                    .source
                    .files
                    .push((file.display().to_string(), text));
                self.out.modules.push(old.module.clone());
                self.out.parsed.push(old.parsed.clone());
                session.reused = true;
                return Ok(());
            }
        }
        let layout = raw.tree.clone();
        let reused = selected.is_some();
        let parsed = selected.unwrap_or_else(|| select(raw, &text, self.configuration));
        let embedded_manifest = parsed
            .tree
            .root()
            .children()
            .any(|n| n.kind() == Kind::Frontmatter);
        if embedded_manifest && !(self.single_file && logical.is_empty()) {
            return Err(invalid(format!(
                "{}: an embedded manifest is read only at the top of a single-file package; \
                 this file belongs to a package with a Proverb.toml",
                file.display()
            )));
        }
        let entry = self.out.modules.len();
        self.ancestors.push(canonical);
        let result = self.items(
            &text,
            &parsed,
            parsed.tree.root(),
            file,
            child_dir,
            logical,
            visibility,
            true,
            block,
        );
        self.ancestors.pop();
        if cacheable
            && result.is_ok()
            && parsed.diags.is_empty()
            && self.out.modules.len() == entry + 1
            && parsed
                .tree
                .root()
                .children()
                .all(|n| !n.kind().is_module_declaration())
            && let Some(session) = &mut self.projection
        {
            session.leaves.insert(
                file.to_owned(),
                Leaf {
                    logical: self.out.modules[entry].logical_path.clone(),
                    text,
                    raw: layout.clone(),
                    configuration: self.configuration.clone(),
                    parsed: self.out.parsed[entry].clone(),
                },
            );
        }
        if root && let Some(session) = &mut self.projection {
            // Selection strips module declarations. Preserve the body edit
            // on that selected root only after ordinary file discovery.
            // Never project across an inline module or a spec block.
            let modules = || {
                parsed
                    .tree
                    .root()
                    .children()
                    .filter(|n| n.kind().is_module_declaration())
            };
            let external = self.out.modules.len() > 1;
            let eligible = result.is_ok()
                && parsed.diags.is_empty()
                && modules()
                    .all(|m| m.kind() == Kind::ModItem && m.child(Kind::ItemList).is_none())
                && (external || modules().count() == 0);
            if eligible
                && external
                && let Some(old) = &mut session.prior
                && reused
                && old.module == self.out.modules[0]
            {
                self.out.parsed[0] = old.parsed.clone();
                session.reused = true;
                return result;
            }
            session.prior = eligible.then(|| Projection {
                external: external.then_some(parsed),
                raw: layout,
                configuration: self.configuration.clone(),
                parsed: self.out.parsed[0].clone(),
                module: self.out.modules[0].clone(),
            });
        }
        result
    }

    // Apply discovery constraints and attach current parent metadata
    // even when the selected leaf has already been validated.
    fn register(
        &mut self,
        logical: &[String],
        file: &Path,
        text: &proverb_syntax::SourceText,
        visibility: Vis,
        block: Option<SpecBlock>,
    ) -> io::Result<usize> {
        if logical.len() >= 256 {
            return Err(invalid("module nesting exceeds 255 levels"));
        }
        // the blocks of a module with a spec are paired, and reported, by
        // `mod.spec`; a plain module is declared once
        if block.is_none() && !self.definitions.insert(logical.to_vec()) {
            return Err(invalid(format!(
                "module {} is declared twice",
                logical.join("::")
            )));
        }
        self.out
            .source
            .files
            .push((file.display().to_string(), text.clone()));
        let entry = self.out.modules.len();
        let declared_in = self.declaring.take();
        self.out.modules.push(ModuleInput {
            logical_path: logical.to_vec(),
            physical_path: file.to_path_buf(),
            visibility,
            declared_in,
            block,
        });
        Ok(entry)
    }

    #[allow(clippy::too_many_arguments)]
    fn items(
        &mut self,
        text: &proverb_syntax::SourceText,
        parsed: &Parsed,
        items: Node<'_>,
        file: &Path,
        child_dir: &Path,
        logical: Vec<String>,
        visibility: Vis,
        include_diagnostics: bool,
        block: Option<SpecBlock>,
    ) -> io::Result<()> {
        let entry = self.register(&logical, file, text, visibility, block)?;
        let tree = parsed.tree.module_items(items);
        if parsed.diags.is_empty() {
            for modifier in tree.all().filter(|n| n.kind() == Kind::Vis) {
                module_visibility(modifier, text, &logical, file)?;
            }
        }
        self.out.parsed.push(Parsed {
            tree,
            diags: if include_diagnostics {
                parsed.diags.clone()
            } else {
                vec![]
            },
            comments: vec![],
            ordinals: parsed.ordinals.clone(),
        });
        if !parsed.diags.is_empty() {
            return Ok(());
        }
        // Plain modules and specs first, so that an implementation is
        // paired with a spec written after it.
        let declarations = items
            .children()
            .filter(|n| matches!(n.kind(), Kind::ModItem | Kind::SpecModItem))
            .chain(items.children().filter(|n| n.kind() == Kind::ImplModItem));
        for declaration in declarations {
            // the name is the last word before the body or `;`
            let Some(name_node) = declaration
                .children()
                .filter(|n| n.kind() == Kind::Ident)
                .last()
            else {
                continue;
            };
            let name = name_node.text(text);
            let mut child = logical.clone();
            child.push(name.into());
            let visibility = declaration
                .child(Kind::Vis)
                .map(|modifier| module_visibility(modifier, text, &logical, file))
                .transpose()?
                .unwrap_or(Vis::File);
            let path = path_attribute(declaration, text)?;
            let body = declaration.child(Kind::ItemList);
            let kind = match declaration.kind() {
                Kind::SpecModItem => Some(BlockKind::Spec),
                Kind::ImplModItem => Some(BlockKind::Implementation),
                _ => None,
            };
            self.declaring = Some((entry, name_node.span()));
            let mut block = kind.map(|kind| SpecBlock {
                kind,
                declared_in: entry,
                name_at: name_node.span(),
                unloaded: None,
            });
            if self.single_file && (path.is_some() || body.is_none()) {
                return Err(invalid(format!(
                    "{}: module `{name}` would load another file, but a single-file package \
                     is one file; write `mod {name} {{ .. }}` here, or make it a package with \
                     a Proverb.toml",
                    file.display()
                )));
            }
            if let Some(body) = body {
                let dir = match path {
                    Some(path) => {
                        let base = if items.kind() == Kind::File {
                            file.parent().expect("module file has a parent")
                        } else {
                            child_dir
                        };
                        base.join(path)
                    }
                    None => child_dir.join(name),
                };
                if let Some(b) = &mut block {
                    b.unloaded = self.pair(&child, b.kind, None);
                    if b.unloaded.is_some() {
                        self.unloaded(file, text, child, visibility, block);
                        continue;
                    }
                }
                self.items(
                    text, parsed, body, file, &dir, child, visibility, false, block,
                )?;
            } else if let Some(path) = path {
                let dir = if items.kind() == Kind::File {
                    file.parent().expect("module file has a parent")
                } else {
                    child_dir
                };
                let source = dir.join(path);
                if let Err(error) = self.canonical_file(&source) {
                    if error.kind() == ErrorKind::NotFound {
                        return Err(invalid(format!(
                            "module path does not exist: {}",
                            source.display()
                        )));
                    }
                    return Err(error);
                }
                if let Some(b) = &mut block {
                    let canonical = self.canonical_file(&source)?;
                    b.unloaded = self.pair(&child, b.kind, Some(canonical));
                    if b.unloaded.is_some() {
                        self.unloaded(file, text, child, visibility, block);
                        continue;
                    }
                }
                self.file(
                    &source,
                    source.parent().expect("module file has a parent"),
                    child,
                    visibility,
                    block,
                )?;
            } else {
                let flat = child_dir.join(format!("{name}.prvb"));
                let dir = child_dir.join(name);
                let nested = dir.join("mod.prvb");
                let exists = |path: &Path| {
                    if self.embedded.is_none() {
                        return path.try_exists();
                    }
                    match self.canonical_file(path) {
                        Ok(_) => Ok(true),
                        Err(error) if error.kind() == ErrorKind::NotFound => Ok(false),
                        Err(error) => Err(error),
                    }
                };
                let source = match (exists(&flat)?, exists(&nested)?) {
                    (true, false) => flat,
                    (false, true) => nested,
                    (false, false) => {
                        return Err(invalid(format!(
                            "module `{name}` has no source at {} or {}",
                            flat.display(),
                            nested.display()
                        )));
                    }
                    (true, true) => {
                        return Err(invalid(format!(
                            "module `{name}` has two sources at {} and {}",
                            flat.display(),
                            nested.display()
                        )));
                    }
                };
                if let Some(b) = &mut block {
                    let canonical = self.canonical_file(&source)?;
                    b.unloaded = self.pair(&child, b.kind, Some(canonical));
                    if b.unloaded.is_some() {
                        self.unloaded(file, text, child, visibility, block);
                        continue;
                    }
                }
                self.file(&source, &dir, child, visibility, block)?;
            }
        }
        Ok(())
    }
}

impl Loader<'_> {
    /// Pair a block of a module with a spec with the blocks already loaded
    /// for it, and say why it is not loaded, if it is not (`mod.spec`).
    fn pair(
        &mut self,
        logical: &[String],
        kind: BlockKind,
        loaded: Option<PathBuf>,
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
                    Some((_, spec_file))
                        if loaded.is_some() && spec_file.as_ref() == loaded.as_ref() =>
                    {
                        Some(Unloaded::SameFile)
                    }
                    Some(_) => None,
                }
            }
        };
        if unloaded.is_none() {
            blocks.push((kind, loaded));
        }
        unloaded
    }

    /// An entry for a block whose items are not loaded, so that its
    /// declaration can be reported.
    fn unloaded(
        &mut self,
        file: &Path,
        text: &str,
        logical: Vec<String>,
        visibility: Vis,
        block: Option<SpecBlock>,
    ) {
        self.out
            .source
            .files
            .push((file.display().to_string(), text.into()));
        self.out.parsed.push(Parsed {
            diags: vec![],
            comments: vec![],
            ..proverb_syntax::parse_module("")
        });
        let declared_in = block.as_ref().map(|b| (b.declared_in, b.name_at));
        self.out.modules.push(ModuleInput {
            logical_path: logical,
            physical_path: file.to_path_buf(),
            visibility,
            declared_in,
            block,
        });
    }
}

fn module_visibility(
    modifier: Node<'_>,
    text: &str,
    logical: &[String],
    file: &Path,
) -> io::Result<Vis> {
    Vis::in_module(modifier, text, logical).ok_or_else(|| {
        invalid(format!(
            "{}: visibility restriction must name an ancestor: {}",
            file.display(),
            modifier.text(text)
        ))
    })
}

fn path_attribute(
    item: Node<'_>,
    text: &proverb_syntax::SourceText,
) -> io::Result<Option<PathBuf>> {
    let mut path = None;
    for attr in item.children().filter(|n| n.kind() == Kind::Attr) {
        let parts = attr.children().collect::<Vec<_>>();
        if !parts.first().is_some_and(|n| n.text(text) == "path") {
            continue;
        }
        let [_, eq, value] = parts.as_slice() else {
            return Err(invalid("expected #[path = \"file\"]"));
        };
        if eq.kind() != Kind::Eq || value.kind() != Kind::Str || path.is_some() {
            return Err(invalid("expected one path attribute with a string literal"));
        }
        let value = PathBuf::from(decode_string(value.text(text)).map_err(invalid)?);
        if value.is_absolute() {
            return Err(invalid("a module path must be relative"));
        }
        path = Some(value);
    }
    Ok(path)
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
    mut parse: impl FnMut(&Path, &proverb_syntax::SourceText) -> Parsed,
) -> io::Result<OrganizedCrate> {
    load(
        package.canonicalize()?,
        root,
        name,
        None,
        cfg,
        &mut parse,
        false,
        None,
        None,
    )
}

/// Read the one-file crate of a single-file package (`pkg.script`), whose
/// root is `file`. Out-of-line modules are errors.
pub fn read_script_with_parser(
    file: &Path,
    name: &str,
    cfg: &Configuration,
    mut parse: impl FnMut(&Path, &proverb_syntax::SourceText) -> Parsed,
) -> io::Result<OrganizedCrate> {
    let file = file.canonicalize()?;
    let (Some(package), Some(root)) = (file.parent(), file.file_name()) else {
        return Err(invalid("a single-file package names a file"));
    };
    load(
        package.to_path_buf(),
        Path::new(root),
        name,
        None,
        cfg,
        &mut parse,
        true,
        None,
        None,
    )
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
    let embedded = BTreeMap::from([(package.join(root), text.to_string())]);
    let mut out = load(
        package,
        root,
        name,
        Some(embedded),
        cfg,
        &mut |_, text| parse_module(text),
        true,
        None,
        None,
    )?;
    // read from memory, but not the library
    out.source.standard = false;
    Ok(out)
}

/// Read a standard library from its source texts, given by path relative to
/// `package`, the directory they are shown under. `parsed` holds the trees
/// of the sources, in their order: the caller parses them together, and the
/// module traversal here stays the ordinary deterministic one.
pub(crate) fn read_embedded_standard(
    name: &str,
    package: PathBuf,
    sources: Vec<(String, String)>,
    parsed: Vec<Parsed>,
    cfg: &Configuration,
) -> io::Result<OrganizedCrate> {
    let mut ready: BTreeMap<_, _> = sources
        .iter()
        .map(|(path, _)| package.join(path))
        .zip(parsed)
        .collect();
    let embedded = sources
        .into_iter()
        .map(|(path, text)| (package.join(path), text))
        .collect();
    load(
        package,
        Path::new("lib.prvb"),
        name,
        Some(embedded),
        cfg,
        &mut |path, text| ready.remove(path).unwrap_or_else(|| parse_module(text)),
        false,
        None,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn load<'a>(
    package: PathBuf,
    root: &Path,
    name: &str,
    embedded: Option<BTreeMap<PathBuf, String>>,
    cfg: &'a Configuration,
    parse: &'a mut dyn FnMut(&Path, &proverb_syntax::SourceText) -> Parsed,
    single_file: bool,
    mut projection: Option<&'a mut RootProjection>,
    read: Option<SourceReader<'a>>,
) -> io::Result<OrganizedCrate> {
    let root = package.join(root);
    let mut loader = Loader {
        read,
        prior_leaves: projection
            .as_mut()
            .map(|p| std::mem::take(&mut p.leaves))
            .unwrap_or_default(),
        projection,
        package,
        configuration: cfg,
        out: OrganizedCrate {
            source: PackageSource {
                layout: Default::default(),
                name: name.into(),
                standard: embedded.is_some(),
                shown_under: String::new(),
                files: vec![],
            },
            parsed: vec![],
            modules: vec![],
        },
        embedded,
        ancestors: vec![],
        definitions: BTreeSet::new(),
        blocks: BTreeMap::new(),
        declaring: None,
        texts: BTreeMap::new(),
        parse,
        single_file,
    };
    loader.file(
        &root,
        root.parent()
            .ok_or_else(|| invalid("crate root has no parent"))?,
        vec![],
        Vis::Public,
        None,
    )?;
    Ok(loader.out)
}
