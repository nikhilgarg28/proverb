//! Packages, modules, files and the declarations in them.
//!
//! The loader supplies each module identity. Fixture paths are diagnostic
//! names, independent of the host filesystem.

use crate::names;
use crate::organization::ModuleInput;
use crate::resolve::Def;
use proverb_syntax::hash::{FastMap, FastSet};
use proverb_syntax::{Kind, Node, Parsed, Span};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub struct PackageId(pub u32);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub struct ModuleId(pub u32);
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct FileId(pub u32);
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ItemId(pub u32);

/// How files and items are written while a [`codec::Codec`] is set:
/// by an index into a table the codec keeps, such as one of identities,
/// so that a stored value does not depend on this build's numbering
/// (RFC 0056). Without one, by number.
pub mod codec {
    use super::{FileId, ItemId};
    use std::cell::RefCell;

    pub trait Codec {
        fn into_any(self: Box<Self>) -> Box<dyn std::any::Any>;
        fn write_file(&mut self, file: FileId) -> Option<u32>;
        fn write_item(&mut self, item: ItemId) -> Option<u32>;
        fn read_file(&mut self, index: u32) -> Option<FileId>;
        fn read_item(&mut self, index: u32) -> Option<ItemId>;
    }

    thread_local! {
        static CODEC: RefCell<Option<Box<dyn Codec>>> = const { RefCell::new(None) };
    }

    /// Run `f` with `codec` translating every file and item it writes or
    /// reads on this thread; the codec is given back with the result.
    pub fn with<C: Codec + 'static, R>(codec: C, f: impl FnOnce() -> R) -> (R, C) {
        let previous = CODEC.with(|c| c.borrow_mut().replace(Box::new(codec)));
        let result = f();
        let codec = CODEC
            .with(|c| std::mem::replace(&mut *c.borrow_mut(), previous))
            .expect("the codec is still set");
        let codec = codec
            .into_any()
            .downcast::<C>()
            .expect("the codec set is the one given");
        (result, *codec)
    }

    pub(super) fn write(file: Option<FileId>, item: Option<ItemId>) -> Result<Option<u32>, ()> {
        CODEC.with(|c| match c.borrow_mut().as_mut() {
            None => Ok(None),
            Some(codec) => match (file, item) {
                (Some(file), _) => codec.write_file(file).map(Some).ok_or(()),
                (_, Some(item)) => codec.write_item(item).map(Some).ok_or(()),
                _ => Err(()),
            },
        })
    }

    pub(super) fn read(index: u32, file: bool) -> Result<u32, ()> {
        CODEC.with(|c| match c.borrow_mut().as_mut() {
            None => Ok(index),
            Some(codec) => if file {
                codec.read_file(index).map(|f| f.0)
            } else {
                codec.read_item(index).map(|i| i.0)
            }
            .ok_or(()),
        })
    }
}

impl serde::Serialize for FileId {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match codec::write(Some(*self), None) {
            Ok(index) => s.serialize_u32(index.unwrap_or(self.0)),
            Err(()) => Err(serde::ser::Error::custom("a file with no identity")),
        }
    }
}

impl<'de> serde::Deserialize<'de> for FileId {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let index = u32::deserialize(d)?;
        codec::read(index, true)
            .map(FileId)
            .map_err(|()| serde::de::Error::custom("a file that is gone"))
    }
}

impl serde::Serialize for ItemId {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        match codec::write(None, Some(*self)) {
            Ok(index) => s.serialize_u32(index.unwrap_or(self.0)),
            Err(()) => Err(serde::ser::Error::custom("an item with no identity")),
        }
    }
}

impl<'de> serde::Deserialize<'de> for ItemId {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let index = u32::deserialize(d)?;
        codec::read(index, false)
            .map(ItemId)
            .map_err(|()| serde::de::Error::custom("an item that is gone"))
    }
}

pub use crate::source::{Layout, PackageSource, Vis};

#[derive(Clone, Copy, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub enum ItemKind {
    Fn,
    Struct,
    Enum,
    Union,
    Interface,
    Type,
    Const,
    Static,
    Prop,
    Perm,
    /// `macro fn` (`macro.fn`): in the namespace of functions, used as
    /// `name!(..)`
    Macro,
}

impl ItemKind {
    pub fn of(kind: Kind) -> Option<ItemKind> {
        Some(match kind {
            Kind::FnItem => ItemKind::Fn,
            Kind::StructItem => ItemKind::Struct,
            Kind::EnumItem => ItemKind::Enum,
            Kind::UnionItem => ItemKind::Union,
            Kind::TraitItem => ItemKind::Interface,
            Kind::TypeItem => ItemKind::Type,
            Kind::ConstItem => ItemKind::Const,
            Kind::StaticItem => ItemKind::Static,
            Kind::PropItem => ItemKind::Prop,
            Kind::PermItem => ItemKind::Perm,
            Kind::MacroItem => ItemKind::Macro,
            _ => return None,
        })
    }

    pub fn noun(self) -> &'static str {
        match self {
            ItemKind::Fn => "function",
            ItemKind::Macro => "macro",
            ItemKind::Struct => "struct",
            ItemKind::Enum => "enum",
            ItemKind::Union => "union",
            ItemKind::Interface => "trait",
            ItemKind::Type => "type",
            ItemKind::Const => "constant",
            ItemKind::Static => "static",
            ItemKind::Prop => "proposition",
            ItemKind::Perm => "permission",
        }
    }
}

/// A declaration with a name of its module.
#[derive(serde::Serialize, serde::Deserialize, Clone)]
pub struct Item {
    pub name: String,
    pub kind: ItemKind,
    pub vis: Vis,
    pub module: ModuleId,
    pub file: FileId,
    /// the element of the file's tree that is the declaration
    pub node: u32,
    /// where its name is written
    pub name_span: Span,
    /// the variants of an enum or union, or the constructors of a
    /// proposition, with where each is written
    pub variants: Vec<(String, Span)>,
    /// The variant that stands for forms with no name of their own (language
    /// item `proof.term.unlisted`): only its module may name it.
    pub unlisted: Option<u32>,
    /// A tuple struct (`types.struct.tuple`): its name is also its
    /// constructor, a value (`mod.names.struct`).
    pub constructor: bool,
    /// A constant or a static that a block declares (`const.local`): no name
    /// of its module, and only its block sees it.
    pub local: bool,
}

impl Item {
    /// The variant `name`, for a path written in the module `from`.
    pub fn variant(&self, name: &str, from: ModuleId) -> Option<u32> {
        let i = self.variants.iter().position(|(v, _)| v == name)? as u32;
        (self.unlisted != Some(i) || self.module == from).then_some(i)
    }
}

#[derive(serde::Serialize, serde::Deserialize, Clone)]
pub struct Module {
    pub package: PackageId,
    /// the path of the module: the package's name, then directories
    pub path: Vec<String>,
    pub files: Vec<FileId>,
    /// by name, in the order of the files and of the text
    pub names: FastMap<String, Vec<ItemId>>,
    pub children: FastMap<String, ModuleId>,
}

impl Module {
    pub fn shown(&self) -> String {
        self.path.join("::")
    }
}

#[derive(Clone)]
pub struct File {
    pub module: ModuleId,
    /// the path as given, for messages
    pub path: String,
    pub text: proverb_syntax::SourceText,
    pub parsed: Parsed,
    /// What derives generated after the written text, and where each
    /// generated item comes from.
    pub expansion: Option<proverb_syntax::Expansion>,
    /// Source Bound nodes whose entire derive request generated items,
    /// in syntax order. A neighboring expansion does not cover a request.
    pub expanded_derives: Box<[u32]>,
}

impl File {
    /// The file as a pass that rewrites it copies tokens from it.
    pub fn input(&self, id: FileId) -> proverb_syntax::expansion::Input<'_> {
        proverb_syntax::expansion::Input {
            text: &self.text,
            file: id.0,
        }
    }

    /// The derive itself, excluding code copied from a user's field test.
    /// Distinguish them by the origin of the generated item.
    pub fn in_derive(&self, pos: u32) -> bool {
        let Some(origin) = self.expansion.as_ref().and_then(|x| x.origin(pos)) else {
            return false;
        };
        self.expanded_derives
            .iter()
            .any(|&n| self.parsed.tree.node(n).span() == origin.at)
    }

    /// A generated zero proof points to the proof annotation it must
    /// establish. Only the generated item has this expansion origin.
    pub fn zero_proof(&self, pos: u32, is_zero: impl Fn(u32) -> bool) -> Option<(Span, &str)> {
        let at = self.expansion.as_ref()?.origin(pos)?.at;
        let field = self.parsed.tree.root().subtree().find(|n| {
            n.kind() == Kind::Field && n.proof_annotation().is_some_and(|p| p.span() == at)
        })?;
        let decl = field.parent()?.parent()?;
        let bound = decl.child(Kind::Bounds)?.children().find(|b| {
            b.kind() == Kind::Bound
                && b.subtree()
                    .any(|tok| tok.kind() == Kind::Ident && is_zero(tok.index()))
        })?;
        Some((bound.span(), field.child(Kind::Ident)?.text(&self.text)))
    }

    /// A generated test belongs to a particular proof field. Match the
    /// expansion's source span, never a generated name or diagnostic text.
    pub fn field_test(&self, pos: u32) -> Option<(Span, &str)> {
        let at = self.expansion.as_ref()?.origin(pos)?.at;
        let test = self
            .parsed
            .tree
            .root()
            .subtree()
            .find(|n| n.kind() == Kind::FieldCheck && n.span() == at)?;
        let field = test.parent()?.parent()?;
        Some((at, field.child(Kind::Ident)?.text(&self.text)))
    }

    /// The file as diagnostics show it: the written text only, with
    /// generated places shown where they come from.
    pub fn source(&self) -> proverb_syntax::Source<'_> {
        self.text
            .diagnostic_source(&self.path, self.expansion.as_ref())
    }
}

#[derive(serde::Serialize, serde::Deserialize, Clone)]
pub struct Package {
    pub name: String,
    pub root: ModuleId,
}

impl PackageSource {
    /// The packages of an example written as one text. A line
    /// `// file: pkg/dir/name.prvb` starts a file of the package `pkg`; a
    /// line `// file: name.prvb` starts a file of the package `example`,
    /// in its top module. What follows a `,` on the line is a comment.
    /// Text before the first such line is the file `example/main.prvb`,
    /// unless it is only comments and blank lines and such a line follows:
    /// then it is a header, and no file, so that a later `// file:` line
    /// may name `main.prvb` without a package holding two files of one
    /// path.
    pub fn from_example(text: &str) -> Vec<PackageSource> {
        let mut files: Vec<(String, String)> = Vec::new();
        for line in text.lines() {
            match line.strip_prefix("// file: ") {
                Some(path) => {
                    let path = path.split(',').next().unwrap_or("").trim();
                    let path = if path.contains('/') {
                        path.to_string()
                    } else {
                        format!("example/{path}")
                    };
                    files.push((path, String::new()));
                }
                None => {
                    if files.is_empty() {
                        files.push(("example/main.prvb".to_string(), String::new()));
                    }
                    let body = &mut files.last_mut().expect("there is a file").1;
                    body.push_str(line);
                    body.push('\n');
                }
            }
        }
        let header = |body: &str| {
            body.lines()
                .all(|l| l.trim().is_empty() || l.trim_start().starts_with("//"))
        };
        if files.len() > 1 && !text.starts_with("// file: ") && header(&files[0].1) {
            files.remove(0);
        }
        let mut packages: Vec<PackageSource> = Vec::new();
        for (path, body) in files {
            let (package, rest) = path.split_once('/').unwrap_or(("example", &path));
            let at = match packages.iter().position(|p| p.name == package) {
                Some(i) => i,
                None => {
                    packages.push(PackageSource {
                        layout: Layout::Fixture(Default::default()),
                        name: package.to_string(),
                        standard: false,
                        shown_under: package.to_string(),
                        files: Vec::new(),
                    });
                    packages.len() - 1
                }
            };
            // Virtual litmus headers explicitly name a package and module path.
            if let Some((module, _)) = rest.rsplit_once('/') {
                let Layout::Fixture(paths) = &mut packages[at].layout else {
                    unreachable!()
                };
                paths.insert(rest.into(), module.split('/').map(String::from).collect());
            }
            packages[at].files.push((rest.to_string(), body.into()));
        }
        packages
    }

    /// Read only the files explicitly selected by a resolver fixture.
    pub fn read_files(
        path: &std::path::Path,
        name: &str,
        names: &[&str],
    ) -> std::io::Result<PackageSource> {
        let spelling = format!("use {name};");
        let parsed = proverb_syntax::parse(&spelling);
        let valid = parsed.diags.is_empty()
            && parsed.tree.root().children().count() == 1
            && parsed.tree.root().children().next().is_some_and(|n| {
                n.kind() == Kind::UseItem
                    && n.children().filter(|c| c.kind() == Kind::Ident).count() == 1
                    && n.children()
                        .find(|c| c.kind() == Kind::Ident)
                        .is_some_and(|n| n.text(&spelling) == name)
            });
        if !valid {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "package naming metadata must provide one valid source identifier",
            ));
        }
        let files = names
            .iter()
            .map(|file| {
                let text = std::fs::read_to_string(path.join(file))?;
                Ok((file.to_string(), text.into()))
            })
            .collect::<std::io::Result<_>>()?;
        Ok(PackageSource {
            layout: Layout::Root,
            name: name.into(),
            standard: false,
            shown_under: path.display().to_string(),
            files,
        })
    }

    /// One raw compiler test or benchmark input, with no sibling discovery.
    pub fn read_file(path: &std::path::Path) -> std::io::Result<PackageSource> {
        let file = path
            .file_name()
            .ok_or_else(|| std::io::Error::other("expected a file"))?;
        Ok(PackageSource {
            layout: Layout::Root,
            name: path
                .file_stem()
                .unwrap_or(file)
                .to_string_lossy()
                .into_owned(),
            standard: false,
            shown_under: path
                .parent()
                .unwrap_or(std::path::Path::new(""))
                .display()
                .to_string(),
            files: vec![(
                file.to_string_lossy().into_owned(),
                std::fs::read_to_string(path)?.into(),
            )],
        })
    }
}

/// Work done when resolving `Fn` inputs to module macros in one batch.
/// A visit is a top-level item examined to find an input's imports.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FunctionInputWork {
    pub requests: usize,
    pub signatures: usize,
    pub files_scanned: usize,
    pub items_visited: usize,
}

#[derive(serde::Serialize, serde::Deserialize, Default, Clone)]
pub struct World {
    /// Counts for this construction of the world, not subsequent uses.
    #[serde(skip)]
    pub function_inputs: FunctionInputWork,
    /// Each package's manifest edges, by package: none for the standard
    /// library, and none at all for packages loaded without a manifest.
    crate_edges: Vec<Option<crate::CrateEdges>>,
    pub(crate) imports: crate::imports::ImportIndex,
    /// Re-enter the module header phase on a non-body edit.
    #[serde(skip)]
    pub(crate) module_macros: bool,
    /// Written-only stage. The caller checks these entries as computations
    /// before any of their output names are visible.
    #[serde(skip)]
    pub(crate) record_inputs: FastSet<(FileId, u32)>,
    /// Library trait owners that supply a derive. Retain their resolved
    /// identities in the prefix so client files need no library scan.
    pub(crate) library_derives: std::collections::BTreeMap<ItemId, Option<ItemId>>,
    /// Resolved type names in module templates, relative to the final
    /// suffix. They move with it during a body edit.
    #[serde(skip)]
    pub(crate) module_scopes: FastMap<FileId, crate::module_macros::Scope>,
    /// Organized module declarations carry visibility at their parent binding.
    pub organized_modules: FastMap<ModuleId, Vis>,
    pub packages: Vec<Package>,
    pub modules: Vec<Module>,
    #[serde(skip)]
    pub files: Vec<File>,
    pub items: crate::positions::Items,
    /// every item of every module, by name: for the help that says which
    /// module declares a name that was not found
    pub by_name: FastMap<String, Vec<ItemId>>,
    /// the package the compiler loaded as the standard library (`mod.std`)
    pub std: Option<PackageId>,
    /// the crate below it, `foundation` (RFC 0082), loaded with it
    pub foundation: Option<PackageId>,
    /// `mod.prelude`: value and type meanings, indexed by the type namespace flag.
    /// `Some` names both an Option variant and a type in std::any.
    #[serde(skip)]
    pub prelude: FastMap<&'static str, [Option<Def>; 2]>,
    /// The `pub use` re-exports of the standard crates (RFC 0085
    /// `mod.foundation.basics`): each module's re-exported names, and what
    /// they name, for files that look a name up outside the import index (a
    /// package without module roots, or `std` loaded without its own).
    pub reexports: FastMap<(ModuleId, String), Def>,
    /// The language items (`mod.std.lang`, RFC 0018): each declaration of
    /// `std` marked `#[attr(Lang { item: "name" })]`, by its name. A name
    /// marked twice keeps its first declaration here.
    pub lang: FastMap<String, ItemId>,
    /// The blocks of modules with a spec (`mod.spec`, RFC 0051), by the
    /// file that holds each block's items.
    pub spec_blocks: FastMap<FileId, SpecBlockAt>,
    /// For each open function or struct of a spec that its implementation
    /// completes, the spec's declaration (`mod.spec.restate`,
    /// `mod.spec.fields`). The item itself is the implementation's copy: the
    /// merged module has one declaration, with the spec's visibility.
    pub spec_declarations: FastMap<ItemId, (FileId, u32)>,
    /// Each node of an implementation that completes one of a spec, the
    /// spec's node: the copy of an open item and its listed fields. Its
    /// visibility is the spec's (`mod.spec`).
    pub completions: FastMap<(FileId, u32), (FileId, u32)>,
    /// The spec's nodes of `spec_declarations`: open declarations that an
    /// implementation completes.
    pub completed: FastSet<(FileId, u32)>,
    /// The file that declares each organized module's file, and where it
    /// writes the module's name, by file; none for a crate root.
    pub declared_in: FastMap<FileId, (FileId, Span)>,
    /// An implementation's declaration whose name the spec declares
    /// complete, or another kind: written again (`mod.spec.final`). It is
    /// not a name of the module.
    pub written_again: Vec<(FileId, u32, ItemId)>,
    /// The constants and statics that blocks declare (`const.local`), each
    /// by the token of its name.
    pub local_items: FastMap<(FileId, u32), ItemId>,
}

/// One block of a module with a spec, placed in the world.
#[derive(serde::Serialize, serde::Deserialize, Clone, Debug)]
pub struct SpecBlockAt {
    pub kind: crate::organization::BlockKind,
    /// the file that holds the `spec mod` or `impl mod` declaration, and
    /// where it writes the module's name
    pub declared: (FileId, Span),
    pub unloaded: Option<crate::organization::Unloaded>,
}

/// The file that declares a module, and where, in a world in which the
/// files of its package start at `first`.
fn declared(input: &ModuleInput, first: u32) -> Option<(FileId, Span)> {
    let (entry, at) = input.declared_in?;
    Some((FileId(first + entry as u32), at))
}

/// The language item for each sequence position of a template. Callers
/// check the resolved declaration too, since these names are not reserved.
pub fn fragment_alias_tag(name: &str) -> Option<&'static str> {
    Some(match name {
        "Fields" => "macros.fields",
        "Inits" => "macros.inits",
        "Variants" => "macros.variants",
        "Arms" => "macros.arms",
        "Stmts" => "macros.stmts",
        "Items" => "macros.items",
        "Elems" => "macros.elems",
        "Params" => "macros.params",
        "Args" => "macros.args",
        "Generics" => "macros.generics",
        "Bounds" => "macros.bounds",
        _ => return None,
    })
}

impl World {
    /// Take where each module of the files from `first` on is declared now.
    /// They are the same modules as before, in the same files.
    pub(crate) fn place_modules<'a>(
        &mut self,
        first: usize,
        modules: impl Iterator<Item = &'a ModuleInput>,
    ) {
        // the files of a package stand together
        let mut package = None;
        for (id, input) in (first as u32..).map(FileId).zip(modules) {
            let own = self.module(self.file(id).module).package;
            let entries = match package {
                Some((last, entries)) if last == own => entries,
                _ => id.0,
            };
            package = Some((own, entries));
            if let Some(declared) = declared(input, entries) {
                self.declared_in.insert(id, declared);
            }
            if let (Some(block), Some(at)) = (&input.block, self.spec_blocks.get_mut(&id)) {
                at.declared = (FileId(entries + block.declared_in as u32), block.name_at);
            }
        }
    }

    pub fn module(&self, id: ModuleId) -> &Module {
        &self.modules[id.0 as usize]
    }
    pub fn file(&self, id: FileId) -> &File {
        &self.files[id.0 as usize]
    }
    /// The declaration batch is the final suffix of a file. Other source
    /// transformations, including the built-in derives, can precede it.
    pub fn module_output(&self, id: FileId, at: Span) -> bool {
        self.module_macros
            && self
                .module_scopes
                .get(&id)
                .is_some_and(|scope| at.start >= self.file(id).text.len() as u32 - scope.len)
    }
    pub fn item(&self, id: ItemId) -> &Item {
        &self.items[id.0 as usize]
    }
    /// The package a path begins with. `std` is the standard library and
    /// `foundation` the crate below it, whatever else is named so
    /// (`mod.std`).
    pub fn package_named(&self, name: &str) -> Option<PackageId> {
        if let Some(library) = self.library_named(name) {
            return Some(library);
        }
        self.packages
            .iter()
            .position(|p| p.name == name)
            .map(|i| PackageId(i as u32))
    }

    /// `std` or `foundation`, if `name` is one of them and it is loaded.
    fn library_named(&self, name: &str) -> Option<PackageId> {
        match name {
            "std" => self.std,
            "foundation" => self.foundation,
            _ => None,
        }
    }

    /// Whether a package is one of the libraries the compiler loads with
    /// every program: `std` or `foundation`.
    pub fn is_library(&self, package: PackageId) -> bool {
        self.std == Some(package) || self.foundation == Some(package)
    }

    /// Whether the packages were loaded from manifests, with edges.
    pub fn has_manifests(&self) -> bool {
        !self.crate_edges.is_empty()
    }

    /// A package's manifest edges: none for the standard library.
    pub fn edges(&self, package: PackageId) -> Option<&crate::CrateEdges> {
        self.crate_edges.get(package.0 as usize)?.as_ref()
    }

    /// Give the packages that are not the standard library their manifest
    /// edges, `edges[i]` to the `i`th of them in load order. An edge's
    /// target is numbered as `edges` is, and is renumbered to that
    /// package's id here: the library may be loaded before them.
    pub(crate) fn set_crate_edges(&mut self, edges: Vec<crate::CrateEdges>) {
        if edges.is_empty() {
            // loaded without manifests
            self.crate_edges.clear();
            return;
        }
        let others: Vec<PackageId> = (0..self.packages.len() as u32)
            .map(PackageId)
            .filter(|p| !self.is_library(*p))
            .collect();
        assert_eq!(others.len(), edges.len(), "one entry of edges per package");
        let mut by_package: Vec<Option<crate::CrateEdges>> = vec![None; self.packages.len()];
        for (package, mut entry) in others.iter().zip(edges) {
            for (target, _) in entry.aliases.values_mut() {
                *target = others[target.0 as usize];
            }
            by_package[package.0 as usize] = Some(entry);
        }
        self.crate_edges = by_package;
    }

    pub fn package_named_from(&self, from: ModuleId, name: &str) -> Option<PackageId> {
        let source = self.module(from).package;
        if let Some(edges) = self.edges(source) {
            if let Some(library) = self.library_named(name) {
                return Some(library);
            }
            edges.aliases.get(name).map(|edge| edge.0)
        } else if self.organized_modules.contains_key(&from) {
            self.library_named(name)
        } else {
            self.package_named(name)
        }
    }

    pub fn public_path(&self, from: PackageId, to: PackageId) -> bool {
        if self.is_library(to) {
            return true;
        }
        let mut pending = vec![from];
        let mut seen = FastSet::default();
        while let Some(id) = pending.pop() {
            if id == to {
                return true;
            }
            if seen.insert(id)
                && let Some(edges) = self.edges(id)
            {
                pending.extend(
                    edges
                        .aliases
                        .values()
                        .filter_map(|&(target, public)| public.then_some(target)),
                );
            }
        }
        false
    }

    pub(crate) fn crate_display_name(&self, id: PackageId) -> &str {
        let name = &self.packages[id.0 as usize].name;
        // Manifest crate names are source identifiers. A suffix distinguishes
        // cache and lowering identities of otherwise equally named instances.
        name.split_once('#').map_or(name, |(name, _)| name)
    }

    /// Shortest manifest path, including private edges, for an exposure error.
    pub(crate) fn dependency_path(
        &self,
        from: PackageId,
        to: PackageId,
    ) -> Option<Vec<(PackageId, &str, bool)>> {
        let mut queue = std::collections::VecDeque::from([from]);
        let mut previous = FastMap::default();
        while let Some(source) = queue.pop_front() {
            if source == to {
                let mut path = Vec::new();
                let mut target = to;
                while target != from {
                    let edge: (PackageId, &str, bool) = previous[&target];
                    path.push(edge);
                    target = edge.0;
                }
                path.reverse();
                return Some(path);
            }
            if let Some(edges) = self.edges(source) {
                for (alias, &(target, public)) in &edges.aliases {
                    if target != from
                        && let std::collections::hash_map::Entry::Vacant(slot) =
                            previous.entry(target)
                    {
                        slot.insert((source, alias.as_str(), public));
                        queue.push_back(target);
                    }
                }
            }
        }
        None
    }

    fn add_module(&mut self, package: PackageId, path: Vec<String>) -> ModuleId {
        self.modules.push(Module {
            package,
            path,
            files: Vec::new(),
            names: FastMap::default(),
            children: FastMap::default(),
        });
        ModuleId(self.modules.len() as u32 - 1)
    }

    /// The module for a directory of a package, made with those above it if
    /// this is the first file seen there.
    fn module_at<'a>(
        &mut self,
        package: PackageId,
        dirs: impl Iterator<Item = &'a str>,
    ) -> ModuleId {
        let mut at = self.packages[package.0 as usize].root;
        for dir in dirs {
            at = match self.module(at).children.get(dir) {
                Some(&child) => child,
                None => {
                    let mut path = self.module(at).path.clone();
                    path.push(dir.to_string());
                    let child = self.add_module(package, path);
                    self.modules[at.0 as usize]
                        .children
                        .insert(dir.to_string(), child);
                    child
                }
            };
        }
        at
    }

    /// Build the world from parsed files. `parsed` has one entry per file,
    /// in the order of the sources.
    pub fn new(sources: Vec<PackageSource>, parsed: Vec<Parsed>) -> World {
        let modules = sources
            .iter()
            .flat_map(|source| {
                let mut inputs = vec![None; source.files.len()];
                if let Layout::Embedded(input, _) = &source.layout {
                    for (slot, module) in inputs.iter_mut().zip(&input.modules) {
                        *slot = Some(module.clone());
                    }
                }
                inputs
            })
            .collect();
        Self::with_organizations(sources, parsed, modules)
    }

    pub(crate) fn with_organizations(
        sources: Vec<PackageSource>,
        parsed: Vec<Parsed>,
        organization: Vec<Option<crate::organization::ModuleInput>>,
    ) -> World {
        let mut world = World::default();
        world.extend(sources, parsed, organization);
        world.reexports = world.find_reexports();
        world.prelude = world.find_prelude();
        world.lang = world.find_lang_items();
        world
    }

    /// Add packages after those already loaded: their modules, files and
    /// items come after the others, whose ids stay as they are.
    pub(crate) fn extend(
        &mut self,
        sources: Vec<PackageSource>,
        mut parsed: Vec<Parsed>,
        organization: Vec<Option<crate::organization::ModuleInput>>,
    ) {
        let world = self;
        let mut organization = organization.into_iter();
        parsed.reverse();
        for source in sources {
            let package = PackageId(world.packages.len() as u32);
            let root = world.add_module(package, vec![source.name.clone()]);
            if source.standard && source.name == "foundation" && world.foundation.is_none() {
                world.foundation = Some(package);
            } else if source.standard && world.std.is_none() {
                world.std = Some(package);
            }
            world.packages.push(Package {
                name: source.name,
                root,
            });
            let under = source.shown_under;
            let first = world.files.len() as u32;
            for (path, mut text) in source.files {
                let mut syntax = parsed.pop().expect("one parse per file");
                // The library prefix is frozen before client expansion.
                if source.standard {
                    use proverb_syntax::{Kind as K, expansion};
                    let file = world.files.len() as u32;
                    while syntax.tree.all().any(|n| n.kind() == K::ClosureType) {
                        let input = expansion::Input { text: &text, file };
                        let edits = syntax
                            .tree
                            .all()
                            .filter(|n| n.kind() == K::FnItem && n.child(K::Logic).is_none())
                            .filter_map(|n| {
                                expansion::closure_parameter(
                                    &syntax.tree,
                                    n,
                                    &input,
                                    None,
                                    |a, b| a.text(&text) == b.text(&text),
                                )
                            })
                            .collect();
                        let remap = |_: &[u32], _: &dyn Fn(u32) -> u32| {};
                        if !expansion::expand_expressions(
                            &mut syntax,
                            &mut text,
                            file,
                            edits,
                            remap,
                        ) {
                            break;
                        }
                    }
                }
                let module = if let Some(Some(input)) = organization.next() {
                    let module =
                        world.module_at(package, input.logical_path.iter().map(String::as_str));
                    // a spec's visibility is the module's; an implementation
                    // writes none
                    if input
                        .block
                        .as_ref()
                        .is_none_or(|b| b.kind == crate::organization::BlockKind::Spec)
                    {
                        world.organized_modules.insert(module, input.visibility);
                    } else {
                        world.organized_modules.entry(module).or_insert(Vis::File);
                    }
                    let file = FileId(world.files.len() as u32);
                    if let Some(declared) = declared(&input, first) {
                        world.declared_in.insert(file, declared);
                    }
                    if let Some(block) = input.block {
                        world.spec_blocks.insert(
                            file,
                            SpecBlockAt {
                                kind: block.kind,
                                declared: (FileId(first + block.declared_in as u32), block.name_at),
                                unloaded: block.unloaded,
                            },
                        );
                    }
                    module
                } else {
                    match &source.layout {
                        Layout::Fixture(paths) if paths.contains_key(&path) => {
                            world.module_at(package, paths[&path].iter().map(String::as_str))
                        }
                        _ => root,
                    }
                };
                let id = FileId(world.files.len() as u32);
                world.modules[module.0 as usize].files.push(id);
                let shown = if under.is_empty() {
                    path.clone()
                } else {
                    format!("{under}/{path}")
                };
                world.files.push(File {
                    module,
                    path: shown,
                    text,
                    parsed: syntax,
                    expansion: None,
                    expanded_derives: Box::default(),
                });
                world.declare(id);
            }
        }
    }

    /// The declarations of `std` marked as language items, by name.
    fn find_lang_items(&self) -> FastMap<String, ItemId> {
        let mut lang = FastMap::default();
        for (id, item) in self.items.iter() {
            if !self.in_std(item.module) {
                continue;
            }
            // A sealed type's item points at its completed definition.
            // Its language identity is declared on the public spec.
            let attr = |(file, node)| {
                let file = self.file(file);
                lang_attr(file.parsed.tree.node(node), &file.text)
            };
            let key = (item.file, item.node);
            if let Some(name) = self
                .completions
                .get(&key)
                .copied()
                .and_then(attr)
                .or_else(|| attr(key))
            {
                lang.entry(name).or_insert(id);
            }
        }
        lang
    }

    /// The declaration of `std` that is the language item `name`.
    pub fn lang_item(&self, name: &str) -> Option<ItemId> {
        self.lang.get(name).copied()
    }

    /// The logical comparison trait identified by a standard library
    /// declaration: one that a type can implement for its own model.
    pub fn model_relation(&self, id: ItemId) -> Option<&'static str> {
        [
            "logic.partial_equiv",
            "logic.equiv",
            "logic.exact_equiv",
            "logic.decidable_eq",
            "logic.total_order",
        ]
        .into_iter()
        .find(|name| self.is_lang(id, name))
    }

    /// Whether an item is the language item `name` (`mod.std.lang`).
    pub fn is_lang(&self, id: ItemId, name: &str) -> bool {
        self.lang_item(name) == Some(id)
    }

    /// Whether a file is of the standard library, loaded beside the
    /// packages being compiled: what is printed of them leaves it out.
    pub fn beside_std(&self, file: FileId) -> bool {
        self.in_std(self.file(file).module) && self.client_package().is_some()
    }

    /// The package being compiled: the first that is not the standard
    /// library, which is loaded first; the library when it is alone.
    pub fn root_package(&self) -> PackageId {
        self.client_package().unwrap_or(PackageId(0))
    }

    /// None when checking just the built-in libraries, even when the
    /// prefix contains both foundation and std.
    pub fn client_package(&self) -> Option<PackageId> {
        (0..self.packages.len() as u32)
            .map(PackageId)
            .find(|p| !self.is_library(*p))
    }

    /// Whether a module is of the standard library: of `std`, or of the
    /// crate below it, `foundation`.
    pub fn in_std(&self, module: ModuleId) -> bool {
        self.is_library(self.module(module).package)
    }

    /// The module `std::<name>`, if the standard library is loaded and has it.
    pub fn std_module(&self, name: &str) -> Option<ModuleId> {
        let root = self.packages[self.std?.0 as usize].root;
        self.module(root).children.get(name).copied()
    }

    /// The module `foundation::<name>`, if the crate below `std` is loaded
    /// and has it.
    pub fn foundation_module(&self, name: &str) -> Option<ModuleId> {
        let root = self.packages[self.foundation?.0 as usize].root;
        self.module(root).children.get(name).copied()
    }

    /// The item `std::<module>` declares as `name`, if the standard
    /// library is loaded and declares it, or else the item of the same
    /// name in `foundation::<module>`, which `std` re-exports there
    /// (RFC 0085 `mod.foundation.basics`).
    pub fn std_item(&self, module: &str, name: &str) -> Option<ItemId> {
        let declared = |m: ModuleId| self.module(m).names.get(name)?.first().copied();
        self.std_module(module)
            .and_then(declared)
            .or_else(|| self.foundation_module(module).and_then(declared))
    }

    /// The module of `std` a module of the standard library is, by name:
    /// `mem` for `std::mem`.
    pub fn std_module_name(&self, module: ModuleId) -> Option<&str> {
        if !self.in_std(module) {
            return None;
        }
        match self.module(module).path.as_slice() {
            [_, name] => Some(name),
            _ => None,
        }
    }

    /// A name of a module of `std` that is declared with no source: by
    /// rule (`mod.std.builtin`), or provisionally.
    pub fn std_by_rule(&self, module: ModuleId, name: &str) -> Option<Def> {
        type Rules = FastMap<(&'static str, &'static str), Def>;
        static RULES: std::sync::OnceLock<Rules> = std::sync::OnceLock::new();
        let m = self.std_module_name(module)?;
        let rules = RULES.get_or_init(|| {
            let mut rules = FastMap::default();
            for (index, &(name, module, _)) in names::BUILTIN.iter().enumerate() {
                rules
                    .entry((module, name))
                    .or_insert(Def::Builtin(index as u16));
            }
            for (index, &(name, module, _)) in names::PLANNED.iter().enumerate() {
                rules
                    .entry((module, name))
                    .or_insert(Def::Planned(index as u16));
            }
            rules
        });
        rules.get(&(m, name)).copied()
    }

    /// Look up only the requested namespace, even if the other one also
    /// has a declaration with this name.
    pub(crate) fn prelude_name(&self, name: &str, ty: bool) -> Option<Def> {
        self.prelude.get(name)?[ty as usize]
    }

    /// What each name of the prelude refers to: a declaration of its
    /// module's source, a variant of one, or a name declared with no
    /// source. A name the standard library does not have is left out, and
    /// is not found.
    pub(crate) fn find_prelude(&self) -> FastMap<&'static str, [Option<Def>; 2]> {
        let mut found = FastMap::default();
        for &(name, module) in names::PRELUDE {
            // a basic `foundation` declares is found there; `std` re-exports it
            let def = self
                .foundation_module(module)
                .and_then(|m| self.prelude_in(m, name, true))
                .or_else(|| {
                    // A prelude module can publicly forward a declaration,
                    // e.g. std::perm::Heap from std::heap.
                    self.std_module(module).and_then(|m| {
                        self.prelude_in(m, name, true)
                            .or_else(|| self.reexports.get(&(m, name.to_owned())).copied())
                    })
                });
            if let Some(def) = def {
                let meanings = found.entry(name).or_insert([None; 2]);
                for ty in [false, true] {
                    if crate::resolve::in_namespace(self, def, ty) {
                        meanings[ty as usize] = Some(def);
                    }
                }
            }
        }
        found
    }

    /// A prelude name declared in module `m`: an item, a variant of an enum
    /// there, or (when `by_rule`) a built-in the module provides by rule.
    fn prelude_in(&self, m: ModuleId, name: &str, by_rule: bool) -> Option<Def> {
        let names = &self.module(m).names;
        if let Some(&id) = names.get(name).and_then(|ids| ids.first()) {
            return Some(Def::Item(id));
        }
        names
            .values()
            .flatten()
            .find_map(|&id| {
                let item = self.item(id);
                item.variants
                    .iter()
                    .position(|(v, _)| v == name)
                    .filter(|_| item.kind == ItemKind::Enum)
                    .map(|i| Def::Variant(id, i as u32))
            })
            .or_else(|| by_rule.then(|| self.std_by_rule(m, name)).flatten())
    }

    /// The re-exports of the standard crates' modules. A target
    /// is a path from a crate root (`foundation::option::Option`) to a
    /// declaration, an enum's variant, or a name declared by rule, possibly
    /// through another re-export; `{..}` groups and `as` are followed.
    fn find_reexports(&self) -> FastMap<(ModuleId, String), Def> {
        let mut sites = Vec::new();
        for file in &self.files {
            let module = file.module;
            if !self.in_std(module) {
                continue;
            }
            for item in file.parsed.tree.root().children().filter(|n| {
                n.kind() == Kind::UseItem && !n.has_error() && n.child(Kind::Vis).is_some()
            }) {
                // a file read without its crate's module roots writes the
                // path in the item itself; a manifest crate's, in a `UseTree`
                let tree = item.child(Kind::UseTree).unwrap_or(item);
                use_leaves(&file.text, tree, &mut Vec::new(), module, &mut sites);
            }
        }
        // a target may itself be re-exported: settle in rounds, each of which
        // resolves at least one more or stops
        let mut found = FastMap::default();
        loop {
            let before = found.len();
            for (module, path, name) in &sites {
                if found.contains_key(&(*module, name.clone())) {
                    continue;
                }
                if let Some(def) = self.reexport_target(path, &found) {
                    found.insert((*module, name.clone()), def);
                }
            }
            if found.len() == before {
                return found;
            }
        }
    }

    fn reexport_target(
        &self,
        path: &[String],
        found: &FastMap<(ModuleId, String), Def>,
    ) -> Option<Def> {
        let (last, modules) = path.split_last()?;
        let (first, rest) = modules.split_first()?;
        let package = self.packages.iter().find(|p| &p.name == first)?;
        let mut m = package.root;
        for segment in rest {
            m = *self.module(m).children.get(segment)?;
        }
        self.prelude_in(m, last, true)
            .or_else(|| found.get(&(m, last.clone())).copied())
    }

    /// Whether a variant of an enum holds no payload.
    pub fn unit_variant(&self, id: ItemId, i: u32) -> bool {
        let item = self.item(id);
        let file = self.file(item.file);
        let decl = file.parsed.tree.node(item.node);
        decl.child(Kind::VariantList)
            .and_then(|l| {
                l.children()
                    .filter(|v| v.kind() == Kind::Variant)
                    .nth(i as usize)
            })
            .is_some_and(|v| v.child(Kind::TupleType).is_none())
    }

    /// Give each item from `first` on the number that `last` has for the one
    /// in its place, and the others numbers of their own.
    pub(crate) fn number_as(&mut self, last: &World, first: usize) {
        let known: FastMap<_, _> = (last.items.iter_from(first))
            .map(|(id, item)| ((item.file, item.node), id))
            .collect();
        let mut len = last.items.len() as u32;
        let ids: Vec<ItemId> = (self.items.iter_from(first))
            .map(|(_, item)| {
                let same = |id: &ItemId| {
                    let old = last.item(*id);
                    (old.kind, &old.name) == (item.kind, &item.name)
                };
                let id = known.get(&(item.file, item.node)).copied();
                id.filter(same).unwrap_or_else(|| {
                    len += 1;
                    ItemId(len - 1)
                })
            })
            .collect();
        self.items.number(first, &ids, len as usize);
        let number = |id: ItemId| match (id.0 as usize).checked_sub(first) {
            Some(own) => ids[own],
            None => id,
        };
        let lists = (self.modules.iter_mut().flat_map(|m| m.names.values_mut()))
            .chain(self.by_name.values_mut());
        for id in lists.flatten() {
            *id = number(*id);
        }
        for scope in self.module_scopes.values_mut() {
            scope.renumber(number);
        }
        let declarations = std::mem::take(&mut self.spec_declarations);
        self.spec_declarations = (declarations.into_iter())
            .map(|(id, at)| (number(id), at))
            .collect();
        let written = self.written_again.iter_mut().map(|(_, _, id)| id);
        for id in written.chain(self.local_items.values_mut()) {
            *id = number(*id);
        }
    }

    /// The item that a declaration of a file is.
    fn item_of(&self, id: FileId, name: Node<'_>, n: Node<'_>, kind: ItemKind) -> Item {
        let file = self.file(id);
        let mut unlisted = None;
        let mut variants = Vec::new();
        for v in n
            .children()
            .flat_map(|c| match c.kind() {
                Kind::VariantList => c.children().collect::<Vec<_>>(),
                Kind::PropCtor => vec![c],
                _ => Vec::new(),
            })
            .filter(|v| matches!(v.kind(), Kind::Variant | Kind::PropCtor))
        {
            let Some(name) = v.child(Kind::Ident) else {
                continue;
            };
            if v.child(Kind::Attr).is_some() && unlisted_variant(v, &file.text) {
                unlisted = Some(variants.len() as u32);
            }
            variants.push((name.text(&file.text).to_string(), name.span()));
        }
        Item {
            name: name.text(&file.text).to_string(),
            kind,
            vis: self.visibility_of(id, n),
            module: file.module,
            file: id,
            node: n.index(),
            name_span: name.span(),
            variants,
            unlisted,
            // `Merged(&mut a, &mut b)` lends its two sides (`perm.merged`)
            constructor: kind == ItemKind::Struct
                && (n.child(Kind::TupleFieldList).is_some()
                    || lang_attr(n, &file.text).as_deref() == Some("perm.merged")),
            local: false,
        }
    }

    /// The items that a file declares, in the order of the text, where the
    /// module has no spec.
    pub(crate) fn declared_items(&self, id: FileId) -> Vec<Item> {
        let file = self.file(id);
        let mut found = Vec::new();
        collect(file.parsed.tree.root(), &file.text, &mut found);
        let item = |(node, kind, local)| {
            let n = file.parsed.tree.node(node);
            let item = self.item_of(id, name_of(n)?, n, kind);
            Some(Item { local, ..item })
        };
        found.into_iter().filter_map(item).collect()
    }

    /// Enter the declarations of a file into its module.
    fn declare(&mut self, id: FileId) {
        let file = &self.files[id.0 as usize];
        let module = file.module;
        let mut found = Vec::new();
        self.module_macros |= collect(file.parsed.tree.root(), &file.text, &mut found);
        let implementation = self
            .spec_blocks
            .get(&id)
            .is_some_and(|b| b.kind == crate::organization::BlockKind::Implementation);
        for (node, kind, local) in found {
            let n = file.parsed.tree.node(node);
            let Some(name) = name_of(n) else {
                continue;
            };
            if local {
                let item = self.item_of(id, name, n, kind);
                let item_id = ItemId(self.items.len() as u32);
                self.local_items.insert((id, name.index()), item_id);
                self.items.push(Item { local, ..item });
                continue;
            }
            // An implementation's copy of an open item of the spec completes
            // it: the module has one declaration (`mod.spec`).
            if implementation {
                let open = self.modules[module.0 as usize]
                    .names
                    .get(name.text(&file.text))
                    .into_iter()
                    .flatten()
                    .copied()
                    .find(|&i| {
                        let item = &self.items[i.0 as usize];
                        let spec = &self.files[item.file.0 as usize];
                        item.kind == kind
                            && !self.spec_declarations.contains_key(&i)
                            && self
                                .spec_blocks
                                .get(&item.file)
                                .is_some_and(|b| b.kind == crate::organization::BlockKind::Spec)
                            && open_item(&spec.parsed, item.node, self.in_std(module))
                    });
                if open.is_none()
                    && let Some(&spec_item) = self.modules[module.0 as usize]
                        .names
                        .get(name.text(&file.text))
                        .into_iter()
                        .flatten()
                        .find(|&&i| {
                            self.spec_blocks
                                .get(&self.items[i.0 as usize].file)
                                .is_some_and(|b| b.kind == crate::organization::BlockKind::Spec)
                                || self.spec_declarations.contains_key(&i)
                        })
                {
                    self.written_again.push((id, node, spec_item));
                    continue;
                }
                if let Some(open) = open {
                    let item = &mut self.items[open.0 as usize];
                    let spec_at = (item.file, item.node);
                    self.spec_declarations.insert(open, spec_at);
                    self.completed.insert(spec_at);
                    self.completions.insert((id, node), spec_at);
                    if kind == ItemKind::Struct {
                        let spec = &self.files[spec_at.0.0 as usize];
                        let spec_fields = fields_of(spec.parsed.tree.node(spec_at.1), &spec.text);
                        for (field_name, field_node) in fields_of(n, &file.text) {
                            if let Some((_, spec_field)) =
                                spec_fields.iter().find(|(f, _)| *f == field_name)
                            {
                                self.completions
                                    .insert((id, field_node), (spec_at.0, *spec_field));
                            }
                        }
                    }
                    let item = &mut self.items[open.0 as usize];
                    item.file = id;
                    item.node = node;
                    item.name_span = name.span();
                    item.constructor = false;
                    continue;
                }
            }
            let item = self.item_of(id, name, n, kind);
            let item_id = ItemId(self.items.len() as u32);
            self.modules[module.0 as usize]
                .names
                .entry(item.name.clone())
                .or_default()
                .push(item_id);
            self.by_name
                .entry(item.name.clone())
                .or_default()
                .push(item_id);
            self.items.push(item);
        }
    }

    /// Install just the new top-level items. Written declarations and
    /// their addresses have already been entered by `declare`.
    pub(crate) fn declare_suffix(&mut self, id: FileId, start: u32) {
        let file = self.file(id);
        let added = file
            .parsed
            .tree
            .root()
            .children()
            .filter(|n| n.span().start >= start)
            .filter_map(|n| Some(self.item_of(id, name_of(n)?, n, ItemKind::of(n.kind())?)))
            .collect::<Vec<_>>();
        for item in added {
            let key = ItemId(self.items.len() as u32);
            self.modules[item.module.0 as usize]
                .names
                .entry(item.name.clone())
                .or_default()
                .push(key);
            self.by_name.entry(item.name.clone()).or_default().push(key);
            self.items.push(item);
        }
    }

    pub fn is_descendant(&self, ancestor: ModuleId, child: ModuleId) -> bool {
        let ancestor = self.module(ancestor);
        let child = self.module(child);
        ancestor.package == child.package && child.path.starts_with(&ancestor.path)
    }

    pub fn parent_module(&self, id: ModuleId) -> Option<ModuleId> {
        let module = self.module(id);
        let (_, path) = module.path.split_first()?;
        let (_, ancestors) = path.split_last()?;
        let mut parent = self.packages[module.package.0 as usize].root;
        for name in ancestors {
            parent = *self.module(parent).children.get(name)?;
        }
        Some(parent)
    }

    pub fn module_visible(&self, id: ModuleId, from: ModuleId) -> bool {
        let Some(&visibility) = self.organized_modules.get(&id) else {
            return true;
        };
        self.parent_module(id)
            .is_none_or(|parent| self.module_scope_permits(visibility, parent, from))
    }

    /// Describe a declaration's audience using the vocabulary of its input mode.
    pub fn visibility_reach(&self, vis: Vis, file: FileId) -> &'static str {
        if self.organized_modules.contains_key(&self.file(file).module) {
            match vis {
                Vis::File | Vis::Module => "its module and descendants",
                Vis::Ancestor(_) => "its specified ancestor module and descendants",
                Vis::Package => "its crate",
                Vis::Public => "every crate",
            }
        } else {
            vis.reach()
        }
    }

    pub(crate) fn visibility_written(&self, vis: Vis, file: FileId) -> &'static str {
        if vis == Vis::Package && self.organized_modules.contains_key(&self.file(file).module) {
            "`pub(crate)`"
        } else {
            vis.written()
        }
    }

    /// Whether the node is an open declaration of a spec that its
    /// implementation completes: the module's declaration is the
    /// implementation's copy, and the spec's is compared with it
    /// (`mod.spec.restate`).
    pub fn completed_in_spec(&self, file: FileId, node: u32) -> bool {
        self.completed.contains(&(file, node))
    }

    /// For an open struct of a module that has no active implementation (an
    /// incomplete module, `mod.spec.complete`), the module: its hidden
    /// fields are not known, and neither is any fact that depends on them.
    pub fn incomplete_struct(&self, id: ItemId) -> Option<ModuleId> {
        if self.spec_blocks.is_empty() {
            return None;
        }
        let item = &self.items[id.0 as usize];
        if item.kind != ItemKind::Struct
            || self.spec_declarations.contains_key(&id)
            || !self
                .spec_blocks
                .get(&item.file)
                .is_some_and(|b| b.kind == crate::organization::BlockKind::Spec)
            || !open_declaration(
                self.files[item.file.0 as usize].parsed.tree.node(item.node),
                self.in_std(self.files[item.file.0 as usize].module),
            )
        {
            return None;
        }
        let module = self.files[item.file.0 as usize].module;
        let implemented = self.modules[module.0 as usize].files.iter().any(|f| {
            self.spec_blocks.get(f).is_some_and(|b| {
                b.kind == crate::organization::BlockKind::Implementation && b.unloaded.is_none()
            })
        });
        (!implemented).then_some(module)
    }

    /// The declaration that writes an item's classes and attributes: for an
    /// open struct of a spec, the spec's (`mod.spec.fields`); otherwise the
    /// item's own.
    pub fn attributed(&self, id: ItemId) -> (FileId, u32) {
        let item = &self.items[id.0 as usize];
        self.spec_declarations
            .get(&id)
            .copied()
            .unwrap_or((item.file, item.node))
    }

    /// For an `impl` block written directly in an implementation, the
    /// `impl` the module's spec declares and the block restates
    /// (`mod.spec.restate`): the same trait, or none, and the same
    /// implementing type, as written.
    pub fn restated_impl(&self, file: FileId, node: u32) -> Option<(FileId, u32)> {
        let block = self.spec_blocks.get(&file)?;
        if block.kind != crate::organization::BlockKind::Implementation {
            return None;
        }
        let n = self.file(file).parsed.tree.node(node);
        crate::specs::declared_impl(self, file, n)
    }

    /// Whether a file holds the items of a spec (`mod.spec`).
    pub fn is_spec_block(&self, file: FileId) -> bool {
        self.spec_blocks
            .get(&file)
            .is_some_and(|b| b.kind == crate::organization::BlockKind::Spec)
    }

    pub fn visibility_of(&self, file: FileId, item: Node<'_>) -> Vis {
        // the implementation's copy of an open item has the spec's
        // visibility (`mod.spec`)
        if let Some(&(spec_file, spec_node)) = self.completions.get(&(file, item.index())) {
            let spec = self.file(spec_file);
            return self.visibility_of(spec_file, spec.parsed.tree.node(spec_node));
        }
        let f = self.file(file);
        if self.organized_modules.contains_key(&f.module) {
            item.child(Kind::Vis)
                .and_then(|modifier| {
                    Vis::in_module(modifier, &f.text, &self.module(f.module).path[1..])
                })
                .unwrap_or(Vis::File)
        } else {
            Vis::of(item, &f.text)
        }
    }

    fn module_scope_permits(&self, vis: Vis, declared: ModuleId, from: ModuleId) -> bool {
        let owner = self.module(declared);
        let caller = self.module(from);
        match vis {
            Vis::Public => true,
            Vis::Package => owner.package == caller.package,
            Vis::Ancestor(levels) => {
                owner.package == caller.package
                    && caller
                        .path
                        .starts_with(&owner.path[..owner.path.len() - levels])
            }
            Vis::File | Vis::Module => self.is_descendant(declared, from),
        }
    }

    /// Whether a visibility declared in one source scope permits another.
    pub fn visibility_permits(&self, visibility: Vis, declared: FileId, from: FileId) -> bool {
        let here = self.file(from).module;
        let there = self.file(declared).module;
        if self.organized_modules.contains_key(&there) {
            return self.module_scope_permits(visibility, there, here);
        }

        declared == from
            || match visibility {
                Vis::File => false,
                Vis::Module => there == here,
                Vis::Package => self.module(there).package == self.module(here).package,
                Vis::Public => true,
                Vis::Ancestor(_) => unreachable!("ancestor visibility requires an explicit module"),
            }
    }

    /// Whether the referenced declaration admits all callers of the signature.
    pub fn visibility_covers(&self, referenced: &Item, signature: Vis, file: FileId) -> bool {
        self.visibility_scope_covers(referenced.vis, referenced.module, signature, file)
    }

    /// Fields and associated functions have a declaring module and a
    /// visibility, but no standalone item in the module's name table.
    pub fn visibility_scope_covers(
        &self,
        vis: Vis,
        module: ModuleId,
        signature: Vis,
        file: FileId,
    ) -> bool {
        let declaring = self.file(file).module;
        let other = self.organized_modules.contains_key(&module);
        if !self.organized_modules.contains_key(&declaring) || !other {
            return vis >= signature;
        }

        let mut path = self.module(declaring).path.as_slice();
        match signature {
            Vis::Public => return vis == Vis::Public,
            Vis::Package => path = &path[..1],
            Vis::Ancestor(levels) => path = &path[..path.len() - levels],
            Vis::Module | Vis::File => {}
        }
        let caller = self.module_at_path(self.module(declaring).package, &path[1..]);
        self.module_scope_permits(vis, module, caller)
    }

    fn module_at_path(&self, package: PackageId, path: &[String]) -> ModuleId {
        let root = self.packages[package.0 as usize].root;
        path.iter()
            .fold(root, |parent, name| self.module(parent).children[name])
    }

    pub fn exported_module(&self, mut id: ModuleId) -> bool {
        loop {
            if self
                .organized_modules
                .get(&id)
                .is_some_and(|&vis| vis != Vis::Public)
            {
                return false;
            }
            let Some(parent) = self.parent_module(id) else {
                return true;
            };
            id = parent;
        }
    }

    pub fn visible(&self, item: &Item, from: FileId) -> bool {
        self.visibility_permits(item.vis, item.file, from)
    }
}

/// The token that names a declaration.
pub fn name_of(item: Node<'_>) -> Option<Node<'_>> {
    let mut names = item.children().filter(|c| c.kind() == Kind::Ident);
    // `perm` is a name everywhere but at the start of its declaration
    if item.kind() == Kind::PermItem {
        names.next();
    }
    names.next()
}

/// Whether a declaration is a permission record, `perm Name(indices) { fields }`.
/// It is a struct in the tree, declared with the word `perm`, and is
/// always `Logical`.
pub fn is_perm_record(item: Node<'_>) -> bool {
    item.kind() == Kind::StructItem && item.child(Kind::PermWord).is_some()
}

/// The declarations of a file that have a name of the module: its items,
/// and those of the C headers it imports.
/// Whether a declaration written directly in a spec is open
/// (`mod.spec.items`): a function with no body, or a struct whose field list
/// ends in `..`. A function of a C import block is complete.
fn open_item(parsed: &Parsed, node: u32, in_std: bool) -> bool {
    let root = parsed.tree.root();
    root.children().any(|c| c.index() == node) && open_declaration(parsed.tree.node(node), in_std)
}

/// Whether a declaration of a spec is open, wherever it is written. In
/// `std`, a function marked `trusted` is complete without a body
/// (`mod.std.trusted`).
pub fn open_declaration(n: Node<'_>, in_std: bool) -> bool {
    match n.kind() {
        Kind::FnItem => {
            n.child(Kind::Block).is_none() && !(in_std && n.child(Kind::TrustedNote).is_some())
        }
        Kind::StructItem => n
            .child(Kind::FieldList)
            .is_some_and(|list| list.child(Kind::Elided).is_some()),
        _ => false,
    }
}

/// The named fields of a struct, with their nodes.
pub(crate) fn fields_of<'t>(n: Node<'t>, text: &'t str) -> Vec<(&'t str, u32)> {
    n.child(Kind::FieldList)
        .into_iter()
        .flat_map(|list| list.children())
        .filter(|c| c.kind() == Kind::Field)
        .filter_map(|f| {
            f.child(Kind::Ident)
                .map(|name| (name.text(text), f.index()))
        })
        .collect()
}

fn collect(root: Node<'_>, text: &str, out: &mut Vec<(u32, ItemKind, bool)>) -> bool {
    let mut pending = false;
    for item in root.children() {
        if let Some(kind) = ItemKind::of(item.kind()) {
            if kind == ItemKind::Macro {
                pending |= crate::module_macros::candidate(item, text);
            }
            out.push((item.index(), kind, false));
        } else if item.kind() == Kind::MacroInvocation {
            pending = true;
        }
        if item.kind() == Kind::ForeignBlock {
            if let Some(list) = item.child(Kind::ItemList) {
                collect(list, text, out);
            }
        } else {
            let locals = local_items(item, text);
            out.extend(locals.into_iter().map(|(node, kind)| (node, kind, true)));
        }
    }
    pending
}

fn written_in_blocks(declaration: Node<'_>) -> impl Iterator<Item = Node<'_>> {
    let blocks = (declaration.subtree()).filter(|n| n.kind() == Kind::Block);
    let items = blocks.flat_map(|block| block.children());
    items.filter(|n| matches!(n.kind(), Kind::ConstItem | Kind::StaticItem))
}

/// Whether a block of a declaration declares a constant or a static
/// (`const.local`).
pub(crate) fn has_local_items(declaration: Node<'_>) -> bool {
    written_in_blocks(declaration).next().is_some()
}

/// The constants and statics that the blocks of a declaration declare
/// (`const.local`), in the order of the text.
pub(crate) fn local_items(declaration: Node<'_>, text: &str) -> Vec<(u32, ItemKind)> {
    let written = declaration.text(text);
    // Most declarations have none, which their text shows without a walk.
    if !written.contains("const") && !written.contains("static") {
        return Vec::new();
    }
    let mut found: Vec<_> = written_in_blocks(declaration)
        .filter_map(|n| Some((n.index(), ItemKind::of(n.kind())?)))
        .collect();
    found.sort_unstable_by_key(|(node, _)| *node);
    found
}

/// `#[attr(Lang { item: "name" })]` among a declaration's attributes: the
/// language item it marks (RFC 0018), whatever file it is in.
/// `#[attr(Erase)]` on a function: its calls are removed from the compiled
/// program (`fn.erase`, RFC 0080).
pub fn erase_attr(decl: proverb_syntax::Node<'_>, text: &str) -> bool {
    use proverb_syntax::Kind as K;
    decl.children().filter(|c| c.kind() == K::Attr).any(|attr| {
        let toks: Vec<proverb_syntax::Node<'_>> = attr
            .children()
            .filter(|t| !matches!(t.kind(), K::Hash | K::LBracket | K::RBracket))
            .collect();
        toks.len() == 4
            && toks[0].kind() == K::Ident
            && toks[0].text(text) == "attr"
            && toks[1].kind() == K::LParen
            && toks[2].kind() == K::Ident
            && toks[2].text(text) == "Erase"
            && toks[3].kind() == K::RParen
    })
}

/// Whether an enum's variant stands for the forms with no name of their own,
/// which a `match` covers only by `_` or a binding (`logic.strategy.term`).
pub fn unlisted_variant(
    variant: proverb_syntax::Node<'_>,
    text: &(impl std::ops::Index<std::ops::Range<usize>, Output = str> + ?Sized),
) -> bool {
    lang_attr(variant, text).as_deref() == Some("proof.term.unlisted")
}

pub fn lang_attr(
    decl: proverb_syntax::Node<'_>,
    text: &(impl std::ops::Index<std::ops::Range<usize>, Output = str> + ?Sized),
) -> Option<String> {
    use proverb_syntax::Kind as K;
    decl.children()
        .filter(|c| c.kind() == K::Attr)
        .find_map(|attr| {
            // `#[` and `]` may or may not be children of the attribute
            let toks: Vec<proverb_syntax::Node<'_>> = attr
                .children()
                .filter(|t| !matches!(t.kind(), K::Hash | K::LBracket | K::RBracket))
                .collect();
            let words = [
                (0, K::Ident, Some("attr")),
                (1, K::LParen, None),
                (2, K::Ident, Some("Lang")),
                (3, K::LBrace, None),
                (4, K::Ident, Some("item")),
                (5, K::Colon, None),
                (7, K::RBrace, None),
                (8, K::RParen, None),
            ];
            if toks.len() != 9
                || !words.iter().all(|&(i, k, word)| {
                    toks[i].kind() == k && word.is_none_or(|w| toks[i].text(text) == w)
                })
                || toks[6].kind() != K::Str
            {
                return None;
            }
            proverb_syntax::lex::string_value(toks[6].text(text))
        })
}

/// The leaves of a `use` tree: for each name it brings in, the path it
/// follows and the name it binds (`as` included). A group's entry is a
/// nested tree, or a name with its `as`.
fn use_leaves(
    text: &str,
    tree: Node<'_>,
    prefix: &mut Vec<String>,
    module: ModuleId,
    out: &mut Vec<(ModuleId, Vec<String>, String)>,
) {
    let depth = prefix.len();
    let (mut group, mut alias, mut after_as) = (None, None, false);
    for n in tree.children() {
        match n.kind() {
            Kind::As => after_as = true,
            Kind::Ident if after_as => alias = Some(n.text(text).to_string()),
            Kind::Ident => prefix.push(n.text(text).to_string()),
            Kind::ImportList => group = Some(n),
            _ => {}
        }
    }
    if let Some(group) = group {
        let mut entries = group.children().peekable();
        while let Some(entry) = entries.next() {
            match entry.kind() {
                Kind::UseTree => use_leaves(text, entry, prefix, module, out),
                Kind::Ident => {
                    let name = entry.text(text).to_string();
                    let mut bound = name.clone();
                    if entries.peek().map(|n| n.kind()) == Some(Kind::As) {
                        entries.next();
                        if let Some(a) = entries.next_if(|n| n.kind() == Kind::Ident) {
                            bound = a.text(text).to_string();
                        }
                    }
                    let mut path = prefix.clone();
                    path.push(name);
                    out.push((module, path, bound));
                }
                _ => {}
            }
        }
    } else if let Some(last) = prefix.last() {
        out.push((
            module,
            prefix.clone(),
            alias.unwrap_or_else(|| last.clone()),
        ));
    }
    prefix.truncate(depth);
}

/// Whether it declares generic Rust functions. They have no C prototype: their
/// parameters cross by address, and rustc has checked what may leave a thread
/// (`rust.generic.instances`).
pub fn generic_for_rust(path: &str) -> bool {
    path.ends_with("/generic.prvb") && made_for_rust(path)
}

/// Whether the compiler made a file for the Rust crates of a program.
pub fn made_for_rust(path: &str) -> bool {
    let mut parts = std::path::Path::new(path)
        .components()
        .rev()
        .map(|part| part.as_os_str());
    parts.any(|part| part == "bridge")
        && ["rust", "proverb-cache", "target"]
            .iter()
            .all(|name| parts.next() == Some(name.as_ref()))
}
