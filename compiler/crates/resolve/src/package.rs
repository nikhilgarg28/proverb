//! Packages, modules, files and the declarations in them.
//!
//! A package is a directory tree: each directory is a module, and the
//! files of a directory share the module's names (`mod.module`,
//! `mod.package`). This is built once from the parsed files and then only
//! read, so files can be resolved against it on any number of threads.

use proverb_syntax::{Kind, Node, Parsed, Span};
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PackageId(pub u32);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ModuleId(pub u32);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FileId(pub u32);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ItemId(pub u32);

/// Where a declaration can be used from (`mod.vis`), narrowest first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Vis {
    File,
    Module,
    Package,
    Public,
}

impl Vis {
    /// How it is written.
    pub fn written(self) -> &'static str {
        match self {
            Vis::File => "no keyword",
            Vis::Module => "`pub(mod)`",
            Vis::Package => "`pub(pkg)`",
            Vis::Public => "`pub`",
        }
    }

    /// Where it reaches.
    pub fn reach(self) -> &'static str {
        match self {
            Vis::File => "its file",
            Vis::Module => "its module",
            Vis::Package => "its package",
            Vis::Public => "every package",
        }
    }

    /// The visibility written on a declaration or a field.
    pub fn of(item: Node<'_>, text: &str) -> Vis {
        match item.child(Kind::Vis) {
            None => Vis::File,
            Some(v) => match v.child(Kind::Ident).map(|i| i.text(text)) {
                Some("mod") => Vis::Module,
                Some("pkg") => Vis::Package,
                _ => Vis::Public,
            },
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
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
}

impl ItemKind {
    pub fn of(kind: Kind) -> Option<ItemKind> {
        Some(match kind {
            Kind::FnItem => ItemKind::Fn,
            Kind::StructItem => ItemKind::Struct,
            Kind::EnumItem => ItemKind::Enum,
            Kind::UnionItem => ItemKind::Union,
            Kind::InterfaceItem => ItemKind::Interface,
            Kind::TypeItem => ItemKind::Type,
            Kind::ConstItem => ItemKind::Const,
            Kind::StaticItem => ItemKind::Static,
            Kind::PropItem => ItemKind::Prop,
            Kind::PermItem => ItemKind::Perm,
            _ => return None,
        })
    }

    pub fn noun(self) -> &'static str {
        match self {
            ItemKind::Fn => "function",
            ItemKind::Struct => "struct",
            ItemKind::Enum => "enum",
            ItemKind::Union => "union",
            ItemKind::Interface => "interface",
            ItemKind::Type => "type",
            ItemKind::Const => "constant",
            ItemKind::Static => "static",
            ItemKind::Prop => "proposition",
            ItemKind::Perm => "permission",
        }
    }
}

/// A declaration with a name of its module.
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
}

pub struct Module {
    pub package: PackageId,
    /// the path of the module: the package's name, then directories
    pub path: Vec<String>,
    pub files: Vec<FileId>,
    /// by name, in the order of the files and of the text
    pub names: HashMap<String, Vec<ItemId>>,
    pub children: HashMap<String, ModuleId>,
}

impl Module {
    pub fn shown(&self) -> String {
        self.path.join("::")
    }
}

pub struct File {
    pub module: ModuleId,
    /// the path as given, for messages
    pub path: String,
    pub text: String,
    pub parsed: Parsed,
}

pub struct Package {
    pub name: String,
    pub root: ModuleId,
}

/// The source of one package: its name and its files, each with a path
/// from the package's root, `/` between directories.
#[derive(Clone)]
pub struct PackageSource {
    pub name: String,
    /// what to put before a file's path in a message, so that it is a
    /// path the reader can open; empty for none
    pub shown_under: String,
    pub files: Vec<(String, String)>,
}

impl PackageSource {
    /// The packages of an example written as one text. A line
    /// `// file: pkg/dir/name.prvb` starts a file of the package `pkg`; a
    /// line `// file: name.prvb` starts a file of the package `example`,
    /// in its top module. What follows a `,` on the line is a comment.
    /// Text before the first such line is a file of `example` too.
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
        let mut packages: Vec<PackageSource> = Vec::new();
        for (path, body) in files {
            let (package, rest) = path.split_once('/').unwrap_or(("example", &path));
            let at = match packages.iter().position(|p| p.name == package) {
                Some(i) => i,
                None => {
                    packages.push(PackageSource {
                        name: package.to_string(),
                        shown_under: package.to_string(),
                        files: Vec::new(),
                    });
                    packages.len() - 1
                }
            };
            packages[at].files.push((rest.to_string(), body));
        }
        packages
    }

    /// Read a package from disk. A directory is a package named after it,
    /// with every `.prvb` file beneath it; a file is a package of one
    /// module with that one file, named after the file.
    ///
    /// How a package is named, and what else a manifest says, is not yet
    /// specified; this is what stands in for it.
    pub fn read(path: &std::path::Path) -> std::io::Result<PackageSource> {
        let stem = |p: &std::path::Path| {
            p.file_stem().map_or_else(
                || "package".to_string(),
                |s| s.to_string_lossy().to_string(),
            )
        };
        if path.is_file() {
            let name = path
                .file_name()
                .map_or_else(String::new, |n| n.to_string_lossy().to_string());
            let dir = path
                .parent()
                .map_or_else(String::new, |d| d.to_string_lossy().to_string());
            return Ok(PackageSource {
                name: stem(path),
                shown_under: dir,
                files: vec![(name, std::fs::read_to_string(path)?)],
            });
        }
        let mut files = Vec::new();
        fn visit(
            dir: &std::path::Path,
            prefix: &str,
            files: &mut Vec<(String, String)>,
        ) -> std::io::Result<()> {
            let mut entries: Vec<_> = std::fs::read_dir(dir)?.collect::<Result<_, _>>()?;
            entries.sort_by_key(|e| e.file_name());
            for entry in entries {
                let path = entry.path();
                let name = entry.file_name().to_string_lossy().to_string();
                if path.is_dir() {
                    visit(&path, &format!("{prefix}{name}/"), files)?;
                } else if path.extension().is_some_and(|e| e == "prvb") {
                    files.push((format!("{prefix}{name}"), std::fs::read_to_string(&path)?));
                }
            }
            Ok(())
        }
        visit(path, "", &mut files)?;
        let canonical = path.canonicalize().unwrap_or_else(|_| path.to_path_buf());
        Ok(PackageSource {
            name: stem(&canonical),
            shown_under: path.to_string_lossy().trim_end_matches('/').to_string(),
            files,
        })
    }
}

#[derive(Default)]
pub struct World {
    pub packages: Vec<Package>,
    pub modules: Vec<Module>,
    pub files: Vec<File>,
    pub items: Vec<Item>,
    /// every item of every module, by name: for the help that says which
    /// module declares a name that was not found
    pub by_name: HashMap<String, Vec<ItemId>>,
}

impl World {
    pub fn module(&self, id: ModuleId) -> &Module {
        &self.modules[id.0 as usize]
    }
    pub fn file(&self, id: FileId) -> &File {
        &self.files[id.0 as usize]
    }
    pub fn item(&self, id: ItemId) -> &Item {
        &self.items[id.0 as usize]
    }
    pub fn package_named(&self, name: &str) -> Option<PackageId> {
        self.packages
            .iter()
            .position(|p| p.name == name)
            .map(|i| PackageId(i as u32))
    }

    fn add_module(&mut self, package: PackageId, path: Vec<String>) -> ModuleId {
        self.modules.push(Module {
            package,
            path,
            files: Vec::new(),
            names: HashMap::new(),
            children: HashMap::new(),
        });
        ModuleId(self.modules.len() as u32 - 1)
    }

    /// The module for a directory of a package, made with those above it if
    /// this is the first file seen there.
    fn module_at(&mut self, package: PackageId, dirs: &[&str]) -> ModuleId {
        let mut at = self.packages[package.0 as usize].root;
        for dir in dirs {
            at = match self.module(at).children.get(*dir) {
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
    pub fn new(sources: Vec<PackageSource>, mut parsed: Vec<Parsed>) -> World {
        let mut world = World::default();
        parsed.reverse();
        for source in sources {
            let package = PackageId(world.packages.len() as u32);
            let root = world.add_module(package, vec![source.name.clone()]);
            world.packages.push(Package {
                name: source.name,
                root,
            });
            let under = source.shown_under;
            for (path, text) in source.files {
                let mut dirs: Vec<&str> = path.split('/').collect();
                dirs.pop();
                let module = world.module_at(package, &dirs);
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
                    parsed: parsed.pop().expect("one parse per file"),
                });
                world.declare(id);
            }
        }
        world
    }

    /// Enter the declarations of a file into its module.
    fn declare(&mut self, id: FileId) {
        let file = &self.files[id.0 as usize];
        let module = file.module;
        let mut found = Vec::new();
        collect(file.parsed.tree.root(), &file.text, &mut found);
        for (node, kind) in found {
            let n = file.parsed.tree.node(node);
            let Some(name) = name_of(n) else {
                continue;
            };
            let variants = n
                .children()
                .flat_map(|c| match c.kind() {
                    Kind::VariantList => c.children().collect::<Vec<_>>(),
                    Kind::PropCtor => vec![c],
                    _ => Vec::new(),
                })
                .filter(|v| matches!(v.kind(), Kind::Variant | Kind::PropCtor))
                .filter_map(|v| v.child(Kind::Ident))
                .map(|v| (v.text(&file.text).to_string(), v.span()))
                .collect();
            let item = Item {
                name: name.text(&file.text).to_string(),
                kind,
                vis: Vis::of(n, &file.text),
                module,
                file: id,
                node,
                name_span: name.span(),
                variants,
            };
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

    /// Whether an item can be named from a file (`mod.vis`).
    pub fn visible(&self, item: &Item, from: FileId) -> bool {
        let here = self.file(from).module;
        item.file == from
            || match item.vis {
                Vis::File => false,
                Vis::Module => item.module == here,
                Vis::Package => self.module(item.module).package == self.module(here).package,
                Vis::Public => true,
            }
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

/// The declarations of a file that have a name of the module: its items,
/// and those of the C headers it imports.
fn collect(root: Node<'_>, text: &str, out: &mut Vec<(u32, ItemKind)>) {
    let _ = text;
    for item in root.children() {
        if let Some(kind) = ItemKind::of(item.kind()) {
            out.push((item.index(), kind));
        } else if item.kind() == Kind::ForeignBlock
            && let Some(list) = item.child(Kind::ItemList)
        {
            collect(list, text, out);
        }
    }
}
