//! The checked program: its declarations' typed trees, by name, and those of
//! `std`, which say how its functions are called.

use std::collections::{BTreeMap, HashMap};
use std::path::Path;

use proverb_resolve::organization::{read_crate, standard_configuration};
use proverb_resolve::{CrateEdges, FileId, PackageId, Resolved, resolve_organized_beside};
use proverb_typed::{DeclKind, EnumDecl, FnDecl, StructDecl, Ty, TyId, TypedDecl};
use proverb_types::typed_out;

pub type R<T> = Result<T, String>;

pub struct World {
    pub resolved: Resolved,
    /// Those of the program, and then those of `std`.
    pub decls: Vec<TypedDecl>,
    pub own: usize,
    pub packages: Vec<Package>,
    /// Those of each file, which its tree no longer has.
    pub comments: Vec<Vec<proverb_syntax::Span>>,
    pub bridge: crate::bridge::Bridge,
    types: HashMap<String, usize>,
    fns: HashMap<String, usize>,
}

/// A package of the program, the root first.
#[derive(Default)]
pub struct Package {
    /// Its first file, `src/lib.prvb` unless `Proverb.toml` says another.
    pub root: String,
    pub name: String,
    pub folder: std::path::PathBuf,
    pub binary: bool,
    /// The names that it gives other packages, and theirs.
    pub uses: Vec<(String, usize, bool)>,
    /// The declarations checked with the driver, used only to resolve calls.
    pub rust: bool,
}

/// The package in a folder, with those that it depends on by path. That
/// `proverb check` accepts it is checked before.
pub fn load_package(folder: &Path, test: bool) -> R<World> {
    let mut packages = Vec::new();
    find(folder, &mut packages)?;
    let prefix = proverb_sysroot::prefix(proverb_target::Target::host());
    let (mut sources, mut parsed, mut modules, mut edges) = (vec![], vec![], vec![], vec![]);
    for (i, p) in packages.iter().enumerate() {
        let made = read_crate(
            &p.folder,
            Path::new(&p.root),
            &p.name,
            &standard_configuration(test && i == 0),
        )
        .map_err(|e| format!("{}: {e}", p.folder.display()))?;
        sources.push(made.source);
        parsed.extend(made.parsed);
        modules.extend(made.modules.into_iter().map(Some));
        edges.push(CrateEdges {
            library: !p.binary,
            aliases: p
                .uses
                .iter()
                .map(|(n, i, public)| (n.clone(), (PackageId(*i as u32), *public)))
                .collect::<BTreeMap<_, _>>(),
        });
    }
    world(
        resolve_organized_beside(&prefix.resolved, sources, parsed, modules, edges, 1),
        packages,
    )
}

fn find(folder: &Path, out: &mut Vec<Package>) -> R<usize> {
    let folder = folder
        .canonicalize()
        .map_err(|e| format!("{}: {e}", folder.display()))?;
    if let Some(i) = out.iter().position(|p| p.folder == folder) {
        return Ok(i);
    }
    let read = |name: &str| {
        std::fs::read_to_string(folder.join(name))
            .map_err(|e| format!("{}/{name}: {e}", folder.display()))
    };
    let manifest: toml::Table = read("Proverb.toml")?
        .parse()
        .map_err(|e| format!("Proverb.toml: {e}"))?;
    let name = manifest["package"]["name"]
        .as_str()
        .ok_or("a package without a name")?
        .replace('-', "_");
    let at = out.len();
    let binary = folder.join("src/main.prvb").exists();
    let written = manifest
        .get("lib")
        .and_then(|l| l.get("path"))
        .and_then(|p| p.as_str());
    let root = written
        .unwrap_or(if binary {
            "src/main.prvb"
        } else {
            "src/lib.prvb"
        })
        .to_string();
    out.push(Package {
        name,
        root,
        binary,
        rust: false,
        folder: folder.clone(),
        uses: vec![],
    });
    if let Some(all) = manifest.get("dependencies").and_then(|d| d.as_table()) {
        for (alias, of) in all {
            if alias == "rust" {
                let path = folder.join("target/proverb-cache/rust/bridge/proverb");
                let i = find(&path, out)?;
                out[i].rust = true;
                out[at].uses.push(("rust".into(), i, false));
                continue;
            }
            let path = of
                .get("path")
                .and_then(|p| p.as_str())
                .ok_or("only `path` dependencies")?;
            let i = find(&folder.join(path), out)?;
            let public = of.get("public").and_then(|v| v.as_bool()).unwrap_or(false);
            out[at].uses.push((alias.replace('-', "_"), i, public));
        }
    }
    Ok(at)
}

fn world(resolved: Resolved, packages: Vec<Package>) -> R<World> {
    let target = proverb_target::Target::host();
    let prefix = proverb_sysroot::prefix(target);
    if resolved.errors() != 0 {
        return Err(format!("not accepted: {}", resolved.render()));
    }
    let checked = proverb_types::check_beside_prefix(&prefix.types, &resolved, 1, true, target);
    if checked.errors() != 0 {
        return Err(format!("not accepted: {}", checked.render(&resolved)));
    }
    let mut decls = typed_out::emit_all(&resolved, &checked)
        .into_iter()
        .map(|(_, tree)| tree.map_err(|e| format!("no typed tree: {}", e.what)))
        .collect::<R<Vec<_>>>()?;
    let own = decls.len();
    decls.extend(
        typed_out::emit_std(&resolved, &checked)
            .into_iter()
            .filter_map(|(_, tree)| tree.ok()),
    );
    let mut world = World {
        resolved,
        decls: Vec::new(),
        own,
        comments: vec![],
        bridge: crate::bridge::Bridge::read(&packages)?,
        packages,
        types: HashMap::new(),
        fns: HashMap::new(),
    };
    for (i, d) in decls.iter_mut().enumerate() {
        // `foundation` is the part of `std` that proofs are made of
        for path in &mut d.paths {
            if let Some(rest) = path.strip_prefix("foundation::") {
                *path = format!("std::{rest}").into();
            }
        }
        let path = d.path_of(d.path).to_string();
        match d.kind {
            DeclKind::Fn(_) | DeclKind::LogicFn(_) => world.fns.insert(path, i),
            DeclKind::Struct(_) | DeclKind::Enum(_) | DeclKind::Trait(_) | DeclKind::Perm(_) => {
                world.types.insert(path, i)
            }
            _ => None,
        };
    }
    world.decls = decls;
    world.comments = (world.resolved.world.files.iter())
        .map(|f| {
            if world.packages.is_empty() {
                f.parsed.comments.to_vec()
            } else {
                proverb_syntax::parse_module(&f.text).comments.to_vec()
            }
        })
        .collect();
    Ok(world)
}

impl World {
    pub fn line(&self, d: &TypedDecl, node: u32) -> usize {
        let file = self.resolved.world.file(FileId(d.file));
        let at = file.parsed.tree.node(node).span().start as usize;
        file.text[0..at].matches('\n').count() + 1
    }

    pub fn type_decl(&self, path: &str) -> Option<&TypedDecl> {
        self.types.get(path).map(|&i| &self.decls[i])
    }

    /// A runtime function of the program, by its path.
    pub fn runtime_fn(&self, path: &str) -> Option<&FnDecl> {
        match &self.decls[*self.fns.get(path)?].kind {
            DeclKind::Fn(f) => Some(f),
            _ => None,
        }
    }

    pub fn fn_decl(&self, path: &str) -> Option<&TypedDecl> {
        self.fns.get(path).map(|&i| &self.decls[i])
    }

    pub fn struct_decl(&self, path: &str) -> Option<(&TypedDecl, &StructDecl)> {
        let d = self.type_decl(path)?;
        match &d.kind {
            DeclKind::Struct(s) => Some((d, s)),
            _ => None,
        }
    }

    pub fn enum_decl(&self, path: &str) -> Option<(&TypedDecl, &EnumDecl)> {
        let d = self.type_decl(path)?;
        match &d.kind {
            DeclKind::Enum(e) => Some((d, e)),
            _ => None,
        }
    }

    /// Whether values of the type exist only in proofs. Such fields,
    /// parameters, bindings and arguments are left out.
    pub fn ghost(&self, d: &TypedDecl, ty: TyId) -> bool {
        match d.ty(ty) {
            Ty::Proof(_) | Ty::Nat | Ty::IntLogic | Ty::Prop | Ty::Arrow { .. } | Ty::Snap(_) => {
                true
            }
            Ty::Tuple(parts) | Ty::Dependent { parts, .. } => {
                !parts.is_empty() && parts.iter().all(|&p| self.ghost(d, p))
            }
            Ty::Adt { path, .. } => self.ghost_type(d.path_of(*path)),
            _ => false,
        }
    }

    pub fn ghost_type(&self, path: &str) -> bool {
        if path.starts_with("std::logical::")
            || path.starts_with("std::perm::")
            || matches!(path, "std::lifetime::Alive" | "std::alloc::Malloc")
        {
            return true;
        }
        match self.type_decl(path).map(|d| &d.kind) {
            Some(DeclKind::Struct(s)) => s.logical || s.phantom,
            Some(DeclKind::Enum(e)) => e.logical || e.phantom,
            Some(DeclKind::Perm(_)) => true,
            _ => false,
        }
    }
}

impl World {
    /// Where another crate finds an item: its module may be private, and a
    /// `pub use` above it public.
    pub fn exported(&self, package: &str, inside: &str, outside: bool) -> String {
        if !outside {
            return inside.to_string();
        }
        let name = inside.rsplit("::").next().unwrap_or(inside);
        for file in &self.resolved.world.files {
            let module = &self.resolved.world.modules[file.module.0 as usize].path;
            if module.len() != 1 || module[0] != package {
                continue;
            }
            for item in file.parsed.tree.root().children() {
                let text = item.text(&file.text).to_string();
                let exports =
                    item.kind() == proverb_syntax::Kind::UseItem && text.starts_with("pub use");
                if exports
                    && text
                        .split(|c: char| !c.is_alphanumeric() && c != '_')
                        .any(|w| w == name)
                {
                    return name.to_string();
                }
            }
        }
        inside.to_string()
    }
}
