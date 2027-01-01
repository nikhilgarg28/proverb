//! The checked program: its declarations' typed trees, by name.

use std::collections::HashMap;

use proverb_resolve::{FileId, PackageSource, Resolved, parse_all, resolve_beside};
use proverb_testkit::litmus;
use proverb_typed::{DeclKind, EnumDecl, FnDecl, StructDecl, Ty, TyId, TypedDecl};
use proverb_types::typed_out;

pub type R<T> = Result<T, String>;

pub struct World {
    pub resolved: Resolved,
    pub decls: Vec<TypedDecl>,
    types: HashMap<String, usize>,
    fns: HashMap<String, usize>,
}

/// Checks the program and keeps its typed trees.
pub fn load(text: &str) -> R<World> {
    if let Some(e) = litmus::report(text).all().next() {
        return Err(format!("not accepted: {}: {}", e.code, e.message));
    }
    let target = proverb_target::Target::host();
    let prefix = proverb_sysroot::prefix(target);
    let sources = PackageSource::from_example(text);
    let parsed = parse_all(&sources, 1);
    let resolved = resolve_beside(&prefix.resolved, sources, parsed, 1);
    let checked = proverb_types::check_beside_prefix(&prefix.types, &resolved, 1, true, target);
    let decls = typed_out::emit_all(&resolved, &checked)
        .into_iter()
        .map(|(_, tree)| match tree {
            Ok(mut tree) => {
                // Much of what this knows by a path in `std` is declared in
                // `foundation` now, and `std` hands it on.
                for path in &mut tree.paths {
                    if let Some(rest) = path.strip_prefix("foundation::") {
                        *path = format!("std::{rest}");
                    }
                }
                Ok(tree)
            }
            Err(e) => Err(format!("no typed tree: {}", e.what)),
        })
        .collect::<R<Vec<_>>>()?;
    let mut world = World {
        resolved,
        decls: Vec::new(),
        types: HashMap::new(),
        fns: HashMap::new(),
    };
    for (i, d) in decls.iter().enumerate() {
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
    Ok(world)
}

impl World {
    pub fn line(&self, d: &TypedDecl, node: u32) -> usize {
        let file = self.resolved.world.file(FileId(d.file));
        let at = file.parsed.tree.node(node).span().start as usize;
        file.text.as_str()[..at].matches('\n').count() + 1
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
        if path.starts_with("std::logical::") || path.starts_with("std::perm::") {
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
