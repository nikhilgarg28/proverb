//! The checked program: its declarations' typed trees, by name.

use std::collections::HashMap;

use proverb_elab::diagnostics::{self, Failure};
use proverb_resolve::organization::standard_configuration;
use proverb_resolve::{FileId, PackageSource, Resolved};
use proverb_syntax::{Diagnostic, configuration::select, parse_direct_captures, render_text};
use proverb_typed::{DeclKind, EnumDecl, FnDecl, StructDecl, Ty, TyId, TypedDecl};
use proverb_types::typed_out;

use crate::checked::{Rejection, verify};
use crate::closures;

pub type R<T> = Result<T, String>;

pub struct World {
    pub resolved: Resolved,
    pub decls: Vec<TypedDecl>,
    types: HashMap<String, usize>,
    fns: HashMap<String, usize>,
}

/// Checks the program and keeps its typed trees.
pub fn load(text: &str) -> R<World> {
    let target = proverb_target::Target::host();
    let prefix = proverb_sysroot::prefix(target);
    let mut sources = PackageSource::from_example(text);
    // a crate has a file of its own, and the facade may leave it out
    for crate_ in &mut sources {
        if crate_.files.iter().all(|(path, _)| path.contains('/')) {
            crate_.files.push(("lib.prvb".into(), String::new().into()));
        }
    }
    // the tests too, which Rust leaves out of what is not a test build
    let configuration = standard_configuration(true);
    let parsed = sources
        .iter()
        .flat_map(|p| &p.files)
        .map(|(_, text)| select(parse_direct_captures(text), text, &configuration))
        .collect();
    let resolved = closures::expand(&prefix, target, sources, parsed);
    let accepted = |found: Vec<(usize, Diagnostic)>| {
        let errors: Vec<_> = found
            .iter()
            .filter(|(_, d)| !d.is_warning())
            .map(|(file, d)| render_text(&resolved.world.files[*file].source(), d))
            .collect();
        match errors.is_empty() {
            true => Ok(()),
            false => Err(format!("not accepted:\n{}", errors.join("\n"))),
        }
    };
    let each = resolved.files.iter().enumerate();
    accepted(
        each.flat_map(|(i, f)| f.diags.iter().map(move |d| (i, d.clone())))
            .collect(),
    )?;
    let checked = proverb_types::check_beside_prefix(&prefix.types, &resolved, 1, true, target);
    let each = checked.files.iter().enumerate();
    accepted(
        each.flat_map(|(i, f)| f.diags.iter().map(move |d| (i, d.clone())))
            .collect(),
    )?;
    let errors = typed_out::declaration_errors(&resolved, &checked);
    accepted(errors.into_iter().map(|(f, d)| (f.0 as usize, d)).collect())?;
    let mut decls = typed_out::emit_all(&resolved, &checked)
        .into_iter()
        .map(|(_, tree)| tree.map_err(|e| format!("no typed tree: {}", e.what)))
        .collect::<R<Vec<_>>>()?;
    // the proofs, which takes the checked program
    let reported = |found: Result<(u32, Diagnostic), Failure>| match found {
        Ok((file, d)) => accepted(vec![(file as usize, d)]),
        Err(f) => Err(format!("not accepted:\n{}\nhelp: {}", f.message, f.help)),
    };
    match verify(&resolved, checked, target, 1, |_| ()) {
        Ok(()) => {}
        Err(Rejection::Instances(d)) => reported(*d)?,
        Err(Rejection::Elaboration(stop)) => reported(diagnostics::elaboration(&stop, &resolved))?,
        Err(Rejection::Core(e, origins)) => {
            reported(diagnostics::rejection(&e, &origins, |file| {
                let f = resolved.world.files.get(file as usize)?;
                Some((&f.parsed.tree, &f.text))
            }))?
        }
    }
    // `std` re-exports part of what it has from `foundation`, which Rust's
    // names don't distinguish
    for d in &mut decls {
        for path in &mut d.paths {
            if let Some(rest) = path.strip_prefix("foundation::") {
                *path = format!("std::{rest}").into();
            }
        }
    }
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

    /// Whether a value of the type may not be dropped (`!Discard`).
    pub fn linear(&self, d: &TypedDecl, ty: TyId) -> bool {
        match d.ty(ty) {
            Ty::Tuple(parts) => parts.iter().any(|&p| self.linear(d, p)),
            Ty::Adt { path, args, .. } => {
                let of = self.type_decl(d.path_of(*path)).map(|d| &d.kind);
                let own = match of {
                    Some(DeclKind::Struct(s)) => s.linear,
                    Some(DeclKind::Enum(e)) => e.linear,
                    _ => false,
                };
                own || args.iter().any(|&a| self.linear(d, a))
            }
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
