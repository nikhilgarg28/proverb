//! Types, bounds and paths.

use std::collections::BTreeMap;

use proverb_typed::{
    DeclKind, EnumDecl, ExprKind, ImplDecl, IntTy, LenKey, LocalDecl, LocalId, Mode, PathId,
    StructDecl, TermId, TraitRef, Ty, TyId, TyParam, TypedDecl,
};

use crate::names::{StdTrait, ident, std_trait, std_type};
use crate::world::{R, World};

/// The names a module's code uses from elsewhere: short name to full path.
#[derive(Default)]
pub struct Uses(pub BTreeMap<String, String>);

impl Uses {
    /// The path as code writes it, importing its last part when that name
    /// is free.
    pub fn name(&mut self, full: &str) -> String {
        let short = full.rsplit("::").next().unwrap_or(full);
        if short == full {
            return full.to_string();
        }
        let known = self
            .0
            .entry(short.to_string())
            .or_insert_with(|| full.to_string());
        if known == full {
            short.to_string()
        } else {
            full.to_string()
        }
    }

    /// Keeps a name of the module's own from being imported over.
    pub fn reserve(&mut self, name: &str) {
        self.0.insert(name.to_string(), String::new());
    }

    pub fn lines(&self) -> String {
        let mut from: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (module, name) in self.0.values().filter_map(|full| full.rsplit_once("::")) {
            from.entry(module).or_default().push(name);
        }
        from.into_iter()
            .map(|(module, names)| match names.as_slice() {
                [one] => format!("use {module}::{one};\n"),
                _ => format!("use {module}::{{{}}};\n", names.join(", ")),
            })
            .collect()
    }
}

/// What printing one declaration needs.
pub struct Cx<'a> {
    pub test: bool,
    pub world: &'a World,
    pub decl: &'a TypedDecl,
    pub uses: &'a mut Uses,
}

impl Cx<'_> {
    pub fn path(&self, id: PathId) -> &str {
        self.decl.path_of(id)
    }

    /// The path of a declaration of the program.
    pub fn item(&mut self, path: &str) -> R<String> {
        if let Some(known) = self.world.bridge.direct(path) {
            let known = known.to_string();
            return Ok(self.uses.name(&known));
        }
        if path.starts_with("rust::") {
            return Err(format!("`{path}`, which only the bridge has"));
        }
        if path.starts_with("std::") || path.contains('#') || path.contains('$') {
            return Err(format!("`{}`", unmarked(path)));
        }
        let (package, inside) = path.split_once("::").ok_or("a path of one part")?;
        // the root package is `crate`; a dependency's path has its own name
        let own = self.decl.module.split("::").next();
        let head = if self.world.packages[0].name == package {
            "crate".to_owned()
        } else {
            format!("crate::{package}")
        };
        let inside = &self.world.exported(package, inside, own != Some(package));
        let in_module = path.strip_prefix(&format!("{}::", self.decl.module));
        Ok(match in_module {
            Some(name) if !name.contains("::") => ident(name),
            _ => {
                let inside: Vec<_> = inside.split("::").map(ident).collect();
                self.uses.name(&format!("{head}::{}", inside.join("::")))
            }
        })
    }

    pub fn type_name(&mut self, path: &str) -> R<String> {
        match std_type(path) {
            Some(name) => Ok(self.uses.name(name)),
            None => self.item(path),
        }
    }

    pub fn ty(&mut self, id: TyId) -> R<String> {
        let ghost = |cx: &Self, ty| cx.world.ghost(cx.decl, ty);
        Ok(match self.decl.ty(id) {
            Ty::Int(int) => int_name(*int).to_string(),
            Ty::Bool => "bool".into(),
            Ty::Char => "char".into(),
            Ty::Float { width } => format!("f{width}"),
            Ty::Str => "str".into(),
            Ty::Never => "!".into(),
            Ty::Tuple(parts) | Ty::Dependent { parts, .. } => {
                let mut out = Vec::new();
                for &part in parts {
                    if !ghost(self, part) {
                        out.push(self.ty(part)?);
                    }
                }
                tuple(&out)
            }
            Ty::Array { elem, len } => {
                let len = length(len);
                format!("[{}; {len}]", self.ty(*elem)?)
            }
            Ty::Slice(elem) => format!("[{}]", self.ty(*elem)?),
            Ty::Adt {
                path,
                args,
                indices,
            } => {
                let path = self.path(*path).to_string();
                if path == "std::ffi::Foreign" {
                    let t = self.ty(args[0])?;
                    if t != "CxxString" {
                        return Err("unmapped foreign object".into());
                    }
                    return Ok(t);
                }
                let lives = self.lifetimes(&path, indices);
                if path == "rust::Str" || path == "rust::Bytes" {
                    let of = if path == "rust::Str" { "str" } else { "[u8]" };
                    return Ok(format!(
                        "&{}{of}",
                        lives.first().map(|l| format!("{l} ")).unwrap_or_default()
                    ));
                }
                if let Some(sigil) = reference(&path) {
                    let life = lives.first().map(|l| format!("{l} ")).unwrap_or_default();
                    let sigil = sigil.replacen('&', &format!("&{life}"), 1);
                    return Ok(format!("{sigil}{}", self.ty(args[0])?));
                }
                let name = self.type_name(&path)?;
                let args = self.args_of(&path, args)?;
                let args = lives.into_iter().chain(args).collect::<Vec<_>>();
                if args.is_empty() {
                    name
                } else {
                    format!("{name}<{}>", args.join(", "))
                }
            }
            Ty::Param(name) => ident(name),
            Ty::Assoc {
                r#trait,
                name,
                args,
                ..
            } => {
                let of = self.ty(args[0])?;
                let r#trait = self
                    .trait_name(*r#trait)?
                    .ok_or("an associated type of a proof-only trait")?;
                let rest = self.ty_args(&args[1..])?;
                if matches!(self.decl.ty(args[0]), Ty::Param(_)) && rest.is_empty() {
                    return Ok(format!("{of}::{name}"));
                }
                format!("<{of} as {trait}{rest}>::{name}")
            }
            Ty::FnPtr {
                modes, params, ret, ..
            } => {
                let mut out = Vec::new();
                for (mode, param) in modes.iter().zip(params) {
                    out.push(format!("{}{}", sigil(*mode), self.ty(*param)?));
                }
                format!("fn({}) -> {}", out.join(", "), self.ty(*ret)?)
            }
            Ty::Ptr(of) => format!("*mut {}", self.ty(*of)?),
            Ty::Closure(_) => return Err("a closure's type".into()),
            Ty::Any { .. } | Ty::Bound { .. } => return Err("a trait value".into()),
            Ty::ExternFn { .. } => return Err("a C function pointer".into()),
            Ty::Static(_) => return Err("a handle to a static".into()),
            Ty::Const(len) => length(len),
            Ty::Infer => "_".into(),
            Ty::Arrow { .. } | Ty::Nat | Ty::IntLogic | Ty::Prop | Ty::Proof(_) | Ty::Snap(_) => {
                return Err("a type of the logic".into());
            }
        })
    }

    /// The arguments of a type that Rust has too: an allocator is only a
    /// permission, since Rust's containers have one of their own.
    fn args_of(&mut self, path: &str, args: &[TyId]) -> R<Vec<String>> {
        let world = self.world;
        let kept: Option<Vec<bool>> = world.type_decl(path).and_then(|d| match &d.kind {
            DeclKind::Struct(StructDecl { type_params, .. })
            | DeclKind::Enum(EnumDecl { type_params, .. }) => {
                Some(type_params.iter().map(|p| !ghost_param(d, p)).collect())
            }
            _ => None,
        });
        let mut out = Vec::new();
        for (i, &arg) in args.iter().enumerate() {
            let kept = kept
                .as_ref()
                .is_none_or(|k| k.get(i).copied().unwrap_or(true));
            if kept && !self.world.ghost(self.decl, arg) && !self.is_assurance(arg) {
                out.push(self.ty(arg)?);
            }
        }
        Ok(out)
    }

    /// The names of the periods among a type's logical arguments.
    fn lifetimes(&self, path: &str, indices: &[TermId]) -> Vec<String> {
        let takes: Vec<bool> = match self.world.type_decl(path).map(|d| (d, &d.kind)) {
            Some((d, DeclKind::Struct(s))) => {
                s.indices.iter().map(|p| is_lifetime(d, p.ty)).collect()
            }
            _ => return vec![],
        };
        let mut out = Vec::new();
        for (term, _) in indices.iter().zip(takes).filter(|(_, t)| *t) {
            let name = match &self.decl.term(*term).kind {
                ExprKind::Local(l) => self
                    .declared_lifetimes()
                    .into_iter()
                    .find(|(id, _)| id == l),
                _ => None,
            };
            out.extend(name.map(|(_, n)| format!("'{n}")));
        }
        out
    }

    /// The periods that the declaration is generic over.
    pub fn declared_lifetimes(&self) -> Vec<(LocalId, String)> {
        let d = self.decl;
        let named = |locals: &[LocalDecl], n: usize| {
            locals
                .iter()
                .take(n)
                .enumerate()
                .filter(|(_, l)| is_lifetime(d, l.ty))
                .map(|(i, l)| (LocalId(i as u32), l.name.clone()))
                .collect()
        };
        match &d.kind {
            DeclKind::Fn(f) => f
                .generic
                .iter()
                .map(|(l, _)| (*l, &f.locals[l.0 as usize]))
                .filter(|(_, l)| is_lifetime(d, l.ty))
                .map(|(i, l)| (i, l.name.clone()))
                .collect(),
            DeclKind::Struct(s) => named(&s.locals, s.indices.len()),
            DeclKind::Impl(i) => named(&i.locals, i.indices.len()),
            _ => vec![],
        }
    }

    pub fn ty_args(&mut self, args: &[TyId]) -> R<String> {
        let mut out = Vec::new();
        for &arg in args {
            if !self.world.ghost(self.decl, arg) && !self.is_assurance(arg) {
                out.push(self.ty(arg)?);
            }
        }
        Ok(if out.is_empty() {
            String::new()
        } else {
            format!("<{}>", out.join(", "))
        })
    }

    fn is_assurance(&self, ty: TyId) -> bool {
        matches!(self.decl.ty(ty), Ty::Adt { path, .. }
            if matches!(self.path(*path), "std::ops::Proved" | "std::ops::Asserted"))
    }

    /// The trait's name, or none for one that speaks only to proofs.
    pub fn trait_name(&mut self, id: PathId) -> R<Option<String>> {
        let path = self.path(id).to_string();
        match std_trait(&path) {
            Some(StdTrait::Ghost) => Ok(None),
            Some(StdTrait::Rust(name, _)) => Ok(Some(self.uses.name(name))),
            None => self.item(&path).map(Some),
        }
    }

    pub fn trait_ref(&mut self, r: &TraitRef) -> R<Option<String>> {
        let Some(name) = self.trait_name(r.r#trait)? else {
            return Ok(None);
        };
        let mut args = Vec::new();
        for &arg in &r.args {
            args.push(self.ty(arg)?);
        }
        for (name, ty) in &r.bindings {
            args.push(format!("{name} = {}", self.ty(*ty)?));
        }
        let args = if args.is_empty() {
            String::new()
        } else {
            format!("<{}>", args.join(", "))
        };
        Ok(Some(format!("{name}{args}")))
    }

    fn bounds(&mut self, p: &TyParam) -> R<String> {
        let mut out = Vec::new();
        if p.copy {
            out.push("Copy".to_string());
        }
        for bound in &p.bounds {
            out.extend(self.trait_ref(bound)?);
        }
        Ok(if out.is_empty() {
            String::new()
        } else {
            format!(": {}", out.join(" + "))
        })
    }

    /// Whether the parameter picks how proofs are found, or is logical.
    pub fn ghost_param(&self, p: &TyParam) -> bool {
        ghost_param(self.decl, p)
    }

    /// `<T: Bound, ..>`, without the parameters in `outer`.
    pub fn generics(&mut self, params: &[TyParam], outer: &[TyParam], lifetime: bool) -> R<String> {
        let mut out: Vec<String> = lifetime.then(|| "'a".to_string()).into_iter().collect();
        out.extend(
            self.declared_lifetimes()
                .into_iter()
                .map(|(_, l)| format!("'{l}")),
        );
        for p in params {
            if p.name == "Self" || self.ghost_param(p) || outer.iter().any(|o| o.name == p.name) {
                continue;
            }
            out.push(format!("{}{}", ident(&p.name), self.bounds(p)?));
        }
        Ok(if out.is_empty() {
            String::new()
        } else {
            format!("<{}>", out.join(", "))
        })
    }

    pub fn impl_head(&mut self, i: &ImplDecl) -> R<Option<String>> {
        let of = match &i.r#trait {
            Some(r) => match self.trait_ref(r)? {
                Some(name) => format!("{name} for "),
                None => return Ok(None),
            },
            None => String::new(),
        };
        let generics = self.generics(&i.type_params, &[], false)?;
        Ok(Some(format!("impl{generics} {of}{}", self.ty(i.self_ty)?)))
    }
}

pub fn sigil(mode: Mode) -> &'static str {
    match mode {
        Mode::Val => "",
        Mode::Shr => "&",
        Mode::Mut => "&mut ",
    }
}

pub fn tuple(parts: &[String]) -> String {
    match parts {
        [one] => format!("({one},)"),
        _ => format!("({})", parts.join(", ")),
    }
}

/// A path without the marks that tell equal names apart.
pub fn unmarked(path: &str) -> String {
    path.split("::")
        .map(|part| part.split('#').next().unwrap_or(part))
        .collect::<Vec<_>>()
        .join("::")
}

pub fn int_name(int: IntTy) -> &'static str {
    match int {
        IntTy::I8 => "i8",
        IntTy::I16 => "i16",
        IntTy::I32 => "i32",
        IntTy::I64 => "i64",
        IntTy::I128 => "i128",
        IntTy::Isize => "isize",
        IntTy::U8 => "u8",
        IntTy::U16 => "u16",
        IntTy::U32 => "u32",
        IntTy::U64 => "u64",
        IntTy::U128 => "u128",
        IntTy::Usize => "usize",
    }
}

pub fn length(len: &LenKey) -> String {
    match len {
        LenKey::Lit(n) => n.to_string(),
        LenKey::Param(name) => name.clone(),
    }
}

/// The types of `std` that are references in Rust.
pub fn reference(path: &str) -> Option<&'static str> {
    match path {
        "std::lifetime::Ref" => Some("&"),
        "std::lifetime::RefMut" => Some("&mut "),
        _ => None,
    }
}

fn is_lifetime(d: &TypedDecl, ty: TyId) -> bool {
    matches!(d.ty(ty), Ty::Adt { path, .. } if d.path_of(*path) == "std::lifetime::Lifetime")
}

fn ghost_param(d: &TypedDecl, p: &TyParam) -> bool {
    p.logical
        || p.bounds.iter().any(|b| {
            matches!(
                d.path_of(b.r#trait),
                "std::ops::Assurance" | "std::alloc::Allocator"
            )
        })
}
