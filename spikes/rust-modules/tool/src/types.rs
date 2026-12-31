//! Types, bounds and paths.

use std::collections::BTreeMap;

use proverb_typed::{
    DeclKind, ExprKind, ImplDecl, IntTy, LenKey, LocalDecl, LocalId, LogicalParam, Mode, PathId,
    TermId, TraitRef, Ty, TyId, TyParam, TypedDecl,
};

use crate::names::{StdTrait, ident, std_trait, std_type};
use crate::world::{R, World};

/// The names a module's code uses from elsewhere: short name to full path.
#[derive(Default)]
pub struct Uses(BTreeMap<String, String>);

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
        self.0
            .values()
            .filter(|full| !full.is_empty())
            .map(|full| format!("use {full};\n"))
            .collect()
    }
}

/// What printing one declaration needs.
pub struct Cx<'a> {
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
        if path.starts_with("std::") || path.contains('#') || path.contains('$') {
            return Err(format!("`{}`", unmarked(path)));
        }
        let (_, inside) = path.split_once("::").ok_or("a path of one part")?;
        let in_module = path.strip_prefix(&format!("{}::", self.decl.module));
        Ok(match in_module {
            Some(name) if !name.contains("::") => ident(name),
            _ => {
                // another package is another crate
                let own = self.decl.module.split("::").next();
                let first = path.split("::").next();
                let krate = if first == own {
                    "crate"
                } else {
                    // the facade of Rust's `std`
                    match first {
                        Some("rust_std") => "std",
                        first => first.unwrap_or_default(),
                    }
                };
                let inside: Vec<_> = inside.split("::").map(ident).collect();
                self.uses.name(&format!("{krate}::{}", inside.join("::")))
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
                let len = match len {
                    LenKey::Lit(n) => n.to_string(),
                    LenKey::Param(name) => name.clone(),
                };
                format!("[{}; {len}]", self.ty(*elem)?)
            }
            Ty::Slice(elem) => format!("[{}]", self.ty(*elem)?),
            Ty::Adt {
                path,
                args,
                indices,
            } => {
                let path = self.path(*path).to_string();
                let lives = self.life_args(&path, indices);
                let reference = match path.as_str() {
                    "std::lifetime::Ref" => Some(""),
                    "std::lifetime::RefMut" => Some("mut "),
                    _ => None,
                };
                if let Some(mutable) = reference {
                    return Ok(format!("&{} {mutable}{}", lives[0], self.ty(args[0])?));
                }
                let name = self.type_name(&path)?;
                let args = self.ty_args(args)?;
                format!("{name}{}", with_lives(&lives, &args))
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
            Ty::Static(_)
            | Ty::Const(_)
            | Ty::ExternFn { .. }
            | Ty::Any { .. }
            | Ty::Bound { .. } => {
                return Err("a type with no Rust form here".into());
            }
            Ty::Ptr(_) => return Err("a raw pointer".into()),
            Ty::Closure(_) => return Err("a closure's type".into()),
            Ty::Infer => "_".into(),
            Ty::Arrow { .. } | Ty::Nat | Ty::IntLogic | Ty::Prop | Ty::Proof(_) | Ty::Snap(_) => {
                return Err("a type of the logic".into());
            }
        })
    }

    fn is_lifetime(&self, decl: &TypedDecl, ty: TyId) -> bool {
        matches!(decl.ty(ty), Ty::Adt { path, .. } if decl.path_of(*path) == "std::lifetime::Lifetime")
    }

    /// The logical parameters that are lifetimes, as Rust writes them.
    pub fn lives(&self, params: &[LogicalParam]) -> Vec<String> {
        let of = params.iter().filter(|p| self.is_lifetime(self.decl, p.ty));
        of.map(|p| format!("'{}", p.name)).collect()
    }

    /// The same of a function, whose logical parameters are locals.
    pub fn fn_lives(&self, generic: impl Iterator<Item = LocalId>, locals: &[LocalDecl]) -> Vec<String> {
        generic
            .map(|l| &locals[l.0 as usize])
            .filter(|l| self.is_lifetime(self.decl, l.ty))
            .map(|l| format!("'{}", l.name))
            .collect()
    }

    /// The lifetimes among the indices of a type. One that the declaration
    /// doesn't name, such as that of a `using`, is left to Rust.
    fn life_args(&self, path: &str, indices: &[TermId]) -> Vec<String> {
        let (declared, locals) = match &self.decl.kind {
            DeclKind::Struct(s) => (self.lives(&s.indices), &s.locals),
            DeclKind::Impl(i) => (self.lives(&i.indices), &i.locals),
            DeclKind::Fn(f) => {
                (self.fn_lives(f.generic.iter().map(|(l, _)| *l), &f.locals), &f.locals)
            }
            _ => return indices.iter().map(|_| "'_".into()).collect(),
        };
        // the program holds no declarations of `std`
        let is_life = |i: usize| match self.world.struct_decl(path) {
            Some((d, s)) => self.is_lifetime(d, s.indices[i].ty),
            None => path.starts_with("std::lifetime::"),
        };
        indices
            .iter()
            .enumerate()
            .filter(|(i, _)| is_life(*i))
            .map(|(_, term)| {
                let mut term = self.decl.term(*term);
                while let ExprKind::Use { place, .. } = &term.kind {
                    term = place;
                }
                match &term.kind {
                    ExprKind::Local(l) => Some(format!("'{}", locals[l.0 as usize].name)),
                    _ => None,
                }
            })
            .map(|name| name.filter(|n| declared.contains(n)).unwrap_or("'_".into()))
            .collect()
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
        p.logical
            || p.bounds
                .iter()
                .any(|b| self.path(b.r#trait) == "std::ops::Assurance")
    }

    /// `<T: Bound, ..>`, without the parameters in `outer`.
    pub fn generics(&mut self, params: &[TyParam], outer: &[TyParam], lives: &[String]) -> R<String> {
        let mut out: Vec<String> = lives.to_vec();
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
        let generics = self.generics(&i.type_params, &[], &self.lives(&i.indices))?;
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

/// `<'k>` and `<T>` as one list.
fn with_lives(lives: &[String], args: &str) -> String {
    if lives.is_empty() {
        return args.to_string();
    }
    match args.strip_prefix('<') {
        Some(rest) => format!("<{}, {rest}", lives.join(", ")),
        None => format!("<{}>", lives.join(", ")),
    }
}
