//! Types that name typed records (`mach.type.records`): one of their values
//! is of a type that holds records of memory, as the stakes of the Heap do.
//! Such a type has no exact type, so generic code, which may store what it is
//! given, takes none (`mach.type.arg`).
//!
//! The kernel refuses what this misses (`core.type.exact`), with a message
//! that names less.

use super::{R, SourceError, SourceMessage, Types, Unsupported, t};
use t::ExprKind as K;

/// Whether the values of a type hold typed records.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Holds {
    No,
    /// As far as is known: the type is a type parameter's, or an associated
    /// type of one, and which types it takes is not checked (RFC 0159).
    Perhaps,
    Yes,
}

/// A type that names records, and the value among its arguments that does.
struct Names<'a> {
    ty: t::TyId,
    value: &'a t::Expr,
    holds: Holds,
}

impl<'e> Types<'e> {
    /// An error at `node` where the type `ty` that the generic item `of` is
    /// given names records.
    pub(super) fn stored(&self, node: t::NodeId, ty: t::TyId, of: &str) -> R<()> {
        self.taken(node, ty, Some(of))
    }

    /// [`Self::stored`] for what the implementation that `met` selects is
    /// given, which the program doesn't name.
    pub(super) fn stored_by(&self, node: t::NodeId, met: Option<&t::ImplRef>) -> R<()> {
        let Some(t::ImplRef::Impl { args, .. }) = met else {
            return Ok(());
        };
        (args.iter()).try_for_each(|u| self.taken(node, *u, None))
    }

    fn taken(&self, node: t::NodeId, ty: t::TyId, of: Option<&str>) -> R<()> {
        let Some(names) = self.names_records(ty) else {
            return Ok(());
        };
        // callers give an ordinary type (`Body::target`)
        if names.holds == Holds::Perhaps && self.limited(names.value.ty) {
            return Ok(());
        }
        let so = match of.map(|of| of.rsplit("::").next().unwrap_or(of)) {
            Some(of) => format!("it can't be given to `{of}`"),
            None => "generic code can't take it".into(),
        };
        let holds = match names.holds {
            Holds::Yes => "holds",
            _ => "may hold",
        };
        let message = match self.of_closure(names.ty) {
            true => format!(
                "this closure uses `{}`, which {holds} typed records, so {so}",
                self.spelled_value(names.value)
            ),
            false => format!(
                "`{}` has an argument that {holds} typed records, so {so}",
                self.spelled(names.ty)
            ),
        };
        Err(Unsupported {
            node,
            construct: "a type that names typed records".into(),
            diagnostic: Some(SourceError {
                file: self.d.file,
                code: crate::codes::NAMES_RECORDS.0,
                message: SourceMessage::Text(message.into()),
                help: "Generic code may store what it is given, and memory can't record this type. Write a function that names the type, or take the value apart first.".into(),
            }),
            internal: false,
            origin: None,
        })
    }

    /// [`Self::stored`] for the type arguments `args` of the type at `path`
    /// whose exact types its fields use.
    pub(super) fn stored_in(&self, node: t::NodeId, path: &str, args: &[t::TyId]) -> R<()> {
        // most arguments name no value at all
        if !args.iter().any(|u| self.names_records(*u).is_some()) {
            return Ok(());
        }
        let Some(exact) = self.env.exact_params.get(path) else {
            return Ok(());
        };
        (args.iter().zip(exact))
            .filter(|(_, exact)| exact.always())
            .try_for_each(|(u, _)| self.stored(node, *u, path))
    }

    /// [`Self::stored`] for what the declaration elaborated here writes
    /// outside its body: the arguments of the traits that it names, and the
    /// associated types that an implementation gives.
    pub(super) fn stored_declared(&self) -> R<()> {
        let bounds = |params: &'e [t::TyParam]| params.iter().flat_map(|q| &q.bounds);
        let (bounds, i): (Vec<_>, _) = match &self.d.kind {
            t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f) => {
                (bounds(&f.type_params).collect(), None)
            }
            // a closure's is about what the closure uses, which is reported
            // where the closure is given
            t::DeclKind::Impl(i) if !self.of_closure(i.self_ty) => {
                (bounds(&i.type_params).chain(&i.r#trait).collect(), Some(i))
            }
            _ => return Ok(()),
        };
        for tr in bounds {
            let path = self.d.path_of(tr.r#trait);
            (tr.args.iter()).try_for_each(|u| self.stored(self.d.node, *u, path))?;
        }
        let Some((i, tr)) = i.and_then(|i| Some((i, i.r#trait.as_ref()?))) else {
            return Ok(());
        };
        let path = self.d.path_of(tr.r#trait);
        let types = i.assoc_tys.iter().map(|(_, u)| *u);
        let types = types.chain(i.assoc_values.iter().map(|a| a.value));
        { types }.try_for_each(|u| self.stored(self.d.node, u, path))
    }

    /// Whether the type `ty` is written for a closure
    /// (`pipeline::callbacks`).
    fn of_closure(&self, ty: t::TyId) -> bool {
        let t::Ty::Adt { path, .. } = self.d.ty(ty) else {
            return false;
        };
        let path = self.d.path_of(*path);
        let name = path.rsplit("::").next().unwrap_or(path);
        name.starts_with("ProverbCallback")
    }

    fn names_records(&self, ty: t::TyId) -> Option<Names<'e>> {
        let within = |tys: &[t::TyId]| tys.iter().find_map(|u| self.names_records(*u));
        match self.d.ty(ty) {
            t::Ty::Adt { args, indices, .. } => {
                let values = indices.iter().map(|e| self.d.term(*e));
                let own = values
                    .map(|value| (value, self.holds(value.ty)))
                    .filter(|(_, holds)| *holds != Holds::No)
                    .max_by_key(|(_, holds)| *holds)
                    .map(|(value, holds)| Names { ty, value, holds });
                own.or_else(|| within(args))
            }
            t::Ty::Tuple(parts) | t::Ty::Dependent { parts, .. } => within(parts),
            t::Ty::Array { elem: u, .. }
            | t::Ty::Slice(u)
            | t::Ty::Ptr(u)
            | t::Ty::Static(u)
            | t::Ty::Snap(u) => self.names_records(*u),
            t::Ty::Assoc { args, .. } => within(args),
            t::Ty::Arrow { param, ret } => within(&[*param, *ret]),
            t::Ty::FnPtr {
                params,
                ret,
                needs,
                gives,
                ..
            } => within(params)
                .or_else(|| within(&[*ret]))
                .or_else(|| needs.iter().find_map(|(_, u)| self.names_records(*u)))
                .or_else(|| within(gives)),
            _ => None,
        }
    }

    /// Whether a value of the logical type `ty` holds records
    /// (`logic.level`).
    fn holds(&self, ty: t::TyId) -> Holds {
        let any = |tys: &[t::TyId]| tys.iter().map(|u| self.holds(*u)).max();
        let any = |tys| any(tys).unwrap_or(Holds::No);
        match self.d.ty(ty) {
            t::Ty::Adt { path, args, .. } => {
                match self.env.large_types.contains(self.d.path_of(*path)) {
                    true => Holds::Yes,
                    false => any(args),
                }
            }
            // a snapshot of a value of a type parameter that code runs with is
            // ordinary, and a value of one of the logic's need not be
            t::Ty::Param(a) if self.logic_param(a) => Holds::Perhaps,
            t::Ty::Assoc { r#trait, name, .. } if self.logical_assoc(*r#trait, name) => {
                Holds::Perhaps
            }
            t::Ty::Tuple(parts) | t::Ty::Dependent { parts, .. } => any(parts),
            t::Ty::Array { elem: u, .. } | t::Ty::Slice(u) | t::Ty::Snap(u) => self.holds(*u),
            t::Ty::Arrow { ret, .. } if matches!(self.d.ty(*ret), t::Ty::Proof(_)) => Holds::No,
            t::Ty::Arrow { param, ret } => any(&[*param, *ret]),
            _ => Holds::No,
        }
    }

    fn logic_param(&self, a: &str) -> bool {
        self.scope_params().iter().any(|q| q.name == a && q.logical)
    }

    fn logical_assoc(&self, tr: t::PathId, name: &str) -> bool {
        let logical = self.env.logical_assocs.get(self.d.path_of(tr));
        logical.is_some_and(|names| names.iter().any(|n| n == name))
    }

    /// Whether the signature of the function declared here stores a value of a
    /// type that has a value of the type `of` as its argument. That limits
    /// `of` to ordinary types (`logic.level.param`).
    pub(super) fn limited(&self, of: t::TyId) -> bool {
        let (t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f)) = &self.d.kind else {
            return true;
        };
        let params = f.params.iter().map(|p| f.locals[p.local.0 as usize].ty);
        let entries = (f.needs.iter().map(|n| n.ty)).chain(f.gives.iter().map(|g| g.ty));
        (params.chain([f.ret]).chain(entries)).any(|u| self.stores(u, of))
    }

    fn stores(&self, ty: t::TyId, of: t::TyId) -> bool {
        let any = |tys: &[t::TyId]| tys.iter().any(|u| self.stores(*u, of));
        match self.d.ty(ty) {
            t::Ty::Adt { path, args, .. } => {
                let exact = self.env.exact_params.get(self.d.path_of(*path));
                let stored = args.iter().enumerate().any(|(i, u)| {
                    let used = exact.and_then(|exact| exact.get(i));
                    let used = used.is_some_and(|exact| exact.always());
                    let names = || self.names_records(*u).map(|n| self.d.ty(n.value.ty));
                    used && names() == Some(self.d.ty(of))
                });
                stored || any(args)
            }
            t::Ty::Tuple(parts) | t::Ty::Dependent { parts, .. } => any(parts),
            _ => false,
        }
    }

    /// The type `ty` as the source would write it, for a message.
    fn spelled(&self, ty: t::TyId) -> String {
        let last = |p: t::PathId| {
            let path = self.d.path_of(p);
            path.rsplit("::").next().unwrap_or(path).to_string()
        };
        match self.d.ty(ty) {
            t::Ty::Adt {
                path,
                args,
                indices,
            } => {
                let types = args.iter().map(|u| self.spelled(*u));
                let values = indices.iter().map(|e| self.spelled_value(self.d.term(*e)));
                let args: Vec<_> = types.chain(values).collect();
                match args.is_empty() {
                    true => last(*path),
                    false => format!("{}<{}>", last(*path), args.join(", ")),
                }
            }
            t::Ty::Param(a) => a.clone(),
            t::Ty::Assoc { name, args, .. } => match args.first() {
                Some(u) => format!("{}::{name}", self.spelled(*u)),
                None => name.clone(),
            },
            t::Ty::Tuple(parts) => {
                let parts: Vec<_> = parts.iter().map(|u| self.spelled(*u)).collect();
                format!("({})", parts.join(", "))
            }
            t::Ty::Snap(u) => format!("Snap<{}>", self.spelled(*u)),
            t::Ty::Nat => "Nat".into(),
            t::Ty::IntLogic => "Int".into(),
            t::Ty::Prop => "Prop".into(),
            t::Ty::Bool => "bool".into(),
            _ => "..".into(),
        }
    }

    fn spelled_value(&self, e: &t::Expr) -> String {
        let locals = match &self.d.kind {
            t::DeclKind::Fn(f) | t::DeclKind::LogicFn(f) => &f.locals,
            t::DeclKind::Struct(s) => &s.locals,
            t::DeclKind::Impl(i) => &i.locals,
            _ => return "..".into(),
        };
        match e.kind {
            K::Local(l) => locals[l.0 as usize].name.clone(),
            _ => "{..}".into(),
        }
    }
}
