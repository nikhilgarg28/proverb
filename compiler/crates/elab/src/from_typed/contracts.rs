//! Resolve omitted record arguments at the call's exact indices
//! (`fn.contract.find`, `fn.contract.find.choice`). Core independently
//! checks the actual place, mode and substituted contract type.

use super::{
    Body, R, SourceError, Types, Unsupported, c, holes, local_names, logic, t, unsupported,
};

/// The index expressions belong to the declaration's scope, while
/// the call's typed entries already carry its actual payload types.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(super) struct Requests {
    types: Vec<String>,
    pub(super) generics: Vec<String>,
    params: Vec<String>,
    indices: Vec<(usize, Vec<c::TmTree>)>,
}

impl Types<'_> {
    pub(super) fn record_requests(&self, f: &t::FnDecl) -> R<Requests> {
        self.check_record_contract(f)?;
        let names = local_names(f);
        let logical = self.runtime_contract(f);
        let modeled = self
            .runtime_params(f)
            .1
            .iter()
            .map(|p| p.local)
            .collect::<Vec<_>>();
        let mut scope = logic::Scope::new(&logical, &modeled, &names);
        let mut indices = Vec::new();
        for (at, q) in f.needs.iter().enumerate() {
            if self.record_ty(q.ty) {
                indices.push((at, self.record_indices(self.d.node, q.ty, &mut scope)?));
            }
        }
        Ok(Requests {
            types: f.type_params.iter().map(|p| p.name.clone()).collect(),
            generics: f
                .generic
                .iter()
                .map(|(x, _)| names[x.0 as usize].clone())
                .collect(),
            params: f
                .params
                .iter()
                .map(|p| names[p.local.0 as usize].clone())
                .collect(),
            indices,
        })
    }

    fn record_indices(
        &self,
        node: t::NodeId,
        ty: t::TyId,
        scope: &mut logic::Scope,
    ) -> R<Vec<c::TmTree>> {
        let t::Ty::Adt { args, .. } = self.d.ty(ty) else {
            return unsupported(node, "a contract without a record type");
        };
        let (logic::Entry::Perm { indices, .. }, _) = self.entry_type(node, ty, scope)? else {
            return unsupported(node, "a contract without permission indices");
        };
        // Each payload contributes a type identity and snapshot type.
        // Check those by matching the actual type arguments separately.
        Ok(indices.into_iter().skip(2 * args.len()).collect())
    }
}

impl Body<'_> {
    pub(super) fn instantiate_requests(
        &self,
        callee: &t::Callee,
        args: &[t::Expr],
        indices: &[c::TmTree],
    ) -> R<Vec<(usize, Vec<c::TmTree>)>> {
        let Some(req) = self
            .tys
            .env
            .record_requests
            .get(&self.tys.path(callee.item))
        else {
            return Ok(vec![]);
        };
        let t::DeclKind::Fn(f) = &self.tys.d.kind else {
            return unsupported(self.at, "a record argument outside a function");
        };
        let modeled = self
            .tys
            .runtime_params(f)
            .1
            .iter()
            .map(|p| p.local)
            .collect::<Vec<_>>();
        let mut scope = logic::Scope::new(&self.contract, &modeled, &self.names);
        let used = |x: &str| {
            req.indices
                .iter()
                .any(|(_, xs)| xs.iter().any(|t| t.any_var(&|v| v == x)))
        };
        let mut subst: Vec<_> = req
            .generics
            .iter()
            .cloned()
            .zip(indices.iter().cloned())
            .collect();
        for (name, &ty) in req.types.iter().zip(&callee.types) {
            if used(name) {
                subst.push((name.clone(), self.tys.snapshot_type(self.at, ty)?));
            }
        }
        for (name, arg) in req.params.iter().zip(args) {
            if used(name) {
                subst.push((name.clone(), self.tys.snapshot(arg, &mut scope)?));
            }
        }
        Ok(req
            .indices
            .iter()
            .map(|(at, xs)| {
                (
                    *at,
                    xs.iter().map(|x| holes::subst_under(x, &subst)).collect(),
                )
            })
            .collect())
    }

    pub(super) fn shared_record(
        &self,
        node: t::NodeId,
        wanted: t::TyId,
        indices: &[c::TmTree],
        reserved: &[c::LArg],
    ) -> R<c::LArg> {
        let d = self.tys.d;
        let (t::DeclKind::Fn(f), t::Ty::Adt { path, args, .. }) = (&d.kind, d.ty(wanted)) else {
            return unsupported(node, "a permission outside a function contract");
        };
        let modeled = self
            .tys
            .runtime_params(f)
            .1
            .iter()
            .map(|p| p.local)
            .collect::<Vec<_>>();
        let mut scope = logic::Scope::new(&self.contract, &modeled, &self.names);
        let params = f
            .params
            .iter()
            .filter(|p| self.tys.record_ty(p.ty))
            .map(|p| (p.local, p.ty));
        let candidates = params.chain(self.perms.iter().copied()).map(|(x, ty)| {
            (
                f.locals[x.0 as usize].name == "_",
                self.names[x.0 as usize].as_str(),
                ty,
            )
        });
        let selected = select_record(c::Mode::Shr, candidates, reserved.iter(), |ty| {
            let t::Ty::Adt {
                path: other,
                args: xs,
                ..
            } = d.ty(ty)
            else {
                return Ok(false);
            };
            Ok(d.path_of(*other) == d.path_of(*path)
                && args.len() == xs.len()
                && args.iter().zip(xs).all(|(a, b)| self.same_ty(*a, *b))
                && self.tys.record_indices(node, ty, &mut scope)? == indices)
        })?;
        selected.ok_or_else(|| Unsupported {
            node,
            construct: "a missing indexed permission",
            diagnostic: Some(SourceError {
                file: d.file,
                code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                message: "no permission in scope matches this call's indices",
                help: format!(
                    "Provide a shared {} permission for the same arguments.",
                    d.path_of(*path)
                ),
            }),
            internal: false,
        })
    }
}

/// Prefer the most recent unnamed candidate to any named one. Reserve
/// non-shared places before searching, including later explicit arguments.
/// Runtime contracts and erased steps use the same choice order.
pub(super) fn select_record<'a, 'b, T>(
    mode: c::Mode,
    candidates: impl DoubleEndedIterator<Item = (bool, &'a str, T)>,
    reserved: impl Iterator<Item = &'b c::LArg> + Clone,
    mut exact: impl FnMut(T) -> R<bool>,
) -> R<Option<c::LArg>> {
    let mut named = None;
    for (unnamed, name, ty) in candidates.rev() {
        if reserved.clone().any(|arg| matches!(arg, c::LArg::Perm { k, mode: taken } if k == name && (mode != c::Mode::Shr || *taken != c::Mode::Shr)))
            || !exact(ty)?
        {
            continue;
        }
        let arg = c::LArg::Perm {
            k: name.to_string(),
            mode,
        };
        if unnamed {
            return Ok(Some(arg));
        }
        named.get_or_insert(arg);
    }
    Ok(named)
}
