//! Indexed runtime permissions. A typed call carries the receiver and
//! ordinary type arguments. The index expressions belong to the defining
//! declaration, so retain them in its own scope and instantiate them at
//! each call, using the same witnesses as a logical call.

use super::*;

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct Pattern {
    name: String,
    indices: Vec<c::TmTree>,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(super) struct Contract {
    binders: Vec<String>,
    needs: Vec<(usize, Pattern)>,
    gives: Vec<(usize, Pattern)>,
    result: Option<Pattern>,
}

#[derive(Default)]
pub(super) struct Applied {
    pub needs: Vec<(usize, c::LogicalTy)>,
    pub gives: Vec<(usize, c::LogicalTy)>,
    pub result: Option<c::LogicalTy>,
}

pub(super) fn indexed(env: &Env, d: &t::TypedDecl, ty: t::TyId) -> bool {
    matches!(d.ty(ty), t::Ty::Adt { path, indices, .. }
        if env.bound.get(d.path_of(*path)).is_some_and(|name| name == "Deed")
        || (env.perms.contains(d.path_of(*path)) && !indices.is_empty()))
}

impl Types<'_> {
    /// A returned permission has indices determined by the callee. A
    /// written binding constrains that result and cannot rename its asset.
    pub(super) fn check_permission_binding(
        &self,
        st: &mut Store,
        local: &t::LocalDecl,
        actual: &c::LogicalTy,
        scope: &mut logic::Scope<'_>,
    ) -> R<()> {
        if matches!(self.d.ty(local.ty), t::Ty::Adt { indices, .. } if !indices.is_empty()) {
            let (written, perm) = self.entry_type(local.node, local.ty, scope)?;
            if !perm || &written.core(st) != actual {
                return Err(Unsupported {
                    node: local.node,
                    construct: "a permission binding with different indices",
                    internal: false,
                    diagnostic: Some(SourceError {
                        file: self.d.file,
                        code: crate::codes::PERMISSION_NOT_IN_SCOPE.0,
                        message: SourceMessage::Plain("the returned permission does not match its binding"),
                        help: "Check the permission type and its indices against the value returned by the call.".into(),
                    }),
                });
            }
        }
        Ok(())
    }

    pub(super) fn permission_result(&self, f: &t::FnDecl) -> Option<t::TyId> {
        (!f.attrs.erased && f.ret_mode == t::Mode::Val && indexed(self.env, self.d, f.ret))
            .then_some(f.ret)
    }
}

impl Contract {
    pub(super) fn logical_names(&self, count: usize) -> Option<&[String]> {
        Some(&self.binders[self.binders.len().checked_sub(count)?..])
    }

    pub(super) fn required_index(&self, name: &str) -> bool {
        self.needs
            .iter()
            .any(|(_, p)| p.indices.iter().any(|i| i.any_var(&|x| x == name)))
    }

    /// Only written arguments determine omitted logical parameters. Matching
    /// fills holes once. The regular argument pass then checks every slot
    /// against the resulting substitution, including repeated indices.
    pub(super) fn infer_written(
        &self,
        st: &Store,
        needs: &[t::Entry],
        held: &[PermissionInput],
        solved: &mut Vec<(String, Option<c::TmTree>)>,
    ) {
        for (slot, p) in &self.needs {
            let Some(t::Entry::Perm {
                explicit: Some(local),
                ..
            }) = needs.get(*slot)
            else {
                continue;
            };
            let Some(c::LogicalTy::Perm { name, indices }) = held
                .iter()
                .find(|h| h.local == *local)
                .and_then(|h| h.core.as_ref())
            else {
                continue;
            };
            if name == &p.name && indices.len() == p.indices.len() {
                for (pattern, given) in p.indices.iter().zip(indices) {
                    logic::first_order_match(pattern, &c::tree::tree(st, *given), solved);
                }
            }
        }
    }

    pub(super) fn collect(env: &Env, d: &t::TypedDecl, f: &t::FnDecl) -> R<Option<Self>> {
        let tys = Types::new(env, d);
        let result = tys.permission_result(f);
        if f.attrs.erased
            || result.is_none()
                && !f
                    .needs
                    .iter()
                    .map(|n| n.ty)
                    .chain(f.gives.iter().map(|g| g.ty))
                    .any(|ty| indexed(env, d, ty))
        {
            return Ok(None);
        }
        let names = signature_names(f);
        let logical = contract_locals(d, f);
        let pattern = |ty| {
            let mut scope = logic::Scope::new(&logical, &[], &names);
            let (logic::Entry::Perm { name, indices }, true) =
                tys.entry_type(d.node, ty, &mut scope)?
            else {
                return unsupported(d.node, "an indexed permission contract");
            };
            Ok(Pattern { name, indices })
        };
        let slot = |(i, ty)| indexed(env, d, ty).then(|| pattern(ty).map(|p| (i, p)));
        let mut binders: Vec<_> = tys
            .generic_binders(d.node, &f.type_params)?
            .into_iter()
            .map(|(x, _)| x)
            .collect();
        for (binder, param) in binders.iter_mut().zip(&f.type_params) {
            *binder = tys.model_var(&param.name);
        }
        binders.extend(f.generic.iter().map(|(id, _)| names[id.0 as usize].clone()));
        Ok(Some(Self {
            binders,
            needs: f
                .needs
                .iter()
                .map(|n| n.ty)
                .enumerate()
                .filter_map(slot)
                .collect::<R<_>>()?,
            gives: f
                .gives
                .iter()
                .map(|g| g.ty)
                .enumerate()
                .filter_map(slot)
                .collect::<R<_>>()?,
            result: result.map(pattern).transpose()?,
        }))
    }
}

impl Body<'_> {
    pub(super) fn applied_contract(
        &mut self,
        node: t::NodeId,
        callee: &t::Callee,
        indices: &[c::TmTree],
    ) -> R<Applied> {
        let path = self.tys.d.path_of(callee.item);
        let Some(contract) = self.tys.env.indexed_contracts.get(path) else {
            return Ok(Applied::default());
        };
        let mut args = self.tys.generic_args(node, path, callee, None)?;
        args.extend_from_slice(indices);
        if args.len() != contract.binders.len() {
            return unsupported(node, "an incomplete permission substitution");
        }
        let subst: Vec<_> = contract.binders.iter().cloned().zip(args).collect();
        let mut apply = |p: &Pattern| c::LogicalTy::Perm {
            name: p.name.clone(),
            indices: p
                .indices
                .iter()
                .map(|i| instantiate_index(self.st, i, &subst))
                .collect(),
        };
        let mut slots =
            |patterns: &[(usize, Pattern)]| patterns.iter().map(|(i, p)| (*i, apply(p))).collect();
        Ok(Applied {
            needs: slots(&contract.needs),
            gives: slots(&contract.gives),
            result: contract.result.as_ref().map(apply),
        })
    }
}

pub(super) fn instantiate_index(
    st: &mut Store,
    index: &c::TmTree,
    subst: &[(String, c::TmTree)],
) -> c::Tm {
    let mut index = holes::subst_under(index, subst);
    select_members(&mut index);
    c::tree::id(st, &index)
}

/// A generic index projects a method from its dictionary. At a concrete
/// call the same method is a constant. Read the selector generated by
/// logic::project_field at a constructed dictionary so the two compare
/// alike. This only chooses a candidate. Core rechecks each original
/// index at the call, including the dictionary and its arguments.
fn select_members(t: &mut c::TmTree) {
    use c::TmTree as T;
    let T::App { f, a } = t else { return };
    if let Some((mk, _, values)) = search::spine(a)
        && let Some(interface) = mk.strip_suffix(".mk")
        && let Some((rec, _, args)) = search::spine(f)
        && rec.strip_suffix(".rec") == Some(interface)
        && let [params @ .., _, arm] = args.as_slice()
        && values.starts_with(params)
    {
        let mut body = *arm;
        let mut fields = 0;
        while let T::Lam { body: inner, .. } = body {
            fields += 1;
            body = inner;
        }
        if let T::Bound { i } = body
            && fields + params.len() == values.len()
            && (*i as usize) < fields
        {
            *t = values[values.len() - 1 - *i as usize].clone();
            return;
        }
    }
    select_members(f);
    select_members(a);
}
