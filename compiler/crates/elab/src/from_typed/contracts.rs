//! Indexed runtime permissions. A typed call carries the receiver and
//! ordinary type arguments. The index expressions belong to the defining
//! declaration, so retain them in its own scope and instantiate them at
//! each call, using the same witnesses as a logical call.

use super::*;

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
struct Pattern {
    slot: usize,
    name: String,
    indices: Vec<c::TmTree>,
}

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(super) struct Contract {
    binders: Vec<String>,
    needs: Vec<Pattern>,
    gives: Vec<Pattern>,
}

#[derive(Default)]
pub(super) struct Applied {
    pub needs: Vec<(usize, c::LogicalTy)>,
    pub gives: Vec<(usize, c::LogicalTy)>,
}

pub(super) fn indexed(env: &Env, d: &t::TypedDecl, ty: t::TyId) -> bool {
    matches!(d.ty(ty), t::Ty::Adt { path, indices, .. }
        if env.bound.get(d.path_of(*path)).is_some_and(|name| name == "Deed")
        || (env.perms.contains(d.path_of(*path)) && !indices.is_empty()))
}

impl Contract {
    pub(super) fn logical_names(&self, count: usize) -> Option<&[String]> {
        Some(&self.binders[self.binders.len().checked_sub(count)?..])
    }

    pub(super) fn required_index(&self, name: &str) -> bool {
        self.needs
            .iter()
            .any(|p| p.indices.iter().any(|i| i.any_var(&|x| x == name)))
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
        for p in &self.needs {
            let Some(t::Entry::Perm {
                explicit: Some(local),
                ..
            }) = needs.get(p.slot)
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
        if f.attrs.erased
            || !f
                .needs
                .iter()
                .map(|n| n.ty)
                .chain(f.gives.iter().map(|g| g.ty))
                .any(|ty| indexed(env, d, ty))
        {
            return Ok(None);
        }
        let tys = Types::new(env, d);
        let names = signature_names(f);
        let logical = contract_locals(d, f);
        let patterns = |entries: Vec<t::TyId>| -> R<Vec<Pattern>> {
            let mut result = vec![];
            for (slot, ty) in entries.into_iter().enumerate() {
                if !indexed(env, d, ty) {
                    continue;
                }
                let mut scope = logic::Scope::new(&logical, &[], &names);
                let (logic::Entry::Perm { name, indices }, true) =
                    tys.entry_type(d.node, ty, &mut scope)?
                else {
                    return unsupported(d.node, "an indexed permission contract");
                };
                result.push(Pattern {
                    slot,
                    name,
                    indices,
                });
            }
            Ok(result)
        };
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
            needs: patterns(f.needs.iter().map(|n| n.ty).collect())?,
            gives: patterns(f.gives.iter().map(|g| g.ty).collect())?,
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
        let mut apply = |patterns: &[Pattern]| {
            patterns
                .iter()
                .map(|p| {
                    let indices = p
                        .indices
                        .iter()
                        .map(|i| instantiate_index(self.st, i, &subst))
                        .collect();
                    (
                        p.slot,
                        c::LogicalTy::Perm {
                            name: p.name.clone(),
                            indices,
                        },
                    )
                })
                .collect()
        };
        Ok(Applied {
            needs: apply(&contract.needs),
            gives: apply(&contract.gives),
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
