//! The level of an argument is checked before substitution, including
//! parameters which disappear from a field type or a function signature.
use super::check::Chk;
use super::error::{CoreError, Rule};
use super::kernel::{Kernel, lead};
use super::lookup::declared;
use super::{Ev, LogicalTy, Ty, TyParam};
use proverb_store::terms::Store;

impl Kernel<'_> {
    /// The types that evidence puts in for an implementation's parameters
    /// have the levels these ask for, under `l`, the context of the use.
    pub(super) fn evidence_levels_ok(
        &self,
        st: &mut Store,
        l: &[(String, LogicalTy)],
        e: &Ev,
    ) -> bool {
        let Ev::Impl {
            name, types, reqs, ..
        } = e
        else {
            return true;
        };
        let Some(i) = self.impls().impl_named(st, name) else {
            // No such declaration has a level telescope. The evidence
            // check diagnoses the missing implementation.
            return true;
        };
        self.levels_ok(st, l, &i.type_params, types)
            && reqs.iter().all(|r| self.evidence_levels_ok(st, l, r))
    }

    pub(super) fn type_levels_in(&self, st: &mut Store, t: &Ty, l: &[(String, LogicalTy)]) -> bool {
        let p = self.program;
        match t {
            Ty::Named {
                name,
                args,
                evidence,
                ..
            } => {
                let params = declared(&p.structs, name)
                    .map(|d| &d.type_params)
                    .or_else(|| declared(&p.enums, name).map(|d| &d.type_params));
                params.is_none_or(|ps| self.levels_ok(st, l, ps, args))
                    && evidence.0.iter().all(|e| self.evidence_levels_ok(st, l, e))
                    && args.iter().all(|a| self.type_levels_in(st, a, l))
            }
            Ty::Assoc {
                r#trait,
                args,
                evidence,
                ..
            } => {
                declared(&p.traits, r#trait).is_none_or(|t| {
                    let ps = lead(st, t);
                    self.levels_ok(st, l, &ps, args)
                }) && evidence.0.iter().all(|e| self.evidence_levels_ok(st, l, e))
                    && args.iter().all(|a| self.type_levels_in(st, a, l))
            }
            Ty::Ptr { target: t } | Ty::Slice { elem: t } | Ty::Array { elem: t, .. } => {
                self.type_levels_in(st, t, l)
            }
            Ty::Tuple { elems, .. } => elems.iter().all(|a| self.type_levels_in(st, a, l)),
            Ty::FnPtr { params, ret, .. } | Ty::ExternFn { params, ret, .. } => params
                .iter()
                .chain([&**ret])
                .all(|a| self.type_levels_in(st, a, l)),
            Ty::Any { binders, body, .. } => {
                let under = self.under_any(binders);
                binders.iter().all(|b| {
                    b.0.iter()
                        .all(|e| e.1.iter().all(|a| under.type_levels_in(st, a, l)))
                }) && under.type_levels_in(st, body, l)
            }
            _ => true,
        }
    }

    /// The arguments in a type that a declaration or a body writes have the
    /// levels and the classes that their parameters ask for.
    pub(super) fn written_type(
        &self,
        st: &mut Store,
        t: &Ty,
        l: &[(String, LogicalTy)],
    ) -> Chk<()> {
        if !self.type_levels_in(st, t, l) {
            return Err(CoreError::new(
                Rule::LevelCheck,
                "an argument of a type has the wrong level",
            ));
        }
        self.written_classes(st, t)
    }

    /// The arguments in `t` have the classes that their parameters ask for
    /// (`core.check.instance`).
    pub(super) fn written_classes(&self, st: &mut Store, t: &Ty) -> Chk<()> {
        match self.argument_classes(st, t) {
            true => Ok(()),
            false => Err(CoreError::new(
                Rule::CheckInstance,
                "an argument of a type lacks a class its parameter asks for",
            )),
        }
    }

    /// The bounds of a declaration's type parameters `ps`, and the types
    /// `ts`, read under its logical parameters `l`.
    pub(super) fn declaration_levels<'a>(
        &self,
        st: &mut Store,
        name: &str,
        ps: &'a [TyParam],
        l: &[(String, LogicalTy)],
        ts: impl IntoIterator<Item = &'a Ty>,
    ) -> Chk<()> {
        let under = self.scoped(ps.to_vec());
        let bad = |detail: &str| CoreError::new(Rule::LevelCheck, detail).in_decl(name);
        let bounds = ps
            .iter()
            .flat_map(|p| &p.bounds)
            .flat_map(|b| b.args.iter().chain(b.bindings.iter().map(|(_, t)| t)));
        for t in bounds.chain(ts) {
            under.written_type(st, t, l).map_err(|e| e.in_decl(name))?;
        }
        for q in ps {
            for b in &q.bounds {
                let Some(t) = declared(&self.program.traits, &b.r#trait) else {
                    continue;
                };
                let params = lead(st, t);
                let args: Vec<_> = std::iter::once(q.arg())
                    .chain(b.args.iter().cloned())
                    .collect();
                if !under.levels_ok(st, l, &params, &args) {
                    return Err(bad("a trait argument has the wrong level"));
                }
                for (n, u) in &b.bindings {
                    if !under.type_level_ok(st, l, u, t.marked_assocs.contains(n)) {
                        return Err(bad("a fixed associated type has the wrong level"));
                    }
                }
            }
        }
        Ok(())
    }
}

/// Instantiate the level variables before substituting any term. The terms
/// supplied by the caller may mention its own variables with the same indices.
/// A missing variable must fail even if another part of the term ignores it.
pub fn instantiate(st: &mut Store, t: super::Tm, levels: &[u32]) -> Option<super::Tm> {
    use super::terms::TmId;
    use proverb_store::terms::View;
    if levels.is_empty() {
        return Some(t);
    }
    let args = st.list(levels);
    let mut failed = false;
    let id = st.rewrite(
        t.0,
        &|_| false,
        &mut |st, id| {
            let mut put = |st: &mut Store, u| {
                st.level_at(u, args).unwrap_or_else(|_| {
                    failed = true;
                    0
                })
            };
            match st.kernel_view(id)? {
                View::Sort { level } => {
                    let level = put(st, level);
                    Some(st.sort(level))
                }
                View::Constant { name, levels } => {
                    let mut us = st.items(levels).to_vec();
                    for u in &mut us {
                        *u = put(st, *u);
                    }
                    let ls = st.list(&us);
                    Some(st.constant_at(name, ls))
                }
                _ => None,
            }
        },
        &mut Default::default(),
    );
    (!failed).then_some(TmId(id))
}
