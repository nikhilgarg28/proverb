//! Functions with scalar results can be used by the guest and by the runtime program.
//! Reuse the worker's checked export for both. Only an evaluation read,
//! including one inside a splice, makes its body part of the guest.
use super::{Rejection, Resolved, Sigs};
use crate::{Job, items::Mode, ty::Kind};
use proverb_resolve::{Def, ItemKind};
use proverb_syntax::{Diagnostic, Kind as K, Node};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// A helper may compute a plain record locally. This grants no Literal
/// evidence for caller inputs, options, or values crossing a splice.
pub(crate) fn result_record(
    resolved: &Resolved,
    sigs: &Sigs,
    index: usize,
) -> Option<proverb_resolve::ItemId> {
    let Kind::Adt(id, args) = sigs.interner.global_kind(sigs.fns[index].ret) else {
        return None;
    };
    let adt = sigs.adts.get(&id)?;
    (sigs.interner.global_list(args).is_empty()
        && !adt.logical
        && super::input_fields(sigs, resolved.world.lang_item("option"), adt))
    .then_some(id)
}

/// Only calls made while computing code come here. A call in a quote
/// belongs to the generated program, even if it names the same function.
pub(crate) fn function(
    resolved: &Resolved,
    sigs: &Sigs,
    def: Def,
    at: Node<'_>,
) -> Result<Option<usize>, Box<Diagnostic>> {
    let Def::Item(item) = def else {
        return Ok(None);
    };
    if resolved.world.item(item).kind != ItemKind::Fn {
        return Ok(None);
    }
    let Some(id) = sigs.fn_of_item.get(&item) else {
        return Ok(None);
    };
    let i = id.0 as usize;
    let f = &sigs.fns[i];
    if resolved.world.beside_std(f.file) {
        return Ok(None);
    }
    let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
    if decl.child(K::TrustedNote).is_some() {
        return Err(Box::new(Diagnostic::new(
            crate::codes::MACRO_STAGE,
            format!("a macro cannot call the trusted function `{}`", f.name),
            at.span(),
            "this call runs while computing code",
        )));
    }
    if sigs.is_template(i)
        || f.logic
        || f.erase
        || f.receiver.is_some()
        || !f.generics.is_empty()
        || f.ret_mode != Mode::Val
        || f.restated_by.is_some()
    {
        return Ok(None);
    }
    let scalar = |ty| {
        matches!(
            sigs.interner.global_kind(ty),
            Kind::Bool | Kind::Int(_) | Kind::Char
        )
    };
    let unit = matches!(sigs.interner.global_kind(f.ret), Kind::Tuple(l) if sigs.interner.global_list(l).is_empty());
    let input = |mode: Mode, ty| {
        if scalar(ty) {
            return matches!(mode, Mode::Val | Mode::Shr);
        }
        let Kind::Adt(id, args) = sigs.interner.global_kind(ty) else {
            return false;
        };
        mode == Mode::Shr
            && sigs.interner.global_list(args).is_empty()
            && sigs.adts.get(&id).is_some_and(|adt| {
                super::input_record(sigs, resolved.world.lang_item("option"), adt)
            })
    };
    if !(scalar(f.ret) || unit || result_record(resolved, sigs, i).is_some())
        || f.params.iter().any(|p| !input(p.mode, p.ty))
    {
        return Ok(None);
    }
    if decl.kind() != K::FnItem
        || [K::Attr, K::Needs, K::Gives]
            .iter()
            .any(|&k| decl.child(k).is_some())
    {
        return Ok(None);
    }
    Ok(decl.child(K::Block).map(|_| i))
}

type Incoming = BTreeMap<usize, BTreeSet<usize>>;

#[derive(Clone, Default, PartialEq, Eq)]
pub(crate) struct Ordinary(Option<Arc<Incoming>>);

impl Ordinary {
    pub(crate) fn collect<'a>(
        resolved: &Resolved,
        sigs: &Sigs,
        roots: impl Iterator<Item = (usize, Option<&'a crate::Body>)>,
    ) -> Result<Self, Rejection> {
        let lookup = |file: proverb_resolve::FileId, def, at| {
            let node = resolved.world.file(file).parsed.tree.node(at);
            function(resolved, sigs, def, node).map_err(|diagnostic| Rejection {
                reason: diagnostic.message.clone(),
                source: Some(Box::new((file.0, *diagnostic))),
            })
        };
        let mut pending = BTreeSet::new();
        let mut users = Incoming::new();
        let mut record = |i: usize, j: usize, pending: &mut BTreeSet<usize>| {
            let callers = users.entry(j).or_default();
            if callers.is_empty() {
                pending.insert(j);
            }
            callers.insert(i);
        };
        for (i, body) in roots {
            let f = &sigs.fns[i];
            if let Some(source) = sigs.computation_body(resolved, f) {
                if let Some(body) = body {
                    for id in crate::typed_out::macro_code::callbacks(resolved, sigs, body, &source)
                    {
                        for m in &sigs.impls[id.0 as usize].methods {
                            if !sigs.is_template(m.0 as usize) {
                                record(i, m.0 as usize, &mut pending);
                            }
                        }
                    }
                }
                for u in source.evaluation {
                    if let Some(j) = lookup(f.file, u.def, u.at)? {
                        record(i, j, &mut pending);
                    }
                }
            }
        }
        while let Some(i) = pending.pop_first() {
            let f = &sigs.fns[i];
            let decl = resolved.world.file(f.file).parsed.tree.node(f.node);
            let body = decl
                .child(K::Block)
                .ok_or_else(|| format!("{}: missing function body", f.name))?;
            if body
                .subtree()
                .any(|n| matches!(n.kind(), K::BangExpr | K::TemplateExpr))
                || !crate::check::simple_computation(body)
            {
                return Err(format!(
                    "{}: only scalar expressions, bindings, branches and direct calls in a shared function", f.name,
                ).into());
            }
            // Matching a record field may name its enum and constructors.
            // Only include dependencies reachable from checked record slots.
            let record_type = result_record(resolved, sigs, i);
            let option = resolved.world.lang_item("option");
            let inputs = f.params.iter().filter_map(|p| {
                let Kind::Adt(id, _) = sigs.interner.global_kind(p.ty) else {
                    return None;
                };
                super::input_record(sigs, option, sigs.adts.get(&id)?).then_some(id)
            });
            let dependencies: BTreeSet<_> = record_type
                .into_iter()
                .chain(inputs)
                .flat_map(|id| {
                    super::record_dependencies(sigs, option, id)
                        .into_iter()
                        .flatten()
                })
                .collect();
            let names = &resolved.files[f.file.0 as usize].uses;
            for u in names.within(body.index()..body.end_index()) {
                if matches!(u.def, Def::Local(_) | Def::Module(_) | Def::Unresolved) {
                    continue;
                }
                if record_type.is_some_and(|record| u.def == Def::Item(record))
                    || matches!(u.def, Def::Item(id) | Def::Variant(id, _) if dependencies.contains(&id))
                {
                    continue;
                }
                let j = lookup(f.file, u.def, u.at)?.ok_or_else(|| {
                    format!("{}: unsupported dependency in a shared function", f.name)
                })?;
                record(i, j, &mut pending);
            }
        }
        Ok(Self((!users.is_empty()).then(|| Arc::new(users))))
    }

    pub(crate) fn reads(&self, i: usize) -> bool {
        self.0.as_ref().is_some_and(|m| m.contains_key(&i))
    }

    pub(crate) fn functions(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().flat_map(|users| users.keys().copied())
    }

    /// Keep the old ordinary call chains reachable from unaffected
    /// builders. Recompute the other chains from the current bodies. A
    /// shared suffix can be reachable through both sets of roots. Keep
    /// a recursive component only if a surviving root still uses it.
    ///
    /// The old reverse walk has already selected every builder that
    /// could read a changed ordinary body. No retained chain can contain
    /// one of those edits.
    pub(crate) fn replacing(&self, indices: &[(usize, usize)], mut next: Self) -> Self {
        let Some(old) = &self.0 else { return next };
        let changed = |i| indices.binary_search_by_key(&i, |&(_, id)| id).is_ok();
        if next.0.is_none() && !old.values().any(|users| users.iter().any(|&i| changed(i))) {
            return self.clone();
        }
        // Keys are ordinary functions. A caller absent from the keys
        // is an entry or a private helper and hence a potential root.
        let mut outgoing = BTreeMap::<usize, Vec<usize>>::new();
        let mut pending = BTreeSet::new();
        let users = Arc::make_mut(next.0.get_or_insert_with(Arc::default));
        for (&callee, callers) in old.iter() {
            for &caller in callers {
                if old.contains_key(&caller) {
                    outgoing.entry(caller).or_default().push(callee);
                } else if !changed(caller) {
                    users.entry(callee).or_default().insert(caller);
                    pending.insert(callee);
                }
            }
        }
        while let Some(i) = pending.pop_first() {
            if let Some(callees) = outgoing.remove(&i) {
                for j in callees {
                    users.entry(j).or_default().insert(i);
                    pending.insert(j);
                }
            }
        }
        if users.is_empty() {
            Self::default()
        } else {
            next
        }
    }

    /// Traverse only the edges to the private program. Ordinary callers
    /// of the same function still depend only on its signature.
    pub(crate) fn include(
        &self,
        jobs: &[Job],
        edits: &mut Vec<usize>,
        function_job: impl Fn(usize) -> Option<usize>,
    ) -> Option<()> {
        let Some(map) = &self.0 else { return Some(()) };
        let mut seen = BTreeSet::new();
        let mut n = 0;
        while n < edits.len() {
            if let Job::Function(i) = jobs[edits[n]]
                && let Some(users) = map.get(&i)
                && seen.insert(i)
            {
                for &j in users {
                    edits.push(function_job(j)?);
                }
            }
            n += 1;
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph(edges: &[(usize, usize)]) -> Ordinary {
        let mut map = Incoming::new();
        for &(caller, callee) in edges {
            map.entry(callee).or_default().insert(caller);
        }
        Ordinary(Some(Arc::new(map)))
    }

    #[test]
    fn replacing_one_root_preserves_shared_suffixes_and_prunes_disconnected_cycles() {
        let old = graph(&[(1, 3), (2, 4), (3, 5), (4, 5), (3, 6), (6, 7), (7, 6)]);
        let swapped = old.replacing(&[(19, 1)], graph(&[(1, 8), (8, 5)]));
        assert_eq!(swapped.0, graph(&[(1, 8), (2, 4), (4, 5), (8, 5)]).0);
        let kept = old.replacing(&[(13, 2)], Ordinary::default());
        assert_eq!(kept.0, graph(&[(1, 3), (3, 5), (3, 6), (6, 7), (7, 6)]).0);
        let removed = kept.replacing(&[(19, 1)], Ordinary::default());
        assert!(removed.0.is_none());
        let unrelated = old.replacing(&[(5, 42)], Ordinary::default());
        assert!(Arc::ptr_eq(
            old.0.as_ref().unwrap(),
            unrelated.0.as_ref().unwrap()
        ));
    }
}
