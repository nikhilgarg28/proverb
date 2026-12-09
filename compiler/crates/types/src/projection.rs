//! Projections whose implementation is known exactly.

use crate::items::{ImplId, Sigs, TraitApplication};
use crate::ty::{Kind, List, Store, Ty};

/// Each projection in `t` whose implementation is a single non-generic
/// implementation, or `own`, the one being checked, replaced by the value
/// that implementation gives it. The trait solver cannot represent every
/// projection (a logical associated type, a trait whose `Self` must have a
/// model); such a projection still has the value of an exactly known
/// implementation.
pub(crate) fn direct(sigs: &Sigs, store: &mut impl Store, own: Option<ImplId>, t: Ty) -> Ty {
    walk(sigs, store, own, t, 0)
}

fn walk(sigs: &Sigs, store: &mut impl Store, own: Option<ImplId>, t: Ty, depth: usize) -> Ty {
    if depth > 64 {
        return t;
    }
    fn each<S: Store>(
        sigs: &Sigs,
        store: &mut S,
        own: Option<ImplId>,
        l: List,
        depth: usize,
    ) -> List {
        let ts: Vec<Ty> = (0..store.len(l)).map(|i| store.at(l, i)).collect();
        let ts: Vec<Ty> = ts
            .into_iter()
            .map(|t| walk(sigs, store, own, t, depth + 1))
            .collect();
        store.mk_list(&ts)
    }
    match store.kind(t) {
        Kind::Associated(id, member, l) => {
            let l = each(sigs, store, own, l, depth);
            let parts: Vec<Ty> = (0..store.len(l)).map(|i| store.at(l, i)).collect();
            let Some((&receiver, arguments)) = parts.split_first() else {
                return store.mk(Kind::Associated(id, member, l));
            };
            let goal = TraitApplication {
                interface: id,
                receiver,
                arguments: arguments.to_vec(),
            };
            let name = sigs
                .traits
                .get(&id)
                .and_then(|tr| tr.associated.iter().find(|a| a.token == member))
                .map(|a| a.name.as_str());
            let mut heads = sigs.impls.iter().enumerate().filter(|(i, imp)| {
                (imp.generics.is_empty() || own == Some(ImplId(*i as u32)))
                    && imp.application().as_ref() == Some(&goal)
            });
            let value = match (heads.next(), heads.next(), name) {
                (Some((_, imp)), None, Some(name)) => imp
                    .associated
                    .iter()
                    .find(|a| a.name == name)
                    .and_then(|a| a.value),
                _ => None,
            };
            match value {
                Some(v) => walk(sigs, store, own, v, depth + 1),
                None => store.mk(Kind::Associated(id, member, l)),
            }
        }
        Kind::Tuple(l) => {
            let l = each(sigs, store, own, l, depth);
            store.mk(Kind::Tuple(l))
        }
        Kind::Adt(id, l) => {
            let l = each(sigs, store, own, l, depth);
            store.mk(Kind::Adt(id, l))
        }
        Kind::Std(s, l) => {
            let l = each(sigs, store, own, l, depth);
            store.mk(Kind::Std(s, l))
        }
        Kind::Array(e, n) => {
            let e = walk(sigs, store, own, e, depth + 1);
            store.mk(Kind::Array(e, n))
        }
        Kind::Slice(e) => {
            let e = walk(sigs, store, own, e, depth + 1);
            store.mk(Kind::Slice(e))
        }
        Kind::Arrow(a, b) => {
            let a = walk(sigs, store, own, a, depth + 1);
            let b = walk(sigs, store, own, b, depth + 1);
            store.mk(Kind::Arrow(a, b))
        }
        _ => t,
    }
}
