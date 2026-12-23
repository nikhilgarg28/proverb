//! A term that is written once and read by many.
//!
//! A term made here is a tree. A term of a stored library is an id in the
//! library's store ([`with_stored`](crate::chapter13::terms::with_stored)):
//! a program uses few of a library's definitions, and those the kernel
//! takes in as they are in the store, so the tree is built only for a
//! reader that asks for one.

use crate::chapter13::{TmTree, terms};
use crate::proof_kernel::{Term, stored};
use proverb_store::terms::{Id, Store};
use std::fmt;
use std::sync::{Arc, OnceLock};

/// A kind of term as a tree and as a node of a store.
pub trait Tree: Sized {
    fn intern(&self, st: &mut Store) -> Result<Id, String>;
    /// Whether `id`, a term of `st`, is of this kind with all its parts.
    fn is_in(st: &Store, id: Id) -> bool;
    /// The term `id` names, when [`Self::is_in`].
    fn unfold(st: &Store, id: Id) -> Self;
}

impl Tree for Term {
    fn intern(&self, st: &mut Store) -> Result<Id, String> {
        stored::intern(st, self)
    }
    fn is_in(st: &Store, id: Id) -> bool {
        !st.info(id).has_core()
    }
    fn unfold(st: &Store, id: Id) -> Term {
        stored::unfold(st, id).expect("no part is of Core")
    }
}

impl Tree for TmTree {
    fn intern(&self, st: &mut Store) -> Result<Id, String> {
        terms::intern(st, self).map(|t| t.0)
    }
    fn is_in(_: &Store, _: Id) -> bool {
        true
    }
    fn unfold(st: &Store, id: Id) -> TmTree {
        terms::unfold(st, terms::TmId(id))
    }
}

/// A term, shared by its clones. It reads as the tree it is.
pub struct Shared<T>(Arc<Held<T>>);

/// A kernel term.
pub type SharedTerm = Shared<Term>;
/// A Core term.
pub type SharedTm = Shared<TmTree>;

struct Held<T> {
    tree: OnceLock<T>,
    /// Where the term is stored; without a place, `tree` is set.
    stored: Option<(Arc<Store>, Id)>,
}

impl<T: Tree> Shared<T> {
    /// The term `id` names in the sealed store `st`; `None` if it is of
    /// another kind.
    pub(crate) fn stored(st: Arc<Store>, id: Id) -> Option<Shared<T>> {
        T::is_in(&st, id).then(|| {
            Shared(Arc::new(Held {
                tree: OnceLock::new(),
                stored: Some((st, id)),
            }))
        })
    }

    /// The term's id in `st`, when it is held by a store under it.
    pub(crate) fn id_in(&self, st: &Store) -> Option<Id> {
        let (at, id) = self.0.stored.as_ref()?;
        let under = st.lineage().iter().any(|l| l.serial == at.serial());
        under.then_some(*id)
    }
}

impl<T> Clone for Shared<T> {
    fn clone(&self) -> Self {
        Shared(self.0.clone())
    }
}

impl<T: Tree> std::ops::Deref for Shared<T> {
    type Target = T;
    fn deref(&self) -> &T {
        self.0.tree.get_or_init(|| {
            let (st, id) = (self.0.stored.as_ref()).expect("a term with no tree is stored");
            T::unfold(st, *id)
        })
    }
}

impl<T> From<T> for Shared<T> {
    fn from(t: T) -> Shared<T> {
        Shared(Arc::new(Held {
            tree: t.into(),
            stored: None,
        }))
    }
}

impl<T: Tree + PartialEq> PartialEq for Shared<T> {
    fn eq(&self, other: &Shared<T>) -> bool {
        if Arc::ptr_eq(&self.0, &other.0) {
            return true;
        }
        match (&self.0.stored, &other.0.stored) {
            // a store holds a term once
            (Some((a, i)), Some((b, j))) if Arc::ptr_eq(a, b) => i == j,
            _ => **self == **other,
        }
    }
}
impl<T: Tree + Eq> Eq for Shared<T> {}
impl<T: Tree + PartialEq> PartialEq<T> for Shared<T> {
    fn eq(&self, other: &T) -> bool {
        **self == *other
    }
}

impl<T: Tree + fmt::Debug> fmt::Debug for Shared<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        (**self).fmt(f)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use terms::{mk, with_ids, with_stored};

    fn constant(name: &str) -> Term {
        Term::Constant {
            name: name.into(),
            levels: vec![],
        }
    }

    /// A term read back is an id where its store is under the reader's, and
    /// the tree it was everywhere else.
    #[test]
    fn a_stored_term_is_read_where_it_is_stored() {
        let whole = SharedTerm::from(Term::App {
            r#fn: Box::new(constant("Nat.succ")),
            arg: Box::new(constant("Nat.zero")),
        });
        let mut st = Store::new();
        let text = with_ids(&mut st, || serde_json::to_string(&whole)).unwrap();
        let read = |st: &Arc<Store>| -> SharedTerm {
            with_stored(st, || serde_json::from_str(&text)).unwrap()
        };
        let st = Arc::new(st);
        let back = read(&st);
        let id = back.id_in(&Store::over_sealed(st.clone())).unwrap();
        assert!(back.id_in(&Store::new()).is_none());
        assert!(whole.id_in(&st).is_none());
        assert_eq!(Term::unfold(&st, id), *whole);
        // equal by its place, with no tree built
        assert!(back == read(&st) && back.0.tree.get().is_none());
        assert!(back == whole && back.0.tree.get().is_some());
        // written again: the same text, whichever form it has
        let mut over = Store::over_sealed(st.clone());
        let again = with_ids(&mut over, || serde_json::to_string(&read(&st)));
        assert_eq!(again.unwrap(), text);
        // outside `with_stored` an id reads as its tree
        let tree: SharedTerm = with_ids(&mut over, || serde_json::from_str(&text)).unwrap();
        assert!(tree.0.stored.is_none() && tree == whole);
    }

    /// An id that names no kernel term is refused when it is read.
    #[test]
    fn an_id_of_another_kind_is_refused() {
        let mut st = Store::new();
        let core = mk::var(&mut st, "x").0;
        let part = st.app(core, core);
        let st = Arc::new(st);
        for n in [core.0, part.0, st.len()] {
            let text = serde_json::to_string(&n).unwrap();
            let read = with_stored(&st, || serde_json::from_str::<SharedTerm>(&text));
            assert!(read.is_err(), "{n}");
        }
        // as a Core term, each is itself
        for id in [core, part] {
            let text = id.0.to_string();
            let read: SharedTm = with_stored(&st, || serde_json::from_str(&text)).unwrap();
            assert_eq!(*read, terms::unfold(&st, terms::TmId(id)));
        }
    }
}
