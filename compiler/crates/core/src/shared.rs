//! A term that is written once and read by many.
//!
//! A term made here is a tree. A term of a stored library is an id in the
//! library's store ([`with_stored`](crate::chapter13::terms::with_stored)):
//! a program uses few of a library's definitions, and those the kernel
//! takes in as they are in the store, so the tree is built only for a
//! reader that asks for one. A definition the elaborator makes is in a
//! store of its own ([`Shared::alone`]): a proof can be tens of times
//! larger as a tree.

use crate::chapter13::lower::TypeDecls;
use crate::chapter13::{TmTree, kernel, terms};
use crate::proof_kernel::{Term, stored};
use proverb_store::terms::{Copying, Id, Store};
use std::collections::BTreeSet;
use std::fmt;
use std::sync::{Arc, OnceLock};

/// A kind of term as a tree and as a node of a store.
pub trait Tree: Sized {
    fn intern(&self, st: &mut Store) -> Result<Id, String>;
    /// Whether `id`, a term of `st`, is of this kind with all its parts.
    fn is_in(st: &Store, id: Id) -> bool;
    /// The term `id` names, when [`Self::is_in`].
    fn unfold(st: &Store, id: Id) -> Self;
    /// The names of the constants the term uses.
    fn constants(&self) -> BTreeSet<&str>;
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
    fn constants(&self) -> BTreeSet<&str> {
        Term::constants(self)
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
    fn constants(&self) -> BTreeSet<&str> {
        TmTree::constants(self)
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

    /// The term `t` in a store of its own. One that no store takes, such as
    /// one with a wrong numeral, stays a tree, for its reader to refuse.
    pub fn packed(t: T) -> Shared<T> {
        let mut st = Store::new();
        match t.intern(&mut st) {
            Ok(id) => Shared::stored(Arc::new(st), id).expect("the term's own kind"),
            Err(_) => t.into(),
        }
    }

    /// The term `id` names in `st`, in a store of its own: each of its parts
    /// held once, and nothing else of `st` kept. `None` if it is of another
    /// kind.
    pub fn alone(st: &Store, id: Id) -> Option<Shared<T>> {
        let mut own = Store::new();
        let id = own.copy(st, id, &mut Copying::new(st, &own));
        Shared::stored(Arc::new(own), id)
    }

    pub(crate) fn is_stored(&self) -> bool {
        self.0.stored.is_some()
    }

    /// The id of the term in `st`, putting in what `st` lacks.
    pub fn intern(&self, st: &mut Store) -> Result<Id, String> {
        if let Some(id) = self.id_in(st) {
            return Ok(id);
        }
        match &self.0.stored {
            Some((at, id)) => Ok(st.copy(at, *id, &mut Copying::new(at, st))),
            None => (**self).intern(st),
        }
    }

    /// The term's id in `st`, when it is held by a store under it.
    fn id_in(&self, st: &Store) -> Option<Id> {
        let (at, id) = self.0.stored.as_ref()?;
        let under = st.lineage().iter().any(|l| l.serial == at.serial());
        under.then_some(*id)
    }

    /// What `read` finds of the term, given its id and the store that has it.
    /// `None` for a term that no store takes ([`Self::packed`]).
    pub fn read<R>(&self, read: impl FnOnce(&Store, Id) -> R) -> Option<R> {
        if let Some((st, id)) = &self.0.stored {
            return Some(read(st, *id));
        }
        let mut st = Store::new();
        let id = (**self).intern(&mut st).ok()?;
        Some(read(&st, id))
    }

    /// The names of the constants the term uses.
    pub fn constants(&self) -> BTreeSet<&str> {
        let Some((st, id)) = &self.0.stored else {
            return T::constants(self);
        };
        terms::constants(st, *id)
    }
}

impl SharedTm {
    /// The kernel term of this closed term, in a program that declares
    /// `types` ([`kernel::lower_closed_at`]), whose ids are `st`'s.
    pub fn lowered(&self, st: &mut Store, types: TypeDecls<'_>) -> Result<SharedTerm, String> {
        let t = self.intern(st)?;
        kernel::lower_closed_at(st, types, terms::TmId(t))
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
            (Some((a, i)), Some(_)) => {
                let both = &mut Store::over_sealed(a.clone());
                other.intern(both) == Ok(*i)
            }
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

    /// A term in a store of its own is the term it was copied from, and
    /// holds a part that occurs many times once. Nothing done with it
    /// builds the tree.
    #[test]
    fn a_term_alone_holds_each_part_once() {
        let twice = |part: Term| Term::App {
            r#fn: Box::new(part.clone()),
            arg: Box::new(part),
        };
        let whole = (0..12).fold(constant("Nat.zero"), |t, _| twice(t));
        let alone = |t: &Term| {
            let mut st = Store::new();
            st.constant("Nat.succ", &[]);
            let id = t.intern(&mut st).unwrap();
            SharedTerm::alone(&st, id).unwrap()
        };
        let term = alone(&whole);
        // a constant says itself what it is
        assert_eq!(term.0.stored.as_ref().unwrap().0.len(), 12);
        assert_eq!(term.constants(), whole.constants());
        assert!(term == alone(&whole) && term != alone(&twice(whole.clone())));

        // in a store with other terms, the same id as the tree's
        let mut st = Store::new();
        st.constant("Nat.succ", &[]);
        let id = term.intern(&mut st).unwrap();
        assert_eq!(whole.intern(&mut st), Ok(id));
        assert!(term.0.tree.get().is_none());
        assert_eq!(*term, whole);
    }

    /// An id that names no kernel term is refused when it is read.
    #[test]
    fn an_id_of_another_kind_is_refused() {
        let mut st = Store::new();
        let core = mk::var(&mut st, "x").0;
        let part = st.app(core, core);
        let st = Arc::new(st);
        for n in [core.0, part.0, u32::MAX] {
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
