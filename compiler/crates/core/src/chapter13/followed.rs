//! Telling how much of a scope is the same as before without reading it.
//!
//! The facts in scope grow with a function, and every judgement is made in a
//! scope that has nearly all entries of the last one. What the kernel and the
//! search keep of a scope they keep up to the first entry that differs. To
//! find it, they would compare each entry, for each judgement.
//!
//! So a [`Logic`] gives each entry a mark when it is added, a number that is
//! given once. The entry at a mark, and all before it, are then the same in
//! any list that has the mark at that place. Each thread counts for itself, so
//! nothing here that has marks can go to another one.

use super::LogicalTy;
use super::context::Shared;
use std::cell::{Cell, RefCell};
use std::marker::PhantomData;
use std::ops::Deref;
use std::rc::Rc;

pub type Entry = (String, LogicalTy);

/// The logical context of a state (`L` of `core.ctx`). Entries are only added:
/// nothing changes or removes one, which the marks rely on.
#[derive(Debug, Clone, Default)]
pub struct Logic {
    entries: Shared<Entry>,
    marks: Shared<u64>,
}

impl Logic {
    pub fn push(&mut self, entry: Entry) {
        self.extend([entry]);
    }

    pub fn extend(&mut self, entries: impl IntoIterator<Item = Entry>) {
        thread_local!(static LAST: Cell<u64> = const { Cell::new(0) });
        let before = self.entries.len();
        self.entries.extend(entries);
        let last = LAST.get();
        let added = (self.entries.len() - before) as u64;
        LAST.set(last + added);
        self.marks.extend(last + 1..=last + added);
    }
}

impl Deref for Logic {
    type Target = [Entry];
    fn deref(&self) -> &[Entry] {
        &self.entries
    }
}

impl PartialEq for Logic {
    fn eq(&self, other: &Logic) -> bool {
        self.entries == other.entries
    }
}
impl Eq for Logic {}

impl From<Vec<Entry>> for Logic {
    fn from(entries: Vec<Entry>) -> Logic {
        let mut logic = Logic::default();
        logic.extend(entries);
        logic
    }
}

/// The [`Logic`] that judgements are made in at the moment: a slice of its
/// entries, by its address, has its marks. As it is kept here, no other list
/// can be at that address.
#[derive(Default)]
pub struct Current(RefCell<Option<Logic>>);

/// While this lives, the list it was made of is the current one.
pub struct Within<'a> {
    current: &'a Current,
    before: Option<Logic>,
}

impl Current {
    pub fn enter(&self, list: &Logic) -> Within<'_> {
        Within {
            current: self,
            before: self.0.replace(Some(list.clone())),
        }
    }

    /// The list that `l` is, in full or the start of it, where it is the
    /// current one.
    fn whole(&self, l: &[Entry]) -> Option<Logic> {
        let current = self.0.borrow();
        let same = |list: &&Logic| std::ptr::eq(list.as_ptr(), l.as_ptr()) && l.len() <= list.len();
        current.as_ref().filter(same).cloned()
    }

    /// `l` to keep, without a copy where it is the current list.
    pub fn keep(&self, l: &[Entry]) -> Logic {
        let whole = self.whole(l).filter(|list| list.len() == l.len());
        whole.unwrap_or_else(|| l.to_vec().into())
    }

    /// The marks of `l`, where it is the current list or the start of it;
    /// none of any other.
    pub fn marks(&self, l: &[Entry]) -> Marks {
        Marks(self.whole(l).map(|list| list.marks))
    }
}

impl Drop for Within<'_> {
    fn drop(&mut self) {
        self.current.0.replace(self.before.take());
    }
}

/// The marks of a list that [`Current::marks`] was asked about.
pub struct Marks(Option<Shared<u64>>);

impl Marks {
    /// The mark of the entry at `i`; 0 where it has none.
    pub fn at(&self, i: usize) -> u64 {
        self.0.as_ref().map_or(0, |marks| marks[i])
    }
}

/// The entries of the last scope that something was read from.
#[derive(Default)]
pub struct Followed {
    entries: Vec<Entry>,
    /// The mark of each; 0 where it has none. An entry with one, and all
    /// before it, are as in the lists that have it.
    marks: Vec<u64>,
    /// Marks are of one thread.
    _here: PhantomData<Rc<()>>,
}

impl Followed {
    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }

    /// How many of the entries from `start` on are those of `l`, whose marks
    /// are `marks`. Only entries after the last one marked the same are
    /// compared.
    pub fn shared(&self, start: usize, l: &[Entry], marks: &Marks) -> usize {
        let (own, own_marks) = (&self.entries[start..], &self.marks[start..]);
        let most = own.len().min(l.len());
        let same = |i: usize| own_marks[i] != 0 && own_marks[i] == marks.at(i);
        // the last place with one mark in both lists
        let (mut from, mut to) = (0, most);
        if most > 0 && same(most - 1) {
            from = most;
        }
        while from < to {
            let middle = from + (to - from) / 2;
            if same(middle) {
                from = middle + 1;
            } else {
                to = middle;
            }
        }
        let rest = own[from..].iter().zip(&l[from..]);
        from + rest.take_while(|(a, b)| a == b).count()
    }

    pub fn truncate(&mut self, length: usize) {
        self.entries.truncate(length);
        self.marks.truncate(length);
    }

    /// Add an entry of a list, with its mark there. The ones before it must
    /// be those of that list.
    pub fn push(&mut self, entry: Entry, mark: u64) {
        self.entries.push(entry);
        self.marks.push(mark);
    }

    /// The entries from `start` on are those of a list with `marks`.
    pub fn mark(&mut self, start: usize, marks: &Marks) {
        // those before an entry that has its mark already have theirs
        for (i, own) in self.marks[start..].iter_mut().enumerate().rev() {
            let mark = marks.at(i);
            if mark == 0 || *own == mark {
                break;
            }
            *own = mark;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(name: &str) -> Entry {
        (name.into(), LogicalTy::None)
    }
    fn follow(followed: &mut Followed, current: &Current, l: &[Entry]) -> usize {
        let marks = current.marks(l);
        let shared = followed.shared(0, l, &marks);
        followed.truncate(shared);
        followed.mark(0, &marks);
        for (i, e) in l.iter().enumerate().skip(shared) {
            followed.push(e.clone(), marks.at(i));
        }
        assert_eq!(followed.entries(), l);
        shared
    }

    #[test]
    fn a_scope_shares_what_is_the_same() {
        let (mut followed, current) = (Followed::default(), Current::default());
        let mut a = Logic::from(vec![entry("x"), entry("y")]);
        let mut b = a.clone();
        a.push(entry("z"));
        b.extend([entry("w"), entry("z")]);
        for (list, shared) in [(&a, 0), (&a, 3), (&b, 2), (&a, 2), (&b, 2)] {
            let _within = current.enter(list);
            assert_eq!(follow(&mut followed, &current, list), shared);
            // the start of it, and an equal list elsewhere
            assert_eq!(follow(&mut followed, &current, &list[..1]), 1);
            let copy = list.to_vec();
            assert_eq!(follow(&mut followed, &current, &copy), 1);
            assert_eq!(follow(&mut followed, &current, list), list.len());
        }
        // an equal list that was made apart, then one that differs at the end
        let apart = Logic::from(b.to_vec());
        let _within = current.enter(&apart);
        assert_eq!(follow(&mut followed, &current, &apart), 4);
        assert_eq!(follow(&mut followed, &current, &b), 4);
        assert_eq!(follow(&mut followed, &current, &a), 2);
    }

    #[test]
    fn a_list_is_current_only_within() {
        let current = Current::default();
        let (a, b) = (
            Logic::from(vec![entry("x")]),
            Logic::from(vec![entry("y"), entry("z")]),
        );
        let outer = current.enter(&a);
        {
            let _inner = current.enter(&b);
            assert_ne!(current.marks(&b).at(1), 0);
            assert_eq!(current.marks(&a).at(0), 0);
            assert_eq!(current.marks(&b[1..]).at(0), 0);
        }
        assert_ne!(current.marks(&a).at(0), 0);
        assert!(std::ptr::eq(current.keep(&a).as_ptr(), a.as_ptr()));
        assert_eq!(current.keep(&b[..1])[..], b[..1]);
        drop(outer);
        assert_eq!(current.marks(&a).at(0), 0);
    }
}
