//! What the check of each body read of its program, and the other way
//! around: which bodies read a row.
use super::{BodyReads, Dependencies, RowChanges};
use crate::chapter13::kernel::Lookups;
use crate::intern::{FxMap, FxSet, Name};

#[derive(Default)]
pub(super) struct Readers {
    reads: Dependencies,
    /// Array users by the helper whose body they depend on.
    arrays: FxMap<String, FxSet<Name>>,
    /// Made when an edit first asks who read something.
    index: Option<Index>,
}

#[derive(Default)]
struct Index {
    signatures: Table,
    statics: Table,
    /// by the name of the definition that ran
    ran: FxMap<String, FxSet<Name>>,
}

/// Who looked up the rows of one table.
#[derive(Default)]
struct Table {
    found: FxMap<usize, FxSet<Name>>,
    missed: FxSet<Name>,
}

impl Table {
    fn add(&mut self, body: Name, reads: &Lookups) {
        for &row in &reads.found {
            self.found.entry(row).or_default().insert(body);
        }
        if reads.missed {
            self.missed.insert(body);
        }
    }

    fn remove(&mut self, body: Name, reads: &Lookups) {
        for row in &reads.found {
            if let Some(bodies) = self.found.get_mut(row) {
                bodies.remove(&body);
            }
        }
        if reads.missed {
            self.missed.remove(&body);
        }
    }

    /// The bodies that these changes affect ([`RowChanges::affects`]).
    fn affected(&self, changes: &RowChanges, into: &mut FxSet<Name>) {
        if changes.named {
            into.extend(&self.missed);
        }
        let read = |row| self.found.get(row).into_iter().flatten();
        into.extend(changes.positions.iter().flat_map(read));
    }
}

impl Index {
    fn add(&mut self, body: Name, reads: &BodyReads) {
        self.signatures.add(body, &reads.signatures);
        self.statics.add(body, &reads.statics);
        for name in &reads.ran {
            self.ran.entry(name.clone()).or_default().insert(body);
        }
    }

    fn remove(&mut self, body: Name, reads: &BodyReads) {
        self.signatures.remove(body, &reads.signatures);
        self.statics.remove(body, &reads.statics);
        for name in &reads.ran {
            if let Some(bodies) = self.ran.get_mut(name) {
                bodies.remove(&body);
            }
        }
    }
}

impl Readers {
    pub fn get(&self, body: &str) -> Option<&BodyReads> {
        self.reads.get(body)
    }

    pub fn runs(&self) -> impl Iterator<Item = (&str, &str, &[String])> {
        self.arrays
            .values()
            .flatten()
            .copied()
            .collect::<FxSet<_>>()
            .into_iter()
            .flat_map(|body| {
                let r = &self.reads[body.as_str()];
                r.runs
                    .iter()
                    .map(move |(f, range)| (body.as_str(), f.as_str(), &r.array[range.clone()]))
            })
    }

    pub fn array_users<'a>(
        &self,
        all: bool,
        changed: impl Iterator<Item = &'a str>,
    ) -> FxSet<Name> {
        if self.arrays.is_empty() {
            return FxSet::default();
        }
        if all {
            return self.arrays.values().flatten().copied().collect();
        }
        changed
            .filter_map(|g| self.arrays.get(g))
            .flatten()
            .copied()
            .collect()
    }

    pub fn remove(&mut self, body: &str) {
        let Some(reads) = self.reads.remove(body) else {
            return;
        };
        for g in &reads.array {
            if let Some(users) = self.arrays.get_mut(g) {
                users.remove(&Name::new(body));
                if users.is_empty() {
                    self.arrays.remove(g);
                }
            }
        }
        if let Some(index) = &mut self.index {
            index.remove(Name::new(body), &reads);
        }
    }

    pub fn extend(&mut self, reads: Dependencies) {
        for (body, reads) in reads {
            self.remove(&body);
            if let Some(index) = &mut self.index {
                index.add(Name::new(&body), &reads);
            }
            for g in &reads.array {
                self.arrays
                    .entry(g.clone())
                    .or_default()
                    .insert(Name::new(&body));
            }
            self.reads.insert(body, reads);
        }
    }

    /// The bodies that read a changed row, or ran a definition of these
    /// names.
    pub fn affected<'a>(
        &mut self,
        signatures: &RowChanges,
        statics: &RowChanges,
        ran: impl Iterator<Item = &'a str> + Clone,
    ) -> FxSet<Name> {
        let index = self.index.get_or_insert_with(|| {
            let mut index = Index::default();
            for (body, reads) in &self.reads {
                index.add(Name::new(body), reads);
            }
            index
        });
        let mut affected = FxSet::default();
        index.signatures.affected(signatures, &mut affected);
        index.statics.affected(statics, &mut affected);
        for name in ran.clone() {
            affected.extend(index.ran.get(name).into_iter().flatten());
        }
        #[cfg(debug_assertions)]
        {
            let affects = |reads: &BodyReads| {
                signatures.affects(&reads.signatures)
                    || statics.affects(&reads.statics)
                    || ran.clone().any(|name| reads.ran.contains(name))
            };
            let read = self.reads.iter().filter(|(_, reads)| affects(reads));
            let read: FxSet<_> = read.map(|(body, _)| Name::new(body)).collect();
            assert_eq!(affected, read, "the bodies that read these rows");
        }
        affected
    }
}
