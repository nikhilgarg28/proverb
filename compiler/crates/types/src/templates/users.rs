//! Reverse calls of the code stage in a live snapshot. Only callers of
//! macros and code helpers are indexed. A caller that has been placed is
//! an ordinary runtime function: its own callers do not need placement.
use crate::{FnId, Job, Sigs};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

// Both keys and callers are function numbers. Job slots can move.
type Index = BTreeMap<usize, Arc<BTreeSet<usize>>>;

#[derive(Clone, Default)]
pub(crate) struct Users(Option<Arc<Index>>);

impl Users {
    pub(crate) fn revise(
        &mut self,
        sigs: &Sigs,
        caller: usize,
        old: &[(u32, FnId)],
        new: &[(u32, FnId)],
    ) {
        if sigs.macro_fns.is_empty() || old == new {
            return;
        }
        let roots = |calls: &[(u32, FnId)]| {
            calls
                .iter()
                .map(|(_, id)| id.0 as usize)
                .filter(|&i| sigs.is_template(i))
                .collect::<BTreeSet<_>>()
        };
        let old = roots(old);
        let new = roots(new);
        if old == new {
            return;
        }
        let map = Arc::make_mut(self.0.get_or_insert_with(Arc::default));
        for root in old.difference(&new) {
            if let Some(set) = map.get_mut(root) {
                Arc::make_mut(set).remove(&caller);
                if set.is_empty() {
                    map.remove(root);
                }
            }
        }
        for &root in new.difference(&old) {
            Arc::make_mut(map.entry(root).or_default()).insert(caller);
        }
    }

    /// Follow the previous revision's calls transitively through code.
    /// The edited bodies themselves are already included. Their new
    /// edges belong to the next successful snapshot.
    pub(crate) fn include(
        &self,
        jobs: &[Job],
        edits: &mut Vec<usize>,
        function_job: impl Fn(usize) -> Option<usize>,
    ) -> Option<()> {
        let Some(map) = &self.0 else {
            return Some(());
        };
        let mut seen = edits.iter().copied().collect::<BTreeSet<_>>();
        let mut i = 0;
        while i < edits.len() {
            if let Job::Function(id) = jobs[edits[i]]
                && let Some(users) = map.get(&id)
            {
                for &caller in users.iter() {
                    let job = function_job(caller)?;
                    if seen.insert(job) {
                        edits.push(job);
                    }
                }
            }
            i += 1;
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_cycle_and_a_shared_caller_are_visited_once() {
        let jobs = (0..7).rev().map(Job::Function).collect::<Vec<_>>();
        // Job indices differ from function numbers. 6 calls 5 and 5
        // calls 6. Jobs 3 and 5 use these entries. Job 2 is unrelated.
        let users = Users(Some(Arc::new(BTreeMap::from([
            (6, Arc::new(BTreeSet::from([5, 3]))),
            (5, Arc::new(BTreeSet::from([6, 3, 1]))),
        ]))));
        let mut edits = vec![0, 4];
        users.include(&jobs, &mut edits, |i| Some(6 - i)).unwrap();
        assert_eq!(edits, [0, 4, 3, 1, 5]);
    }
}
