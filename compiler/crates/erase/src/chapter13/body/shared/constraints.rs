//! Specialization is forced by a concrete ABI or a path to one through
//! dynamic calls. Keep reverse edges for updates in a live session.
use super::{Cx, Requirement, requirement};
use proverb_core::intern::FxMap;
use std::collections::HashSet;
use std::sync::Arc;

/// The functions that something has asked about, and every function that
/// their answers depend on: std has thousands of generic functions, and a
/// program reaches few of them.
///
/// Only declaration names identify constraints across revisions. The
/// indices below are private to this graph and never enter the IR or keys.
#[derive(Default)]
pub(crate) struct Constraints {
    ids: FxMap<Arc<str>, usize>,
    nodes: Vec<Sharing>,
}

struct Sharing {
    name: Arc<str>,
    concrete: bool,
    callees: Vec<usize>,
    callers: FxMap<usize, ()>,
    forced: bool,
}

impl Constraints {
    pub(crate) fn contains(&self, name: &str) -> bool {
        self.ids.get(name).is_some_and(|&i| self.nodes[i].forced)
    }

    /// The rows of every generic function, against which the rows read on
    /// demand are checked.
    #[cfg(any(test, debug_assertions))]
    pub(crate) fn new(cx: &Cx<'_>) -> Self {
        let mut graph = Self::default();
        let mut work = vec![];
        for name in cx.p.fns.generic_names() {
            if let Some(req) = requirement(cx, name)
                && let Some(i) = graph.set(name, req)
                && graph.nodes[i].concrete
            {
                work.push(i);
            }
        }
        graph.propagate(work);
        graph
    }

    pub(crate) fn demand(&mut self, cx: &Cx<'_>, name: &str) -> bool {
        self.discover(name, |n| requirement(cx, n))
    }

    // Before each query the existing graph is closed under outgoing
    // edges. Newly interned names form a queue, including cycles only
    // once. An edge to the old graph can import a forced answer but
    // cannot change one: no old node has an edge into this suffix.
    fn discover(&mut self, name: &str, mut read: impl FnMut(&str) -> Option<Requirement>) -> bool {
        if let Some(&id) = self.ids.get(name) {
            return self.nodes[id].forced;
        }
        let root = self.id(name);
        let mut next = root;
        let mut work = vec![];
        while next < self.nodes.len() {
            let name = self.nodes[next].name.clone();
            // The callees of a concrete row are read too: an edit of one of
            // them has this row read again.
            self.set(&name, read(&name).unwrap_or_default());
            let node = &self.nodes[next];
            if node.concrete || node.callees.iter().any(|&j| self.nodes[j].forced) {
                work.push(next);
            }
            next += 1;
        }
        self.propagate(work);
        self.nodes[root].forced
    }

    fn id(&mut self, name: &str) -> usize {
        if let Some(&i) = self.ids.get(name) {
            return i;
        }
        let name = Arc::<str>::from(name);
        let i = self.nodes.len();
        self.ids.insert(name.clone(), i);
        self.nodes.push(Sharing {
            name,
            concrete: false,
            callees: vec![],
            callers: FxMap::default(),
            forced: false,
        });
        i
    }

    /// Replace the outgoing edges of one definition. Order and repeated
    /// calls have no bearing on the choice of ABI.
    fn set(&mut self, name: &str, next: Requirement) -> Option<usize> {
        let Requirement { concrete, callees } = next;
        let i = if !concrete && callees.is_empty() {
            *self.ids.get(name)?
        } else {
            self.id(name)
        };
        let mut callees: Vec<_> = callees.iter().map(|n| self.id(n)).collect();
        callees.sort_unstable();
        callees.dedup();
        if self.nodes[i].concrete == concrete && self.nodes[i].callees == callees {
            return None;
        }
        self.nodes[i].concrete = concrete;
        for old in std::mem::take(&mut self.nodes[i].callees) {
            self.nodes[old].callers.remove(&i);
        }
        for &callee in &callees {
            self.nodes[callee].callers.insert(i, ());
        }
        self.nodes[i].callees = callees;
        Some(i)
    }

    /// Bring the graph up to date with an edit that changed these functions'
    /// bodies, and the signatures of the functions that `declared` names, as
    /// they were or are. Those that lead to a type, a trait or an
    /// implementation that differs count as changed too. The names given
    /// back are those of the functions for which the answer changed: their
    /// instances and every call of them are compiled another way now.
    pub(crate) fn update<'a>(
        &mut self,
        cx: &Cx<'_>,
        bodies: impl Iterator<Item = &'a str>,
        declared: impl Iterator<Item = &'a str>,
    ) -> HashSet<String> {
        let mut names: HashSet<Arc<str>> = bodies.map(Arc::from).collect();
        for name in declared {
            let callers = self.ids.get(name).map(|&i| self.nodes[i].callers.keys());
            names.extend(
                callers
                    .into_iter()
                    .flatten()
                    .map(|&i| self.nodes[i].name.clone()),
            );
            names.insert(Arc::from(name));
        }
        // Nothing was compiled by the answer for a function that nothing
        // asked about, so only the others are read again.
        names.retain(|name| self.ids.contains_key(name));
        let edits = (names.iter())
            .map(|name| (&**name, requirement(cx, name).unwrap_or_default()))
            .collect::<Vec<_>>();
        // What a row newly leads to is read first: every row here stays one
        // that was read, under the answers from before the edit.
        for callee in edits.iter().flat_map(|(_, row)| &row.callees) {
            self.demand(cx, callee);
        }
        let changed = self.revise(edits.into_iter());
        #[cfg(debug_assertions)]
        {
            let fresh = Self::new(cx);
            for name in self.ids.keys() {
                assert_eq!(self.contains(name), fresh.contains(name), "{name}");
            }
        }
        changed
    }

    fn revise<'a>(
        &mut self,
        edits: impl Iterator<Item = (&'a str, Requirement)>,
    ) -> HashSet<String> {
        let mut work: Vec<_> = edits
            .filter_map(|(name, req)| self.set(name, req))
            .collect();
        // Any path whose answer changed reaches a first edited vertex
        // through unchanged edges. Walk back along just those caller paths.
        let mut before = FxMap::default();
        while let Some(i) = work.pop() {
            if let std::collections::hash_map::Entry::Vacant(e) = before.entry(i) {
                e.insert(std::mem::take(&mut self.nodes[i].forced));
                work.extend(self.nodes[i].callers.keys().copied());
            }
        }
        // Clearing the entire affected set first lets a recursive component
        // lose its last reason to specialize. Only concrete requirements and
        // forced edges out of the set can seed the new fixed point.
        for &i in before.keys() {
            let node = &self.nodes[i];
            if node.concrete || node.callees.iter().any(|&j| self.nodes[j].forced) {
                work.push(i);
            }
        }
        self.propagate(work);
        before
            .into_iter()
            .filter_map(|(i, old)| {
                let node = &self.nodes[i];
                (old != node.forced).then(|| node.name.to_string())
            })
            .collect()
    }

    fn propagate(&mut self, mut work: Vec<usize>) {
        while let Some(i) = work.pop() {
            let node = &mut self.nodes[i];
            if !node.forced {
                node.forced = true;
                work.extend(node.callers.keys().copied());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    const NAMES: [&str; 3] = ["a", "b", "c"];

    // One bit per callee, and one for a concrete ABI.
    fn decode(row: u8) -> Requirement {
        let callees = NAMES.iter().enumerate();
        let callees = callees.filter(|(i, _)| row & (1 << i) != 0);
        Requirement {
            concrete: row & 8 != 0,
            callees: callees.map(|(_, name)| name.to_string()).collect(),
        }
    }

    fn rows(code: usize) -> [u8; 3] {
        [0, 4, 8].map(|shift| (code >> shift & 15) as u8)
    }

    // Independent least fixed point from scratch on the outgoing edges.
    fn solve(rows: [u8; 3]) -> u8 {
        let mut forced = 0;
        loop {
            let old = forced;
            for (i, row) in rows.iter().enumerate() {
                if row & (8 | forced) != 0 {
                    forced |= 1 << i;
                }
            }
            if old == forced {
                return forced;
            }
        }
    }

    fn replace(graph: &mut Constraints, old: [u8; 3], new: [u8; 3]) {
        let changed = graph.revise(
            (0..3)
                .filter(|&i| old[i] != new[i])
                .map(|i| (NAMES[i], decode(new[i]))),
        );
        let expected = solve(new);
        let delta = solve(old) ^ expected;
        for (i, name) in NAMES.iter().enumerate() {
            assert_eq!(
                graph.contains(name),
                expected & (1 << i) != 0,
                "{old:?} -> {new:?}, {name}"
            );
            assert_eq!(
                changed.contains(*name),
                delta & (1 << i) != 0,
                "{old:?} -> {new:?}, {name}"
            );
        }
    }

    #[test]
    fn every_three_function_graph_matches_demand_in_every_order() {
        for code in 0..1 << 12 {
            let rows = rows(code);
            let expected = solve(rows);
            for order in [
                [0, 1, 2],
                [0, 2, 1],
                [1, 0, 2],
                [1, 2, 0],
                [2, 0, 1],
                [2, 1, 0],
            ] {
                let mut graph = Constraints::default();
                let mut visited = 0u8;
                let mut reachable = 0u8;
                for i in order {
                    reachable |= 1 << i;
                    for _ in 0..3 {
                        for (j, row) in rows.iter().enumerate() {
                            if reachable & (1 << j) != 0 {
                                reachable |= row & 7;
                            }
                        }
                    }
                    let got = graph.discover(NAMES[i], |name| {
                        let j = NAMES.iter().position(|&n| n == name).unwrap();
                        assert_eq!(visited & (1 << j), 0);
                        visited |= 1 << j;
                        Some(decode(rows[j]))
                    });
                    assert_eq!(got, expected & (1 << i) != 0, "{rows:?} {order:?}");
                    assert_eq!(visited, reachable);
                }
            }
        }
    }

    #[test]
    fn every_three_function_graph_and_single_edit_matches_clean_propagation() {
        let mut graph = Constraints::default();
        let mut prior = [0; 3];
        for code in 0..1 << 12 {
            let rows = rows(code);
            replace(&mut graph, prior, rows);
            for i in 0..3 {
                for value in 0..16 {
                    let mut edit = rows;
                    edit[i] = value;
                    replace(&mut graph, rows, edit);
                    replace(&mut graph, edit, rows);
                }
            }
            prior = rows;
        }
    }

    #[test]
    fn repeated_dynamic_calls_only_contribute_one_edge() {
        let mut graph = Constraints::default();
        replace(&mut graph, [0; 3], [6, 1, 8]);
        assert!(
            graph
                .set(
                    "a",
                    Requirement {
                        concrete: false,
                        callees: vec!["c".into(), "b".into(), "c".into()],
                    }
                )
                .is_none()
        );
        // Delete the sole path out of the mutually recursive pair.
        replace(&mut graph, [6, 1, 8], [2, 1, 8]);
        replace(&mut graph, [2, 1, 8], [6, 1, 8]);
    }
}
