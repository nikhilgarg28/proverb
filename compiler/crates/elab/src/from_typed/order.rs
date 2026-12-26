//! Stable admission order for named declarations. Only names produced in
//! this batch block a declaration. The kernel still checks every result.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
struct Name {
    remaining: usize,
    users: Vec<usize>,
}

/// Items are indexed in priority order. A name becomes available when
/// its producers have been submitted (sorting) or when admission reports
/// it as defined or failed (proof search).
pub(super) struct AdmissionOrder {
    names: BTreeMap<String, Name>,
    ready: BTreeSet<usize>,
    blocked: Vec<Option<usize>>,
    fallback: usize,
    left: usize,
}

impl AdmissionOrder {
    pub(super) fn new<'a>(names: impl Iterator<Item = &'a str>, fallback: usize) -> Self {
        let mut producers = BTreeMap::<String, Name>::new();
        for name in names {
            producers.entry(name.to_owned()).or_default().remaining += 1;
        }
        Self {
            names: producers,
            ready: BTreeSet::new(),
            blocked: Vec::new(),
            fallback,
            left: 0,
        }
    }

    pub(super) fn push(&mut self, uses: BTreeSet<&str>) {
        let index = self.blocked.len();
        let mut count = 0;
        for used in uses {
            if let Some(entry) = self.names.get_mut(used) {
                entry.users.push(index);
                count += 1;
            }
        }
        self.left += 1;
        self.blocked.push(Some(count));
        if count == 0 {
            self.ready.insert(index);
        }
    }

    /// Keep the old cycle tie break for invalid inputs. Proof search
    /// starts with the first pending proof, then wraps if only already
    /// elaborated definitions remain. Admission diagnoses the cycle.
    pub(super) fn next(&mut self) -> Option<usize> {
        if self.left == 0 {
            return None;
        }
        self.left -= 1;
        let index = self.ready.pop_first().unwrap_or_else(|| {
            loop {
                if self.fallback == self.blocked.len() {
                    self.fallback = 0;
                }
                if self.blocked[self.fallback].is_some() {
                    break self.fallback;
                }
                self.fallback += 1;
            }
        });
        self.blocked[index] = None;
        Some(index)
    }

    pub(super) fn resolve(&mut self, name: &str) {
        // Generated equations need not be in this batch. An admission
        // failure can also be reported for a definition we already saw.
        let Some(entry) = self.names.remove(name) else {
            return;
        };
        for user in entry.users {
            // An item used to break a cycle is already out.
            if let Some(count) = &mut self.blocked[user] {
                *count -= 1;
                if *count == 0 {
                    self.ready.insert(user);
                }
            }
        }
    }
}

/// What is admitted at once: the names it admits and those it uses.
pub(super) struct Item<'a> {
    pub(super) names: Vec<&'a str>,
    pub(super) uses: BTreeSet<&'a str>,
}

impl<'a> Item<'a> {
    /// An item does not wait for its own names.
    pub fn new(names: impl IntoIterator<Item = &'a str>, mut uses: BTreeSet<&'a str>) -> Self {
        let names = Vec::from_iter(names);
        names.iter().for_each(|name| {
            uses.remove(name);
        });
        Item { names, uses }
    }
}

/// An item in admission order.
pub(super) struct Step {
    pub item: usize,
    /// How many steps come before every name of this batch the item uses
    /// is admitted. An item that breaks a cycle waits for its own turn.
    pub after: usize,
}

/// An order in which to admit `items`, each after those it uses, in rounds.
/// The items `searched` says have proofs to find: a round is all of these
/// that wait for none of its own, side by side, after the items that need no
/// search and wait for no more than they do. So there are no more rounds
/// than searched items in the longest chain of uses, however the source is
/// ordered. Within a round, and in a cycle, the order is
/// [`AdmissionOrder`]'s.
pub(super) fn steps(
    items: &[Item<'_>],
    fallback: usize,
    searched: impl Fn(usize) -> bool,
) -> Vec<Step> {
    let names = || items.iter().flat_map(|item| item.names.iter().copied());
    let mut order = AdmissionOrder::new(names(), fallback);
    for item in items {
        order.push(item.uses.clone());
    }
    // the first round in which each name is there to be used, once its item
    // has come
    let mut usable: BTreeMap<&str, usize> = BTreeMap::new();
    let mut rounds = Vec::with_capacity(items.len());
    while let Some(item) = order.next() {
        let Item { names, uses } = &items[item];
        let used = uses.iter().filter_map(|used| usable.get(used));
        let round = used.copied().max().unwrap_or(0);
        for name in names {
            usable
                .entry(name)
                .or_insert(round + usize::from(searched(item)));
            order.resolve(name);
        }
        rounds.push((round, searched(item), item));
    }
    // stable: what is used in a round by an item of the same round, neither
    // of them searched, still comes first
    rounds.sort_by_key(|&(round, searched, _)| (round, searched));
    // the step that admits each name, once it has come
    let mut admitted: BTreeMap<&str, Option<usize>> = names().map(|name| (name, None)).collect();
    let mut steps = Vec::with_capacity(items.len());
    for (turn, (_, _, item)) in rounds.into_iter().enumerate() {
        let Item { names, uses } = &items[item];
        let after = uses
            .iter()
            .filter_map(|used| admitted.get(used))
            .map(|step| step.map_or(turn, |step| step + 1))
            .max()
            .unwrap_or(0);
        for name in names {
            admitted.get_mut(name).unwrap().get_or_insert(turn);
        }
        steps.push(Step { item, after });
    }
    steps
}

/// Trait interfaces observe complete rounds in source order. If a cycle
/// stalls the pass, try all remaining declarations once in source order.
/// As in the source scan, a ready declaration retires its entire name.
pub(super) fn rounds<T: Copy>(
    items: &[T],
    name: impl Fn(&T) -> &str,
    uses: impl Fn(&T) -> BTreeSet<&str>,
) -> Vec<T> {
    let mut order = AdmissionOrder::new(items.iter().map(&name), 0);
    for item in items {
        order.push(uses(item));
    }
    let mut sorted = Vec::with_capacity(items.len());
    while !order.ready.is_empty() {
        let start = sorted.len();
        for i in std::mem::take(&mut order.ready) {
            let item = items[i];
            if order.names.contains_key(name(&item)) {
                sorted.push(item);
            }
        }
        for item in &sorted[start..] {
            order.resolve(name(item));
        }
    }
    if !order.names.is_empty() {
        sorted.extend(
            items
                .iter()
                .filter(|item| order.names.contains_key(name(item)))
                .copied(),
        );
    }
    sorted
}

/// Take the first unblocked item in source order. An item brings all its
/// names at once. Duplicate producers block a name until the last one is
/// submitted.
pub(super) fn ordered<T>(
    items: Vec<T>,
    names: impl Fn(&T) -> Vec<&str>,
    uses: impl Fn(&T) -> BTreeSet<&str>,
) -> Vec<T> {
    let mut order = AdmissionOrder::new(items.iter().flat_map(&names), 0);
    for item in &items {
        order.push(uses(item));
    }
    let mut sorted = Vec::with_capacity(items.len());
    let mut items: Vec<_> = items.into_iter().map(Some).collect();
    while let Some(index) = order.next() {
        let item = items[index].take().unwrap();
        for name in names(&item) {
            let entry = order.names.get_mut(name).unwrap();
            entry.remaining -= 1;
            if entry.remaining == 0 {
                order.resolve(name);
            }
        }
        sorted.push(item);
    }
    sorted
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    #[test]
    fn interface_rounds_match_source_scan_on_every_four_node_graph() {
        let names = ["a", "b", "c", "d"];
        for edges in 0..=u16::MAX {
            let mut pending = vec![0usize, 1, 2, 3];
            let uses = |i: usize, j: usize| edges & (1 << (4 * i + j)) != 0;
            let actual = rounds(
                &pending,
                |&i| names[i],
                |&i| (0..4).filter(|&j| uses(i, j)).map(|j| names[j]).collect(),
            );
            let mut expected = Vec::new();
            while !pending.is_empty() {
                let start = expected.len();
                expected.extend(
                    pending
                        .iter()
                        .copied()
                        .filter(|&i| pending.iter().all(|&j| !uses(i, j))),
                );
                if expected.len() == start {
                    expected.extend(pending);
                    break;
                }
                pending.retain(|i| !expected[start..].contains(i));
            }
            assert_eq!(actual, expected, "graph {edges:016b}");
        }
        let items = [("a", "b"), ("a", "base"), ("b", "a"), ("a", "external")];
        assert_eq!(
            rounds(&items, |i| i.0, |i| BTreeSet::from([i.1])),
            [items[1], items[3], items[2]]
        );
    }

    #[test]
    fn every_four_node_graph_matches_first_ready_including_cycles() {
        let names = ["a", "b", "c", "d"];
        for edges in 0..=u16::MAX {
            let mut pending = vec![0usize, 1, 2, 3];
            let actual = ordered(
                pending.clone(),
                |&i| vec![names[i]],
                |&i| {
                    (0..4)
                        .filter(|j| edges & (1 << (4 * i + j)) != 0)
                        .map(|j| names[j])
                        .collect()
                },
            );
            let mut expected = Vec::new();
            while !pending.is_empty() {
                let next = pending
                    .iter()
                    .position(|&i| pending.iter().all(|&j| edges & (1 << (4 * i + j)) == 0))
                    .unwrap_or(0);
                expected.push(pending.remove(next));
            }
            assert_eq!(actual, expected, "graph {edges:016b}");
        }
    }

    /// Every item a step's `after` lets start has all it uses admitted,
    /// and could not have started a step sooner. With no cycle, each comes
    /// after all it uses, and the searched items are taken in as few rounds
    /// as their longest chain.
    #[test]
    fn a_step_may_start_once_all_it_uses_is_admitted() {
        let names = ["a", "b", "c", "d"];
        for edges in 0..=u16::MAX {
            let uses = |i: usize, j: usize| i != j && edges & (1 << (4 * i + j)) != 0;
            let items: Vec<_> = (0..4)
                .map(|i| {
                    let used = (0..4).filter(|&j| uses(i, j));
                    Item::new([names[i]], used.map(|j| names[j]).collect())
                })
                .collect();
            // the most searched items on a chain of uses from each item,
            // itself included, or none if there is a cycle
            let chains = |searched: u8| {
                let mut chain = [0usize; 4];
                for _ in 0..4 {
                    chain = std::array::from_fn(|i| {
                        let used = (0..4).filter(|&j| uses(i, j)).map(|j| chain[j]);
                        used.max().unwrap_or(0) + usize::from(searched & (1 << i) != 0)
                    });
                }
                chain
            };
            let mut reach: [[bool; 4]; 4] =
                std::array::from_fn(|i| std::array::from_fn(|j| uses(i, j)));
            for k in 0..4 {
                for i in 0..4 {
                    for j in 0..4 {
                        reach[i][j] |= reach[i][k] && reach[k][j];
                    }
                }
            }
            let cyclic = (0..4).any(|i| reach[i][i]);
            // no item, and a choice of items that differs from graph to graph
            for searched in [0, (edges % 15 + 1) as u8] {
                let is_searched = |i: usize| searched & (1 << i) != 0;
                let steps = steps(&items, 0, is_searched);
                let turn = |i| steps.iter().position(|s| s.item == i).unwrap();
                for (at, step) in steps.iter().enumerate() {
                    let last = (0..4)
                        .filter(|&j| uses(step.item, j))
                        .map(|j| turn(j) + 1)
                        .max()
                        .unwrap_or(0);
                    // in a cycle, an item waits for its own turn at the latest
                    assert_eq!(step.after, last.min(at), "graph {edges:016b}");
                    assert!(cyclic || last <= at, "graph {edges:016b}");
                }
                if cyclic {
                    continue;
                }
                // take at each searched step all that can start by then
                let mut taken = [false; 4];
                let mut rounds = 0;
                for (at, step) in steps.iter().enumerate() {
                    if is_searched(step.item) && !taken[step.item] {
                        rounds += 1;
                        for s in steps.iter().filter(|s| s.after <= at) {
                            taken[s.item] = true;
                        }
                    }
                }
                let longest = chains(searched).into_iter().max().unwrap();
                assert_eq!(rounds, longest, "graph {edges:016b}, {searched:04b}");
            }
        }
    }

    /// A user of any of an item's names starts right after that item.
    #[test]
    fn an_item_admits_all_its_names_at_once() {
        let items = [
            Item::new(["user"], BTreeSet::from(["P.Arm", "lemma"])),
            Item::new(["lemma"], BTreeSet::new()),
            Item::new(["P", "P.Arm"], BTreeSet::from(["P", "P.Arm", "lemma"])),
            Item::new(["last"], BTreeSet::new()),
        ];
        let steps = |searched: fn(usize) -> bool| -> Vec<_> {
            let steps = steps(&items, 0, searched);
            steps.iter().map(|s| (s.item, s.after)).collect()
        };
        assert_eq!(steps(|_| false), [(1, 0), (2, 1), (0, 2), (3, 0)]);
        // what waits for no search comes before the lemma that needs one
        assert_eq!(steps(|i| i == 1), [(3, 0), (1, 0), (2, 2), (0, 3)]);
    }

    #[test]
    fn duplicate_names_and_external_uses() {
        let a = ("a", "b");
        let b = ("b", "external");
        let c = ("c", "b");
        let d = ("b", "e");
        let e = ("e", "external");
        assert_eq!(
            ordered(
                vec![a, b, c, d, e],
                |i| vec![i.0],
                |i| BTreeSet::from([i.1])
            ),
            [b, e, d, a, c]
        );
    }

    #[test]
    fn long_reverse_chain_visits_each_term_once() {
        let nodes: Vec<_> = (0..10_000)
            .map(|i| (i.to_string(), (i + 1).to_string()))
            .collect();
        let visited = Cell::new(0);
        let result = ordered(
            nodes,
            |i| vec![&i.0],
            |i| {
                visited.set(visited.get() + 1);
                BTreeSet::from([i.1.as_str()])
            },
        );
        assert_eq!(visited.get(), result.len());
        for (i, node) in result.iter().rev().enumerate() {
            assert_eq!(node.0, i.to_string());
        }
    }

    #[test]
    fn proof_search_publishes_generated_and_failed_names_once() {
        // ordinary a, b, c followed by pending p, q
        let mut order = AdmissionOrder::new(["a", "b", "c", "p", "q"].into_iter(), 3);
        order.push(BTreeSet::from(["b", "p"]));
        order.push(BTreeSet::from(["q"]));
        order.push(BTreeSet::from(["a"]));
        order.push(BTreeSet::new());
        order.push(BTreeSet::new());
        assert_eq!(order.next(), Some(3));
        order.resolve("p");
        order.resolve("p");
        order.resolve("unrelated");
        order.resolve("b");
        assert_eq!(order.next(), Some(0));
        order.resolve("a");
        assert_eq!(order.next(), Some(2));
        order.resolve("c");
        assert_eq!(order.next(), Some(4));
        order.resolve("q");
        assert_eq!(order.next(), Some(1));
        order.resolve("b");
        assert_eq!(order.next(), None);
    }

    #[test]
    fn cycle_tries_pending_proof_first_then_wraps_without_panicking() {
        let mut order = AdmissionOrder::new(["a", "b", "pending"].into_iter(), 2);
        order.push(BTreeSet::from(["b"]));
        order.push(BTreeSet::from(["a"]));
        order.push(BTreeSet::from(["a"]));
        for (index, name) in [(2, "pending"), (0, "a"), (1, "b")] {
            assert_eq!(order.next(), Some(index));
            order.resolve(name);
        }
        assert_eq!(order.next(), None);
    }
}
