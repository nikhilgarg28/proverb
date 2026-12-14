//! Stable admission order for named declarations. Only names produced in
//! this batch block a declaration. The kernel still checks every result.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
struct Name {
    remaining: usize,
    users: Vec<usize>,
}

/// Take the first unblocked item in source order. Keep the old tie break
/// for invalid inputs too: if there is a cycle, submit the first remaining
/// item and let admission diagnose it. Duplicate producers block a name
/// until the last one is submitted.
pub(super) fn ordered<T>(
    items: Vec<T>,
    name: impl Fn(&T) -> &str,
    uses: impl Fn(&T) -> BTreeSet<&str>,
) -> Vec<T> {
    let mut names = BTreeMap::<&str, Name>::new();
    for item in &items {
        names.entry(name(item)).or_default().remaining += 1;
    }
    let mut ready = BTreeSet::new();
    let mut blocked = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        let mut count = 0;
        for used in uses(item) {
            if let Some(entry) = names.get_mut(used) {
                entry.users.push(index);
                count += 1;
            }
        }
        blocked.push(Some(count));
        if count == 0 {
            ready.insert(index);
        }
    }

    let mut first = 0;
    let mut order = Vec::with_capacity(items.len());
    while order.len() < items.len() {
        let index = ready.pop_first().unwrap_or_else(|| {
            while blocked[first].is_none() {
                first += 1;
            }
            first
        });
        blocked[index] = None;
        order.push(index);
        let entry = names.get_mut(name(&items[index])).unwrap();
        entry.remaining -= 1;
        if entry.remaining == 0 {
            for &user in &entry.users {
                // An item used to break a cycle is already out.
                if let Some(count) = &mut blocked[user] {
                    *count -= 1;
                    if *count == 0 {
                        ready.insert(user);
                    }
                }
            }
        }
    }
    let mut items: Vec<_> = items.into_iter().map(Some).collect();
    order
        .into_iter()
        .map(|i| items[i].take().unwrap())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    #[test]
    fn every_four_node_graph_matches_first_ready_including_cycles() {
        let names = ["a", "b", "c", "d"];
        for edges in 0..=u16::MAX {
            let mut pending = vec![0usize, 1, 2, 3];
            let actual = ordered(
                pending.clone(),
                |&i| names[i],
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

    #[test]
    fn duplicate_names_and_external_uses() {
        let a = ("a", "b");
        let b = ("b", "external");
        let c = ("c", "b");
        let d = ("b", "e");
        let e = ("e", "external");
        assert_eq!(
            ordered(vec![a, b, c, d, e], |i| i.0, |i| BTreeSet::from([i.1])),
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
            |i| &i.0,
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
}
