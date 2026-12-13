//! Priority is a hint on a job that already exists. Never create another
//! copy of a job to service a pull. An interested consumer holds a ticket
//! until it no longer needs priority, including when it cancels.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Mutex;

type Key = [u8; 32];

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Priority {
    Edit,
    Launch,
    Blocking,
}

/// Interests for one immutable revision. A consumer can hold tickets
/// across stages. Jobs without a ticket make progress in source order.
#[derive(Default)]
pub struct Requests {
    state: Mutex<State>,
}

#[derive(Default)]
struct State {
    active: BTreeMap<(Priority, Key), usize>,
    generation: u64,
}

#[must_use = "dropping the ticket withdraws its request"]
pub struct Ticket<'a> {
    queue: &'a Requests,
    key: (Priority, Key),
}

impl Requests {
    pub fn request(&self, key: Key, priority: Priority) -> Ticket<'_> {
        let key = (priority, key);
        let mut state = self.state.lock().unwrap();
        let subscribers = state.active.entry(key).or_default();
        *subscribers += 1;
        if *subscribers == 1 {
            state.generation += 1;
        }
        Ticket { queue: self, key }
    }
}

impl Drop for Ticket<'_> {
    fn drop(&mut self) {
        let mut state = self.queue.state.lock().unwrap();
        let count = state.active.get_mut(&self.key).unwrap();
        *count -= 1;
        if *count == 0 {
            state.active.remove(&self.key);
            state.generation += 1;
        }
    }
}

/// A pass can share a revision's request priorities with other passes.
/// Without subscribers, no job index or extra reorder buffer is built.
#[derive(Clone, Copy)]
pub struct Schedule<'a> {
    pub threads: usize,
    pub requests: Option<&'a Requests>,
}

impl From<usize> for Schedule<'_> {
    fn from(threads: usize) -> Self {
        Self {
            threads,
            requests: None,
        }
    }
}

impl Schedule<'_> {
    /// As `ordered`, with a bounded number of jobs pulled out of order.
    /// Workers may offer provisional products to subscribers as they finish.
    /// Only the ordered reducer can commit diagnostics and final results.
    pub fn ordered<T: Send, E>(
        self,
        count: usize,
        key: impl Fn(usize) -> Key,
        work: impl Fn(usize) -> T + Sync,
        publish: impl FnMut(usize, T) -> Result<(), E>,
    ) -> Result<(), E> {
        match self.requests {
            None => super::ordered(count, self.threads, key, work, publish),
            Some(requests) => requested(count, self.threads, requests, key, work, publish),
        }
    }
}

fn requested<T: Send, E>(
    count: usize,
    threads: usize,
    requests: &Requests,
    key: impl Fn(usize) -> Key,
    work: impl Fn(usize) -> T + Sync,
    mut publish: impl FnMut(usize, T) -> Result<(), E>,
) -> Result<(), E> {
    // Multiple jobs can share an owner, for example associated items of
    // an implementation. Their source positions are still distinct.
    // Keep a chain of positions for each identity in a single array.
    // Most keys have just one job. The end of a chain is `count`.
    let mut jobs = HashMap::with_capacity(count);
    let mut links = vec![count; count];
    for i in (0..count).rev() {
        if let Some(next) = jobs.insert(key(i), i) {
            links[i] = next;
        }
    }
    let mut front = 0;
    let mut pulled = BTreeSet::new();
    // Keep the extra reorder buffer bounded even if the consumer asks
    // for every job in reverse order. One worker must also make progress.
    let budget = super::workers(threads);
    let mut generation = 0;
    let mut candidate = None;
    let roots = (0..count).map(|_| {
        while pulled.remove(&front) {
            front += 1;
        }
        let state = requests.state.lock().unwrap();
        if generation != state.generation {
            generation = state.generation;
            candidate = state.active.keys().next_back().copied();
        }
        while let Some((priority, k)) = candidate {
            // Reserve room for later, more urgent requests. In particular,
            // a speculative edit must never occupy the last blocking slot.
            if pulled.len() >= budget.saturating_mul(priority as usize + 1) {
                break;
            }
            if let Some(head) = jobs.get_mut(&k) {
                while *head < count {
                    let i = *head;
                    *head = links[i];
                    if i >= front {
                        pulled.insert(i);
                        return i;
                    }
                }
            }
            candidate = state
                .active
                .range(..(priority, k))
                .next_back()
                .map(|(k, _)| *k);
        }
        let i = front;
        front += 1;
        i
    });
    let mut waiting = BTreeMap::new();
    let mut next = 0;
    super::discover(
        roots,
        threads,
        |i| super::owner(&key(*i)),
        |i| (i, work(i)),
        |_, (i, result), _| {
            if i != next {
                waiting.insert(i, result);
                return Ok(());
            }
            publish(i, result)?;
            next += 1;
            while let Some(result) = waiting.remove(&next) {
                publish(next, result)?;
                next += 1;
            }
            Ok(())
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    fn key(i: usize) -> Key {
        let mut k = [0; 32];
        k[..8].copy_from_slice(&(i as u64).to_be_bytes());
        k
    }

    #[test]
    fn pulls_join_with_running_pass_and_cancel_independently() {
        let queue = Requests::default();
        let _edit = queue.request(key(60), Priority::Edit);
        let _launch = queue.request(key(50), Priority::Launch);
        let fast = queue.request(key(60), Priority::Blocking);
        let _other = queue.request(key(60), Priority::Blocking);
        drop(fast);
        let withdrawn = queue.request(key(61), Priority::Blocking);
        drop(withdrawn);
        let calls = Mutex::new(Vec::new());
        let mut ordered = vec![];
        requested(
            64,
            1,
            &queue,
            key,
            |i| {
                calls.lock().unwrap().push(i);
                i
            },
            |i, v| {
                assert_eq!(i, v);
                ordered.push(v);
                Ok::<_, ()>(())
            },
        )
        .unwrap();
        let mut calls = calls.into_inner().unwrap();
        assert_eq!(&calls[..3], &[60, 50, 0]);
        calls.sort();
        assert_eq!(calls, ordered);
        assert_eq!(ordered, (0..64).collect::<Vec<_>>());
    }

    #[test]
    fn promote_while_running_without_reordering_errors() {
        for threads in [1, 4] {
            let queue = Requests::default();
            let _background = queue.request(key(250), Priority::Edit);
            let calls = Mutex::new(Vec::new());
            let demand = Mutex::new(None);
            let result = requested(
                256,
                threads,
                &queue,
                key,
                |i| {
                    if i == 0 {
                        *demand.lock().unwrap() = Some(queue.request(key(251), Priority::Blocking));
                    }
                    calls.lock().unwrap().push(i);
                    i
                },
                |_, v| if v == 251 || v == 65 { Err(v) } else { Ok(()) },
            );
            assert_eq!(result, Err(65));
            let calls = calls.into_inner().unwrap();
            assert_eq!(calls.iter().filter(|i| **i == 251).count(), 1);
            assert!(calls.len() <= 66 + 7 * threads);
        }
    }

    #[test]
    fn many_requests_and_coincident_keys_do_not_starve_the_reducer() {
        let queue = Requests::default();
        let _tickets: Vec<_> = (0..256)
            .map(|i| queue.request(key(i), Priority::Blocking))
            .collect();
        for threads in [1, 2, 8] {
            let mut next = 0;
            requested(
                512,
                threads,
                &queue,
                |i| key(i / 2),
                |i| i,
                |i, v| {
                    assert_eq!((i, v), (next, next));
                    next += 1;
                    Ok::<_, ()>(())
                },
            )
            .unwrap();
            assert_eq!(next, 512);
        }
    }
}
