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
    dispatched: usize,
}

#[must_use = "dropping the ticket withdraws its request"]
pub struct Ticket<'a> {
    queue: &'a Requests,
    key: (Priority, Key),
}

impl Requests {
    /// Count dispatches matched to an active interest across all passes.
    pub fn dispatched(&self) -> usize {
        self.state.lock().unwrap().dispatched
    }

    pub fn request(&self, key: Key, priority: Priority) -> Ticket<'_> {
        self.add(key, priority);
        Ticket {
            queue: self,
            key: (priority, key),
        }
    }

    /// Register a root for the lifetime of this revision. Temporary
    /// subscribers should hold a ticket from [`Self::request`] instead.
    pub fn add(&self, key: Key, priority: Priority) {
        let key = (priority, key);
        let mut state = self.state.lock().unwrap();
        let subscribers = state.active.entry(key).or_default();
        *subscribers += 1;
        if *subscribers == 1 {
            state.generation += 1;
        }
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
        self.ordered_with(count, key, || || &work, publish)
    }

    /// As [`Self::ordered`], with one private worker per active lane. The
    /// worker itself never crosses a thread boundary.
    pub fn ordered_with<T: Send, E, Init, Worker>(
        self,
        count: usize,
        key: impl Fn(usize) -> Key,
        fork: impl FnMut() -> Init,
        publish: impl FnMut(usize, T) -> Result<(), E>,
    ) -> Result<(), E>
    where
        Init: FnOnce() -> Worker + Send,
        Worker: FnMut(usize) -> T,
    {
        match self.requests {
            None => super::ordered_with(count, self.threads, key, fork, publish),
            Some(requests) => requested(count, self.threads, requests, key, fork, publish),
        }
    }
}

fn requested<T: Send, E, Init, Worker>(
    count: usize,
    threads: usize,
    requests: &Requests,
    key: impl Fn(usize) -> Key,
    mut fork: impl FnMut() -> Init,
    mut publish: impl FnMut(usize, T) -> Result<(), E>,
) -> Result<(), E>
where
    Init: FnOnce() -> Worker + Send,
    Worker: FnMut(usize) -> T,
{
    // A queue can stay idle for the entire pass. Index the undispatched
    // suffix once, when a subscriber first needs it. Save the routing byte
    // alongside each link so the dispatcher never recomputes an identity.
    let mut jobs = HashMap::new();
    let mut links = vec![];
    let mut lanes = vec![];
    let mut first = count;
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
        let mut state = requests.state.lock().unwrap();
        if first == count && !state.active.is_empty() {
            // A key can be expensive or itself register interest. Do not
            // hold the ticket lock during lookup. Re-read the priorities
            // after indexing in case a client promoted or cancelled a job.
            drop(state);
            first = front;
            jobs.reserve(count - first);
            links.resize(count - first, count);
            lanes.resize(count - first, 0);
            for i in (first..count).rev() {
                let k = key(i);
                lanes[i - first] = super::owner(&k);
                // Associated items may share a key. Link them in source order.
                if let Some(next) = jobs.insert(k, i) {
                    links[i - first] = next;
                }
            }
            state = requests.state.lock().unwrap();
        }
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
                    *head = links[i - first];
                    if i >= front {
                        pulled.insert(i);
                        state.dispatched += 1;
                        return (i, lanes[i - first]);
                    }
                }
            }
            candidate = state
                .active
                .range(..(priority, k))
                .next_back()
                .map(|(k, _)| *k);
        }
        drop(state);
        let i = front;
        front += 1;
        let lane = if first != count {
            lanes[i - first]
        } else if budget > 1 && count > 1 {
            super::owner(&key(i))
        } else {
            0
        };
        (i, lane)
    });
    let mut waiting = BTreeMap::new();
    let mut next = 0;
    super::dispatch(
        roots,
        threads,
        |(_, lane)| *lane,
        || {
            let init = fork();
            move || {
                let mut work = init();
                move |(i, _)| (i, work(i))
            }
        },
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
        Schedule {
            threads: 1,
            requests: Some(&queue),
        }
        .ordered(
            64,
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
            let result = Schedule {
                threads,
                requests: Some(&queue),
            }
            .ordered(
                256,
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
            let mut longest = 0;
            Schedule {
                threads,
                requests: Some(&queue),
            }
            .ordered_with(
                512,
                |i| key(i / 2),
                || {
                    || {
                        let counter = std::rc::Rc::new(std::cell::Cell::new(0));
                        move |i| {
                            counter.set(counter.get() + 1);
                            (i, counter.get())
                        }
                    }
                },
                |i, (v, n)| {
                    longest = longest.max(n);
                    assert_eq!((i, v), (next, next));
                    next += 1;
                    Ok::<_, ()>(())
                },
            )
            .unwrap();
            assert_eq!(next, 512);
            assert!(longest >= 512 / threads);
        }
    }

    #[test]
    fn a_late_pull_only_indexes_work_still_waiting_for_dispatch() {
        for threads in [1, 4] {
            let queue = Requests::default();
            let reads = std::cell::RefCell::new([0; 128]);
            let started = Mutex::new(Vec::new());
            let mut published = Vec::new();
            Schedule {
                threads,
                requests: Some(&queue),
            }
            .ordered(
                128,
                |i| {
                    reads.borrow_mut()[i] += 1;
                    key(i)
                },
                |i| {
                    started.lock().unwrap().push(i);
                    i
                },
                |i, v| {
                    assert_eq!(i, v);
                    published.push(v);
                    if i == 7 {
                        // No ticket yet. Even the parallel route only looks
                        // up jobs in the bounded window ahead of us.
                        assert_eq!(reads.borrow()[127], 0);
                        queue.add(key(127), Priority::Blocking);
                    }
                    Ok::<_, ()>(())
                },
            )
            .unwrap();
            assert_eq!(queue.dispatched(), 1);
            assert_eq!(published, (0..128).collect::<Vec<_>>());
            assert!(reads.into_inner().iter().all(|&n| n <= 1));
            if threads == 1 {
                assert_eq!(started.into_inner().unwrap()[8], 127);
            }
        }
    }

    #[test]
    fn indexing_observes_cancellation_and_replacement_before_dispatch() {
        let queue = Requests::default();
        let original = std::cell::Cell::new(Some(queue.request(key(9), Priority::Blocking)));
        let order = Mutex::new(Vec::new());
        Schedule {
            threads: 1,
            requests: Some(&queue),
        }
        .ordered(
            10,
            |i| {
                if i == 5 {
                    // Simulate a client changing interest during lookup.
                    drop(original.take());
                    queue.add(key(7), Priority::Launch);
                }
                key(i)
            },
            |i| order.lock().unwrap().push(i),
            |_, ()| Ok::<_, ()>(()),
        )
        .unwrap();
        assert_eq!(queue.dispatched(), 1);
        assert_eq!(order.into_inner().unwrap(), [7, 0, 1, 2, 3, 4, 5, 6, 8, 9]);
    }

    #[test]
    fn idle_serial_queue_does_not_read_any_identities() {
        let queue = Requests::default();
        drop(queue.request(key(7), Priority::Edit));
        Schedule {
            threads: 1,
            requests: Some(&queue),
        }
        .ordered(
            128,
            |_| panic!("no subscriber and no routing"),
            |i| i,
            |i, v| {
                assert_eq!(i, v);
                Ok::<_, ()>(())
            },
        )
        .unwrap();
        assert_eq!(queue.dispatched(), 0);
    }
}
