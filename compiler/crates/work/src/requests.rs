//! Priority is a hint on a job that already exists. Never create another
//! copy of a job to service a pull. An interested consumer holds a ticket
//! until it no longer needs priority, including when it cancels.
use super::Pending;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::sync::Mutex;

type Key = [u8; 32];
type Locate<'a> = &'a dyn Fn(&Key, usize) -> Option<usize>;

/// Pending positions for a fixed pass. Keep one machine word in the
/// main index. Only a repeated bucket needs a side list.
#[derive(Default)]
pub struct Positions<S> {
    first: HashMap<u64, usize, S>,
    siblings: HashMap<usize, Vec<usize>>,
}

impl<S: std::hash::BuildHasher> Positions<S> {
    // Only a hint. The dispatcher compares the full identity before
    // running a job, including when two declarations share this prefix.
    fn bucket(key: &Key) -> u64 {
        u64::from_le_bytes(key[..8].try_into().unwrap())
    }

    pub fn reserve(&mut self, count: usize) {
        self.first.reserve(count);
    }

    #[inline]
    pub fn insert(&mut self, key: Key, i: usize) {
        use std::collections::hash_map::Entry;
        match self.first.entry(Self::bucket(&key)) {
            Entry::Vacant(e) => {
                e.insert(i);
            }
            Entry::Occupied(e) => Self::add(&mut self.siblings, *e.get(), i),
        }
    }

    #[cold]
    fn add(siblings: &mut HashMap<usize, Vec<usize>>, first: usize, i: usize) {
        siblings.entry(first).or_default().push(i);
    }

    pub fn get(&self, key: &Key, offset: usize) -> Option<usize> {
        if offset == 0 {
            return self.first.get(&Self::bucket(key)).copied();
        }
        if self.siblings.is_empty() {
            return None;
        }
        self.siblings
            .get(self.first.get(&Self::bucket(key))?)?
            .get(offset - 1)
            .copied()
    }
}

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

impl State {
    fn below(&self, interest: (Priority, Key)) -> Option<(Priority, Key)> {
        self.active.range(..interest).next_back().map(|(k, _)| *k)
    }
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

    /// For a fixed pass, locate(key, n) returns the nth pending job for a
    /// declaration in publication order, starting at zero. None ends that
    /// list. A stale position can only lose the priority hint. Without an
    /// index, use the same queue as [`Self::ordered`].
    pub fn ordered_indexed<T: Send, E>(
        self,
        count: usize,
        key: impl Fn(usize) -> Key,
        locate: Option<Locate<'_>>,
        work: impl Fn(usize) -> T + Sync,
        publish: impl FnMut(usize, T) -> Result<(), E>,
    ) -> Result<(), E> {
        self.ordered_with_index(count, key, locate, || || &work, publish)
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
        self.ordered_with_index(count, key, None, fork, publish)
    }

    /// Like [`Self::ordered_with`] with the reverse lookup contract of
    /// [`Self::ordered_indexed`]. Only the dispatcher consults the index.
    pub fn ordered_with_index<T: Send, E, Init, Worker>(
        self,
        count: usize,
        key: impl Fn(usize) -> Key,
        locate: Option<Locate<'_>>,
        fork: impl FnMut() -> Init,
        publish: impl FnMut(usize, T) -> Result<(), E>,
    ) -> Result<(), E>
    where
        Init: FnOnce() -> Worker + Send,
        Worker: FnMut(usize) -> T,
    {
        self.ordered_with_replay(count, key, locate, |_| None, fork, publish)
    }

    /// Probe a cheap, resident result on the dispatcher after priority
    /// selection. Hits occupy the same bounded publication slots as worker
    /// results. The probe must never wait for a worker or perform I/O.
    pub fn ordered_with_replay<T: Send, E, Init, Worker>(
        self,
        count: usize,
        key: impl Fn(usize) -> Key,
        locate: Option<Locate<'_>>,
        mut replay: impl FnMut(usize) -> Option<T>,
        fork: impl FnMut() -> Init,
        mut publish: impl FnMut(usize, T) -> Result<(), E>,
    ) -> Result<(), E>
    where
        Init: FnOnce() -> Worker + Send,
        Worker: FnMut(usize) -> T,
    {
        match self.requests {
            None => {
                let mut indices = 0..count;
                super::drain(
                    count,
                    self.threads,
                    super::AHEAD,
                    |_: &mut Pending<()>| indices.next().unwrap(),
                    |i| super::owner(&key(*i)),
                    |i| replay(*i),
                    fork,
                    |i, t, _| publish(i, t),
                )
            }
            Some(requests) => requested(
                count,
                self.threads,
                requests,
                |picker, _: &mut Pending<()>| {
                    let (i, lane) = match locate {
                        Some(at) => picker.indexed(count, &key, at),
                        None => picker.next(count, &key),
                    };
                    (i, lane, i)
                },
                |i| replay(*i),
                fork,
                |i, t, _| publish(i, t),
            ),
        }
    }

    /// As `discover`, including priorities on instances added while
    /// publishing earlier results. A declaration can own multiple jobs.
    pub fn discover<J: Send, T: Send, E>(
        self,
        roots: impl ExactSizeIterator<Item = J>,
        route: impl Fn(&J) -> u8,
        key: impl Fn(&J) -> Key,
        work: impl Fn(J) -> T + Sync,
        publish: impl FnMut(usize, T, &mut Pending<J>) -> Result<(), E>,
    ) -> Result<(), E> {
        self.discover_with_replay(roots, route, key, |_| None, work, publish)
    }

    /// Probe after priority selection, before queueing work. Replayed
    /// results publish in the same bounded window and can discover jobs.
    pub fn discover_with_replay<J: Send, T: Send, E>(
        self,
        roots: impl ExactSizeIterator<Item = J>,
        route: impl Fn(&J) -> u8,
        key: impl Fn(&J) -> Key,
        replay: impl FnMut(&J) -> Option<T>,
        work: impl Fn(J) -> T + Sync,
        publish: impl FnMut(usize, T, &mut Pending<J>) -> Result<(), E>,
    ) -> Result<(), E> {
        let Some(requests) = self.requests else {
            return super::dispatch(roots, self.threads, route, replay, || || &work, publish);
        };
        let mut jobs: VecDeque<_> = roots.map(Some).collect();
        requested(
            jobs.len(),
            self.threads,
            requests,
            |picker, pending| {
                // Drop the dispatched prefix. Only pulled jobs leave holes.
                jobs.extend(pending.added.drain(..).map(Some));
                let base = pending.total - jobs.len();
                let (i, lane) =
                    picker.next(pending.total, |i| key(jobs[i - base].as_ref().unwrap()));
                let job = jobs[i - base].take().unwrap();
                while matches!(jobs.front(), Some(None)) {
                    jobs.pop_front();
                }
                (i, lane, job)
            },
            replay,
            || || &work,
            publish,
        )
    }
}

struct Picker<'a> {
    requests: &'a Requests,
    budget: usize,
    // Small request sets keep one forward cursor per identity over a
    // shared deque of keys. A cursor only passes a matching job on
    // dispatch, so canceled and renewed tickets cannot pull it twice.
    probes: Vec<(Key, usize)>,
    exhausted: Option<(u64, usize)>,
    scanned: VecDeque<Key>,
    jobs: HashMap<Key, (usize, usize)>,
    // The general index can grow on every publication. Keep its
    // intersection with active interests across discovery batches.
    ready: BTreeSet<(Priority, Key)>,
    // Scratch space for keys that became nonempty outside the lock.
    activated: Vec<Key>,
    links: Vec<usize>,
    lanes: Vec<u8>,
    first: Option<usize>,
    front: usize,
    pulled: BTreeSet<usize>,
    generation: u64,
    candidate: Option<(Priority, Key)>,
    offset: usize,
}

impl Picker<'_> {
    fn limit(&self, priority: Priority) -> usize {
        self.budget.saturating_mul(priority as usize + 1)
    }

    // None promotes all pending jobs to the general index. Never call
    // the identity provider under the lock: it can change subscriptions.
    fn probe(&mut self, count: usize, key: &impl Fn(usize) -> Key) -> Option<(usize, u8)> {
        let mut state = self.requests.state.lock().unwrap();
        // Bound the number of linear probes over the pass, including
        // replaced subscriptions. Promote once for a larger working set.
        const PROBES: usize = 4;
        if state.active.len() > PROBES {
            return None;
        }
        if self.exhausted == Some((state.generation, count)) {
            drop(state);
            return Some(self.take_front(count, key));
        }
        let mut next = state.active.keys().next_back().copied();
        while let Some((priority, k)) = next {
            if self.pulled.len() >= self.limit(priority) {
                drop(state);
                return Some(self.take_front(count, key));
            }
            let slot = self
                .probes
                .iter()
                .position(|(id, _)| *id == k)
                .unwrap_or(self.probes.len());
            if slot == PROBES {
                return None;
            }
            if slot == self.probes.len() {
                self.probes.push((k, self.front));
            }
            let start = self.probes[slot].1.max(self.front);
            if start < count {
                let generation = state.generation;
                drop(state);
                let hit = (start..count).find(|&i| {
                    let index = i - self.front;
                    if index == self.scanned.len() {
                        self.scanned.push_back(key(i));
                    }
                    self.scanned[index] == k
                });
                state = self.requests.state.lock().unwrap();
                if generation != state.generation {
                    // A callback changed priorities. Index the prefix
                    // too, including any hit that wasn't dispatched.
                    return None;
                }
                if let Some(i) = hit {
                    self.probes[slot].1 = i + 1;
                    self.pulled.insert(i);
                    state.dispatched += 1;
                    return Some((i, super::owner(&k)));
                }
                self.probes[slot].1 = count;
            }
            next = state.below((priority, k));
        }
        self.exhausted = Some((state.generation, count));
        drop(state);
        Some(self.take_front(count, key))
    }

    // No scan, including on a miss. Advance the priority cursor once
    // per interest while subscriptions are stable. As in probe(), both
    // callbacks may change priorities and must run outside the lock.
    fn indexed(
        &mut self,
        count: usize,
        key: &impl Fn(usize) -> Key,
        locate: Locate<'_>,
    ) -> (usize, u8) {
        while self.pulled.remove(&self.front) {
            self.front += 1;
        }
        let mut state = self.requests.state.lock().unwrap();
        loop {
            if self.generation != state.generation {
                self.generation = state.generation;
                self.candidate = state.active.keys().next_back().copied();
                self.offset = 0;
            }
            let Some((priority, k)) = self.candidate else {
                break;
            };
            if self.pulled.len() >= self.limit(priority) {
                break;
            }
            drop(state);
            let mut hit = None;
            // Resume after the last dispatched sibling. On cancellation
            // or renewal the generation changes and we revalidate from
            // the beginning, skipping jobs which already left the queue.
            while self.offset < count {
                let Some(i) = locate(&k, self.offset) else {
                    break;
                };
                self.offset += 1;
                if (self.front..count).contains(&i) && !self.pulled.contains(&i) && key(i) == k {
                    hit = Some(i);
                    break;
                }
            }
            state = self.requests.state.lock().unwrap();
            if self.generation != state.generation {
                continue;
            }
            if let Some(i) = hit {
                self.pulled.insert(i);
                state.dispatched += 1;
                return (i, super::owner(&k));
            }
            self.candidate = state.below((priority, k));
            self.offset = 0;
        }
        drop(state);
        self.take_front(count, key)
    }

    // Only discovery extends an existing index. Reclaim a consumed
    // prefix once it pays for walking the remaining chains. Keep job
    // numbers absolute: pulled holes and publication slots do not move.
    fn reclaim(&mut self, first: usize, count: usize) -> usize {
        let consumed = self.front - first;
        let remaining = self.links.len() - consumed;
        if consumed == 0 || consumed < remaining {
            return first;
        }
        if remaining == 0 {
            self.jobs.clear();
            self.ready.clear();
        } else {
            self.jobs.retain(|_, (head, _)| {
                while *head < self.front {
                    *head = self.links[*head - first];
                }
                *head != usize::MAX
            });
            self.ready.retain(|(_, k)| self.jobs.contains_key(k));
        }
        self.links.drain(..consumed);
        self.lanes.drain(..consumed);
        // HashMap::retain scans capacity, even after a wide batch has
        // drained. Bound the cost of the next sweep by this window.
        let window = count - self.front;
        if self.jobs.capacity() > window.saturating_mul(4) {
            self.jobs.shrink_to(window);
        }
        self.front
    }

    fn next(&mut self, count: usize, key: impl Fn(usize) -> Key) -> (usize, u8) {
        while self.pulled.remove(&self.front) {
            self.front += 1;
            self.scanned.pop_front();
        }
        if self.first.is_none()
            && let Some(job) = self.probe(count, &key)
        {
            return job;
        }
        let mut state = self.requests.state.lock().unwrap();
        // With several requests, index once and extend on discovery.
        // A key lookup may itself register or withdraw an interest.
        let start = self
            .first
            .map_or(self.front, |first| first + self.links.len());
        let extend = start < count && (self.first.is_some() || !state.active.is_empty());
        // A small batch only needs to check its own new keys. Rebuild
        // from subscriptions when that costs less or tickets change.
        let incremental = extend
            && self.first.is_some()
            && self.generation == state.generation
            && count - start < state.active.len();
        if extend {
            drop(state);
            let first = self.first.map_or(start, |first| self.reclaim(first, count));
            self.first = Some(first);
            self.jobs.reserve(count - start);
            self.links.resize(count - first, usize::MAX);
            let mut scanned = std::mem::take(&mut self.scanned);
            let cached = start + scanned.len();
            for i in start..count {
                let k = scanned.pop_front().unwrap_or_else(|| key(i));
                self.lanes.push(super::owner(&k));
                if i < cached && self.pulled.contains(&i) {
                    continue;
                }
                let (head, tail) = self.jobs.entry(k).or_insert((usize::MAX, usize::MAX));
                if *head == usize::MAX {
                    *head = i;
                    if incremental {
                        self.activated.push(k);
                    }
                } else {
                    self.links[*tail - first] = i;
                }
                *tail = i;
            }
            state = self.requests.state.lock().unwrap();
        }
        if self.generation != state.generation || (extend && !incremental) {
            self.generation = state.generation;
            self.activated.clear();
            self.ready.clear();
            self.ready
                .extend(state.active.keys().copied().filter(|(_, k)| {
                    self.jobs
                        .get(k)
                        .is_some_and(|&(head, _)| head != usize::MAX)
                }));
        } else {
            for k in self.activated.drain(..) {
                for priority in [Priority::Blocking, Priority::Launch, Priority::Edit] {
                    if state.active.contains_key(&(priority, k)) {
                        self.ready.insert((priority, k));
                        break;
                    }
                }
            }
        }
        while let Some(&(priority, k)) = self.ready.last() {
            // Reserve room for later, more urgent requests. In particular,
            // a speculative edit must never occupy the last blocking slot.
            if self.pulled.len() >= self.limit(priority) {
                break;
            }
            if let Some((head, _)) = self.jobs.get_mut(&k) {
                let first = self.first.unwrap();
                while *head != usize::MAX {
                    let i = *head;
                    *head = self.links[i - first];
                    if i >= self.front {
                        self.pulled.insert(i);
                        state.dispatched += 1;
                        return (i, self.lanes[i - first]);
                    }
                }
            }
            self.ready.pop_last();
        }
        drop(state);
        self.take_front(count, key)
    }

    fn take_front(&mut self, count: usize, key: impl Fn(usize) -> Key) -> (usize, u8) {
        let i = self.front;
        self.front += 1;
        let lane = if let Some(first) = self.first {
            self.lanes[i - first]
        } else if let Some(k) = self.scanned.pop_front() {
            super::owner(&k)
        } else if self.budget > 1 && count > 1 {
            super::owner(&key(i))
        } else {
            0
        };
        (i, lane)
    }
}

fn requested<J, Job: Send, T: Send, E, Init, Worker>(
    count: usize,
    threads: usize,
    requests: &Requests,
    mut take: impl FnMut(&mut Picker<'_>, &mut Pending<J>) -> (usize, u8, Job),
    mut replay: impl FnMut(&Job) -> Option<T>,
    mut fork: impl FnMut() -> Init,
    mut publish: impl FnMut(usize, T, &mut Pending<J>) -> Result<(), E>,
) -> Result<(), E>
where
    Init: FnOnce() -> Worker + Send,
    Worker: FnMut(Job) -> T,
{
    let mut picker = Picker {
        requests,
        budget: super::workers(threads),
        probes: vec![],
        exhausted: None,
        scanned: VecDeque::new(),
        jobs: HashMap::new(),
        ready: BTreeSet::new(),
        activated: vec![],
        links: vec![],
        lanes: vec![],
        first: None,
        front: 0,
        pulled: BTreeSet::new(),
        generation: 0,
        candidate: None,
        offset: 0,
    };

    let mut waiting = BTreeMap::new();
    let mut next = 0;
    super::drain(
        count,
        threads,
        super::AHEAD_REQUESTED,
        |pending| take(&mut picker, pending),
        |(_, lane, _)| *lane,
        |(i, _, job)| replay(job).map(|result| (*i, result)),
        || {
            let init = fork();
            move || {
                let mut work = init();
                move |(i, _, job)| (i, work(job))
            }
        },
        |_, (i, result), pending| {
            if i != next {
                waiting.insert(i, result);
                return Ok(());
            }
            publish(i, result, pending)?;
            next += 1;
            while let Some(result) = waiting.remove(&next) {
                publish(next, result, pending)?;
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
    fn growing_index_tracks_the_pending_window_and_preserves_pulled_siblings() {
        let requests = Requests::default();
        // More than four tickets select the general index. The first two
        // matches leave holes beyond the first reclamation boundary.
        for id in 1..=8 {
            requests.add(key(id), Priority::Blocking);
        }
        let identity = |i: usize| {
            if i % 31 == 29 || i % 31 == 30 {
                key(1)
            } else {
                key(i + 9)
            }
        };
        let mut seen = vec![false; 10_000];
        let mut order = vec![];
        let mut published = 0;
        requested(
            31,
            1,
            &requests,
            |picker, pending: &mut Pending<()>| {
                let (i, lane) = picker.next(pending.total, identity);
                assert!(picker.links.len() <= 62);
                assert!(picker.lanes.len() <= 62);
                assert!(picker.jobs.len() <= 62);
                assert!(!std::mem::replace(&mut seen[i], true));
                order.push(i);
                (i, lane, i)
            },
            |_| None,
            || || |i| i,
            |i, result, pending| {
                assert_eq!(i, published);
                assert_eq!(i, result);
                published += 1;
                if i + 31 < 10_000 {
                    pending.push(());
                }
                Ok::<_, ()>(())
            },
        )
        .unwrap();
        assert_eq!(published, 10_000);
        assert_eq!(&order[..3], &[29, 30, 0]);
        assert_eq!(requests.dispatched(), 2 * (10_000 / 31));
    }

    #[test]
    fn replay_respects_priority_and_order_across_full_windows() {
        for threads in [1, 2, 4] {
            for prioritized in [false, true] {
                let queue = Requests::default();
                let _ticket = queue.request(key(96), Priority::Launch);
                let mut probes = vec![];
                let mut results = vec![];
                let calls = Mutex::new(vec![]);
                Schedule {
                    threads,
                    requests: prioritized.then_some(&queue),
                }
                .ordered_with_replay(
                    97,
                    key,
                    None,
                    |i| {
                        probes.push(i);
                        (!matches!(i, 17 | 18 | 54)).then_some(i)
                    },
                    || {
                        || {
                            |i| {
                                calls.lock().unwrap().push(i);
                                i
                            }
                        }
                    },
                    |i, result| {
                        assert_eq!(results.len(), i);
                        results.push(result);
                        Ok::<_, ()>(())
                    },
                )
                .unwrap();
                assert_eq!(probes[0], if prioritized { 96 } else { 0 });
                probes.sort_unstable();
                assert_eq!(probes, (0..97).collect::<Vec<_>>());
                assert_eq!(results, probes);
                let mut calls = calls.into_inner().unwrap();
                calls.sort_unstable();
                assert_eq!(calls, [17, 18, 54]);
            }
        }
    }

    #[test]
    fn replay_only_pass_stops_at_first_error_without_waiting_for_workers() {
        for threads in [1, 2] {
            let mut probes = 0;
            let mut published = vec![];
            let result = Schedule {
                threads,
                requests: None,
            }
            .ordered_with_replay(
                10_000,
                key,
                None,
                |i| {
                    probes += 1;
                    Some(i)
                },
                || || -> fn(usize) -> usize { panic!("worker initialized on a hit") },
                |_, result| {
                    published.push(result);
                    if result == 1 { Err(result) } else { Ok(()) }
                },
            );
            assert_eq!(result, Err(1));
            assert_eq!(published, [0, 1]);
            assert!(probes <= crate::AHEAD * threads);
        }
    }

    #[test]
    fn reverse_lookup_skips_distant_jobs_and_revalidates_tickets() {
        let queue = Requests::default();
        use std::cell::RefCell;
        let first = RefCell::new(Some(queue.request(key(9000), Priority::Launch)));
        let observed = Mutex::new(vec![]);
        let mut published = 0;
        let probes = RefCell::new(vec![]);
        let reads = RefCell::new(vec![]);
        let result = Schedule {
            threads: 1,
            requests: Some(&queue),
        }
        .ordered_indexed(
            10_000,
            |i| {
                reads.borrow_mut().push(i);
                key(i)
            },
            Some(&|k, offset| {
                if offset != 0 {
                    return None;
                }
                let i = u64::from_be_bytes(k[..8].try_into().unwrap()) as usize;
                probes.borrow_mut().push(i);
                if i == 9000 {
                    first.take();
                    queue.add(key(9999), Priority::Blocking);
                    queue.add(key(9998), Priority::Blocking);
                    queue.add(key(10_000), Priority::Blocking);
                    queue.add(key(10_001), Priority::Blocking);
                    queue.add(key(9999), Priority::Edit);
                }
                match i {
                    10_001 => None,
                    9998 => Some(8), // stale mapping
                    _ => Some(i),
                }
            }),
            |i| {
                observed.lock().unwrap().push(i);
                if i == 0 {
                    queue.add(key(7777), Priority::Blocking);
                }
                i
            },
            |i, value| {
                assert_eq!((i, value), (published, published));
                published += 1;
                Ok::<_, ()>(())
            },
        );
        result.unwrap();
        assert_eq!(published, 10_000);
        assert_eq!(queue.dispatched(), 2);
        assert_eq!(&observed.into_inner().unwrap()[..4], [9999, 0, 7777, 1]);
        assert_eq!(probes.borrow().iter().filter(|&&i| i == 10_001).count(), 2);
        assert_eq!(*reads.borrow(), [9000, 9999, 8, 8, 7777]);
    }

    #[test]
    fn a_matching_bucket_cannot_promote_another_declaration() {
        let queue = Requests::default();
        let wanted = key(2);
        let mut other = wanted;
        other[31] ^= 1;
        let jobs = [key(0), other, wanted];
        let mut positions = Positions::<std::hash::RandomState>::default();
        for (i, k) in jobs.iter().enumerate() {
            positions.insert(*k, i);
        }
        queue.add(wanted, Priority::Blocking);
        let observed = Mutex::new(vec![]);
        let result: Result<(), ()> = Schedule {
            threads: 1,
            requests: Some(&queue),
        }
        .ordered_indexed(
            jobs.len(),
            |i| jobs[i],
            Some(&|k, n| positions.get(k, n)),
            |i| observed.lock().unwrap().push(i),
            |_, _| Ok(()),
        );
        result.unwrap();
        assert_eq!(observed.into_inner().unwrap(), [2, 0, 1]);
        assert_eq!(queue.dispatched(), 1);
    }

    #[test]
    fn indexed_siblings_skip_unrelated_jobs_and_survive_renewal() {
        use std::cell::{Cell, RefCell};
        let queue = Requests::default();
        let wanted = key(9999);
        let ticket = RefCell::new(Some(queue.request(wanted, Priority::Blocking)));
        let mut group = Positions::<std::hash::RandomState>::default();
        for i in 0..10_000 {
            group.insert(if i >= 9997 { wanted } else { key(i) }, i);
        }
        let reads = Cell::new(0);
        let observed = Mutex::new(Vec::new());
        let mut published = 0;
        let result: Result<(), ()> = Schedule {
            threads: 1,
            requests: Some(&queue),
        }
        .ordered_indexed(
            10_000,
            |i| {
                reads.set(reads.get() + 1);
                if i >= 9997 { wanted } else { key(i) }
            },
            Some(&|k, n| {
                assert_eq!(*k, wanted);
                if n == 1 && ticket.take().is_some() {
                    queue.add(wanted, Priority::Launch);
                }
                group.get(k, n)
            }),
            |i| observed.lock().unwrap().push(i),
            |i, _| {
                assert_eq!(i, published);
                published += 1;
                Ok(())
            },
        );
        result.unwrap();
        assert_eq!(published, 10_000);
        assert_eq!(queue.dispatched(), 3);
        assert_eq!(reads.get(), 4);
        assert_eq!(&observed.into_inner().unwrap()[..4], [9997, 9998, 0, 1]);
    }

    #[test]
    fn replayed_roots_discover_both_hits_and_misses() {
        for threads in [1, 4] {
            let queue = Requests::default();
            let _child = queue.request(key(65), Priority::Blocking);
            for requests in [None, Some(&queue)] {
                let mut probes = vec![];
                let mut published = vec![];
                Schedule { threads, requests }
                    .discover_with_replay(
                        0..64,
                        |_| 0,
                        |&i| key(i),
                        |&i| {
                            probes.push(i);
                            (i != 64).then_some(i)
                        },
                        |i| {
                            assert_eq!(i, 64);
                            i
                        },
                        |i, result, pending| {
                            assert_eq!(i, result);
                            published.push(i);
                            if i == 0 {
                                pending.push(64);
                                pending.push(65);
                            }
                            Ok::<_, ()>(())
                        },
                    )
                    .unwrap();
                assert_eq!(published, (0..66).collect::<Vec<_>>());
                if requests.is_some() {
                    assert!(
                        probes.iter().position(|i| *i == 65) < probes.iter().position(|i| *i == 64)
                    );
                }
                probes.sort_unstable();
                assert_eq!(probes, published);
            }
        }
    }

    #[test]
    fn pulls_include_discovered_children_and_keep_original_slots() {
        for threads in [1, 4] {
            let queue = Requests::default();
            let _root = queue.request(key(37), Priority::Launch);
            let _children = queue.request(key(70), Priority::Blocking);
            let calls = Mutex::new(Vec::new());
            let mut ordered = vec![];
            let reads = std::cell::RefCell::new([0; 72]);
            Schedule {
                threads,
                requests: Some(&queue),
            }
            .discover(
                0..64,
                |_| panic!("subscribed work uses declaration lanes"),
                |&i| {
                    reads.borrow_mut()[i] += 1;
                    key(i.min(70))
                },
                |i| {
                    calls.lock().unwrap().push(i);
                    i
                },
                |i, result, pending| {
                    assert_eq!(i, result);
                    ordered.push(i);
                    if i == 0 {
                        for j in 64..=70 {
                            assert_eq!(pending.push(j), j);
                        }
                    }
                    if i == 1 {
                        // Append a second job with the same key after the
                        // previous chain was exhausted on the serial path.
                        assert_eq!(pending.push(71), 71);
                    }
                    Ok::<_, ()>(())
                },
            )
            .unwrap();
            assert_eq!(ordered, (0..72).collect::<Vec<_>>());
            let calls = calls.into_inner().unwrap();
            if threads == 1 {
                assert_eq!(&calls[..5], &[37, 0, 70, 1, 71]);
            }
            assert_eq!(queue.dispatched(), 3);
            assert_eq!(reads.into_inner(), [1; 72]);
        }
    }

    #[test]
    fn discovered_failures_follow_publication_order() {
        for threads in [1, 4] {
            let queue = Requests::default();
            let _child = queue.request(key(65), Priority::Blocking);
            let mut published = vec![];
            let result = Schedule {
                threads,
                requests: Some(&queue),
            }
            .discover(
                0..1,
                |_| 0,
                |&i| key(i),
                |i| i,
                |i, result, pending| {
                    if i == 0 {
                        for j in 1..=65 {
                            assert_eq!(pending.push(j), j);
                        }
                    }
                    published.push(result);
                    if result == 42 || result == 65 {
                        return Err(result);
                    }
                    Ok(())
                },
            );
            assert_eq!(result, Err(42));
            assert_eq!(published, (0..=42).collect::<Vec<_>>());
            assert_eq!(queue.dispatched(), 1);
        }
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
    fn dispatch_a_nearby_pull_without_reading_the_rest_of_the_pass() {
        let queue = Requests::default();
        let ticket = Mutex::new(Some(queue.request(key(3), Priority::Blocking)));
        let reads = std::sync::atomic::AtomicUsize::new(0);
        let order = Mutex::new(Vec::new());
        Schedule {
            threads: 1,
            requests: Some(&queue),
        }
        .ordered(
            1000,
            |i| {
                reads.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                key(i)
            },
            |i| {
                order.lock().unwrap().push(i);
                if i == 3 {
                    assert_eq!(reads.load(std::sync::atomic::Ordering::Relaxed), 4);
                    drop(ticket.lock().unwrap().take());
                }
            },
            |i, ()| {
                if i == 500 {
                    assert_eq!(reads.load(std::sync::atomic::Ordering::Relaxed), 4);
                    queue.add(key(505), Priority::Blocking);
                }
                Ok::<_, ()>(())
            },
        )
        .unwrap();
        let order = order.into_inner().unwrap();
        assert_eq!(&order[..5], &[3, 0, 1, 2, 4]);
        assert_eq!(order[501], 505);
        assert_eq!(queue.dispatched(), 2);
    }

    #[test]
    fn dispatch_the_leader_before_indexing_lower_priority_jobs() {
        for leader in [3, 999, 1000] {
            let queue = Requests::default();
            queue.add(key(1), Priority::Launch);
            queue.add(key(leader), Priority::Blocking);
            let reads = std::sync::atomic::AtomicUsize::new(0);
            let order = Mutex::new(Vec::new());
            Schedule {
                threads: 1,
                requests: Some(&queue),
            }
            .ordered(
                1000,
                |i| {
                    reads.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    key(i)
                },
                |i| {
                    let mut order = order.lock().unwrap();
                    if order.is_empty() {
                        assert_eq!(
                            reads.load(std::sync::atomic::Ordering::Relaxed),
                            (leader + 1).min(1000)
                        );
                    }
                    order.push(i);
                },
                |_, ()| Ok::<_, ()>(()),
            )
            .unwrap();
            let order = order.into_inner().unwrap();
            if leader < 1000 {
                assert_eq!(&order[..3], &[leader, 1, 0]);
            } else {
                assert_eq!(&order[..2], &[1, 0]);
            }
            assert_eq!(reads.into_inner(), 1000);
        }
    }

    #[test]
    fn discovery_reactivates_exhausted_keys_and_rechecks_changed_priorities() {
        let requests = Requests::default();
        for k in 100..164 {
            requests.add(key(k), Priority::Blocking);
        }
        let _launch = requests.request(key(7), Priority::Launch);
        let urgent = std::cell::RefCell::new(Some(requests.request(key(8), Priority::Blocking)));
        let order = Mutex::new(vec![]);
        let mut published = vec![];
        Schedule {
            threads: 1,
            requests: Some(&requests),
        }
        .discover(
            [0, 7].into_iter(),
            |_| 0,
            |&job| {
                if job == 3 {
                    // Change generation while indexing the new batch.
                    urgent.borrow_mut().take();
                }
                key(job)
            },
            |job| {
                order.lock().unwrap().push(job);
                job
            },
            |i, job, pending| {
                published.push(job);
                if i == 1 {
                    for child in [1, 7, 8] {
                        pending.push(child);
                    }
                }
                if i == 4 {
                    for child in [3, 8, 7] {
                        pending.push(child);
                    }
                }
                Ok::<_, ()>(())
            },
        )
        .unwrap();
        assert_eq!(published, [0, 7, 1, 7, 8, 3, 8, 7]);
        assert_eq!(order.into_inner().unwrap(), [7, 0, 8, 7, 1, 7, 3, 8]);
    }

    #[test]
    fn promotion_keeps_skipped_jobs_and_never_reads_a_dispatched_hole() {
        let queue = Requests::default();
        queue.add(key(9), Priority::Edit);
        let mut seen = [false; 12];
        let order = Mutex::new(Vec::new());
        let reads = std::cell::RefCell::new([0; 12]);
        Schedule {
            threads: 1,
            requests: Some(&queue),
        }
        .discover(
            0..10,
            |_| 0,
            |&i| {
                reads.borrow_mut()[i] += 1;
                key(i)
            },
            |i| {
                order.lock().unwrap().push(i);
                if i == 9 {
                    // Force the general index while the first pull still
                    // leaves a hole in the discovered jobs.
                    for k in 20..24 {
                        queue.add(key(k), Priority::Edit);
                    }
                    queue.add(key(4), Priority::Blocking);
                }
                i
            },
            |i, result, pending| {
                assert_eq!(i, result);
                assert!(!std::mem::replace(&mut seen[i], true));
                if i == 0 {
                    pending.push(10);
                    pending.push(11);
                    queue.add(key(11), Priority::Launch);
                }
                Ok::<_, ()>(())
            },
        )
        .unwrap();
        assert!(seen.into_iter().all(|v| v));
        assert_eq!(reads.into_inner(), [1; 12]);
        assert_eq!(queue.dispatched(), 3);
        assert_eq!(&order.into_inner().unwrap()[..3], &[9, 4, 0]);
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
