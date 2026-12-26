//! Push work to a declaration's preferred lane. An idle worker can pull
//! from another lane. Only the reducer observes completion order, and it
//! publishes in input order, including the first error.
pub mod graph;
mod indexed;
pub use indexed::{map_items, try_for_each_index};
mod requests;
pub use requests::{Positions, Priority, Requests, Schedule, Ticket};
use std::collections::VecDeque;
use std::sync::{Condvar, Mutex, mpsc};

pub fn owner(identity: &[u8; 32]) -> u8 {
    identity[0]
}

pub fn workers(threads: usize) -> usize {
    match threads {
        0 => std::thread::available_parallelism().map_or(1, |n| n.get()),
        n => n,
    }
}

/// Frees `value` on a thread of its own: a large tree has many parts to
/// free, and nothing waits for them. The thread gets the stack that deeply
/// nested parts need. If no thread can be started, the caller frees it.
pub fn free_aside<T: Send + 'static>(value: T) {
    let _ = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || drop(value));
}

/// How many outstanding items (queued, running or completed) a pass keeps
/// per worker. Results are published in order, so a slow item holds back
/// all those after it, and once the window is full the other workers have
/// nothing to do. The bound keeps a slow first item from accumulating a
/// whole program's worth of private term stores behind it.
///
/// Nothing can overtake an item that is already in the window, so a pass
/// that takes requests keeps it short.
const AHEAD: usize = 64;
const AHEAD_REQUESTED: usize = 4;

/// One pool per pass, with at most [`AHEAD`] outstanding items per worker.
pub fn ordered<T: Send, E>(
    count: usize,
    threads: usize,
    key: impl Fn(usize) -> [u8; 32],
    work: impl Fn(usize) -> T + Sync,
    mut publish: impl FnMut(usize, T) -> Result<(), E>,
) -> Result<(), E> {
    discover(
        0..count,
        threads,
        |i| owner(&key(*i)),
        work,
        |i, r, _| publish(i, r),
    )
}

/// Only the ordered publisher can assign new indices. A reference can
/// name an index immediately, including a recursive edge to earlier work.
pub struct Pending<J> {
    total: usize,
    added: VecDeque<J>,
}
impl<J> Pending<J> {
    pub fn push(&mut self, job: J) -> usize {
        let index = self.total;
        self.total += 1;
        self.added.push_back(job);
        index
    }
}

/// Drain roots then newly discovered jobs in first-reference order.
/// New work can start before the last job at the previous depth finishes.
pub fn discover<J: Send, T: Send, E>(
    roots: impl ExactSizeIterator<Item = J>,
    threads: usize,
    route: impl Fn(&J) -> u8,
    work: impl Fn(J) -> T + Sync,
    publish: impl FnMut(usize, T, &mut Pending<J>) -> Result<(), E>,
) -> Result<(), E> {
    dispatch(roots, threads, route, |_| None, || || &work, publish)
}

/// As ordered, but fork a private state once per active worker. The
/// coordinator creates the initializer. Only that initializer crosses the
/// thread boundary, so the resulting worker can use thread-local state.
pub fn ordered_with<T: Send, E, Init, Worker>(
    count: usize,
    threads: usize,
    key: impl Fn(usize) -> [u8; 32],
    fork: impl FnMut() -> Init,
    mut publish: impl FnMut(usize, T) -> Result<(), E>,
) -> Result<(), E>
where
    Init: FnOnce() -> Worker + Send,
    Worker: FnMut(usize) -> T,
{
    dispatch(
        0..count,
        threads,
        |i| owner(&key(*i)),
        |_| None,
        fork,
        |i, r, _| publish(i, r),
    )
}

fn dispatch<J: Send, T: Send, E, Init, Worker>(
    mut roots: impl ExactSizeIterator<Item = J>,
    threads: usize,
    route: impl Fn(&J) -> u8,
    replay: impl FnMut(&J) -> Option<T>,
    fork: impl FnMut() -> Init,
    publish: impl FnMut(usize, T, &mut Pending<J>) -> Result<(), E>,
) -> Result<(), E>
where
    Init: FnOnce() -> Worker + Send,
    Worker: FnMut(J) -> T,
{
    drain(
        roots.len(),
        threads,
        AHEAD,
        |p| roots.next().or_else(|| p.added.pop_front()).unwrap(),
        route,
        replay,
        fork,
        publish,
    )
}

// The coordinator can dispatch jobs in a different order from their
// publication slots. Only the publisher can extend the input sequence.
// The window bounds all queued, running and completed jobs.
// Workers can claim another ready job without a round trip to the reducer.
struct Lanes<J> {
    queues: Mutex<Queues<J>>,
    ready: Condvar,
}

struct Queues<J> {
    /// Empty once the pass is over.
    lanes: Vec<VecDeque<(usize, J)>>,
    /// The workers that wait for a job. Waking one is a system call, so
    /// nobody is woken when all are busy.
    idle: usize,
}

impl<J> Lanes<J> {
    /// Queue jobs, each with its lane and its index.
    fn push(&self, jobs: &mut Vec<(usize, usize, J)>) {
        let count = jobs.len();
        if count == 0 {
            return;
        }
        let idle = {
            let mut queues = self.queues.lock().unwrap();
            for (lane, index, job) in jobs.drain(..) {
                queues.lanes[lane].push_back((index, job));
            }
            queues.idle
        };
        for _ in 0..idle.min(count) {
            self.ready.notify_one();
        }
    }

    fn claim(&self, home: usize) -> Option<(usize, J)> {
        let mut guard = self.queues.lock().unwrap();
        while !guard.lanes.is_empty() {
            let queues = &mut guard.lanes;
            if let Some(job) = queues[home].pop_front() {
                return Some(job);
            }
            // Steal the earliest pending job to unblock ordered publication.
            if let Some((_, lane)) = queues
                .iter()
                .enumerate()
                .filter_map(|(i, q)| q.front().map(|(j, _)| (*j, i)))
                .min()
            {
                return queues[lane].pop_front();
            }
            guard.idle += 1;
            guard = self.ready.wait(guard).unwrap();
            guard.idle -= 1;
        }
        None
    }
}

// Wake all sleepers before the scope joins, even if publication fails
// or a worker panic is resumed. Drop abandoned jobs outside the lock.
struct Close<'a, J>(&'a Lanes<J>);

impl<J> Drop for Close<'_, J> {
    fn drop(&mut self) {
        let _abandoned = std::mem::take(&mut self.0.queues.lock().unwrap().lanes);
        self.0.ready.notify_all();
    }
}

#[allow(clippy::too_many_arguments)]
fn drain<Input, J: Send, T: Send, E, Init, Worker>(
    count: usize,
    threads: usize,
    ahead: usize,
    mut take: impl FnMut(&mut Pending<Input>) -> J,
    route: impl Fn(&J) -> u8,
    mut replay: impl FnMut(&J) -> Option<T>,
    mut fork: impl FnMut() -> Init,
    mut publish: impl FnMut(usize, T, &mut Pending<Input>) -> Result<(), E>,
) -> Result<(), E>
where
    Init: FnOnce() -> Worker + Send,
    Worker: FnMut(J) -> T,
{
    let mut pending = Pending {
        total: count,
        added: VecDeque::new(),
    };
    // A single entry can discover a wide fan-out. Run a serial prefix
    // until there is parallel work, without starting threads for a chain.
    let limit = workers(threads);
    let mut start = 0;
    if start < pending.total && (limit == 1 || pending.total == 1) {
        let mut worker = None;
        while start < pending.total && (limit == 1 || pending.total - start == 1) {
            let job = take(&mut pending);
            let result =
                replay(&job).unwrap_or_else(|| worker.get_or_insert_with(|| fork()())(job));
            publish(start, result, &mut pending)?;
            start += 1;
        }
    }
    let n = limit.min(pending.total - start);
    if n == 0 {
        return Ok(());
    }
    let window = ahead * n;
    let mut ready = (0..window).map(|_| None).collect::<Vec<_>>();
    let lanes = Lanes {
        queues: Mutex::new(Queues {
            lanes: (0..n).map(|_| VecDeque::new()).collect(),
            idle: 0,
        }),
        ready: Condvar::new(),
    };
    std::thread::scope(|scope| {
        let _close = Close(&lanes);
        let (finished, done) = mpsc::channel();
        for home in 0..n {
            let finished = finished.clone();
            let init = fork();
            let lanes = &lanes;
            scope.spawn(move || {
                let mut init = Some(init);
                let mut worker = None;
                while let Some((index, job)) = lanes.claim(home) {
                    // Forward panics so the reducer never waits for a lost claim.
                    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        let work = worker.get_or_insert_with(|| init.take().unwrap()());
                        work(job)
                    }));
                    let failed = result.is_err();
                    if finished.send((index, result)).is_err() || failed {
                        break;
                    }
                }
            });
        }
        drop(finished);
        let mut next = start;
        let mut jobs = Vec::new();
        while start < pending.total {
            while next < pending.total && next - start < window {
                let job = take(&mut pending);
                if let Some(result) = replay(&job) {
                    ready[next % window] = Some(result);
                } else {
                    jobs.push((usize::from(route(&job)) % n, next, job));
                    // Start the workers before the whole window is filled.
                    if jobs.len() == n {
                        lanes.push(&mut jobs);
                    }
                }
                next += 1;
            }
            lanes.push(&mut jobs);
            // The next slot may already be complete, including a full
            // window of hits with no workers producing messages.
            if ready[start % window].is_none() {
                let (index, result) = done.recv().unwrap();
                let result = result.unwrap_or_else(|payload| std::panic::resume_unwind(payload));
                ready[index % window] = Some(result);
            }
            while let Some(result) = ready[start % window].take() {
                publish(start, result, &mut pending)?;
                start += 1;
            }
        }
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn workers_keep_private_state_and_stop_after_a_panic() {
        use std::rc::Rc;
        let mut forks = 0;
        let mut published = vec![];
        ordered_with(
            30,
            2,
            |i| [i as u8; 32],
            || {
                forks += 1;
                || {
                    let local = Rc::new(std::cell::Cell::new(0));
                    move |i| {
                        local.set(local.get() + 1);
                        (i, local.get())
                    }
                }
            },
            |i, (j, count)| {
                assert_eq!(i, j);
                published.push(count);
                Ok::<_, ()>(())
            },
        )
        .unwrap();
        assert_eq!(forks, 2);
        assert_eq!(published.len(), 30);
        assert!(published.contains(&15));
        let result = std::panic::catch_unwind(|| {
            ordered_with(
                10,
                2,
                |_| [0; 32],
                || || -> fn(usize) { panic!("init") },
                |_, _| Ok::<_, ()>(()),
            )
            .unwrap();
        });
        assert!(result.is_err());
    }

    #[test]
    fn skew_and_parallelism_preserve_order_and_exactly_once() {
        for n in [1, 2, 7, 16] {
            for buckets in [1, 3, 256] {
                let calls = AtomicUsize::new(0);
                let mut outputs = vec![];
                ordered(
                    513,
                    n,
                    |i| [(i % buckets) as u8; 32],
                    |i| {
                        calls.fetch_add(1, Ordering::Relaxed);
                        i
                    },
                    |i, value| {
                        assert_eq!(i, outputs.len());
                        outputs.push(value);
                        Ok::<_, ()>(())
                    },
                )
                .unwrap();
                assert_eq!(outputs, (0..513).collect::<Vec<_>>());
                assert_eq!(calls.into_inner(), 513);
            }
        }
    }

    #[test]
    fn ready_workers_can_advance_during_publication() {
        let (tx, rx) = mpsc::channel();
        ordered(
            8,
            2,
            |_| [0; 32],
            |i| tx.send(i).unwrap(),
            |i, ()| {
                if i == 0 {
                    // All eight jobs fit the window. Neither worker needs
                    // the reducer to finish publishing the first result.
                    let mut seen = (0..8)
                        .map(|_| rx.recv_timeout(std::time::Duration::from_secs(5)).unwrap())
                        .collect::<Vec<_>>();
                    seen.sort_unstable();
                    assert_eq!(seen, (0..8).collect::<Vec<_>>());
                }
                Ok::<_, ()>(())
            },
        )
        .unwrap();
    }

    #[test]
    fn a_slow_item_does_not_stop_the_other_workers() {
        let (tx, rx) = mpsc::channel();
        let rx = Mutex::new(rx);
        ordered(
            AHEAD,
            2,
            |_| [0; 32],
            |i| {
                if i > 0 {
                    return tx.send(i).unwrap();
                }
                // The first item ends only after all the others have run.
                let rx = rx.lock().unwrap();
                for _ in 1..AHEAD {
                    rx.recv_timeout(std::time::Duration::from_secs(5)).unwrap();
                }
            },
            |_, ()| Ok::<_, ()>(()),
        )
        .unwrap();
    }

    #[test]
    fn publish_before_join_and_bound_speculation_on_error() {
        use std::sync::{Mutex, mpsc::channel};
        let (send, receive) = channel();
        let receive = Mutex::new(receive);
        let count = AtomicUsize::new(0);
        let result = ordered(
            1024,
            2,
            |_| [0; 32],
            |i| {
                count.fetch_add(1, Ordering::Relaxed);
                if i == 1 {
                    receive
                        .lock()
                        .unwrap()
                        .recv_timeout(std::time::Duration::from_secs(5))
                        .unwrap();
                }
                i
            },
            |_, value| {
                if value == 0 {
                    send.send(()).unwrap();
                    Ok(())
                } else {
                    Err(value)
                }
            },
        );
        assert_eq!(result, Err(1));
        assert!(count.load(Ordering::Relaxed) <= 2 * AHEAD + 1);
    }

    #[test]
    fn discovered_jobs_can_run_while_a_sibling_is_still_in_flight() {
        for roots in 1..=2 {
            let (tx, rx) = mpsc::channel();
            let rx = std::sync::Mutex::new(rx);
            let mut order = vec![];
            discover(
                0..roots,
                2,
                |i| *i as u8,
                |i| {
                    if i == 1 {
                        rx.lock()
                            .unwrap()
                            .recv_timeout(std::time::Duration::from_secs(5))
                            .unwrap();
                    }
                    if i == 2 {
                        tx.send(()).unwrap();
                    }
                    i
                },
                |i, value, pending| {
                    assert_eq!(i, value);
                    order.push(i);
                    if i == 0 {
                        if roots == 1 {
                            assert_eq!(pending.push(1), 1);
                        }
                        assert_eq!(pending.push(2), 2);
                    }
                    Ok::<_, ()>(())
                },
            )
            .unwrap();
            assert_eq!(order, [0, 1, 2]);
        }
    }
}
