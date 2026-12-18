//! Push work to a declaration's preferred lane. An idle worker can pull
//! from another lane. Only the reducer observes completion order, and it
//! publishes in input order, including the first error.
mod requests;
pub use requests::{Positions, Priority, Requests, Schedule, Ticket};
use std::collections::VecDeque;
use std::sync::mpsc;

pub fn owner(identity: &[u8; 32]) -> u8 {
    identity[0]
}

pub fn workers(threads: usize) -> usize {
    match threads {
        0 => std::thread::available_parallelism().map_or(1, |n| n.get()),
        n => n,
    }
}

/// One pool per pass. Keep at most four outstanding items per worker
/// (queued, running or completed). A slow first item cannot cause a whole
/// program's worth of private term stores to accumulate behind it.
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
    dispatch(roots, threads, route, || || &work, publish)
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
        fork,
        |i, r, _| publish(i, r),
    )
}

fn dispatch<J: Send, T: Send, E, Init, Worker>(
    mut roots: impl ExactSizeIterator<Item = J>,
    threads: usize,
    route: impl Fn(&J) -> u8,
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
        |p| roots.next().or_else(|| p.added.pop_front()).unwrap(),
        route,
        fork,
        publish,
    )
}

// The coordinator can dispatch jobs in a different order from their
// publication slots. Only the publisher can extend the input sequence.
fn drain<Input, J: Send, T: Send, E, Init, Worker>(
    count: usize,
    threads: usize,
    mut take: impl FnMut(&mut Pending<Input>) -> J,
    route: impl Fn(&J) -> u8,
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
        let mut work = fork()();
        while start < pending.total && (limit == 1 || pending.total - start == 1) {
            let job = take(&mut pending);
            publish(start, work(job), &mut pending)?;
            start += 1;
        }
    }
    let n = limit.min(pending.total - start);
    if n == 0 {
        return Ok(());
    }
    let window = 4 * n;
    let mut ready = (0..window).map(|_| None).collect::<Vec<_>>();
    let mut lanes = (0..n).map(|_| VecDeque::new()).collect::<Vec<_>>();
    std::thread::scope(|scope| {
        let (finished, done) = mpsc::channel();
        let queues: Vec<_> = (0..n)
            .map(|home| {
                let (send, jobs) = mpsc::channel::<(usize, J)>();
                let finished = finished.clone();
                let init = fork();
                scope.spawn(move || {
                    let mut init = Some(init);
                    let mut worker = None;
                    for (index, job) in jobs {
                        // Forward panics so the reducer can never wait forever for
                        // a worker that exited without reporting its claim.
                        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                            let work = worker.get_or_insert_with(|| init.take().unwrap()());
                            work(job)
                        }));
                        let failed = result.is_err();
                        if finished.send((home, index, result)).is_err() || failed {
                            break;
                        }
                    }
                });
                send
            })
            .collect();
        drop(finished);
        let mut idle: Vec<_> = (0..n).rev().collect();
        let mut next = start;
        while start < pending.total {
            while next < pending.total && next - start < window {
                let job = take(&mut pending);
                lanes[usize::from(route(&job)) % n].push_back((next, job));
                next += 1;
            }
            // Offer local work first, then let idle lanes steal the
            // earliest remaining item so a skewed shard still makes progress.
            idle.retain(|&worker| {
                if let Some(index) = lanes[worker].pop_front() {
                    queues[worker].send(index).unwrap();
                    false
                } else {
                    true
                }
            });
            while let Some(&worker) = idle.last() {
                let Some((_, from)) = lanes
                    .iter()
                    .enumerate()
                    .filter_map(|(i, q)| q.front().map(|(j, _)| (*j, i)))
                    .min()
                else {
                    break;
                };
                let index = lanes[from].pop_front().unwrap();
                idle.pop();
                queues[worker].send(index).unwrap();
            }
            let (worker, index, result) = done.recv().unwrap();
            idle.push(worker);
            let result = result.unwrap_or_else(|payload| std::panic::resume_unwind(payload));
            ready[index % window] = Some(result);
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
        assert!(count.load(Ordering::Relaxed) <= 9);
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
