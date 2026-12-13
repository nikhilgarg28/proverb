//! Push work to a declaration's preferred lane. An idle worker can pull
//! from another lane. Only the reducer observes completion order, and it
//! publishes in input order, including the first error.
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
    let n = workers(threads).min(count);
    if n < 2 {
        for i in 0..count {
            publish(i, work(i))?;
        }
        return Ok(());
    }
    let window = (4 * n).min(count);
    let mut ready = (0..window).map(|_| None).collect::<Vec<_>>();
    let mut lanes = vec![VecDeque::new(); n];
    std::thread::scope(|scope| {
        let (finished, done) = mpsc::channel();
        let queues: Vec<_> = (0..n)
            .map(|home| {
                let (send, jobs) = mpsc::channel::<usize>();
                let finished = finished.clone();
                let work = &work;
                scope.spawn(move || {
                    for index in jobs {
                        // Forward panics so the reducer can never wait forever for
                        // a worker that exited without reporting its claim.
                        let result =
                            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(index)));
                        if finished.send((home, index, result)).is_err() {
                            break;
                        }
                    }
                });
                send
            })
            .collect();
        drop(finished);
        let mut idle: Vec<_> = (0..n).rev().collect();
        let (mut next, mut start) = (0, 0);
        while start < count {
            while next < count && next - start < window {
                lanes[usize::from(owner(&key(next))) % n].push_back(next);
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
                let Some((index, from)) = lanes
                    .iter()
                    .enumerate()
                    .filter_map(|(i, q)| q.front().map(|&j| (j, i)))
                    .min()
                else {
                    break;
                };
                lanes[from].pop_front();
                idle.pop();
                queues[worker].send(index).unwrap();
            }
            let (worker, index, result) = done.recv().unwrap();
            idle.push(worker);
            ready[index % window] = Some(result);
            while let Some(result) = ready[start % window].take() {
                match result {
                    Ok(value) => publish(start, value)?,
                    Err(payload) => std::panic::resume_unwind(payload),
                }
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
}
