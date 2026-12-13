//! CPU work over a sealed declaration set. The high byte selects one of
//! 256 logical owners regardless of parallelism. Workers drain their own
//! lanes first, then steal. Ownership affects neither results nor file keys.
use std::sync::atomic::{AtomicUsize, Ordering};

pub fn owner(identity: &[u8; 32]) -> u8 {
    identity[0]
}

pub fn workers(threads: usize) -> usize {
    match threads {
        0 => std::thread::available_parallelism().map_or(1, |n| n.get()),
        n => n,
    }
}

/// A single producer assigns each index to one lane. Each atomic claim
/// transfers a unique job to a worker. Restore source order at the join.
pub fn map<T: Send>(
    count: usize,
    threads: usize,
    key: impl Fn(usize) -> [u8; 32],
    work: impl Fn(usize) -> T + Sync,
) -> Vec<T> {
    let n = workers(threads).min(count);
    if n < 2 {
        return (0..count).map(work).collect();
    }
    let mut lanes: Vec<_> = (0..n).map(|_| (AtomicUsize::new(0), Vec::new())).collect();
    for index in 0..count {
        lanes[usize::from(owner(&key(index))) % n].1.push(index);
    }
    let run = |home: usize| {
        let mut done = Vec::new();
        for offset in 0..n {
            let (cursor, jobs) = &lanes[(home + offset) % n];
            while let Some(&index) = jobs.get(cursor.fetch_add(1, Ordering::Relaxed)) {
                done.push((index, work(index)));
            }
        }
        done
    };
    std::thread::scope(|scope| {
        let jobs: Vec<_> = (1..n).map(|home| scope.spawn(move || run(home))).collect();
        let mut results: Vec<_> = (0..count).map(|_| None).collect();
        for (i, result) in run(0)
            .into_iter()
            .chain(jobs.into_iter().flat_map(|job| job.join().unwrap()))
        {
            results[i] = Some(result);
        }
        results.into_iter().map(Option::unwrap).collect()
    })
}

#[test]
fn skew_and_parallelism_preserve_order_and_exactly_once() {
    for n in [1, 2, 7, 16] {
        for buckets in [1, 3, 256] {
            let calls = AtomicUsize::new(0);
            let outputs = map(
                513,
                n,
                |i| [(i % buckets) as u8; 32],
                |i| {
                    calls.fetch_add(1, Ordering::Relaxed);
                    i
                },
            );
            assert_eq!(outputs, (0..513).collect::<Vec<_>>());
            assert_eq!(calls.into_inner(), 513);
        }
    }
}
