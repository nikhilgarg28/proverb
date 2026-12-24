//! Independent jobs with a known count and no discovery or publication
//! dependencies. Use ordered dispatch for jobs that publish more work.
use std::convert::Infallible;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

fn lanes(count: usize, threads: usize) -> usize {
    if count <= 1 {
        return count;
    }
    let n = super::workers(threads).min(count);
    // Each worker can increment the cursor once past the last job.
    // A virtual range can span the entire address space.
    if count.checked_add(n).is_none() { 1 } else { n }
}

/// Check independent indices, returning the first error in input order.
/// Higher indices may have started when a lower index fails.
pub fn try_for_each_index<E: Send>(
    count: usize,
    threads: usize,
    check: impl Fn(usize) -> Result<(), E> + Sync,
) -> Result<(), E> {
    let n = lanes(count, threads);
    if n <= 1 {
        return (0..count).try_for_each(check);
    }
    let next = AtomicUsize::new(0);
    let failure = Mutex::new(None);
    let worker = || loop {
        let i = next.fetch_add(1, Ordering::Relaxed);
        if i >= count {
            break;
        }
        if let Err(error) = check(i) {
            // All earlier indices were claimed before this one. Let them
            // finish and replace a later error, even after dispatch stops.
            next.store(count, Ordering::Relaxed);
            let mut first = failure.lock().unwrap();
            if first.as_ref().is_none_or(|(prior, _)| i < *prior) {
                *first = Some((i, error));
            }
            break;
        }
    };
    std::thread::scope(|s| {
        for _ in 1..n {
            s.spawn(worker);
        }
        worker();
    });
    failure
        .into_inner()
        .unwrap()
        .map_or(Ok(()), |(_, e)| Err(e))
}

/// Map a fixed set of independent jobs, preserving source order.
pub fn map_items<T: Send>(count: usize, threads: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let n = lanes(count, threads);
    if n <= 1 {
        return (0..count).map(f).collect();
    }
    let out: Vec<_> = (0..count).map(|_| Mutex::new(None)).collect();
    let Ok(()) = try_for_each_index(count, n, |i| {
        let value = f(i);
        *out[i].lock().unwrap() = Some(value);
        Ok::<_, Infallible>(())
    });
    out.into_iter()
        .map(|x| x.into_inner().unwrap().unwrap())
        .collect()
}

/// Change each of these items. They go to the workers in runs, so that a
/// small change is not a trip to the counter.
pub fn for_each_mut<T: Send>(items: &mut [T], threads: usize, f: impl Fn(&mut T) + Sync) {
    let n = lanes(items.len(), threads);
    if n <= 1 {
        return items.iter_mut().for_each(f);
    }
    let run = items.len().div_ceil(8 * n);
    let runs: Vec<_> = items.chunks_mut(run).map(Mutex::new).collect();
    let Ok(()) = try_for_each_index(runs.len(), n, |i| {
        runs[i].lock().unwrap().iter_mut().for_each(&f);
        Ok::<_, Infallible>(())
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_item_changes_once() {
        for threads in [1, 2, 5] {
            for count in [0, 1, 3, 97] {
                let mut items: Vec<_> = (0..count).collect();
                for_each_mut(&mut items, threads, |item| *item += 1000);
                assert!(items.into_iter().eq(1000..1000 + count));
            }
        }
    }

    #[test]
    fn fixed_jobs_keep_input_order_and_visit_every_index_once() {
        for threads in [1, 2, 5] {
            for count in [0, 1, 3, 97] {
                let hits = vec![0; count];
                let hits = Mutex::new(hits);
                let values = map_items(count, threads, |i| {
                    hits.lock().unwrap()[i] += 1;
                    i.to_string()
                });
                assert_eq!(hits.into_inner().unwrap(), vec![1; count]);
                assert!(values.iter().enumerate().all(|(i, s)| *s == i.to_string()));
            }
        }
    }

    #[test]
    fn maximal_range_stops_before_the_dispatch_cursor_can_wrap() {
        assert_eq!(try_for_each_index(usize::MAX, 4, Err), Err(0));
    }

    #[test]
    fn earlier_error_survives_later_worker_finishing_first() {
        let (tx, rx) = std::sync::mpsc::channel();
        let rx = Mutex::new(rx);
        let result = try_for_each_index(100, 2, |i| {
            match i {
                0 => rx
                    .lock()
                    .unwrap()
                    .recv_timeout(std::time::Duration::from_secs(5))
                    .unwrap(),
                1 => tx.send(()).unwrap(),
                _ => panic!("dispatched after failure"),
            }
            Err(i)
        });
        assert_eq!(result, Err(0));
    }
}
