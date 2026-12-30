//! Independent jobs on all cores. Only the reducer observes completion
//! order. It publishes in input order, including the first error.
pub mod graph;
mod indexed;
mod pool;
pub use indexed::{for_each_mut, map_items, try_for_each_index};
use pool::Thread;
use std::any::Any;
use std::collections::VecDeque;
use std::sync::{Condvar, Mutex, MutexGuard, OnceLock};

/// The threads that a pass asked to use `threads` has, where 0 is one for
/// each core.
pub fn workers(threads: usize) -> usize {
    /// Asking reads several files of the system on Linux, and each pass asks.
    static CORES: OnceLock<usize> = OnceLock::new();
    match threads {
        0 => *CORES.get_or_init(|| std::thread::available_parallelism().map_or(1, usize::from)),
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
const AHEAD: usize = 64;

/// How many results per worker the reducer takes at a time while all have
/// enough to do. To wake it is a system call that can cost more than a small
/// job.
const TOGETHER: usize = 8;

/// One pool per pass, with at most [`AHEAD`] outstanding items per worker.
pub fn ordered<T: Send, E>(
    count: usize,
    threads: usize,
    work: impl Fn(usize) -> T + Sync,
    publish: impl FnMut(usize, T) -> Result<(), E>,
) -> Result<(), E> {
    ordered_with(count, threads, || || &work, publish)
}

/// As ordered, but fork a private state once per active worker. The
/// coordinator creates the initializer. Only that initializer crosses the
/// thread boundary, so the resulting worker can use thread-local state.
pub fn ordered_with<T: Send, E, Init, Worker>(
    count: usize,
    threads: usize,
    fork: impl FnMut() -> Init,
    mut publish: impl FnMut(usize, T) -> Result<(), E>,
) -> Result<(), E>
where
    Init: FnOnce() -> Worker + Send,
    Worker: FnMut(usize) -> T,
{
    let publish = |i, result, _: &mut Pending<_>| publish(i, result);
    dispatch(0..count, threads, |_| None, fork, publish)
}

/// As ordered, but ask first whether the result is at hand. That runs on
/// the coordinator, so it must be cheap, and never wait for a worker.
pub fn ordered_with_replay<T: Send, E>(
    count: usize,
    threads: usize,
    mut replay: impl FnMut(usize) -> Option<T>,
    work: impl Fn(usize) -> T + Sync,
    mut publish: impl FnMut(usize, T) -> Result<(), E>,
) -> Result<(), E> {
    let publish = |i, result, _: &mut Pending<_>| publish(i, result);
    dispatch(0..count, threads, |&i| replay(i), || || &work, publish)
}

/// Only the ordered publisher can assign new indices. A reference can
/// name an index immediately, including a recursive edge to earlier work.
pub struct Pending<J> {
    total: usize,
    added: VecDeque<J>,
}
impl<J> Default for Pending<J> {
    fn default() -> Self {
        Self {
            total: 0,
            added: VecDeque::new(),
        }
    }
}
impl<J> IntoIterator for Pending<J> {
    type Item = J;
    type IntoIter = std::collections::vec_deque::IntoIter<J>;

    /// What was added and did not start yet.
    fn into_iter(self) -> Self::IntoIter {
        self.added.into_iter()
    }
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
    work: impl Fn(J) -> T + Sync,
    publish: impl FnMut(usize, T, &mut Pending<J>) -> Result<(), E>,
) -> Result<(), E> {
    discover_with_replay(roots, threads, |_| None, work, publish)
}

/// As discover, with results at hand as in [`ordered_with_replay`]. They
/// can add jobs too.
pub fn discover_with_replay<J: Send, T: Send, E>(
    roots: impl ExactSizeIterator<Item = J>,
    threads: usize,
    replay: impl FnMut(&J) -> Option<T>,
    work: impl Fn(J) -> T + Sync,
    publish: impl FnMut(usize, T, &mut Pending<J>) -> Result<(), E>,
) -> Result<(), E> {
    dispatch(roots, threads, replay, || || &work, publish)
}

/// What the workers and the reducer share. Workers take a job without a
/// round trip to the reducer.
struct Queue<J, T> {
    state: Mutex<State<J, T>>,
    /// For workers without a job.
    ready: Condvar,
    /// For the reducer.
    done: Condvar,
    workers: usize,
}

struct State<J, T> {
    /// Those that no worker has yet, the earliest first: it is the one that
    /// publication will wait for.
    jobs: VecDeque<(usize, J)>,
    over: bool,
    /// The workers that wait for a job. Waking one is a system call, so
    /// nobody is woken when all are busy.
    idle: usize,
    /// Those that the reducer has not taken yet.
    results: Vec<(usize, T)>,
    reducer: Reducer,
    panic: Option<Box<dyn Any + Send>>,
}

#[derive(PartialEq)]
enum Reducer {
    /// It looks at the results again before it sleeps.
    Awake,
    /// It can publish nothing before this result.
    Awaits(usize),
    /// It sleeps on for more, although it could go on.
    Ready,
}

impl<J, T> Queue<J, T> {
    fn new(workers: usize) -> Self {
        Queue {
            state: Mutex::new(State {
                jobs: VecDeque::new(),
                over: false,
                idle: 0,
                results: Vec::new(),
                reducer: Reducer::Awake,
                panic: None,
            }),
            ready: Condvar::new(),
            done: Condvar::new(),
            workers,
        }
    }

    /// What one worker does until the queue closes.
    fn work<Worker: FnMut(J) -> T>(&self, init: impl FnOnce() -> Worker) -> Thread {
        let run = || {
            let mut init = Some(init);
            let mut worker = None;
            let mut result = None;
            while let Some((index, job)) = self.claim(result) {
                let work = worker.get_or_insert_with(|| init.take().unwrap()());
                result = Some((index, work(job)));
            }
        };
        let run = std::panic::AssertUnwindSafe(run);
        match std::panic::catch_unwind(run) {
            Ok(()) => Thread::Stays,
            Err(panic) => {
                self.fail(panic);
                Thread::Ends
            }
        }
    }

    fn state(&self) -> MutexGuard<'_, State<J, T>> {
        self.state.lock().unwrap()
    }

    fn push(&self, jobs: &mut Vec<(usize, J)>) {
        let count = jobs.len();
        if count == 0 {
            return;
        }
        let idle = {
            let mut state = self.state();
            state.jobs.extend(jobs.drain(..));
            state.idle
        };
        for _ in 0..idle.min(count) {
            self.ready.notify_one();
        }
    }

    /// Hand in the result of one job and take the next.
    fn claim(&self, result: Option<(usize, T)>) -> Option<(usize, J)> {
        let mut state = self.state();
        if let Some((index, result)) = result {
            state.results.push((index, result));
            if state.reducer == Reducer::Awaits(index) {
                state.reducer = Reducer::Ready;
            }
        }
        let mut job = state.jobs.pop_front();
        // The reducer may know more jobs, so they must not run out.
        if state.reducer == Reducer::Ready
            && (state.jobs.len() < self.workers || state.results.len() >= TOGETHER * self.workers)
        {
            state.reducer = Reducer::Awake;
            self.done.notify_one();
        }
        while job.is_none() && !state.over {
            state.idle += 1;
            state = self.ready.wait(state).unwrap();
            state.idle -= 1;
            job = state.jobs.pop_front();
        }
        job.filter(|_| !state.over)
    }

    /// The reducer raises the panic of a worker, and never waits for a job
    /// that is lost.
    fn fail(&self, panic: Box<dyn Any + Send>) {
        let mut state = self.state();
        state.panic.get_or_insert(panic);
        state.reducer = Reducer::Awake;
        self.done.notify_one();
    }

    /// All results so far, the awaited one among them.
    fn take(&self, awaited: usize, results: &mut Vec<(usize, T)>) {
        let mut state = self.state();
        if state.panic.is_none() && state.results.iter().all(|&(index, _)| index != awaited) {
            state.reducer = Reducer::Awaits(awaited);
            while state.reducer != Reducer::Awake {
                state = self.done.wait(state).unwrap();
            }
        }
        if let Some(panic) = state.panic.take() {
            drop(state);
            std::panic::resume_unwind(panic);
        }
        std::mem::swap(results, &mut state.results);
    }
}

// Wake all sleepers before the scope joins, even if publication fails
// or a worker panic is resumed. Drop abandoned jobs outside the lock.
struct Close<'a, J, T>(&'a Queue<J, T>);

impl<J, T> Drop for Close<'_, J, T> {
    fn drop(&mut self) {
        let _abandoned = {
            let mut state = self.0.state();
            state.over = true;
            (
                std::mem::take(&mut state.jobs),
                std::mem::take(&mut state.results),
            )
        };
        self.0.ready.notify_all();
    }
}

fn dispatch<J: Send, T: Send, E, Init, Worker>(
    mut roots: impl ExactSizeIterator<Item = J>,
    threads: usize,
    mut replay: impl FnMut(&J) -> Option<T>,
    mut fork: impl FnMut() -> Init,
    mut publish: impl FnMut(usize, T, &mut Pending<J>) -> Result<(), E>,
) -> Result<(), E>
where
    Init: FnOnce() -> Worker + Send,
    Worker: FnMut(J) -> T,
{
    let mut pending = Pending {
        total: roots.len(),
        added: VecDeque::new(),
    };
    let mut take = |pending: &mut Pending<J>| {
        let job = roots.next().or_else(|| pending.added.pop_front());
        job.expect("a job for each index")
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
    let window = AHEAD * n;
    let mut ready = (0..window).map(|_| None).collect::<Vec<_>>();
    let queue = Queue::new(n);
    let inits: Vec<_> = (0..n).map(|_| fork()).collect();
    let inits = Mutex::new(inits);
    let worker = || {
        let init = inits.lock().unwrap().pop();
        queue.work(init.expect("a state for each worker"))
    };
    pool::beside(n, &worker, |_| {
        let _close = Close(&queue);
        let mut next = start;
        let mut jobs = Vec::new();
        let mut results = Vec::new();
        while start < pending.total {
            while next < pending.total && next - start < window {
                let job = take(&mut pending);
                if let Some(result) = replay(&job) {
                    ready[next % window] = Some(result);
                } else {
                    jobs.push((next, job));
                    // Start the workers before the whole window is filled.
                    if jobs.len() == n {
                        queue.push(&mut jobs);
                    }
                }
                next += 1;
            }
            queue.push(&mut jobs);
            // The next slot may already be complete, including a full
            // window of hits with no workers that hand in anything.
            if ready[start % window].is_none() {
                queue.take(start, &mut results);
                for (index, result) in results.drain(..) {
                    ready[index % window] = Some(result);
                }
            }
            while let Some(result) = ready[start % window].take() {
                publish(start, result, &mut pending)?;
                start += 1;
            }
        }
        Ok(())
    })
}

/// Run `body` on this thread while workers do independent jobs, of which no
/// more than `ahead` wait to be published. One worker starts only when the
/// body asks for the results, so that the body has a core for itself.
///
/// The body publishes in the order of the jobs, whatever the number of
/// workers, so what it makes does not depend on them.
pub fn beside<T: Send, R>(
    count: usize,
    threads: usize,
    ahead: usize,
    work: impl Fn(usize) -> T + Sync,
    body: impl FnOnce(Beside<'_, T>) -> R,
) -> R {
    let n = workers(threads).min(count);
    if n < 2 {
        let mut next = 0..count;
        return body(Beside(&mut || next.next().map(|i| (i, work(i)))));
    }
    let queue = Queue::new(n);
    let window = ahead.max(AHEAD * n).min(count);
    let worker = || queue.work(|| &work);
    pool::beside(n - 1, &worker, |crew| {
        let _close = Close(&queue);
        queue.push(&mut (0..window).map(|i| (i, i)).collect());
        let mut ready = (0..window).map(|_| None).collect::<Vec<_>>();
        let mut results = Vec::new();
        let (mut start, mut next, mut last) = (0, window, Some(()));
        body(Beside(&mut || {
            if start == count {
                return None;
            }
            if last.take().is_some() {
                crew.start(1);
            }
            // in groups, since each push can wake a worker
            if next < count && next - start <= window / 2 {
                let to = count.min(start + window);
                queue.push(&mut (next..to).map(|i| (i, i)).collect());
                next = to;
            }
            if ready[start % window].is_none() {
                queue.take(start, &mut results);
                for (index, result) in results.drain(..) {
                    ready[index % window] = Some(result);
                }
            }
            let result = ready[start % window].take().expect("an awaited result");
            start += 1;
            Some((start - 1, result))
        }))
    })
}

/// The results of the jobs that run beside a body, in order.
pub struct Beside<'a, T>(&'a mut dyn FnMut() -> Option<(usize, T)>);

impl<T> Iterator for Beside<'_, T> {
    type Item = (usize, T);
    fn next(&mut self) -> Option<Self::Item> {
        (self.0)()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn jobs_beside_a_body_are_published_in_order() {
        for (count, threads, ahead) in [
            (0, 4, 8),
            (1, 4, 8),
            (900, 1, 8),
            (900, 4, 8),
            (900, 4, 900),
        ] {
            let own = beside(
                count,
                threads,
                ahead,
                |i| i * 2,
                |rest| {
                    let mut seen = 0;
                    for (i, twice) in rest {
                        assert_eq!((i, twice), (seen, seen * 2));
                        seen += 1;
                    }
                    seen
                },
            );
            assert_eq!(own, count);
        }
        // a body that wants none of them ends without waiting for them all
        assert_eq!(beside(900, 4, 900, |i| i, |_| 7), 7);
        let lost =
            std::panic::catch_unwind(|| beside(9, 2, 9, |i| assert_ne!(i, 5), |rest| rest.count()));
        assert!(lost.is_err());
    }

    #[test]
    fn jobs_beside_a_body_start_before_it_asks_for_them() {
        let (send, receive) = mpsc::channel();
        beside(
            2,
            2,
            2,
            move |i| send.send(i).unwrap(),
            |rest| {
                receive.recv().unwrap();
                assert_eq!(rest.count(), 2);
            },
        );
    }
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::mpsc;

    #[test]
    fn workers_keep_private_state_and_stop_after_a_panic() {
        use std::rc::Rc;
        let mut forks = 0;
        let mut published = vec![];
        ordered_with(
            30,
            2,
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
                || || -> fn(usize) { panic!("init") },
                |_, _| Ok::<_, ()>(()),
            )
            .unwrap();
        });
        assert!(result.is_err());
    }

    #[test]
    fn the_reducer_sleeps_while_the_workers_have_enough_to_do() {
        // How many results there are when the reducer that awaits the second
        // one is woken.
        let results = |jobs: usize| {
            let queue = Queue {
                state: Mutex::new(State {
                    jobs: (0..jobs).map(|i| (i, i)).collect(),
                    over: false,
                    idle: 0,
                    results: vec![],
                    reducer: Reducer::Awaits(1),
                    panic: None,
                }),
                ready: Condvar::new(),
                done: Condvar::new(),
                workers: 1,
            };
            let mut result = None;
            loop {
                result = queue.claim(result);
                let state = queue.state();
                if state.reducer == Reducer::Awake {
                    break state.results.len();
                }
            }
        };
        assert_eq!(results(100), TOGETHER);
        assert_eq!(results(5), 4);
        assert_eq!(results(3), 2);
    }

    #[test]
    fn each_job_runs_once_and_results_keep_their_order() {
        for n in [1, 2, 7, 16] {
            let calls = AtomicUsize::new(0);
            let mut outputs = vec![];
            ordered(
                513,
                n,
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

    #[test]
    fn ready_workers_can_advance_during_publication() {
        let (tx, rx) = mpsc::channel();
        ordered(
            8,
            2,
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
        let (send, receive) = mpsc::channel();
        let receive = Mutex::new(receive);
        let count = AtomicUsize::new(0);
        let result = ordered(
            1024,
            2,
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

    #[test]
    fn results_at_hand_keep_their_place_and_take_no_worker() {
        for threads in [1, 2, 4] {
            let mut asked = vec![];
            let mut results = vec![];
            let calls = Mutex::new(vec![]);
            ordered_with_replay(
                97,
                threads,
                |i| {
                    asked.push(i);
                    (!matches!(i, 17 | 18 | 54)).then_some(i)
                },
                |i| {
                    calls.lock().unwrap().push(i);
                    i
                },
                |i, result| {
                    assert_eq!(results.len(), i);
                    results.push(result);
                    Ok::<_, ()>(())
                },
            )
            .unwrap();
            assert_eq!(asked, (0..97).collect::<Vec<_>>());
            assert_eq!(results, asked);
            let mut calls = calls.into_inner().unwrap();
            calls.sort_unstable();
            assert_eq!(calls, [17, 18, 54]);
        }
    }

    #[test]
    fn a_pass_of_results_at_hand_stops_at_the_first_error() {
        for threads in [1, 2] {
            let mut asked = 0;
            let mut published = vec![];
            let result = ordered_with_replay(
                10_000,
                threads,
                |i| {
                    asked += 1;
                    Some(i)
                },
                |_| panic!("no job needs a worker"),
                |_, result| {
                    published.push(result);
                    if result == 1 { Err(result) } else { Ok(()) }
                },
            );
            assert_eq!(result, Err(1));
            assert_eq!(published, [0, 1]);
            assert!(asked <= AHEAD * threads);
        }
    }
}
