//! Threads that stay between passes. An edit goes through many short passes,
//! and starting a thread for each took longer than what the thread then did.
use std::any::Any;
use std::collections::VecDeque;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

/// How long a thread waits for more work before it ends.
const STAYS: Duration = Duration::from_secs(20);

type Work<'a> = dyn Fn() -> Thread + Sync + 'a;

/// What a call says of the thread it ran on.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Thread {
    Stays,
    /// It caught a panic, and what that left in thread-local state is
    /// unknown.
    Ends,
}

/// Lets a body ask for more calls.
pub(crate) struct Crew<'a>(&'a Arc<Calls>);

impl Crew<'_> {
    pub(crate) fn start(&self, helpers: usize) {
        start(self.0, helpers);
    }
}

/// The calls of one [`beside`].
struct Calls {
    /// Borrowed from the caller of [`beside`], which outlives every call.
    work: &'static Work<'static>,
    state: Mutex<Progress>,
    ended: Condvar,
}

#[derive(Default)]
struct Progress {
    running: usize,
    /// No call may start any more.
    closed: bool,
    panic: Option<Box<dyn Any + Send>>,
}

#[derive(Default)]
struct Pool {
    /// One entry per call that no thread has taken yet.
    waiting: VecDeque<Arc<Calls>>,
    idle: usize,
}

static POOL: Mutex<Pool> = Mutex::new(Pool {
    waiting: VecDeque::new(),
    idle: 0,
});
static READY: Condvar = Condvar::new();

/// No code of a caller runs under these locks.
fn lock<T>(of: &Mutex<T>) -> MutexGuard<'_, T> {
    of.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Call `work` on up to `helpers` other threads while `body` runs here. All
/// calls have ended when this returns. One that has not started when `body`
/// ends is left out, so `body` must not count on more of them than it waits
/// for. A panic in a call is resumed here, unless `body` panics itself.
pub(crate) fn beside<R>(helpers: usize, work: &Work<'_>, body: impl FnOnce(Crew<'_>) -> R) -> R {
    // SAFETY: only the lifetime changes. `Calls::run` uses `work` only after
    // it has counted itself in `running` with `closed` unset, and `Close`
    // sets `closed` and waits until `running` is zero. It does so before this
    // function returns or unwinds, so while `work` is still borrowed. A
    // `Calls` that lives longer, in a thread about to drop it, never looks at
    // `work` again.
    let work = unsafe { std::mem::transmute::<&Work<'_>, &'static Work<'static>>(work) };
    let calls = Arc::new(Calls {
        work,
        state: Mutex::default(),
        ended: Condvar::new(),
    });
    let close = Close(&calls);
    start(&calls, helpers);
    let result = body(Crew(&calls));
    drop(close);
    let panic = lock(&calls.state).panic.take();
    match panic {
        Some(panic) => resume_unwind(panic),
        None => result,
    }
}

fn start(calls: &Arc<Calls>, helpers: usize) {
    let missing = {
        let mut pool = lock(&POOL);
        pool.waiting.extend((0..helpers).map(|_| calls.clone()));
        pool.waiting.len().saturating_sub(pool.idle)
    };
    for _ in 0..helpers.saturating_sub(missing) {
        READY.notify_one();
    }
    for _ in 0..missing.min(helpers) {
        std::thread::spawn(serve);
    }
}

/// Take calls until none has come for a while.
fn serve() {
    let mut pool = lock(&POOL);
    loop {
        while let Some(calls) = pool.waiting.pop_front() {
            drop(pool);
            if calls.run() == Thread::Ends {
                return;
            }
            drop(calls);
            pool = lock(&POOL);
        }
        pool.idle += 1;
        let empty = |pool: &mut Pool| pool.waiting.is_empty();
        let (woken, timeout) = READY
            .wait_timeout_while(pool, STAYS, empty)
            .unwrap_or_else(PoisonError::into_inner);
        pool = woken;
        pool.idle -= 1;
        if timeout.timed_out() {
            return;
        }
    }
}

impl Calls {
    fn run(&self) -> Thread {
        {
            let mut state = lock(&self.state);
            if state.closed {
                return Thread::Stays;
            }
            state.running += 1;
        }
        let result = catch_unwind(AssertUnwindSafe(self.work));
        let mut state = lock(&self.state);
        state.running -= 1;
        if state.running == 0 {
            self.ended.notify_all();
        }
        result.unwrap_or_else(|panic| {
            state.panic.get_or_insert(panic);
            Thread::Ends
        })
    }
}

struct Close<'a>(&'a Arc<Calls>);

impl Drop for Close<'_> {
    fn drop(&mut self) {
        lock(&POOL)
            .waiting
            .retain(|calls| !Arc::ptr_eq(calls, self.0));
        let mut state = lock(&self.0.state);
        state.closed = true;
        while state.running > 0 {
            state = (self.0.ended.wait(state)).unwrap_or_else(PoisonError::into_inner);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Barrier;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn as_many_calls_run_at_once_as_were_asked_for() {
        for helpers in [1, 3, 8] {
            for _ in 0..200 {
                let all = Barrier::new(helpers + 1);
                let work = || {
                    all.wait();
                    Thread::Stays
                };
                beside(helpers, &work, |_| work());
            }
        }
    }

    #[test]
    fn no_call_outlives_what_it_borrows() {
        let ran = AtomicUsize::new(0);
        for round in 0..5000 {
            let mut local = [round; 8];
            let work = || {
                assert!(local.iter().all(|&x| x == round));
                ran.fetch_add(1, Ordering::Relaxed);
                Thread::Stays
            };
            beside(2, &work, |crew| crew.start(1));
            local.fill(usize::MAX);
        }
        assert!(ran.into_inner() <= 15_000);
    }

    #[test]
    fn a_call_can_ask_for_calls() {
        let all = Barrier::new(3);
        let inner = || {
            let both = Barrier::new(2);
            let meet = || {
                both.wait();
                Thread::Stays
            };
            beside(1, &meet, |_| meet());
            all.wait();
            Thread::Stays
        };
        beside(2, &inner, |_| inner());
    }

    #[test]
    fn panics_reach_the_caller_and_later_work_still_runs() {
        for _ in 0..50 {
            let started = Barrier::new(2);
            let work = || {
                started.wait();
                panic!("from a call");
            };
            let call = AssertUnwindSafe(|| beside(1, &work, |_| started.wait().is_leader()));
            let panic = catch_unwind(call).unwrap_err();
            assert_eq!(panic.downcast_ref(), Some(&"from a call"));

            let body =
                AssertUnwindSafe(|| beside(2, &|| Thread::Stays, |_| panic!("from the body")));
            let panic = catch_unwind(body).unwrap_err();
            assert_eq!(panic.downcast_ref(), Some(&"from the body"));
        }
        let both = Barrier::new(2);
        let meet = || {
            both.wait();
            Thread::Ends
        };
        beside(1, &meet, |_| meet());
    }
}
