C=[
("wait-that-says-so","accept","Does a function that waits for a message list `&mut Suspend` and nothing else?","perm.suspend",'''
use std::sync::{Receiver, Stop};

fn total(inbox: &mut Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend) {
    let first = inbox.recv()?;
    let second = inbox.recv()?;
    Ok(first.wrapping_add(second))
}
'''),
("wait-that-does-not","reject","Can a function wait without saying so?","perm.suspend",'''
use std::sync::{Receiver, Stop};

fn next(inbox: &mut Receiver<u32>) -> Result<u32, Stop> { inbox.recv() }
''',"Suspend"),
("second-suspend","reject","Can a function make a second `Suspend` for itself?","perm.suspend",'''
fn two() needs(s: &mut Suspend) { let other = s.duplicate(); }
''',"duplicate"),
("own-lock","reject","Does a lock that is written outside std show that it may deadlock?","suspend.primitive",'''
use std::sync::{Acquire, Atomic};
use std::task::wait_until_woken;

pub struct Flag { taken: Atomic<bool> }
impl Flag {
    pub fn take(&self) needs(&mut Suspend) {
        while self.taken.swap(true, Acquire) { wait_until_woken(&self.taken, true); }
    }
}
''',"Deadlock"),
("semaphore-unmarked","reject","Does a function that takes a permit of a semaphore say that it may deadlock?","suspend.primitive",'''
use std::sync::{Permit, Semaphore, Stop};

fn enter(places: &Semaphore) -> Result<Permit, Stop> needs(&mut Suspend) { places.acquire() }
''',"Deadlock"),
("semaphore","accept","Can a program limit how many of its fibers do something at once?","suspend.primitive cancel.report",'''
use std::sync::{Semaphore, Stop};

fn with_a_place(places: &Semaphore, n: u32) -> Result<u32, Stop> needs(&mut Suspend, &Deadlock) {
    let place = places.acquire()?;
    let m = n.wrapping_add(1);
    place.release();
    Ok(m)
}
'''),
("own-lock-that-says-so","accept","Can a lock be written outside std, if it says that it may deadlock?","suspend.primitive",'''
use std::sync::{Acquire, Atomic, Release};
use std::task::{wait_until_woken, wake_one};

pub struct Flag { taken: Atomic<bool> }
impl Flag {
    pub fn take(&self) needs(&mut Suspend, &Deadlock) {
        while self.taken.swap(true, Acquire) { wait_until_woken(&self.taken, true); }
    }
    pub fn give_back(&self) {
        self.taken.store(false, Release);
        wake_one(&self.taken);
    }
}
'''),
("message-that-serves-as-a-lock","accept","Does `&Deadlock` show for a lock that is made of a channel?","suspend.primitive",'''
use std::sync::{Receiver, Sender, Stop};

pub struct Turn {}

// Whoever has the one `Turn` waits for `inbox` with it, so two of these can wait for each other.
fn with_the_turn(turns: &mut Receiver<Turn>, back: &Sender<Turn>, inbox: &mut Receiver<u32>) -> Result<u32, Stop>
    needs(&mut Suspend)
{
    let turn = turns.recv()?;
    let n = inbox.recv();
    let _ = back.send(turn);
    n
}
'''),
("one-function-for-both","accept","Is a function that waits the same one in a thread and in a fiber?","suspend.where fiber.run",'''
use std::fiber;
use std::sync::{Receiver, Stop};

fn next(inbox: &mut Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend) { inbox.recv() }

fn in_a_thread(mut inbox: Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend) { next(&mut inbox) }
fn in_a_fiber(mut inbox: Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend, &Spawn) {
    fiber::run([mut inbox] || needs(&mut Suspend) { next(&mut inbox) })
}
'''),
("run-without-suspend","reject","Does a function that runs a scheduler to its end say that it waits?","fiber.run",'''
use std::fiber;

fn start() -> u32 needs(&Spawn) { fiber::run(|| 1u32) }
''',"Suspend"),
("import-that-waits","accept","Can a fiber call a C function that waits?","suspend.foreign",'''
import c "db.h" {
    pub trusted "a connection may be used on any thread" struct db;
    trusted "waits for the server's answer"
    fn db_query(c: &mut db, n: u32) -> i32 needs(&mut Suspend, &Host);
}

fn ask(c: &mut db) -> i32 needs(&mut Suspend, &Host) { db_query(&mut c, 7) }
'''),
("import-that-waits-with-local-data","reject","Can a C function that waits be declared with data that has to stay on one thread?","suspend.foreign",'''
use std::rc::Rc;

import c "db.h" {
    trusted "waits for the server's answer"
    fn db_wait(n: Ptr<Rc<u32>>) needs(&mut Suspend, &Host);
}
''',"Send"),
("import-that-waits-with-a-right-of-its-thread","reject","Can a C function that waits be lent the right to start fibers on the thread of its caller?","suspend.foreign",'''
import c "db.h" {
    trusted "waits for the server's answer"
    fn db_wait(n: i32) -> i32 needs(&mut Suspend, &Schedule, &Host);
}
''',"Schedule"),
("import-that-waits-on-its-thread","accept","Can a C function that waits stay on the thread of its caller?","suspend.foreign",'''
use std::rc::Rc;
use std::thread::{Current, ThreadId};

import c "window.h" {
    trusted "waits for the next event of the window, which belongs to this thread"
    fn window_wait<t: ThreadId>(n: Ptr<Rc<u32>>) needs(&mut Suspend, &Current<t>, &Host);
}
'''),
("import-calls-back-into-a-wait","reject","Can a C function that says nothing about waiting be given a callback that waits?","suspend.foreign",'''
import c "each.h" {
    trusted "calls f with each number below n"
    fn each(n: u32, f: extern fn(u32));
}

fn rest() needs(&mut Suspend) {}
extern fn slow(n: u32) needs(&mut Suspend) { rest() }

fn all() { each(3, slow) }
''',"Suspend"),
("spawn-without-a-scheduler","reject","Can a function start a fiber where no scheduler runs?","fiber.schedule fiber.spawn",'''
use std::fiber;

fn start(a: u32) -> u32 needs(&mut Suspend, &Abort) {
    let f = fiber::spawn([a] || a).or_abort();
    f.join()
}
''',"Schedule"),
("two-fibers","accept","Can a function start a fiber, wait for something else, and then take the fiber's result?","fiber.spawn fiber.schedule fiber.run",'''
use std::fiber;
use std::sync::{Receiver, Stop};

fn both(mut a: Receiver<u32>, mut b: Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend, &Schedule, &Abort) {
    let left = fiber::spawn([mut a] || needs(&mut Suspend) { a.recv() }).or_abort();
    let right = b.recv();
    let left = left.join();
    Ok(left?.wrapping_add(right?))
}

fn start(a: Receiver<u32>, b: Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend, &Spawn, &Abort) {
    fiber::run([a, b] || needs(&mut Suspend, &Schedule, &Abort) { both(a, b) })
}
'''),
("fiber-forgotten","reject","Can a fiber's handle be lost on an early return?","fiber.spawn",'''
use std::fiber;
use std::sync::{Receiver, Stop};

fn both(mut b: Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend, &Schedule, &Abort) {
    let left = fiber::spawn(|| 1u32).or_abort();
    let right = b.recv()?;
    Ok(left.join().wrapping_add(right))
}
''',"`left`"),
("fiber-handle-to-a-thread","reject","Can another thread join a fiber?","fiber.spawn",'''
use std::fiber;
use std::thread::{spawn, Thread};

fn send(n: u32) -> Thread<u32> needs(&Schedule, &Spawn, &Abort) {
    let f = fiber::spawn([n] || n).or_abort();
    spawn([f] || needs(&mut Suspend) { f.join() }).or_abort()
}
''',"Send"),
("group","accept","Does an early return out of a group take care of its fibers?","fiber.group",'''
use std::fiber;
use std::sync::{Receiver, Stop};

fn both(mut a: Receiver<u32>, mut b: Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend, &Schedule, &Abort) {
    using fiber::group() as mut g {
        let left = g.spawn([mut a] || needs(&mut Suspend) { a.recv() }).or_abort();
        let right = b.recv()?;                 // on an error `left` is cancelled
        Ok(left.join()?.wrapping_add(right))
    }
}

fn all(inboxes: Vec<Receiver<u32>, Malloc>) needs(&mut Suspend, &Schedule, &Abort) {
    using fiber::group() as mut g {
        for mut inbox in inboxes { let _ = g.spawn([mut inbox] || needs(&mut Suspend) { inbox.recv() }).or_abort(); }
        g.wait();                              // let them all finish
    }
}
'''),
("value-opened-before-its-group","accept","Does a value whose `drop` waits for a group's fiber go after the group, on an error too?","fiber.group drop.waits",'''
use std::fiber;
use std::sync::{Receiver, Sender, Stop};

/// Its `drop` waits until every `Sender` for `ended` is gone.
pub struct Session { ended: Receiver<u32> }
impl Drop for Session {
    type Needs = ();
    type NeedsMut = Suspend;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { while let Ok(_) = self.ended.recv() {} }
}

fn serve(ended: Receiver<u32>, done: Sender<u32>, mut a: Receiver<u32>, mut b: Receiver<u32>) -> Result<u32, Stop>
    needs(&mut Suspend, &Schedule, &Abort)
{
    let s = Session { ended };                 // in the group's block its `drop` would wait forever
    using fiber::group() as mut g {
        let _ = g.spawn([mut a, done] || needs(&mut Suspend) { let r = a.recv(); drop(done); r }).or_abort();
        let n = b.recv()?;                     // on an error too: first the group ends, then `s` goes
        Ok(n)
    }
}
'''),
("group-handle-leaves","reject","Can a handle of a group's fiber leave the group's block?","fiber.group",'''
use std::fiber;

fn late(a: u32) -> u32 needs(&mut Suspend, &Schedule, &Abort) {
    let f = using fiber::group() as mut g { g.spawn([a] || a).or_abort() };
    f.join()
}
''',"`g`"),
("scoped-group-handle-leaves","reject","Can such a handle leave if the fiber uses what is lent for longer than the group lasts?","fiber.group",'''
use std::fiber;

fn late(a: &u32) -> u32 needs(&mut Suspend, &Schedule, &Abort) {
    using<k> a.lend() as x {
        let f = using fiber::scoped_group<k>() as mut g {
            g.spawn([x] || needs(&Alive<k>) { x.* }).or_abort()
        };
        f.join()
    }
}
''',"`f`"),
("first-answer-wins","accept","Does the end of a group's block stop the fiber whose answer came too late?","fiber.group select.first cancel.request",'''
use std::fiber;
use std::sync::{Receiver, Stop};
use std::task::{First, Turns};

fn either(mut a: Receiver<u32>, mut b: Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend, &Schedule, &Abort) {
    using fiber::group() as mut g {
        let mut left = g.spawn([mut a] || needs(&mut Suspend) { a.recv() }).or_abort();
        let mut right = g.spawn([mut b] || needs(&mut Suspend) { b.recv() }).or_abort();
        match Turns::new().select((&mut left, &mut right))? {
            First::A(_) => left.join(),            // no `g.wait()`: the end of the block cancels `right`
            First::B(_) => right.join(),
        }
    }
}
'''),
("group-result-that-must-be-used","reject","Can a group's fiber be ignored when its result must be used up?","fiber.group",'''
use std::fiber;

#[derive(!Discard)]
pub struct Ticket { id: u32 }

fn lose(id: u32) needs(&mut Suspend, &Schedule, &Abort) {
    using fiber::group() as mut g { let _ = g.spawn([id] || Ticket { id }).or_abort(); }
}
''',"Ticket"),
("group-over-lent-data","accept","Can the fibers of a group read what is lent to all of them?","fiber.group",'''
use std::fiber;

fn sum(xs: &[u32]) -> u32 {
    let mut n = 0u32;
    for i in 0..xs.len() { n = n.wrapping_add(xs[i]); }
    n
}

fn twice(xs: &[u32]) -> u32 needs(&mut Suspend, &Schedule, &Abort) {
    using<k> xs.lend() as r {
        using fiber::scoped_group<k>() as mut g {
            let a = g.spawn([r] || needs(&Alive<k>) { sum(&r.*) }).or_abort();
            let b = g.spawn([r] || needs(&Alive<k>) { sum(&r.*) }).or_abort();
            a.join().wrapping_add(b.join())
        }
    }
}
'''),
("pool","accept","Can fibers run on several threads at once?","fiber.pool",'''
use std::fiber;
use std::sync::{Atomic, Relaxed};

static DONE: Atomic<u32> = 0;

fn one() needs(&Globals) { let _ = DONE.fetch_add(1, Relaxed); }

fn work(jobs: u32) needs(&mut Suspend, &Spawn, &Abort, globals: &mut Globals) {
    using fiber::pool(8) as mut p {
        for _ in 0u32..jobs {
            let own = globals.duplicate();
            let _ = p.spawn([own] || one() # (&own)).or_abort();
        }
        p.wait();
    }
}
'''),
("pool-fiber-asks-for-its-thread","reject","Can a fiber that may move ask for the thread that it runs on?","fiber.pool",'''
use std::fiber;
use std::thread::{Current, ThreadId};

fn draw<t: ThreadId>() needs(&Current<t>) {}

fn wrong() needs(&mut Suspend, &Spawn, &Abort) {
    using fiber::pool(8) as mut p {
        let _ = p.spawn([]<t> || needs(&Current<t>) { draw<t>() }).or_abort();
    }
}
''',"Current"),
("fiber-on-its-starters-thread","accept","May a fiber do what has to be done on the thread of its starter?","fiber.spawn fiber.run",'''
use std::fiber;
use std::thread::{Current, ThreadId};

fn draw<t: ThreadId>() -> u32 needs(&Current<t>) { 1 }

fn both<t: ThreadId>() -> u32 needs(&mut Suspend, &Spawn, &Abort, &Current<t>) {
    fiber::run(|| needs(&mut Suspend, &Schedule, &Abort, &Current<t>) {
        let other = fiber::spawn_on<t>(|| draw<t>()).or_abort();
        draw<t>().wrapping_add(other.join())
    })
}
'''),
("fiber-asks-for-its-starters-thread","reject","Can a fiber that says nothing of its thread use what belongs to one?","fiber.spawn",'''
use std::fiber;
use std::thread::{Current, ThreadId};

fn draw<t: ThreadId>() -> u32 needs(&Current<t>) { 1 }

fn both<t: ThreadId>() -> u32 needs(&mut Suspend, &Schedule, &Abort, &Current<t>) {
    let other = fiber::spawn(|| needs(&Current<t>) { draw<t>() }).or_abort();
    other.join()
}
''',"Current"),
("fiber-asks-for-a-root","reject","Can a fiber be lent a permission by a starter that may return before it ends?","fiber.spawn",'''
use std::fiber;

fn check(n: u32) needs(&Abort) { assert!(n < 9); }

fn start(n: u32) needs(&mut Suspend, &Schedule, &Abort) {
    let f = fiber::spawn([n] || needs(&Abort) { check(n) }).or_abort();
    f.join()
}
''',"Abort"),
("pool-job-shares-without-a-lock","reject","Can fibers of a pool share data that is made for one thread?","fiber.pool fiber.local",'''
use std::fiber;
use std::sync::LocalMutex;

fn wrong(hits: LocalMutex<u32>) needs(&mut Suspend, &Spawn, &Abort) {
    using fiber::pool(8) as mut p {
        let _ = p.spawn([hits] || needs(&mut Suspend) { hits.set(1) }).or_abort();
    }
}
''',"Send"),
("deep-calls-that-wait","accept","Can a fiber call as deep as its input asks, with a wait at each step?","fiber.memory",'''
use std::sync::{Receiver, Stop};

#[decreases(n)]
fn sum(inbox: &mut Receiver<u32>, n: u32) -> Result<u32, Stop> needs(&mut Suspend) {
    if n == 0 { return Ok(0); }
    let first = inbox.recv()?;
    let rest = sum(&mut inbox, n - 1)?;
    Ok(first.wrapping_add(rest))
}
'''),
("shared-by-the-fibers-of-a-thread","accept","Can fibers of one thread change shared data without atomics?","fiber.local",'''
use std::sync::{LocalMutex, Receiver, Stop};

fn count(hits: &LocalMutex<u32>, inbox: &mut Receiver<u32>) -> Result<(), Stop> needs(&mut Suspend) {
    let n = inbox.recv()?;
    using hits.lock() as mut h { h.* = h.wrapping_add(n); }
    hits.set(hits.get().wrapping_add(1));
    Ok(())
}
'''),
("wait-with-shared-data-open","reject","Can a fiber wait while it has the data of its thread's fibers open?","fiber.local",'''
use std::sync::{LocalMutex, Receiver, Stop};

fn count(hits: &LocalMutex<u32>, inbox: &mut Receiver<u32>) -> Result<(), Stop> needs(&mut Suspend) {
    using hits.lock() as mut h { h.* = inbox.recv()?; }
    Ok(())
}
''',"Suspend"),
("set-while-open","reject","Can a value be replaced while a block has it open?","fiber.local",'''
use std::sync::LocalMutex;

fn wrong(hits: &LocalMutex<u32>) -> u32 needs(&mut Suspend) {
    using hits.lock() as h {
        hits.set(0);
        h.*
    }
}
''',"Suspend"),
("cancelled-while-sending","accept","If a fiber is cancelled while it sends, does it have the message back?","cancel.report cancel.request",'''
use std::sync::{Receiver, Sender, Stop};

#[derive(!Discard)]
pub struct Job { id: u32 }
fn save(j: Job) { let Job { id: _ } = j; }

fn forward(inbox: &mut Receiver<Job>, out: &Sender<Job>) -> Result<(), Stop> needs(&mut Suspend) {
    loop {
        let job = inbox.recv()?;
        if let Err(back) = out.send(job) {
            let why = back.why();
            save(back.into_value());
            return Err(why);
        }
    }
}
'''),
("cancel-a-thread","accept","Can a thread that waits for a message be told to stop?","cancel.thread cancel.request",'''
use std::sync::{Receiver, Stop};
use std::thread::spawn;

fn start_and_stop(mut inbox: Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend, &Spawn, &Abort) {
    let mut worker = spawn([mut inbox] || needs(&mut Suspend) { inbox.recv() }).or_abort();
    worker.cancel();
    worker.join()
}
'''),
("job-lost-when-cancelled","reject","Can a fiber lose a message that must be used up, because a send was cancelled?","cancel.report cancel.request",'''
use std::sync::{Receiver, Sender, Stop};

#[derive(!Discard)]
pub struct Job { id: u32 }

fn forward(inbox: &mut Receiver<Job>, out: &Sender<Job>) -> Result<(), Stop> needs(&mut Suspend) {
    let job = inbox.recv()?;
    if let Err(back) = out.send(job) { return Err(back.why()); }
    Ok(())
}
''',"`back`"),
("time-limit-and-cleanup","accept","Can work have a time limit, and its cleanup some time after that?","cancel.scopes",'''
use std::sync::{Receiver, Sender, Stop};
use std::task::{cancelled, shield, timeout};
use std::time::Duration;

fn ask(inbox: &mut Receiver<u32>, bye: &Sender<u32>) -> Option<u32> needs(&mut Suspend, &Clock) {
    let got = using timeout(Duration::secs(5)) as t { inbox.recv() };
    using shield(Duration::millis(200)) as s { let _ = bye.send(0); }
    got.ok()
}

fn count(n: u64) -> u64 needs(&mut Suspend) {
    let mut i = 0u64;
    while i < n && !cancelled() { i = i.wrapping_add(1); }
    i
}
'''),
("time-limit-without-a-clock","reject","Does a function with a time limit say that it reads the clock?","cancel.scopes",'''
use std::sync::{Receiver, Stop};
use std::task::timeout;
use std::time::Duration;

fn ask(inbox: &mut Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend) {
    using timeout(Duration::secs(5)) as t { inbox.recv() }
}
''',"Clock"),
("end-the-process-if-stuck","accept","Can a program give its fibers ten seconds to stop, and then end itself?","cancel.abort",'''
use std::fiber;
use std::task::abort_after;
use std::time::Duration;

fn serve() needs(&mut Suspend, &Schedule, &Clock, &Abort, &Spawn) {
    using fiber::group() as mut g {
        let _ = g.spawn(|| ()).or_abort();
        using abort_after(Duration::secs(10)) as w {
            g.cancel();
            g.wait();
        }
    }
}
'''),
("end-the-process-unmarked","reject","Does a function that may end the process when it is stuck say so?","cancel.abort",'''
use std::sync::{Receiver, Stop};
use std::task::abort_after;
use std::time::Duration;

fn ask(inbox: &mut Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend, &Clock, &Spawn) {
    using abort_after(Duration::secs(10)) as w { inbox.recv() }
}
''',"Abort"),
("select","accept","Can a function wait for the first of a message and a tick?","select.first select.source",'''
use std::sync::{Receiver, Stop};
use std::task::{First, Turns};
use std::time::Interval;

fn next(turns: &mut Turns, inbox: &mut Receiver<u32>, tick: &mut Interval) -> Result<Option<u32>, Stop>
    needs(&mut Suspend)
{
    match turns.select((&mut inbox, &mut tick))? {
        First::A(Some(msg)) => Ok(Some(msg)),
        First::A(None) => Err(Stop::Closed),          // nobody can send any more
        First::B(_) => Ok(None),
    }
}
'''),
("select-after-the-senders-are-gone","accept","Can a loop go on with its timer when nobody can send to its receiver any more?","select.source select.first",'''
use std::sync::{Receiver, Stop};
use std::task::{First, Turns};
use std::time::Interval;

fn count(mut inbox: Option<Receiver<u32>>, tick: &mut Interval) -> Result<u32, Stop> needs(&mut Suspend) {
    let mut n = 0u32;
    let mut turns = Turns::new();
    while n < 100 {
        match turns.select((&mut inbox, &mut tick))? {
            First::A(Some(_)) => { n = n.wrapping_add(1); }
            First::A(None) => { inbox = None; }        // it would be ready each time, and the loop never wait
            First::B(_) => { n = n.wrapping_add(1); }
        }
    }
    Ok(n)
}
'''),
("own-source","accept","Can a type that is written outside std take part in `select`?","select.source select.first",'''
use std::sync::{Receiver, Stop};
use std::task::{First, Source, Turns, Waiter};
use std::time::Interval;

// Ticks a number of times, and then never again.
pub struct Ticks { left: u32, timer: Interval }
impl Source for Ticks {
    type Item = ();
    fn try_take(&mut self) -> Option<()> needs(&mut Suspend) {
        if self.left == 0 { return None; }
        let tick = self.timer.try_take()?;
        self.left = self.left.wrapping_sub(1);
        Some(tick)
    }
    fn watch(&mut self, w: &mut Waiter) needs(&mut Suspend) {
        if self.left > 0 { self.timer.watch(&mut w); }
    }
}

fn next(turns: &mut Turns, inbox: &mut Receiver<u32>, ticks: &mut Ticks) -> Result<Option<u32>, Stop>
    needs(&mut Suspend)
{
    match turns.select((&mut inbox, &mut ticks))? {
        First::A(msg) => Ok(msg),
        First::B(_) => Ok(None),
    }
}
'''),
("join-with-a-limit","accept","Can a fiber stop waiting for another one after some time?","select.source cancel.report",'''
use std::fiber::Fiber;
use std::task::{First, Turns};
use std::time::Interval;

fn limited(mut f: Fiber<u32>, limit: &mut Interval) -> u32 needs(&mut Suspend) {
    match Turns::new().select((&mut f, &mut limit)) {
        Ok(First::A(_)) => {}
        Ok(First::B(_)) => f.cancel(),
        Err(_) => f.cancel(),
    }
    f.join()                    // as long as `f` takes to notice: a limit for that is `abort_after`
}
'''),
("select-on-a-number","reject","Can `select` wait for something that nothing can wake it for?","select.source",'''
use std::sync::{Receiver, Stop};
use std::task::{First, Turns};

fn next(inbox: &mut Receiver<u32>, n: &mut u32) -> Result<First<Option<u32>, u32>, Stop> needs(&mut Suspend) {
    Turns::new().select((&mut inbox, &mut n))
}
''',"Source"),
("select-without-suspend","reject","Does a function that waits for the first of two things say that it waits?","select.first",'''
use std::sync::{Receiver, Stop};
use std::task::{First, Turns};

fn next(a: &mut Receiver<u32>, b: &mut Receiver<u32>) -> Result<First<Option<u32>, Option<u32>>, Stop> {
    Turns::new().select((&mut a, &mut b))
}
''',"Suspend"),
("select-three","accept","Can a function wait for the first of three things?","select.first",'''
use std::sync::{Receiver, Stop};
use std::task::{First3, Turns};
use std::time::Interval;

fn next(turns: &mut Turns, a: &mut Receiver<u32>, b: &mut Receiver<bool>, tick: &mut Interval) -> Result<u32, Stop>
    needs(&mut Suspend)
{
    match turns.select((&mut a, &mut b, &mut tick))? {
        First3::A(Some(n)) => Ok(n),
        First3::B(Some(yes)) => Ok(if yes { 1 } else { 0 }),
        First3::C(_) => Ok(0),
        First3::A(None) => Err(Stop::Closed),
        First3::B(None) => Err(Stop::Closed),
    }
}
'''),
("select-shares-between-busy-sources","accept","Does a loop take from two receivers in turn when both always have something?","select.turns",'''
use std::sync::{Receiver, Stop};
use std::task::{First, Turns};

fn total(orders: &mut Receiver<u32>, refunds: &mut Receiver<u32>, rounds: u32) -> Result<u32, Stop> needs(&mut Suspend) {
    let mut turns = Turns::new();                      // kept over the loop
    let mut sum = 0u32;
    for _ in 0u32..rounds {
        match turns.select((&mut orders, &mut refunds))? {
            First::A(Some(n)) => { sum = sum.wrapping_add(n); }
            First::B(Some(n)) => { sum = sum.wrapping_sub(n); }
            First::A(None) => return Err(Stop::Closed),
            First::B(None) => return Err(Stop::Closed),
        }
    }
    Ok(sum)
}
'''),
("select-urgent-first","accept","Can a loop always take from one receiver first?","select.turns",'''
use std::sync::{Receiver, Stop};
use std::task::{First, Turns};

fn serve(urgent: &mut Receiver<u32>, normal: &mut Receiver<u32>, rounds: u32) -> Result<u32, Stop> needs(&mut Suspend) {
    let mut late = 0u32;
    for _ in 0u32..rounds {
        match Turns::new().select((&mut urgent, &mut normal))? {      // a new one each time: the first listed wins
            First::A(Some(_)) => {}
            First::B(Some(_)) => { late = late.wrapping_add(1); }
            First::A(None) => return Err(Stop::Closed),
            First::B(None) => return Err(Stop::Closed),
        }
    }
    Ok(late)
}
'''),
("select-with-turns-it-cannot-change","reject","Can `select` use a `Turns` that is lent for reading only?","select.turns",'''
use std::sync::{Receiver, Stop};
use std::task::{First, Turns};

fn next(turns: &Turns, a: &mut Receiver<u32>, b: &mut Receiver<u32>) -> Result<First<Option<u32>, Option<u32>>, Stop>
    needs(&mut Suspend)
{
    turns.select((&mut a, &mut b))
}
''',"turns"),
("yield-in-a-long-computation","accept","Can a fiber let the others run in the middle of a long computation?","fiber.yield",'''
use std::task::yield_now;

fn checksum(bytes: &[u8]) -> u32 needs(&mut Suspend) {
    let mut sum = 0u32;
    for i in 0..bytes.len() {
        sum = sum.rotate_left(5).wrapping_add(bytes[i] as u32);
        if i % 65536 == 65535 { yield_now(); }
    }
    sum
}
'''),
("yield-unmarked","reject","Does a function that lets other fibers run say so?","fiber.yield",'''
use std::task::yield_now;

fn spin(rounds: u32) { for _ in 0u32..rounds { yield_now(); } }
''',"Suspend"),
("yield-in-a-lock-block","reject","Can a fiber let the others run while a block has their shared data open?","fiber.yield",'''
use std::sync::LocalMutex;
use std::task::yield_now;

fn add(total: &LocalMutex<u32>, xs: &[u32]) needs(&mut Suspend) {
    using total.lock() as mut t {
        for i in 0..xs.len() {
            t.* = t.*.wrapping_add(xs[i]);
            yield_now();
        }
    }
}
''',"Suspend"),
("drop-that-waits","accept","Can a value say goodbye to the other side when it goes out of scope?","drop.waits",'''
use std::sync::Sender;

pub struct Session { out: Sender<u32> }
impl Drop for Session {
    type Needs = ();
    type NeedsMut = Suspend;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = self.out.send(0); }
}

fn use_it(out: Sender<u32>) needs(&mut Suspend) {
    let s = Session { out };
}
'''),
("drop-that-waits-in-a-lock-block","reject","Can a value whose cleanup waits go out of scope while a lock is held?","drop.waits",'''
use std::sync::{Mutex, Sender};

pub struct Session { out: Sender<u32> }
impl Drop for Session {
    type Needs = ();
    type NeedsMut = Suspend;
    type Gives = ();
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = self.out.send(0); }
}

fn wrong(total: &Mutex<u32>, out: Sender<u32>) needs(&mut Suspend) {
    using total.lock() as mut n {
        let s = Session { out };
        n.* = 0;
    }
}
''',"Suspend"),
("writer-not-finished","reject","Can bytes in a buffered writer be lost because nobody finished it?","drop.waits",'''
use std::fs::File;
use std::io::{BufWriter, IoError, Write};

fn save(f: File) -> Result<(), IoError> needs(&mut Suspend, &Heap, &Abort) {
    let mut w = BufWriter::new(f).or_abort();
    w.write_all(&b"done"[..])?;
    Ok(())
}
''',"`w`"),
("scope-whose-exit-waits","accept","Can the end of a user's block send a message?","ops.using.needs",'''
use std::lifetime::Scope;
use std::sync::Sender;

#[derive(Logical)]
pub struct Entry {}

pub struct Announced { out: Sender<u32> }
impl Scope for Announced {
    type Key = Entry;
    type Inside<k: Entry> = ();
    type Held<k: Entry> = ();
    type Needs = ();
    type NeedsMut = Suspend;
    type Holds = ();
    logic fn entered<k: Entry>(s: ModelOf<Announced>, x: ()) -> Prop { true }
    fn enter(&self) -> (k: Entry, x: ()) needs(&Needs, &mut NeedsMut, &mut Holds)
        gives(Held<k>, @(Self::entered<k>(self, x))) { (Entry {}, ()) }
    fn exit<k: Entry>(&self) needs(Held<k>, &Needs, &mut NeedsMut, &mut Holds) { let _ = self.out.send(0); }
}

fn work(a: &Announced) -> u32 needs(&mut Suspend) { using a { 7 } }
'''),
("block-that-waits-holding-suspend","reject","Can the body of a user's block wait, if the block holds `Suspend` until its end?","ops.using.needs",'''
use std::lifetime::Scope;
use std::sync::{Receiver, Stop};

#[derive(Logical)]
pub struct Entry {}

pub struct Quietly {}
impl Scope for Quietly {
    type Key = Entry;
    type Inside<k: Entry> = ();
    type Held<k: Entry> = ();
    type Needs = ();
    type NeedsMut = ();
    type Holds = Suspend;
    logic fn entered<k: Entry>(s: ModelOf<Quietly>, x: ()) -> Prop { true }
    fn enter(&self) -> (k: Entry, x: ()) needs(&Needs, &mut NeedsMut, &mut Holds)
        gives(Held<k>, @(Self::entered<k>(self, x))) { (Entry {}, ()) }
    fn exit<k: Entry>(&self) needs(Held<k>, &Needs, &mut NeedsMut, &mut Holds) {}
}

fn work(q: &Quietly, inbox: &mut Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend) {
    using q { inbox.recv() }
}
''',"Suspend"),
("scope-exit-without-what-it-needs","reject","Can a block be entered whose end needs a permission that the function lacks?","ops.using.needs",'''
use std::fiber;

fn start() needs(&Schedule, &Abort) {
    using fiber::group() as mut g { let _ = g.spawn(|| ()).or_abort(); }
}
''',"Suspend"),
]
