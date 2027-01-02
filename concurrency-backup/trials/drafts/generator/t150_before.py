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
use std::sync::{Acquire, Atomic, Relaxed};
use std::task::wait_until_woken;

pub struct Flag { taken: Atomic<bool> }
impl Flag {
    pub fn take(&self) needs(&mut Suspend) {
        while self.taken.swap(true, Acquire) { wait_until_woken(&self.taken, true); }
    }
}
''',"Deadlock"),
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
    fn db_query(c: &mut db, n: u32) -> i32 needs(&mut Suspend);
}

fn ask(c: &mut db) -> i32 needs(&mut Suspend) { db_query(&mut c, 7) }
'''),
("import-calls-back-into-a-wait","reject","Can a C function that says nothing about waiting be given a callback that waits?","suspend.foreign",'''
import c "each.h" {
    trusted "calls f with each number below n"
    fn each(n: u32, f: extern fn(u32));
}

extern fn slow(n: u32) needs(&mut Suspend, &Clock) { std::time::sleep(std::time::Duration::millis(1)); }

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
''',"left"),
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

fn all(inboxes: Vec<Receiver<u32>, Malloc>) needs(&mut Suspend, &Schedule, &Abort, &mut Malloc) {
    using fiber::group() as mut g {
        for mut inbox in inboxes { g.spawn([mut inbox] || needs(&mut Suspend) { inbox.recv() }).or_abort(); }
        g.wait();                              // let them all finish
    }
}
'''),
("group-handle-leaves","reject","Can a handle of a group's fiber leave the group's block?","fiber.group",'''
use std::fiber;

fn late(a: u32) -> u32 needs(&mut Suspend, &Schedule, &Abort) {
    let f = using fiber::group() as mut g { g.spawn([a] || a).or_abort() };
    f.join()
}
''',"g"),
("group-result-that-must-be-used","reject","Can a group's fiber be ignored when its result must be used up?","fiber.group",'''
use std::fiber;

#[derive(!Discard)]
pub struct Ticket { id: u32 }

fn lose(id: u32) needs(&mut Suspend, &Schedule, &Abort) {
    using fiber::group() as mut g { g.spawn([id] || Ticket { id }).or_abort(); }
}
''',"Ticket"),
("group-over-lent-data","accept","Can the fibers of a group read what is lent to all of them?","fiber.group",'''
use std::fiber;

fn sum(xs: &[u32]) -> u32 { xs.iter().copied().fold(0, |a, b| a.wrapping_add(b)) }

fn twice(xs: &[u32]) -> u32 needs(&mut Suspend, &Schedule, &Abort) {
    using<k> xs.lend() as r {
        using fiber::scoped_group() as mut g {
            let a = g.spawn([r] || needs(&Alive<k>) { sum(&r.deref()) }).or_abort();
            let b = g.spawn([r] || needs(&Alive<k>) { sum(&r.deref()) }).or_abort();
            a.join().wrapping_add(b.join())
        }
    }
}
'''),
("pool","accept","Can fibers run on several threads at once?","fiber.pool",'''
use std::fiber;
use std::sync::{Atomic, Relaxed};

static DONE: Atomic<u32> = 0;

fn work(jobs: u32) needs(&mut Suspend, &Spawn, &Abort, globals: &mut Globals) {
    using fiber::pool(8) as mut p {
        for _ in 0u32..jobs {
            let own = globals.duplicate();
            p.spawn([own] || { DONE.fetch_add(1, Relaxed) # (&own); }).or_abort();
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
        p.spawn(|| draw()).or_abort();
    }
}
''',"Current"),
("fiber-on-its-starters-thread","accept","May a fiber do what has to be done on the thread of its starter?","fiber.spawn fiber.run",'''
use std::fiber;
use std::thread::{Current, ThreadId};

fn draw<t: ThreadId>() -> u32 needs(&Current<t>) { 1 }

fn both<t: ThreadId>() -> u32 needs(&mut Suspend, &Spawn, &Abort, &Current<t>) {
    fiber::run(|| needs(&mut Suspend, &Schedule, &Abort, &Current<t>) {
        let other = fiber::spawn(|| needs(&Current<t>) { draw<t>() }).or_abort();
        draw<t>().wrapping_add(other.join())
    })
}
'''),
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
        p.spawn([hits] || needs(&mut Suspend) { hits.set(1) }).or_abort();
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
    using hits.lock() as mut h { h = h.wrapping_add(n); }
    hits.set(hits.get().wrapping_add(1));
    Ok(())
}
'''),
("wait-with-shared-data-open","reject","Can a fiber wait while it has the data of its thread's fibers open?","fiber.local",'''
use std::sync::{LocalMutex, Receiver, Stop};

fn count(hits: &LocalMutex<u32>, inbox: &mut Receiver<u32>) -> Result<(), Stop> needs(&mut Suspend) {
    using hits.lock() as mut h { h = inbox.recv()?; }
    Ok(())
}
''',"Suspend"),
("set-while-open","reject","Can a value be replaced while a block has it open?","fiber.local",'''
use std::sync::LocalMutex;

fn wrong(hits: &LocalMutex<u32>) -> u32 needs(&mut Suspend) {
    using hits.lock() as h {
        hits.set(0);
        h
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
''',"back"),
("time-limit-and-cleanup","accept","Can work have a time limit, and its cleanup some time after that?","cancel.scopes",'''
use std::sync::{Receiver, Sender, Stop};
use std::task::{cancelled, shield, timeout};
use std::time::Duration;

fn ask(inbox: &mut Receiver<u32>, bye: &Sender<u32>) -> Option<u32> needs(&mut Suspend, &Clock) {
    let got = using timeout(Duration::secs(5)) as t { inbox.recv() };
    using shield(Duration::millis(200)) as s { bye.send(0).ok(); }
    got.ok()
}

fn count(n: u64) -> u64 {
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
        g.spawn(|| ()).or_abort();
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
use std::task::{select, First};
use std::time::Interval;

fn next(inbox: &mut Receiver<u32>, tick: &mut Interval) -> Result<Option<u32>, Stop> needs(&mut Suspend) {
    match select(&mut inbox, &mut tick)? {
        First::A(msg) => Ok(Some(msg)),
        First::B(_) => Ok(None),
    }
}
'''),
("own-source","accept","Can a type that is written outside std take part in `select`?","select.source select.first",'''
use std::sync::{Receiver, Stop};
use std::task::{select, First, Source, Waiter};
use std::time::{Duration, Instant, Interval};

// Gives something when nothing has touched it for a while.
pub struct Quiet { last: Instant, wait: Duration, timer: Interval }
impl Source for Quiet {
    type Item = ();
    fn try_take(&mut self) -> Option<()> { self.timer.try_take().map(|_| ()) }
    fn watch(&mut self, w: &mut Waiter) { self.timer.watch(&mut w); }
}

fn next(inbox: &mut Receiver<u32>, quiet: &mut Quiet) -> Result<Option<u32>, Stop> needs(&mut Suspend) {
    match select(&mut inbox, &mut quiet)? {
        First::A(msg) => Ok(Some(msg)),
        First::B(_) => Ok(None),
    }
}
'''),
("select-on-a-number","reject","Can `select` wait for something that nothing can wake it for?","select.source",'''
use std::sync::{Receiver, Stop};
use std::task::{select, First};

fn next(inbox: &mut Receiver<u32>, n: &mut u32) -> Result<First<u32, u32>, Stop> needs(&mut Suspend) {
    select(&mut inbox, &mut n)
}
''',"Source"),
("select-without-suspend","reject","Does a function that waits for the first of two things say that it waits?","select.first",'''
use std::sync::{Receiver, Stop};
use std::task::{select, First};

fn next(a: &mut Receiver<u32>, b: &mut Receiver<u32>) -> Result<First<u32, u32>, Stop> {
    select(&mut a, &mut b)
}
''',"Suspend"),
("drop-that-waits","accept","Can a value say goodbye to the other side when it goes out of scope?","drop.waits",'''
use std::sync::Sender;

pub struct Session { out: Sender<u32> }
impl Drop for Session {
    type Needs = ();
    type NeedsMut = Suspend;
    type Gives = ();
    fn drop(&mut self) needs(&mut Suspend) { self.out.send(0).ok(); }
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
    fn drop(&mut self) needs(&mut Suspend) { self.out.send(0).ok(); }
}

fn wrong(total: &Mutex<u32>, out: Sender<u32>) needs(&mut Suspend) {
    using total.lock() as mut n {
        let s = Session { out };
        n = 0;
    }
}
''',"Suspend"),
("writer-not-finished","reject","Can bytes in a buffered writer be lost because nobody finished it?","drop.waits",'''
use std::fs::File;
use std::io::{BufWriter, IoError};

fn save(f: File) -> Result<(), IoError> needs(&mut Suspend, &mut Malloc, &Abort) {
    let mut w = BufWriter::new(f).or_abort();
    w.write(b"done")?;
    Ok(())
}
''',"w"),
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
    type ExitNeeds = ();
    type ExitNeedsMut = Suspend;
    logic fn entered<k: Entry>(s: ModelOf<Announced>, x: ()) -> Prop { true }
    fn enter(&self) -> (k: Entry, x: ()) gives((), @(Self::entered<k>(self, x))) { (Entry {}, ()) }
    fn exit<k: Entry>(&self) needs((), &mut Suspend) { self.out.send(0).ok(); }
}

fn work(a: &Announced) -> u32 needs(&mut Suspend) { using a { 7 } }
'''),
("scope-exit-without-what-it-needs","reject","Can a block be entered whose end needs a permission that the function lacks?","ops.using.needs",'''
use std::fiber;

fn start() needs(&Schedule, &Abort) {
    using fiber::group() as mut g { g.spawn(|| ()).or_abort(); }
}
''',"Suspend"),
]
