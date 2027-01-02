import t134_old
O={}   # name -> replaced entry
def r(name,verdict,q,rules,src,*err): O[name]=(name,verdict,q,rules,src,*err)
DROP={"callback-in-a-lock","static-plain-handle"}
LARGEST='''fn largest(xs: &[u32]) -> u32 {
    let mut m = 0;
    for i in 0..xs.len() { if m < xs[i] { m = xs[i]; } }
    m
}
'''
r("lent-to-a-thread","accept","Can a thread read what its starter lends it until the join, while its starter reads it too?","thread.scoped corp.apart mach.race",'''
use std::thread::spawn_scoped;

'''+LARGEST+'''
fn both(a: &[u32], b: &[u32]) -> (u32, u32) needs(&Spawn, &mut Suspend, &Abort) {
    using<k> a.lend() as xs {
        let left = spawn_scoped<k>([xs] || needs(&Alive<k>) { largest(&xs.*) }).or_abort();
        let right = largest(&b);
        (left.join(), right)
    }
}
''')
r("write-from-two-threads","reject","Can two threads write to one number without a lock or an atomic?","thread.scoped",'''
use std::thread::spawn_scoped;

fn both(n: &mut u32) needs(&Spawn, &mut Suspend, &Abort) {
    using<k> n.lend_mut() as mut r {
        let other = spawn_scoped<k>([mut r] || needs(&Alive<k>) { r.* = 1; }).or_abort();
        r.* = 2;                       // the job has `r`
        other.join();
    }
}
''',"r")
r("scoped-thread-leaves-its-block","reject","Can a thread outlive the block that lends it something?","thread.scoped",'''
use std::thread::{spawn_scoped, ScopedThread};

'''+LARGEST+'''
fn late(a: &[u32]) -> u32 needs(&Spawn, &mut Suspend, &Abort) {
    let left = using<k> a.lend() as xs {
        spawn_scoped<k>([xs] || needs(&Alive<k>) { largest(&xs.*) }).or_abort()
    };
    left.join()
}
''',"k")
r("scoped-job-in-a-plain-spawn","reject","Can a job that owns a lent handle go to a thread that nothing ties to the loan?","thread.start",'''
use std::thread::{spawn, spawn_scoped};

fn hide(a: &[u32]) needs(&Spawn, &mut Suspend, &Abort) {
    using<k> a.lend() as xs {
        let inner = spawn_scoped<k>([xs] || needs(&Alive<k>) { xs.len() }).or_abort();
        let outer = spawn([inner] || inner).or_abort();
        outer.join().join();
    }
}
''',"Closed")
r("scoped-job-of-another-block","reject","Can a thread that the outer block ends use what the inner block lends?","thread.scoped",'''
use std::thread::spawn_scoped;

fn mix(a: &u32, b: &u32) -> u32 needs(&Spawn, &mut Suspend, &Abort) {
    using<k> a.lend() as x {
        let t = using<j> b.lend() as y {
            spawn_scoped<k>([y] || 0u32).or_abort()          // `y` names `j`
        };
        t.join()
    }
}
''',"Closed")
r("current-of-the-new-thread","accept","May a job do what has to be done on its own thread?","thread.current thread.start fn.closure.generics",'''
use std::thread::{spawn, Current, Thread, ThreadId};

fn on<t: ThreadId>(n: u32) -> u32 needs(&Current<t>) { n }

fn start(n: u32) -> Thread<u32> needs(&Spawn, &Abort) {
    spawn([n]<t> || on<t>(n)).or_abort()          // the new thread's `t`, not the starter's
}
''')
r("job-that-names-too-much","reject","Can a closure name more parameters than the method that it implements has?","fn.closure.generics",'''
use std::thread::{spawn, Thread};

fn start(n: u32) -> Thread<u32> needs(&Spawn, &Abort) {
    spawn([n]<t, u> || n).or_abort()
}
''',"u")
r("local-handle-in-a-box","reject","Can a handle whose count is not atomic go to another thread inside something else?","types.class.send",'''
use std::rc::Rc;
use std::thread::{spawn, Thread};

fn start(name: Box<Rc<u32>, Malloc>) -> Thread<Box<Rc<u32>, Malloc>> needs(&Spawn, &Abort) {
    spawn([name] || name).or_abort()
}
''',"Send")
r("shared-counter","accept","Can two threads add to one counter through `&`?","types.borrow.still mach.atomic mach.thread",'''
use std::sync::{Atomic, Relaxed};
use std::thread::spawn_scoped;

fn count(hits: &Atomic<u64>) needs(&Spawn, &mut Suspend, &Abort) {
    using<k> hits.lend() as h {
        let other = spawn_scoped<k>([h] || needs(&Alive<k>) { h.fetch_add(1, Relaxed); }).or_abort();
        hits.fetch_add(1, Relaxed);
        other.join();
    }
}
''')
r("exchange-that-stores-on-failure","reject","Can the order of the failing case of a `compare_exchange` be a release, though nothing is stored then?","mach.atomic",'''
use std::sync::{Atomic, AcqRel, Release};

fn claim(flag: &Atomic<bool>) -> Result<bool, bool> { flag.compare_exchange(false, true, AcqRel, Release) }
''',"LoadOrder")
r("static-atomic","accept","Can every thread count in one global?","static.shared static.shared.globals",'''
use std::sync::{Atomic, Relaxed};

struct Stats { hits: Atomic<u64>, misses: Atomic<u64> }

static NEXT: Atomic<u64> = 0;
static STATS: Stats = Stats { hits: 0, misses: 0 };

fn next_id() -> u64 needs(&Globals) {
    STATS.hits.fetch_add(1, Relaxed);
    NEXT.fetch_add(1, Relaxed)
}

fn add_one(n: &Atomic<u64>) { n.fetch_add(1, Relaxed); }     // no `&Globals`
fn miss() needs(&Globals) { add_one(&STATS.misses); }
''')
r("static-of-another-handle","reject","Can a static be written as its starting value where its type needs an allocation?","static.shared",'''
use std::sync::Arc;

static ANSWER: Arc<u32> = 42;          // an `Arc` is freed by its last owner, so it is no static storage
''',"Arc")
r("static-lock-around-a-vec","accept","Can a global lock guard a list that frees its memory itself?","static.shared.class static.shared",'''
use std::sync::Mutex;

static JOBS: Mutex<Vec<u32, Malloc>> = Vec::EMPTY;

fn add(n: u32) needs(&Globals, &mut Suspend, &mut Malloc, &Abort) {
    using JOBS.lock() as mut jobs { jobs.push(n).or_abort(); }
}
''')
r("static-holds-a-permission","reject","Can a function leave an `Abort` in a global for one that lists only `&Globals`?","static.shared.class",'''
use std::sync::Mutex;

static SPARE: Mutex<Option<Abort>> = None;
''',"Abort")
r("static-of-a-local-handle","reject","Can a global hold something that belongs to one thread?","static.shared.class",'''
use std::rc::Rc;
use std::sync::Mutex;

static NAME: Mutex<Option<Rc<u32>>> = None;
''',"Send")
r("static-mut-held-elsewhere","reject","Can a function use a `static mut` without asking whether another thread has it?","static.mut.shared",'''
static mut POOL: u32 = 0;

fn once() needs(&Globals) {
    let Some(mut cell) = POOL.acquire();
    cell.get_mut() = 1;
    POOL.release(cell);
}
''',"None")
r("static-mut-from-two-threads","accept","Does the second thread get `None` while the first has a `static mut`?","static.mut.shared",'''
use std::thread::spawn;

static mut POOL: u32 = 0;

fn once() -> bool needs(&Globals) {
    let Some(mut cell) = POOL.acquire() else { return false; };
    cell.get_mut() = cell.get().wrapping_add(1);
    POOL.release(cell);
    true
}

fn twice() -> (bool, bool) needs(&Spawn, &mut Suspend, &Abort, globals: &mut Globals) {
    let own = globals.duplicate();
    let other = spawn([own] || once() # (&own)).or_abort();
    let here = once();
    (other.join(), here)
}
''')
r("lazy","accept","Can a global be made on first use, and another one be set once?","static.lazy",'''
use std::sync::{Lazy, Once, Unset};

fn table() -> [u32; 4] { [1, 2, 4, 8] }

static TABLE: Lazy<[u32; 4]> = table;
static LIMIT: Once<u32> = Unset;

fn look(i: usize) -> Option<u32> needs(&Globals, &mut Suspend) {
    let table = &TABLE.get();
    if i < table.len() { Some(table[i]) } else { None }
}
fn set_limit(n: u32) -> Result<(), u32> needs(&Globals) { LIMIT.set(n) }
fn limit() -> u32 needs(&Globals) {
    using LIMIT.get() as n { if let Some(n) = n { n.* } else { 100 } }
}
''')
r("lazy-without-suspend","reject","Can a function that may not wait use a global that another thread may be making?","static.lazy",'''
use std::sync::Lazy;

fn table() -> [u32; 4] { [1, 2, 4, 8] }

static TABLE: Lazy<[u32; 4]> = table;

fn first() -> u32 needs(&Globals) { TABLE.get()[0] }
''',"Suspend")
r("lazy-that-reads-a-global","reject","Can the function that makes a global use a global, which may be the same one?","static.lazy",'''
use std::sync::Lazy;

static SIZE: Lazy<u32> = size;

fn size() -> u32 needs(&Globals, &mut Suspend) { SIZE.get() }
''',"needs")
r("thread-local","accept","Can a function use its thread's own copy of a global?","static.thread",'''
use std::thread::{Current, ThreadId, ThreadLocal};

static DEPTH: ThreadLocal<u32> = 0;

fn enter<t: ThreadId>() -> bool needs(&Globals, &Current<t>) {
    let Some(mut depth) = DEPTH.acquire<t>() else { return false; };
    depth.get_mut() = depth.get().wrapping_add(1);
    DEPTH.release<t>(depth);
    true
}
''')
r("thread-local-without-current","reject","Can code that may move to another thread use a thread's own global?","static.thread",'''
use std::thread::{ThreadId, ThreadLocal};

static DEPTH: ThreadLocal<u32> = 0;

fn enter<t: ThreadId>() -> bool needs(&Globals) {
    let Some(depth) = DEPTH.acquire<t>() else { return false; };
    DEPTH.release<t>(depth);
    true
}
''',"Current")
r("thread-local-goes-to-another-thread","reject","Can a thread hand its own copy of a global to the thread that joins it?","static.thread types.class.send",'''
use std::thread::{spawn, Current, LocalCell, ThreadId, ThreadLocal};

static DEPTH: ThreadLocal<u32> = 0;

fn away<t: ThreadId>() -> Option<LocalCell<t, u32>> needs(&Globals, &Current<t>) { DEPTH.acquire<t>() }

fn take() needs(&Spawn, &mut Suspend, &Abort, globals: &mut Globals) {
    let own = globals.duplicate();
    let other = spawn([own]<t> || away<t>() # (&own)).or_abort();
    let Some(depth) = other.join() else { return; };
}
''',"LocalCell")
r("circle-through-two-fields","reject","Is a circle found when one field shares and another one changes?","types.owner.circle",'''
use std::sync::{Arc, Mutex};

struct Node { up: Option<Arc<Node>>, slot: Mutex<Option<Node>> }
''',"Node")
r("circle-in-a-union","reject","Is a circle found in a union?","types.owner.circle",'''
use std::sync::{Arc, Mutex};

union Slot { Free(usize), Link(Arc<Mutex<Slot>>) }
''',"Slot")
r("circle-through-an-associated-type","reject","Is a circle found when an implementation closes it?","types.owner.circle",'''
use std::sync::{Arc, Mutex};

trait Shape { type Link; }
struct Node<S: Shape> { link: S::Link }

struct Graph { size: u32 }
impl Shape for Graph { type Link = Option<Arc<Mutex<Node<Graph>>>>; }
''',"Node")
r("callback-that-says-what-it-keeps","accept","Can a lock hold callbacks that say what they may own?","types.owner.hidden",'''
use std::ops::Invoke;
use std::sync::{Arc, Keeps, Mutex};

struct Log { lines: u32 }

type Plain = Any<|F: Invoke<()>| -> Box<F, Malloc>>;                        // owns nothing shared
type Logging = Any<|F: Invoke<()> + Keeps<Mutex<Log>>| -> Box<F, Malloc>>;

struct Button { on_click: Mutex<Vec<Plain, Malloc>>, on_error: Mutex<Vec<Logging, Malloc>> }

fn make(log: Arc<Mutex<Log>>) -> Logging needs(&mut Malloc, &Abort) {
    Logging(Box::new([log] || {}).or_abort())
}
''')
r("callback-keeps-more","reject","Can a callback own more than its type says?","types.owner.hidden",'''
use std::ops::Invoke;
use std::sync::{Arc, Mutex};

type Plain = Any<|F: Invoke<()>| -> Box<F, Malloc>>;

fn make(log: Arc<Mutex<u32>>) -> Plain needs(&mut Malloc, &Abort) {
    Plain(Box::new([log] || {}).or_abort())
}
''',"Keeps")
r("callback-keeps-its-owner","reject","Can a button hold callbacks that may own the button?","types.owner.hidden types.owner.circle",'''
use std::ops::Invoke;
use std::sync::{Keeps, Mutex};

struct Button { on_click: Mutex<Vec<Any<|F: Invoke<()> + Keeps<Button>| -> Box<F, Malloc>>, Malloc>> }
''',"Button")
r("callback-of-any-type","reject","Can generic code hide a closure of which nothing is known?","types.owner.hidden",'''
use std::ops::Invoke;

type Plain = Any<|F: Invoke<()>| -> Box<F, Malloc>>;

fn hide<G: Invoke<()>>(g: G) -> Plain needs(&mut Malloc, &Abort) { Plain(Box::new(g).or_abort()) }
''',"Keeps")
r("lock-block","accept","Is a lock released on every way out of its block?","std.lock.block mach.atomic.step",'''
use std::sync::Mutex;
use std::task::Cancelled;

fn push(queue: &Mutex<Vec<u32, Malloc>>, n: u32) -> bool needs(&mut Suspend, &mut Malloc, &Abort) {
    using queue.lock() as mut q {
        if q.len() >= 8 { return false; }
        q.push(n).or_abort();
        true
    }
}

fn pop(queue: &Mutex<Vec<u32, Malloc>>) -> Result<Option<u32>, Cancelled> needs(&mut Suspend) {
    using queue.lock_when(|q| q.len() > 0) as q {
        let mut q = q?;                                // cancelled while it waited: no lock is held
        Ok(q.pop())
    }
}
''')
r("wait-in-a-lock-block","reject","Can code wait for a message while it holds a lock?","std.lock.block",'''
use std::sync::{Mutex, Receiver, Stop};

fn add(total: &Mutex<u32>, inbox: &mut Receiver<u32>) -> Result<(), Stop> needs(&mut Suspend) {
    using total.lock() as mut n { n.* = inbox.recv()?; }
    Ok(())
}
''',"Suspend")
r("lock-in-a-lock-block","reject","Can code take a second lock while it holds one, with no order between them?","std.lock.block",'''
use std::sync::Mutex;

fn copy(from: &Mutex<u32>, to: &Mutex<u32>) needs(&mut Suspend) {
    using from.lock() as f {
        using to.lock() as mut t { t.* = f.*; }
    }
}
''',"Suspend")
r("lock-in-a-try-lock-block","reject","Can code wait for a second lock when it got the first without waiting?","std.lock.block",'''
use std::sync::Mutex;

fn copy(from: &Mutex<u32>, to: &Mutex<u32>) needs(&mut Suspend) {
    using from.try_lock() as f {
        if let Some(f) = f {
            using to.lock() as mut t { t.* = f.*; }
        }
    }
}
''',"Suspend")
r("guard","accept","Can a lock be held over a wait by code that says it may deadlock?","std.lock.guard perm.root.deadlock",'''
use std::sync::{Mutex, Receiver, Stop};

fn add(total: &Mutex<u32>, inbox: &mut Receiver<u32>) -> Result<(), Stop> needs(&mut Suspend, &Deadlock) {
    using<k> total.lend() as total {
        let mut guard = total.acquire();
        let got = inbox.recv();
        if let Ok(n) = got { guard.* = n; }
        guard.release();
        got.map(|_| ())
    }
}
''')
r("guard-not-released","reject","Can a lock stay taken because its holder forgot it?","std.lock.guard",'''
use std::sync::Mutex;

fn set(total: &Mutex<u32>, n: u32) needs(&mut Suspend, &Deadlock) {
    using<k> total.lend() as total {
        let mut guard = total.acquire();
        guard.* = n;
    }
}
''',"guard")
r("guard-without-deadlock","reject","Does a function that may hold a lock while it waits say so, also if it gets the lock without waiting?","std.lock.guard perm.root.deadlock",'''
use std::sync::Mutex;

fn read(total: &Mutex<u32>) -> Option<u32> needs(&mut Suspend) {
    using<k> total.lend() as total {
        let Some(guard) = total.try_acquire() else { return None; };
        let n = guard.*;
        guard.release();
        Some(n)
    }
}
''',"Deadlock")
r("inner-lock-of-the-owner","accept","Can code take a lock that lies in what the first lock guards?","std.lock.order",'''
use std::sync::{Arc, Mutex};

struct User { visits: u32 }
struct Users { all: Vec<Arc<Mutex<User>>, Malloc> }

fn visit(users: &Mutex<Users>, i: usize) needs(&mut Suspend) {
    using users.lock() as u {
        let all = &u.all;
        if i < all.len() {
            using all[i].lock_in<Users>() as mut x { x.visits = x.visits.wrapping_add(1); }
        }
    }
}
''')
r("inner-lock-first","reject","Can the lock of the inner type be held while the outer one is taken?","std.lock.order",'''
use std::sync::{Arc, Mutex};

struct User { visits: u32 }
struct Users { all: Vec<Arc<Mutex<User>>, Malloc> }

fn wrong(users: &Mutex<Users>, user: &Mutex<User>) needs(&mut Suspend) {
    using user.lock() as mut x {
        using users.lock_in<User>() as u { x.visits = 0; }
    }
}
''',"Above")
r("order-that-a-field-states","accept","Can a library's lock be taken inside a lock of a type that says so?","std.lock.order",'''
use std::sync::{Above, Locked, MayLock, Mutex};

pub struct Lines { count: u32 }
fn log_in<O: Above<Lines>>(log: &Mutex<Lines>) needs(&mut Locked<O>) {
    using log.lock_in<O>() as mut l { l.count = l.count.wrapping_add(1); }
}

struct Users { count: u32, order: MayLock<Lines> }
fn add(users: &Mutex<Users>, log: &Mutex<Lines>) needs(&mut Suspend) {
    using users.lock() as mut u {
        u.count = u.count.wrapping_add(1);
        log_in<Users>(&log);
    }
}
''')
r("order-that-a-bound-does-not-state","reject","Can generic code take a lock inside one of a type that it knows nothing about?","std.lock.order",'''
use std::sync::{Locked, Mutex};

pub struct Lines { count: u32 }
fn log_in<O>(log: &Mutex<Lines>) needs(&mut Locked<O>) {
    using log.lock_in<O>() as mut l { l.count = l.count.wrapping_add(1); }
}
''',"Above")
r("two-locks-in-one-step","accept","Can code take two locks of one type together?","std.lock.order",'''
use std::sync::Mutex;

fn transfer(from: &Mutex<u32>, to: &Mutex<u32>, n: u32) needs(&mut Suspend) {
    if from.same(&to) { return; }
    using (&from, &to).lock() as (mut f, mut t) {
        f.* = f.wrapping_sub(n);
        t.* = t.wrapping_add(n);
    }
}
''')
r("two-locks-that-may-be-one","reject","Can code take two locks together that may be the same lock?","std.lock.order",'''
use std::sync::Mutex;

fn transfer(from: &Mutex<u32>, to: &Mutex<u32>, n: u32) needs(&mut Suspend) {
    using (&from, &to).lock() as (mut f, mut t) {
        f.* = f.wrapping_sub(n);
        t.* = t.wrapping_add(n);
    }
}
''',"same")
r("asm-exchange","accept","Has an atomic instruction the contract of a call of std?","asm.instr.atomic",'''
use foundation::arch::x86_64::xchg;
use std::sync::Atomic;

fn take(flag: &Atomic<u64>) -> u64 {
    asm x86_64 [rax = 1u64, rdi = flag.ptr()] {
        xchg(rdi.mem(&flag), &mut rax);        // flag.swap(1, SeqCst)
        rax.get()
    }
}
''')
r("plain-access-to-an-atomic","accept","Can the only holder of an atomic use it without atomic steps?","mach.atomic.size",'''
use std::sync::{Atomic, Relaxed};

fn reset(hits: &mut Atomic<u64>) -> u64 {
    let old = hits.get_mut();
    hits.get_mut() = 0;
    old
}
fn hit(hits: &Atomic<u64>) { hits.fetch_add(1, Relaxed); }
''')
r("asm-half-of-an-atomic","reject","Can asm code change half of a number that others change as a whole?","mach.atomic.size asm.instr.atomic",'''
use foundation::arch::x86_64::xchg32;
use std::sync::Atomic;

fn set_low(n: &Atomic<u64>) {
    asm x86_64 [rax = 1u64, rdi = n.ptr()] {
        xchg32(rdi.mem(&n), &mut rax);         // this one takes an `Atomic<u32>`
    }
}
''',"Atomic")
r("asm-exclusive-pair","reject","Can asm code use a load that watches its address for a later store?","asm.instr.atomic",'''
use foundation::arch::aarch64::ldxr;
use std::sync::Atomic;

fn read(flag: &Atomic<u64>) -> u64 {
    asm aarch64 [x1 = flag.ptr()] {
        ldxr(&mut x0, x1.mem(&flag));
        x0.get()
    }
}
''',"ldxr")
# ---- after the second review
r("start-fails","accept","If no thread can be started, does the caller have the job back?","thread.start thread.current","""
use std::thread::{spawn, Current, Job, Thread, ThreadId};

#[derive(!Discard)]
pub struct Ticket { id: u32 }
fn redeem(t: Ticket) -> u32 { let Ticket { id } = t; id }

fn start<t: ThreadId>(ticket: Ticket) -> Result<Thread<u32>, u32> needs(&Spawn, &Current<t>, &mut Suspend) {
    match spawn([ticket] || redeem(ticket)) {
        Ok(handle) => Ok(handle),
        Err(job) => Err(job.run<t>()),          // no thread to be had: run it here
    }
}
""")
r("write-from-two-threads","reject","Can two threads that share a number write to it without a lock or an atomic?","mach.race corp.apart types.borrow.still",'''
use std::thread::spawn_scoped;

fn both(n: &mut u32) needs(&Spawn, &mut Suspend, &Abort) {
    using<k> n.lend() as r {
        let other = spawn_scoped<k>([r] || needs(&Alive<k>) { r.* = 1; }).or_abort();
        r.* = 2;
        other.join();
    }
}
''',"`r`")
r("lent-value-in-two-threads","reject","Can two threads each have the one handle that may write?","thread.scoped",'''
use std::thread::spawn_scoped;

fn both(n: &mut u32) needs(&Spawn, &mut Suspend, &Abort) {
    using<k> n.lend_mut() as mut r {
        let other = spawn_scoped<k>([mut r] || needs(&Alive<k>) { r.* = 1; }).or_abort();
        r.* = 2;                       // the job has `r`
        other.join();
    }
}
''',"`r`")
r("scoped-handle-goes-to-another-thread","reject","Can a thread of a block be given the handle of another one of the same block?","thread.scoped",'''
use std::thread::spawn_scoped;

fn chain(a: &u32) -> u32 needs(&Spawn, &mut Suspend, &Abort) {
    using<k> a.lend() as x {
        let inner = spawn_scoped<k>([x] || needs(&Alive<k>) { x.* }).or_abort();
        let outer = spawn_scoped<k>([inner] || needs(&Alive<k>, &mut Suspend) { inner.join() }).or_abort();
        outer.join()
    }
}
''',"ScopedThread")
r("current-by-value","reject","Can a function own the right to run on a thread?","thread.current",'''
use std::thread::{Current, ThreadId};

fn keep<t: ThreadId>(c: Current<t>) -> Current<t> { c }
''',"Current")
r("generic-code-takes-a-local-handle","accept","Can generic code take a type that has to stay on one thread?","types.class.send",'''
use std::rc::Rc;

fn first<T: ?Send>(a: T, b: T) -> T { a }

fn older(a: Rc<u32>, b: Rc<u32>) -> Rc<u32> { first(a, b) }
''')
r("generic-code-without-the-mark","reject","Does generic code take a type that has to stay on one thread without saying so?","types.class.send",'''
use std::rc::Rc;

fn first<T>(a: T, b: T) -> T { a }

fn older(a: Rc<u32>, b: Rc<u32>) -> Rc<u32> { first(a, b) }
''',"Send")
r("marked-parameter-goes-to-a-thread","reject","Can generic code that takes every type send its values to a thread?","types.class.send",'''
use std::marker::Closed;
use std::thread::{spawn, Thread};

fn away<T: ?Send + Closed>(x: T) -> Thread<T> needs(&Spawn, &Abort) { spawn([x] || x).or_abort() }
''',"Send")
r("claim-that-does-not-say-what-it-owns","reject","Can a library's own right to memory go to another thread, if it does not say what it may own?","types.owner types.class.send",'''
use foundation::corp::{Corp, Holding};
use foundation::perm::Charter;
use std::sync::Sender;

#[derive(Phantom, !Discard)]
pub struct Own<S: Charter, K: Corp<Stake = S>, x: S> { stake: Holding<S, K, x> }

fn give<S: Charter, K: Corp<Stake = S>, x: S>(out: &Sender<Own<S, K, x>>) {}
''',"Send")
r("static-lock-around-a-vec","accept","Can a global lock guard a list that frees its memory itself?","static.shared.class static.shared",'''
use std::sync::Mutex;

static JOBS: Mutex<Vec<u32, Malloc>> = Vec::EMPTY;

fn add(n: u32) needs(&Globals, &mut Suspend, &Heap, &Abort) {
    using JOBS.lock() as mut jobs { jobs.push(n).or_abort(); }
}
''')
r("thread-local-goes-to-another-thread","reject","Can a thread hand its own copy of a global to another thread?","static.thread types.class.send",'''
use std::sync::Sender;
use std::thread::{LocalCell, ThreadId};

fn give<t: ThreadId>(cell: LocalCell<t, u32>, out: &Sender<LocalCell<t, u32>>) needs(&mut Suspend, &Abort) {
    out.send(cell).or_abort()
}
''',"LocalCell")
r("thread-local-given-back-to-another","reject","Can a thread give back one of its globals in place of another?","static.thread",'''
use std::thread::{Current, ThreadId, ThreadLocal};

static DEPTH: ThreadLocal<u32> = 0;
static COUNT: ThreadLocal<u32> = 0;

fn mix<t: ThreadId>() needs(&Globals, &Current<t>) {
    let Some(depth) = DEPTH.acquire<t>() else { return; };
    COUNT.release<t>(depth);
}
''',"loc")
r("links-that-cannot-close","accept","Which types may lead back to themselves?","types.owner types.owner.circle",'''
use std::sync::{Arc, Mutex, Sender, Weak};

struct List { next: Option<Arc<List>> }                  // nothing in it can change
struct Chain { next: Option<Mutex<Chain>> }              // each link has one owner
enum Msg { Subscribe(Sender<Msg>), Stop }                // a sender owns no queue
#[derive(!Discard)]
struct Parent { children: Vec<Arc<Mutex<Child>>, Malloc> }
struct Child { parent: Weak<Mutex<Parent>> }             // a `Weak` owns nothing
''')
r("callback-that-says-what-it-keeps","accept","Can a lock hold callbacks that say what they may own?","types.owner.hidden",'''
use std::ops::Invoke;
use std::sync::{Arc, Keeps, Mutex};

struct Log { lines: u32 }
fn touch(log: &Arc<Mutex<Log>>) {}

type Plain = Any<|F: Invoke<()>| -> Box<F, Malloc>>;                        // owns nothing shared
type Logging = Any<|F: Invoke<()> + Keeps<Mutex<Log>>| -> Box<F, Malloc>>;

#[derive(!Discard)]
struct Button { on_click: Mutex<Vec<Plain, Malloc>>, on_error: Mutex<Vec<Logging, Malloc>> }

fn make(log: Arc<Mutex<Log>>) -> Logging needs(&Heap, &Abort) {
    Logging(Box::new([log] || touch(&log)).or_abort())
}
''')
r("callback-keeps-more","reject","Can a callback own more than its type says?","types.owner.hidden",'''
use std::ops::Invoke;
use std::sync::{Arc, Mutex};

fn touch(log: &Arc<Mutex<u32>>) {}

type Plain = Any<|F: Invoke<()>| -> Box<F, Malloc>>;

fn make(log: Arc<Mutex<u32>>) -> Plain needs(&Heap, &Abort) {
    Plain(Box::new([log] || touch(&log)).or_abort())
}
''',"Keeps")
r("callback-keeps-its-owner","reject","Can a button hold callbacks that may own the button?","types.owner.hidden types.owner.circle",'''
use std::ops::Invoke;
use std::sync::{Keeps, Mutex};

#[derive(!Discard)]
struct Button { on_click: Mutex<Vec<Any<|F: Invoke<()> + Keeps<Button>| -> Box<F, Malloc>>, Malloc>> }
''',"`Button`")
r("callback-of-any-type","reject","Can generic code hide a closure of which nothing is known?","types.owner.hidden",'''
use std::marker::Closed;
use std::ops::Invoke;

type Plain = Any<|F: Invoke<()>| -> Box<F, Malloc>>;

fn hide<G: Invoke<()> + Closed>(g: G) -> Plain needs(&Heap, &Abort) { Plain(Box::new(g).or_abort()) }
''',"Keeps")
r("lock-block","accept","Is a lock released on every way out of its block?","std.lock.block mach.atomic.step",'''
use std::sync::Mutex;
use std::task::Cancelled;

fn push(queue: &Mutex<Vec<u32, Malloc>>, n: u32) -> bool needs(&mut Suspend, &Heap, &Abort) {
    using queue.lock() as mut q {
        if q.len() >= 8 { return false; }
        q.push(n).or_abort();
        true
    }
}

fn pop(queue: &Mutex<Vec<u32, Malloc>>) -> Result<Option<u32>, Cancelled> needs(&mut Suspend) {
    using queue.lock_when(|q| q.len() > 0) as q {
        let mut q = q?;                                // cancelled while it waited: no lock is held
        Ok(q.pop())
    }
}
''')
USERS="""struct User { visits: u32 }
#[derive(!Discard)]
struct Users { all: Vec<Arc<Mutex<User>>, Malloc> }
"""
r("inner-lock-of-the-owner","accept","Can code take a lock that lies in what the first lock guards?","std.lock.order","""
use std::sync::{Arc, Mutex};

"""+USERS+"""
fn visit(users: &Mutex<Users>, i: usize) needs(&mut Suspend) {
    using users.lock() as u {
        let all = &u.all;
        if i < all.len() {
            using all[i].lock_in<Users>() as mut x { x.visits = x.visits.wrapping_add(1); }
        }
    }
}
""")
r("inner-lock-first","reject","Can the lock of the inner type be held while the outer one is taken?","std.lock.order","""
use std::sync::{Arc, Mutex};

"""+USERS+"""
fn wrong(users: &Mutex<Users>, user: &Mutex<User>) needs(&mut Suspend) {
    using user.lock() as mut x {
        using users.lock_in<User>() as u { x.visits = 0; }
    }
}
""","Above")
TICKET="""#[derive(!Discard)]
pub struct Ticket { id: u32 }
"""
r("last-owner-gets-the-value","accept","If two threads share a value that must be used up, does the last one get it?","std.sync.own","""
use std::sync::Arc;
use std::thread::spawn;

"""+TICKET+"""fn redeem(t: Ticket) -> u32 { let Ticket { id } = t; id }

fn finish(shared: Arc<Ticket>) -> Option<u32> {
    match shared.into_inner() { Some(t) => Some(redeem(t)), None => None }
}

fn both(t: Ticket) -> (Option<u32>, Option<u32>) needs(&Spawn, &mut Suspend, &Heap, &Abort) {
    let mine = Arc::new(t).or_abort();
    let yours = mine.clone();
    let other = spawn([yours] || finish(yours)).or_abort();
    let here = finish(mine);
    (here, other.join())                        // one of the two is a `Some`
}
""")
r("shared-value-lost","reject","Can a value that must be used up be lost, because it was shared?","std.sync.own","""
use std::sync::Arc;

"""+TICKET+"""
fn lose(shared: Arc<Ticket>) {}
""","`shared`")
SEAT="""use std::perm::Fungible;

#[derive(Phantom, Fungible, !Discard)]
pub struct Seat { _seal: () }
fn free() needs(Seat) { let Seat { _seal } = Seat; }

pub struct Booking { id: u32 }
impl Drop for Booking {
    type Needs = ();
    type NeedsMut = ();
    type Gives = Seat;
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let seat = Seat { _seal: () }; }
}
"""
r("last-owner-ends-a-value-that-gives-something","accept","If the `drop` of a shared value gives something that must be used up, does one of two owners get it?","std.sync.own","""
use std::sync::Arc;
use std::thread::spawn;
"""+SEAT+"""
fn finish(shared: Arc<Booking>) {
    match shared.into_inner() { Some(b) => { drop(b); free(); }, None => {} }
}

fn both(b: Booking) needs(&Spawn, &mut Suspend, &Heap, &Abort) {
    let mine = Arc::new(b).or_abort();
    let yours = mine.clone();
    let other = spawn([yours] || finish(yours)).or_abort();
    finish(mine);
    other.join();
}
""")
r("shared-value-that-gives-something-dropped","reject","Can a handle be dropped if only the last one would give something back?","std.sync.own","""
use std::sync::Arc;
"""+SEAT+"""
fn lose(shared: Arc<Booking>) {}
""","`shared`")
r("receiver-of-values-that-give-something","reject","Can a receiver go out of scope with any number of values that each give something back?","std.sync.own","""
use std::sync::Receiver;
"""+SEAT+"""
fn lose(inbox: Receiver<Booking>) {}
""","`inbox`")
r("static-array-of-locks","accept","Can a static be an array of locks, or a struct with locks and numbers of different sizes?","static.shared static.shared.globals","""
use std::sync::{Atomic, Mutex, Relaxed};

struct Log { lines: u64, last: u8 }
struct Shard { log: Mutex<Log>, hits: Atomic<u8>, bytes: Atomic<u64> }

static SHARDS: [Shard; 2] = [
    Shard { log: Log { lines: 0, last: 1 }, hits: 0, bytes: 0 },
    Shard { log: Log { lines: 0, last: 2 }, hits: 0, bytes: 0 },
];

fn add(i: usize, n: u8) needs(&Globals, &mut Suspend, @(i < 2)) {
    SHARDS[i].hits.fetch_add(1, Relaxed);
    using SHARDS[i].log.lock() as mut l { l.lines = l.lines.wrapping_add(1); l.last = n; }
}
""")
r("static-storage-of-ones-own-form","reject","Can a type choose any storage for its statics, so that nobody knows where the starting value goes?","static.shared","""
use std::marker::Global;
use std::mem::Ptr;

pub struct Slot { at: Ptr<[u32; 2]> }
impl Global for Slot {
    type Start = u32;
    type Storage = [u32; 2];
    fn at(place: Ptr<[u32; 2]>) -> Slot { Slot { at: place } }
}
""","Stored")
r("closure-parameter-without-a-list","reject","May the empty list of captures be left out before the parameters that a closure names?","fn.closure.generics","""
use std::thread::{spawn, Current, Thread, ThreadId};

fn on<t: ThreadId>() -> u32 needs(&Current<t>) { 3 }

fn start() -> Thread<u32> needs(&Spawn, &Abort) {
    spawn(<t> || on<t>()).or_abort()          // `[]<t> || on<t>()` is the closure
}
""","expected `as`")
r("closure-for-any-loan","accept","Can a closure be kept for longer than what each call lends it?","fn.closure.generics","""
use std::lifetime::{Alive, Lifetime, Ref};

trait Click { fn click<k: Lifetime>(&self, x: Ref<k, u32>) -> bool needs(&Alive<k>); }

struct Button<F: Click> { on_click: F }

fn press<F: Click>(b: &Button<F>, x: u32) -> bool {
    using x.lend() as at { b.on_click.click(at) }
}

fn twice(limit: u32) -> bool {
    let b = Button { on_click: [limit]<k> |x: Ref<k, u32>| x.get() < limit };
    press(&b, 1) && press(&b, 9)
}
""")
r("result-holds-its-own-thread","reject","Can the result of a thread hold that thread's handle, so that nobody can join it?","types.owner types.owner.circle thread.join","""
use std::thread::Thread;

#[derive(!Discard)]
struct Ticket { n: u32 }

#[derive(!Discard)]
struct Last { me: Thread<Last>, ticket: Ticket }
""","`Last`")
r("static-with-a-way-to-an-abort","reject","Can a global hold a `Weak` to an `Abort` that somebody else owns?","static.shared.class","""
use std::sync::{Mutex, Weak};

static BACK: Mutex<Option<Weak<Mutex<Abort>>>> = None;
""","`Abort`")
r("second-handle-to-a-storage","reject","Can a program make the handle of a static by hand, and so have two?","static.shared","""
use std::mem::Ptr;
use std::marker::{Global, Stored};
use std::sync::Atomic;

fn second(p: Ptr<Stored<u64, ()>>) -> Atomic<u64> { Atomic<u64>::at(p) }
""","`at`")
r("circle-through-a-hidden-type","reject","Is a circle found that closes where a hidden type fills in a link?","types.owner.circle","""
use std::sync::{Arc, Mutex};

trait Shape { type Link: ?Discard; }

#[derive(!Discard)]
struct Node<S: Shape> { next: Arc<Mutex<Option<S::Link>>> }
#[derive(!Discard)]
struct Dyn { node: Any<|S: Shape| -> Box<Node<S>, Malloc>> }
struct Ring {}

impl Shape for Ring { type Link = Dyn; }
""","`Dyn`")
r("static-lock-moved-out","reject","Can one function take the value out of a global lock and end the lock?","static.shared","""
use std::sync::Mutex;

static COUNT: Mutex<u32> = 0;

fn end() -> u32 needs(&Globals) { COUNT.into_inner() }       // another thread may still use it
""","COUNT")
r("orders-both-ways","reject","Can two types each say that the other's lock comes second?","std.lock.order","""
use std::sync::MayLock;

struct A { n: u32, order: MayLock<B> }
struct B { n: u32, order: MayLock<A> }
""","MayLock")
r("order-of-a-part-and-its-whole","accept","Can a part's own lock come before the lock of a type that contains such a part?","std.lock.order types.owner.circle","""
use std::sync::{MayLock, Mutex};

struct Entry { hits: u32, order: MayLock<Table> }
struct Table { first: Entry, total: u32 }            // it has an `Entry`, with no lock around it

fn hit(entry: &Mutex<Entry>, table: &Mutex<Table>) needs(&mut Suspend) {
    using entry.lock() as mut e {
        e.hits = e.hits.wrapping_add(1);
        using table.lock_in<Entry>() as mut t { t.total = t.total.wrapping_add(1); }
    }
}
""")
TIGHT={"forgotten-join":"`handle`","duplicate-of-a-shared-loan":"`heap`","scoped-thread-leaves-its-block":"`k`","write-through-a-shared-loan":"`hits`",
 "job-that-names-too-much":"`u`","guard-not-released":"`guard`","lazy-that-reads-a-global":"`size`","static-plain-handle":"`STATS`"}
C=[]; seen=set()
for e in t134_old.C:
    if e[0] in DROP: continue
    C.append(O.get(e[0],e)); seen.add(e[0])
C+=[e for n,e in O.items() if n not in seen]
# RFC 0146: a statement ignores no value
import re as _re
def _say(s): return _re.sub(r'(^|\{ )(\s*)([A-Za-z_.*]+\.fetch_(?:add|sub)\([^;\n]*\);)',r'\1\2let _ = \3',s,flags=_re.M) if 'fetch_' in s else s
C=[(e[0],e[1],e[2],e[3],_say(e[4]),*([TIGHT.get(e[0],e[5])] if len(e)>5 else [])) for e in C]
