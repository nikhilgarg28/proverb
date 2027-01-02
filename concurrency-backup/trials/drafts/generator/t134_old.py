C=[
("spawn-and-join","accept","Can a function start a thread, work on, and then take the thread's result?","thread.start thread.join perm.root.spawn types.class.send mach.thread",'''
use std::thread::spawn;

fn square(x: u32) -> u32 { x.wrapping_mul(x) }

fn both(a: u32, b: u32) -> (u32, u32) needs(&Spawn, &mut Suspend, &Abort) {
    let left = spawn([a] || square(a)).or_abort();
    let right = square(b);
    (left.join(), right)
}
'''),
("forgotten-join","reject","Can a thread's handle go out of scope without a join?","thread.join",'''
use std::thread::spawn;

fn start(a: u32) needs(&Spawn, &Abort) {
    let handle = spawn([a] || a.wrapping_mul(a)).or_abort();
}
''',"handle"),
("spawn-without-the-right","reject","Can a function start a thread without saying so?","perm.root.spawn",'''
use std::thread::{spawn, Thread};

fn quiet(a: u32) -> Thread<u32> needs(&Abort) {
    spawn([a] || a.wrapping_mul(a)).or_abort()
}
''',"Spawn"),
("job-asks-for-a-root","reject","Can a thread's job ask to be lent a permission that its starter only borrows?","thread.start",'''
use std::thread::{spawn, Thread};

fn check(n: u32) needs(&Abort) { assert!(n < 9); }

fn start(n: u32) -> Thread<()> needs(&Spawn, &Abort) {
    spawn([n] || needs(&Abort) { check(n) }).or_abort()
}
''',"Abort"),
("job-owns-a-duplicate","accept","Can a job own a second `Abort` that its starter made for it?","thread.start perm.root.duplicate",'''
use std::thread::{spawn, Thread};

fn check(n: u32) needs(&Abort) { assert!(n < 9); }

fn start(n: u32) -> Thread<()> needs(&Spawn, abort: &mut Abort) {
    let own = abort.duplicate();
    spawn([n, own] || { check(n) # (&own) }).or_abort()
}
'''),
("duplicate-of-a-shared-loan","reject","Can a function that is lent `&Heap` make a `Heap` that outlives the loan?","perm.root.duplicate",'''
fn keep() -> Heap needs(heap: &Heap) { heap.duplicate() }
''',"heap"),
("start-fails","accept","If no thread can be started, does the caller have the job back?","thread.start",'''
use std::thread::{spawn, Thread};

#[derive(!Discard)]
pub struct Ticket { id: u32 }
fn redeem(t: Ticket) -> u32 { let Ticket { id } = t; id }

fn start(t: Ticket) -> Result<Thread<u32>, u32> needs(&Spawn) {
    match spawn([t] || redeem(t)) {
        Ok(handle) => Ok(handle),
        Err(job) => Err(job()),
    }
}
'''),
("lent-to-a-thread","accept","Can a thread read what its starter lends it until the join, while its starter reads it too?","thread.scoped corp.apart mach.race",'''
use std::thread::spawn_scoped;

fn largest(xs: &[u32]) -> u32 { xs.iter().copied().fold(0, |a, b| if a < b { b } else { a }) }

fn both(a: &[u32], b: &[u32]) -> (u32, u32) needs(&Spawn, &mut Suspend, &Abort) {
    using<k> a.lend() as xs {
        let left = spawn_scoped([xs] || needs(&Alive<k>) { largest(&xs.deref()) }).or_abort();
        let right = largest(a).max(largest(b));
        (left.join(), right)
    }
}
'''),
("write-from-two-threads","reject","Can two threads write to one number without a lock or an atomic?","mach.race corp.apart mach.thread",'''
use std::thread::spawn_scoped;

fn both(n: &mut u32) needs(&Spawn, &mut Suspend, &Abort) {
    using<k> n.lend_mut() as mut r {
        let other = spawn_scoped([mut r] || needs(&Alive<k>) { r.deref_mut() = 1; }).or_abort();
        r.deref_mut() = 2;
        other.join();
    }
}
''',"r"),
("scoped-thread-leaves-its-block","reject","Can a thread outlive the block that lends it something?","thread.scoped",'''
use std::thread::{spawn_scoped, ScopedThread};

fn largest(xs: &[u32]) -> u32 { xs.iter().copied().fold(0, |a, b| if a < b { b } else { a }) }

fn late(a: &[u32]) -> u32 needs(&Spawn, &mut Suspend, &Abort) {
    let left = using<k> a.lend() as xs {
        spawn_scoped([xs] || needs(&Alive<k>) { largest(&xs.deref()) }).or_abort()
    };
    left.join()
}
''',"k"),
("scoped-job-in-a-plain-spawn","reject","Can a job that owns a lent handle go to a thread that nothing ties to the loan?","thread.start",'''
use std::thread::{spawn, spawn_scoped};

fn first(xs: &[u32]) -> u32 { xs.get(0).copied().unwrap_or(0) }

fn hide(a: &[u32]) needs(&Spawn, &mut Suspend, &Abort) {
    using<k> a.lend() as xs {
        let inner = spawn_scoped([xs] || needs(&Alive<k>) { first(&xs.deref()) }).or_abort();
        let outer = spawn([inner] || needs(&mut Suspend) { 0u32 }).or_abort();
        outer.join();
    }
}
''',"Closed"),
("current-of-the-new-thread","accept","May a job do what has to be done on its own thread?","thread.current thread.start",'''
use std::thread::{spawn, Current, Thread, ThreadId};

fn on<t: ThreadId>(n: u32) -> u32 needs(&Current<t>) { n }

fn start(n: u32) -> Thread<u32> needs(&Spawn, &Abort) {
    spawn([n] || on(n)).or_abort()          // the new thread's `t`, not the starter's
}
'''),
("current-of-the-starter","reject","Can a new thread use the right to run on the thread that started it?","thread.current thread.start",'''
use std::thread::{spawn, Current, Thread, ThreadId};

fn draw<t: ThreadId>() needs(&Current<t>) {}

fn start<t: ThreadId>() -> Thread<()> needs(&Spawn, &Abort, &Current<t>) {
    spawn(|| draw<t>()).or_abort()
}
''',"Current"),
("current-by-value","reject","Can a function own the right to run on a thread?","thread.current",'''
use std::thread::{Current, ThreadId};

fn keep<t: ThreadId>() needs(c: Current<t>) {}
''',"Current"),
("counted-without-atomics","reject","Can a handle whose count is not atomic go to another thread?","types.class.send",'''
use std::rc::Rc;
use std::thread::{spawn, Thread};

fn start(name: Rc<u32>) -> Thread<u32> needs(&Spawn, &Abort) {
    spawn([name] || name.get()).or_abort()
}
''',"Send"),
("shared-counter","accept","Can two threads add to one counter through `&`?","types.borrow.still mach.atomic",'''
use std::sync::{Atomic, Relaxed};
use std::thread::spawn_scoped;

fn count(hits: &Atomic<u64>) needs(&Spawn, &mut Suspend, &Abort) {
    using<k> hits.lend() as h {
        let other = spawn_scoped([h] || needs(&Alive<k>) { h.deref().fetch_add(1, Relaxed); }).or_abort();
        hits.fetch_add(1, Relaxed);
        other.join();
    }
}
'''),
("write-through-a-shared-loan","reject","Can a function change a number that it is lent with `&`?","types.borrow.still",'''
fn count(hits: &u64) { hits = hits.wrapping_add(1); }
''',"hits"),
("load-with-release","reject","Can a load be a release?","mach.atomic",'''
use std::sync::{Atomic, Release};

fn read(hits: &Atomic<u64>) -> u64 { hits.load(Release) }
''',"LoadOrder"),
("static-atomic","accept","Can every thread count in one global?","static.shared static.shared.globals",'''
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
'''),
("static-atomic-unmarked","reject","Can a function use a shared global without saying so?","static.shared.globals",'''
use std::sync::{Atomic, Relaxed};

static NEXT: Atomic<u64> = 0;

fn next_id() -> u64 { NEXT.fetch_add(1, Relaxed) }
''',"Globals"),
("static-plain-handle","reject","Can a static of a type that is no handle to its storage be changed?","static.shared",'''
struct Stats { hits: u64 }

static STATS: Stats = Stats { hits: 0 };

fn hit() needs(&Globals) { STATS.hits = 1; }
''',"STATS"),
("static-lock-around-a-vec","accept","Can a global lock guard a list that frees its memory itself?","static.shared.class static.shared",'''
use std::sync::Mutex;

static JOBS: Mutex<Vec<u32, Malloc>> = Vec::EMPTY;

fn add(n: u32) needs(&Globals, &mut Suspend, &mut Malloc, &Abort) {
    using JOBS.lock() as mut jobs { jobs.push(n).or_abort(); }
}
'''),
("static-holds-a-thread","reject","Can a global hold a thread that nobody then joins?","static.shared.class",'''
use std::sync::Mutex;
use std::thread::Thread;

static WORKER: Mutex<Option<Thread<u32>>> = None;
''',"Thread"),
("static-mut-held-elsewhere","reject","Can a function use a `static mut` without asking whether another thread has it?","static.mut.shared",'''
static mut POOL: u32 = 0;

fn once() needs(&Globals) {
    let Some(mut cell) = POOL.acquire();
    cell.get_mut() += 1;
    POOL.release(cell);
}
''',"None"),
("static-mut-from-two-threads","accept","Does the second thread get `None` while the first has a `static mut`?","static.mut.shared",'''
use std::thread::spawn;

static mut POOL: u32 = 0;

fn once() -> bool needs(&Globals) {
    let Some(mut cell) = POOL.acquire() else { return false; };
    cell.get_mut() += 1;
    POOL.release(cell);
    true
}

fn twice() -> (bool, bool) needs(&Spawn, &mut Suspend, &Abort, globals: &mut Globals) {
    let own = globals.duplicate();
    let other = spawn([own] || once() # (&own)).or_abort();
    let here = once();
    (other.join(), here)
}
'''),
("lazy","accept","Can a global be made on first use, and another one be set once?","static.lazy",'''
use std::sync::{Lazy, Once, Unset};

fn table() -> [u32; 4] { [1, 2, 4, 8] }

static TABLE: Lazy<[u32; 4]> = table;
static LIMIT: Once<u32> = Unset;

fn look(i: usize) -> Option<u32> needs(&Globals, &mut Suspend, &Abort) { TABLE.get().get(i).copied() }
fn limit(n: u32) -> Result<(), u32> needs(&Globals) { LIMIT.set(n) }
'''),
("lazy-without-suspend","reject","Can a function that may not wait use a global that another thread may be making?","static.lazy",'''
use std::sync::Lazy;

fn table() -> [u32; 4] { [1, 2, 4, 8] }

static TABLE: Lazy<[u32; 4]> = table;

fn look(i: usize) -> Option<u32> needs(&Globals, &Abort) { TABLE.get().get(i).copied() }
''',"Suspend"),
("thread-local","accept","Can a function use its thread's own copy of a global?","static.thread",'''
use std::thread::{Current, ThreadId, ThreadLocal};

static DEPTH: ThreadLocal<u32> = 0;

fn enter<t: ThreadId>() -> bool needs(&Globals, &Current<t>) {
    let Some(mut depth) = DEPTH.acquire() else { return false; };
    depth.get_mut() = depth.get().wrapping_add(1);
    DEPTH.release(depth);
    true
}
'''),
("thread-local-without-current","reject","Can code that may move to another thread use a thread's own global?","static.thread",'''
use std::thread::ThreadLocal;

static DEPTH: ThreadLocal<u32> = 0;

fn enter() -> bool needs(&Globals) {
    let Some(depth) = DEPTH.acquire() else { return false; };
    DEPTH.release(depth);
    true
}
''',"Current"),
("node-owns-itself","reject","Can a type own itself through a shared handle to something that changes?","types.owner types.owner.circle",'''
use std::sync::{Arc, Mutex};

struct Node { name: u32, next: Option<Arc<Mutex<Node>>> }
''',"Node"),
("links-that-cannot-close","accept","Which types may lead back to themselves?","types.owner types.owner.circle",'''
use std::sync::{Arc, Mutex, Sender, Weak};

struct List { next: Option<Arc<List>> }                  // nothing in it can change
struct Chain { next: Option<Mutex<Chain>> }              // each link has one owner
enum Msg { Subscribe(Sender<Msg>), Stop }                // a sender owns no queue
struct Parent { children: Vec<Arc<Mutex<Child>>, Malloc> }
struct Child { parent: Weak<Mutex<Parent>> }             // a `Weak` owns nothing
'''),
("circle-through-a-parameter","reject","Is a circle found when a generic type closes it?","types.owner.circle",'''
use std::sync::{Arc, Mutex};

struct Link<T> { to: Option<Arc<Mutex<T>>> }
struct Item { link: Link<Item> }
''',"Item"),
("circle-through-once","reject","Can a value that is set later close a circle?","types.owner.circle",'''
use std::sync::{Arc, Once};

struct Node { next: Once<Arc<Node>> }
''',"Node"),
("callback-in-a-lock","reject","Can a lock hold callbacks of which nothing is known?","types.owner.hidden",'''
use std::sync::Mutex;

struct Button { on_click: Mutex<Vec<Any<|F: FnMut| -> Box<F, Malloc>>, Malloc>> }
''',"Keeps"),
("callback-that-says-what-it-keeps","accept","Can a lock hold callbacks that say what they may own?","types.owner.hidden",'''
use std::sync::{Keeps, Mutex};

struct Log { lines: u32 }

struct Button {
    plain: Mutex<Vec<Any<|F: FnMut + Keeps<()>| -> Box<F, Malloc>>, Malloc>>,
    logging: Mutex<Vec<Any<|F: FnMut + Keeps<Log>| -> Box<F, Malloc>>, Malloc>>,
}
'''),
("callback-keeps-more","reject","Can a callback own more than its type says?","types.owner.hidden",'''
use std::sync::{Arc, Keeps, Mutex};

type Plain = Any<|F: FnMut + Keeps<()>| -> Box<F, Malloc>>;

fn make(log: Arc<Mutex<u32>>) -> Plain needs(&mut Malloc, &Abort) {
    Plain(Box::new([log] || {}).or_abort())
}
''',"Keeps"),
("lock-block","accept","Is a lock released on every way out of its block?","std.lock.block mach.atomic.step",'''
use std::sync::Mutex;

fn push(queue: &Mutex<Vec<u32, Malloc>>, n: u32) -> bool needs(&mut Suspend, &mut Malloc, &Abort) {
    using queue.lock() as mut q {
        if q.len() >= 8 { return false; }
        q.push(n).or_abort();
        true
    }
}

fn pop(queue: &Mutex<Vec<u32, Malloc>>) -> Option<u32> needs(&mut Suspend) {
    using queue.lock_when(|q| q.len() > 0) as mut q { q.pop() }
}
'''),
("wait-in-a-lock-block","reject","Can code wait for a message while it holds a lock?","std.lock.block",'''
use std::sync::{Mutex, Receiver, Stop};

fn add(total: &Mutex<u32>, inbox: &mut Receiver<u32>) -> Result<(), Stop> needs(&mut Suspend) {
    using total.lock() as mut n { n = inbox.recv()?; }
    Ok(())
}
''',"Suspend"),
("lock-in-a-lock-block","reject","Can code take a second lock while it holds one, with no order between them?","std.lock.block",'''
use std::sync::Mutex;

fn copy(from: &Mutex<u32>, to: &Mutex<u32>) needs(&mut Suspend) {
    using from.lock() as f {
        using to.lock() as mut t { t = f; }
    }
}
''',"Suspend"),
("lock-in-a-try-lock-block","reject","Can code wait for a second lock when it got the first without waiting?","std.lock.block",'''
use std::sync::Mutex;

fn copy(from: &Mutex<u32>, to: &Mutex<u32>) needs(&mut Suspend) {
    using from.try_lock() as f {
        if let Some(f) = f {
            using to.lock() as mut t { t = f; }
        }
    }
}
''',"Suspend"),
("guard","accept","Can a lock be held over a wait by code that says it may deadlock?","std.lock.guard perm.root.deadlock",'''
use std::sync::{Mutex, Receiver, Stop};

fn add(total: &Mutex<u32>, inbox: &mut Receiver<u32>) -> Result<(), Stop> needs(&mut Suspend, &Deadlock) {
    using<k> total.lend() as total {
        let mut guard = total.acquire();
        let got = inbox.recv();
        if let Ok(n) = got { guard.get_mut() = n; }
        guard.release();
        got.map(|_| ())
    }
}
'''),
("guard-not-released","reject","Can a lock stay taken because its holder forgot it?","std.lock.guard",'''
use std::sync::Mutex;

fn set(total: &Mutex<u32>, n: u32) needs(&mut Suspend, &Deadlock) {
    using<k> total.lend() as total {
        let mut guard = total.acquire();
        guard.get_mut() = n;
    }
}
''',"guard"),
("guard-without-deadlock","reject","Does a function that may hold a lock while it waits say so, also if it gets the lock without waiting?","std.lock.guard perm.root.deadlock",'''
use std::sync::Mutex;

fn read(total: &Mutex<u32>) -> Option<u32> needs(&mut Suspend) {
    using<k> total.lend() as total {
        let Some(guard) = total.try_acquire() else { return None; };
        let n = guard.get();
        guard.release();
        Some(n)
    }
}
''',"Deadlock"),
("inner-lock-of-the-owner","accept","Can code take a lock that lies in what the first lock guards?","std.lock.order",'''
use std::sync::{Arc, Mutex};

struct User { visits: u32 }
struct Users { all: Vec<Arc<Mutex<User>>, Malloc> }

fn visit(users: &Mutex<Users>, i: usize) needs(&mut Suspend) {
    using users.lock() as mut u {
        let Some(user) = u.all.get(i) else { return; };
        using user.lock_in<Users>() as mut x { x.visits = x.visits.wrapping_add(1); }
    }
}
'''),
("inner-lock-first","reject","Can the lock of the inner type be held while the outer one is taken?","std.lock.order",'''
use std::sync::{Arc, Mutex};

struct User { visits: u32 }
struct Users { all: Vec<Arc<Mutex<User>>, Malloc> }

fn wrong(users: &Mutex<Users>, user: &Mutex<User>) needs(&mut Suspend) {
    using user.lock() as mut x {
        using users.lock_in<User>() as mut u { x.visits = 0; }
    }
}
''',"Above"),
("order-that-a-field-states","accept","Can a library's lock be taken inside a lock of a type that says so?","std.lock.order",'''
use std::sync::{Above, Locked, MayLock, Mutex};

pub struct Lines { count: u32 }
fn log_in<O: Above<Lines>>(log: &Mutex<Lines>) needs(&mut Locked<O>) {
    using log.lock_in<O>() as mut l { l.count = l.count.wrapping_add(1); }
}

struct Users { count: u32, order: MayLock<Lines> }
fn add(users: &Mutex<Users>, log: &Mutex<Lines>) needs(&mut Suspend) {
    using users.lock() as mut u {
        u.count = u.count.wrapping_add(1);
        log_in<Users>(log);
    }
}
'''),
("orders-both-ways","reject","Can two types each say that the other's lock comes second?","std.lock.order types.owner.circle",'''
use std::sync::MayLock;

struct A { n: u32, order: MayLock<B> }
struct B { n: u32, order: MayLock<A> }
''',"MayLock"),
("links-of-one-type","reject","Can a lock be taken inside another one of the same type, when the type owns itself link by link?","std.lock.order",'''
use std::sync::Mutex;

struct Chain { n: u32, next: Option<Mutex<Chain>> }

fn wrong(a: &Mutex<Chain>, b: &Mutex<Chain>) needs(&mut Suspend) {
    using a.lock() as mut x {
        using b.lock_in<Chain>() as mut y { y.n = x.n; }
    }
}
''',"Above"),
("two-locks-in-one-step","accept","Can code take two locks of one type together?","std.lock.order",'''
use std::sync::Mutex;

fn transfer(from: &Mutex<u32>, to: &Mutex<u32>, n: u32) needs(&mut Suspend) {
    if from.same(to) { return; }
    using (from, to).lock() as (mut f, mut t) {
        f = f.wrapping_sub(n);
        t = t.wrapping_add(n);
    }
}
'''),
("two-locks-that-may-be-one","reject","Can code take two locks together that may be the same lock?","std.lock.order",'''
use std::sync::Mutex;

fn transfer(from: &Mutex<u32>, to: &Mutex<u32>, n: u32) needs(&mut Suspend) {
    using (from, to).lock() as (mut f, mut t) {
        f = f.wrapping_sub(n);
        t = t.wrapping_add(n);
    }
}
''',"same"),
("asm-exchange","accept","Has an atomic instruction the contract of a call of std?","asm.instr.atomic",'''
use std::sync::Atomic;

fn take(flag: &Atomic<u32>) -> u32 {
    asm x86_64 [rax = 1u32, rdi = flag.ptr()] {
        xchg(rdi.mem(flag), &mut rax);        // flag.swap(1, SeqCst)
        rax.get()
    }
}
'''),
("plain-access-to-an-atomic","accept","Can the only holder of an atomic use it without atomic steps?","mach.atomic.size",'''
use std::sync::{Atomic, Relaxed};

fn reset(hits: &mut Atomic<u64>) -> u64 {
    let n = hits.get_mut();
    let old = n;
    n = 0;
    old
}
fn hit(hits: &Atomic<u64>) { hits.fetch_add(1, Relaxed); }
'''),
("asm-half-of-an-atomic","reject","Can asm code change half of a number that others change as a whole?","mach.atomic.size asm.instr.atomic",'''
use std::sync::Atomic;

fn set_low(n: &Atomic<u64>) {
    asm x86_64 [rax = 1u64, rdi = n.ptr()] {
        xchg(rdi.mem(n), &mut eax);
    }
}
''',"eax"),
("asm-exclusive-pair","reject","Can asm code use a load that watches its address for a later store?","asm.instr.atomic",'''
use std::sync::Atomic;

fn read(flag: &Atomic<u32>) -> u32 {
    asm aarch64 [x1 = flag.ptr()] {
        ldxr(&mut w0, x1.mem(flag));
        w0.get()
    }
}
''',"ldxr"),
]
