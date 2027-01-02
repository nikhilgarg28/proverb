p='/tmp/gen/t150.py'
s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:90]); s=s.replace(a,b)
def ent(name,new):
    """replace one whole entry"""
    global s
    a=s.index(f'("{name}",'); import re
    m=re.compile(r"^'''(,\".*?\")?\),\n",re.M).search(s,a)
    s=s[:a]+new.strip('\n')+'\n'+s[m.end():]
ent('import-that-waits','''
("import-that-waits","accept","Can a fiber call a C function that waits?","suspend.foreign",\'\'\'
import c "db.h" {
    pub trusted "a connection may be used on any thread" struct db;
    trusted "waits for the server's answer"
    fn db_query(c: &mut db, n: u32) -> i32 needs(&mut Suspend, &Host);
}

fn ask(c: &mut db) -> i32 needs(&mut Suspend, &Host) { db_query(&mut c, 7) }
\'\'\'),
("import-that-waits-with-local-data","reject","Can a C function that waits be declared with data that has to stay on one thread?","suspend.foreign",\'\'\'
use std::rc::Rc;

import c "db.h" {
    trusted "waits for the server's answer"
    fn db_wait(n: Ptr<Rc<u32>>) needs(&mut Suspend, &Host);
}
\'\'\',"Send"),
("import-that-waits-on-its-thread","accept","Can a C function that waits stay on the thread of its caller?","suspend.foreign",\'\'\'
use std::rc::Rc;
use std::thread::{Current, ThreadId};

import c "window.h" {
    trusted "waits for the next event of the window, which belongs to this thread"
    fn window_wait<t: ThreadId>(n: Ptr<Rc<u32>>) needs(&mut Suspend, &Current<t>, &Host);
}
\'\'\'),
''')
ent('import-calls-back-into-a-wait','''
("import-calls-back-into-a-wait","reject","Can a C function that says nothing about waiting be given a callback that waits?","suspend.foreign",\'\'\'
import c "each.h" {
    trusted "calls f with each number below n"
    fn each(n: u32, f: extern fn(u32));
}

fn rest() needs(&mut Suspend) {}
extern fn slow(n: u32) needs(&mut Suspend) { rest() }

fn all() { each(3, slow) }
\'\'\',"Suspend"),
''')
ent('own-lock','''
("own-lock","reject","Does a lock that is written outside std show that it may deadlock?","suspend.primitive",\'\'\'
use std::sync::{Acquire, Atomic};
use std::task::wait_until_woken;

pub struct Flag { taken: Atomic<bool> }
impl Flag {
    pub fn take(&self) needs(&mut Suspend) {
        while self.taken.swap(true, Acquire) { wait_until_woken(&self.taken, true); }
    }
}
\'\'\',"Deadlock"),
("semaphore-unmarked","reject","Does a function that takes a permit of a semaphore say that it may deadlock?","suspend.primitive",\'\'\'
use std::sync::{Semaphore, Stop};

fn enter(places: &Semaphore) -> Result<(), Stop> needs(&mut Suspend) { places.acquire() }
\'\'\',"Deadlock"),
("semaphore","accept","Can a program limit how many of its fibers do something at once?","suspend.primitive cancel.report",\'\'\'
use std::sync::{Semaphore, Stop};

fn with_a_place(places: &Semaphore, n: u32) -> Result<u32, Stop> needs(&mut Suspend, &Deadlock) {
    places.acquire()?;
    let m = n.wrapping_add(1);
    places.release();
    Ok(m)
}
\'\'\'),
''')
# groups and pools
r("for mut inbox in inboxes { g.spawn(","for mut inbox in inboxes { let _ = g.spawn(")
r("using fiber::group() as mut g { g.spawn([id] || Ticket { id }).or_abort(); }","using fiber::group() as mut g { let _ = g.spawn([id] || Ticket { id }).or_abort(); }")
r("using fiber::scoped_group() as mut g {","using fiber::scoped_group<k>() as mut g {")
r("sum(&r.deref())","sum(&r.*)",2)
r('''static DONE: Atomic<u32> = 0;

fn work(''','''static DONE: Atomic<u32> = 0;

fn one() needs(&Globals) { let _ = DONE.fetch_add(1, Relaxed); }

fn work(''')
r("p.spawn([own] || { DONE.fetch_add(1, Relaxed) # (&own); }).or_abort();","let _ = p.spawn([own] || one() # (&own)).or_abort();")
r("        p.spawn(|| draw()).or_abort();","        let _ = p.spawn([]<t> || needs(&Current<t>) { draw<t>() }).or_abort();")
ent('fiber-on-its-starters-thread','''
("fiber-on-its-starters-thread","accept","May a fiber do what has to be done on the thread of its starter?","fiber.spawn fiber.run",\'\'\'
use std::fiber;
use std::thread::{Current, ThreadId};

fn draw<t: ThreadId>() -> u32 needs(&Current<t>) { 1 }

fn both<t: ThreadId>() -> u32 needs(&mut Suspend, &Spawn, &Abort, &Current<t>) {
    fiber::run(|| needs(&mut Suspend, &Schedule, &Abort, &Current<t>) {
        let other = fiber::spawn_on<t>(|| draw<t>()).or_abort();
        draw<t>().wrapping_add(other.join())
    })
}
\'\'\'),
("fiber-asks-for-its-starters-thread","reject","Can a fiber that says nothing of its thread use what belongs to one?","fiber.spawn",\'\'\'
use std::fiber;
use std::thread::{Current, ThreadId};

fn draw<t: ThreadId>() -> u32 needs(&Current<t>) { 1 }

fn both<t: ThreadId>() -> u32 needs(&mut Suspend, &Schedule, &Abort, &Current<t>) {
    let other = fiber::spawn(|| needs(&Current<t>) { draw<t>() }).or_abort();
    other.join()
}
\'\'\',"Current"),
''')
r("        p.spawn([hits] || needs(&mut Suspend) { hits.set(1) }).or_abort();","        let _ = p.spawn([hits] || needs(&mut Suspend) { hits.set(1) }).or_abort();")
r("using hits.lock() as mut h { h = h.wrapping_add(n); }","using hits.lock() as mut h { h.* = h.wrapping_add(n); }")
r("using hits.lock() as mut h { h = inbox.recv()?; }","using hits.lock() as mut h { h.* = inbox.recv()?; }")
r('''    using hits.lock() as h {
        hits.set(0);
        h
    }''','''    using hits.lock() as h {
        hits.set(0);
        h.*
    }''')
r("as s { bye.send(0).ok(); }","as s { let _ = bye.send(0); }")
r("fn count(n: u64) -> u64 {\n    let mut i = 0u64;\n    while i < n && !cancelled()","fn count(n: u64) -> u64 needs(&mut Suspend) {\n    let mut i = 0u64;\n    while i < n && !cancelled()")
r("        g.spawn(|| ()).or_abort();\n        using abort_after","        let _ = g.spawn(|| ()).or_abort();\n        using abort_after")
r("using fiber::group() as mut g { g.spawn(|| ()).or_abort(); }","using fiber::group() as mut g { let _ = g.spawn(|| ()).or_abort(); }")
r("fn drop(&mut self) needs(&mut Suspend) { self.out.send(0).ok(); }","fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { let _ = self.out.send(0); }",2)
r("        let s = Session { out };\n        n = 0;","        let s = Session { out };\n        n.* = 0;")
r('w.write(b"done")?;','w.write_all(&b"done"[..])?;')
r('''    type ExitNeeds = ();
    type ExitNeedsMut = Suspend;
''','''    type Needs = ();
    type NeedsMut = Suspend;
    type Holds = ();
''')
r('''    fn enter(&self) -> (k: Entry, x: ()) gives((), @(Self::entered<k>(self, x))) { (Entry {}, ()) }
    fn exit<k: Entry>(&self) needs((), &mut Suspend) { self.out.send(0).ok(); }''','''    fn enter(&self) -> (k: Entry, x: ()) needs(&Needs, &mut NeedsMut, &mut Holds)
        gives(Held<k>, @(Self::entered<k>(self, x))) { (Entry {}, ()) }
    fn exit<k: Entry>(&self) needs(Held<k>, &Needs, &mut NeedsMut, &mut Holds) { let _ = self.out.send(0); }''')
r('''    fn watch(&mut self, w: &mut Waiter) { self.timer.watch(&mut w); }''','''    fn watch(&mut self, w: &mut Waiter) { self.timer.watch(&mut w) }''')
r('''("select-on-a-number",''','''("join-with-a-limit","accept","Can a fiber stop waiting for another one after some time?","select.source cancel.report",\'\'\'
use std::fiber::Fiber;
use std::task::{select, First};
use std::time::Interval;

fn limited(mut f: Fiber<u32>, limit: &mut Interval) -> u32 needs(&mut Suspend) {
    match select(&mut f, &mut limit) {
        Ok(First::A(_)) => {}
        Ok(First::B(_)) => f.cancel(),
        Err(_) => f.cancel(),
    }
    f.join()
}
\'\'\'),
("select-on-a-number",''')
r('''("scope-exit-without-what-it-needs",''','''("block-that-waits-holding-suspend","reject","Can the body of a user's block wait, if the block holds `Suspend` until its end?","ops.using.needs",\'\'\'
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
\'\'\',"Suspend"),
("scope-exit-without-what-it-needs",''')
open(p,'w').write(s)
