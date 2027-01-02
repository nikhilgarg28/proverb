import re
def edit(p,subs,adds):
    s=open(p).read()
    for a,b in subs:
        assert s.count(a)==1,(p,s.count(a),a[:70]); s=s.replace(a,b)
    for after,new in adds:
        i=s.index('("%s",'%after); j=s.find('\n("',i+1); j=len(s.rstrip().rstrip(']')) if j<0 else j+1
        s=s[:j]+new.strip('\n')+'\n'+s[j:]
    open(p,'w').write(s)

q='/tmp/gen/t134.py'; t=open(q).read()
new='''r("static-lock-moved-out","reject","Can one function take the value out of a global lock and end the lock?","static.shared",\"\"\"
use std::sync::Mutex;

static COUNT: Mutex<u32> = 0;

fn end() -> u32 needs(&Globals) { COUNT.into_inner() }       // another thread may still use it
\"\"\",\"COUNT\")
r("orders-both-ways","reject","Can two types each say that the other's lock comes second?","std.lock.order",\"\"\"
use std::sync::MayLock;

struct A { n: u32, order: MayLock<B> }
struct B { n: u32, order: MayLock<A> }
\"\"\",\"MayLock\")
r("order-of-a-part-and-its-whole","accept","Can a part's own lock come before the lock of a type that contains such a part?","std.lock.order types.owner.circle",\"\"\"
use std::sync::{MayLock, Mutex};

struct Entry { hits: u32, order: MayLock<Table> }
struct Table { first: Entry, total: u32 }            // it has an `Entry`, with no lock around it

fn hit(entry: &Mutex<Entry>, table: &Mutex<Table>) needs(&mut Suspend) {
    using entry.lock() as mut e {
        e.hits = e.hits.wrapping_add(1);
        using table.lock_in<Entry>() as mut t { t.total = t.total.wrapping_add(1); }
    }
}
\"\"\")
'''
assert t.count('\nTIGHT={')==1
t=t.replace('\nTIGHT={','\n'+new+'TIGHT={'); open(q,'w').write(t)
edit('/tmp/gen/t150.py',[
("        Ok(First::B(_)) => f.cancel(),\n        Err(_) => f.cancel(),\n    }\n    f.join()",
 "        Ok(First::B(_)) => f.cancel(),\n        Err(_) => f.cancel(),\n    }\n    f.join()                    // as long as `f` takes to notice: a limit for that is `abort_after`"),
],[
("own-lock-that-says-so",'''
("message-that-serves-as-a-lock","accept","Does `&Deadlock` show for a lock that is made of a channel?","suspend.primitive",\'\'\'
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
\'\'\'),
'''),
("group-handle-leaves",'''
("scoped-group-handle-leaves","reject","Can such a handle leave if the fiber uses what is lent for longer than the group lasts?","fiber.group",\'\'\'
use std::fiber;

fn late(a: &u32) -> u32 needs(&mut Suspend, &Schedule, &Abort) {
    using<k> a.lend() as x {
        let f = using fiber::scoped_group<k>() as mut g {
            g.spawn([x] || needs(&Alive<k>) { x.* }).or_abort()
        };
        f.join()
    }
}
\'\'\',"`f`"),
("first-answer-wins","accept","Does the end of a group's block stop the fiber whose answer came too late?","fiber.group select.first cancel.request",\'\'\'
use std::fiber;
use std::sync::{Receiver, Stop};
use std::task::{select, First};

fn either(mut a: Receiver<u32>, mut b: Receiver<u32>) -> Result<u32, Stop> needs(&mut Suspend, &Schedule, &Abort) {
    using fiber::group() as mut g {
        let mut left = g.spawn([mut a] || needs(&mut Suspend) { a.recv() }).or_abort();
        let mut right = g.spawn([mut b] || needs(&mut Suspend) { b.recv() }).or_abort();
        match select(&mut left, &mut right)? {
            First::A(_) => left.join(),            // no `g.wait()`: the end of the block cancels `right`
            First::B(_) => right.join(),
        }
    }
}
\'\'\'),
'''),
("select",'''
("select-after-the-senders-are-gone","accept","Can a loop go on with its timer when nobody can send to its receiver any more?","select.source select.first",\'\'\'
use std::sync::{Receiver, Stop};
use std::task::{select, First};
use std::time::Interval;

fn count(mut inbox: Option<Receiver<u32>>, tick: &mut Interval) -> Result<u32, Stop> needs(&mut Suspend) {
    let mut n = 0u32;
    while n < 100 {
        match select(&mut inbox, &mut tick)? {
            First::A(Some(_)) => { n = n.wrapping_add(1); }
            First::A(None) => { inbox = None; }        // it would be ready each time, and `tick` never have its turn
            First::B(_) => { n = n.wrapping_add(1); }
        }
    }
    Ok(n)
}
\'\'\'),
'''),
])
s=open('/tmp/gen/t151.py').read()
n=s.count('fn first<R: Read>'); assert n==2
s=s.replace('fn first<R: Read>','fn first<R: ?Send + Read>'); open('/tmp/gen/t151.py','w').write(s)
edit('/tmp/gen/t151.py',[
('''fn handle(mut conn: TcpStream) -> Result<(), IoError> needs(&mut Suspend) {
    let mut buf = [0u8; 512];
    let n = conn.read(&mut buf[..])?;
    conn.write_all(&buf[0..n])
}

pub fn serve(port: u16) -> Result<(), IoError> needs(&mut Suspend, &Schedule, &Net, &Abort) {
    let mut listener = TcpListener::bind(port)?;
    using fiber::group() as mut g {
        loop {
            let conn = listener.accept()?;
            let _ = g.spawn([conn] || needs(&mut Suspend) { handle(conn) }).or_abort();
        }
    }
}''','''fn handle(mut conn: TcpStream) -> Result<(), IoError> needs(&mut Suspend) {
    let mut buf = [0u8; 512];
    let n = conn.read(&mut buf[..])?;
    conn.write_all(&buf[0..n])
}

pub fn serve(port: u16, failed: &Sender<IoError>) -> Result<(), IoError>
    needs(&mut Suspend, &Schedule, &Net, &Abort)
{
    let mut listener = TcpListener::bind(port)?;
    using fiber::group() as mut g {
        loop {                                     // an error of `accept` ends the block and cancels the rest
            let conn = listener.accept()?;
            let report = failed.clone();
            let _ = g.spawn([conn, report] || needs(&mut Suspend) {
                if let Err(e) = handle(conn) { let _ = report.send(e); }
            }).or_abort();
        }
    }
}'''),
('''use std::net::{TcpListener, TcpStream};

fn handle(''','''use std::net::{TcpListener, TcpStream};
use std::sync::Sender;

fn handle('''),
('"rt.own.loop",\'\'\'\nuse std::fiber::{Fifo, Runtime, System};\nuse std::time::Duration;\n\nfn frames(n: u32)','"rt.own.loop",\'\'\'\nuse std::fiber::{Fifo, Runtime, System};\nuse std::time::Duration;\n\nfn frames(n: u32)'),
],[
("a-loop-of-its-own",'''
("a-loop-that-counts-turns","accept","Can a loop whose clock stands still give its fibers a fair share of a frame?","rt.own.loop",\'\'\'
use std::fiber::{Fifo, ReadyFiber, Runtime, System};

fn frame(rt: &mut Runtime<Fifo<ReadyFiber>, System>) needs(&mut Suspend) {
    for _ in 0u32..100 {
        if !rt.run_turn() { return; }              // none of them can run
    }
}
\'\'\'),
'''),
("one-parser-on-a-connection-unmarked",'''
("reader-that-stays-on-its-thread","accept","Can a parser read from something that may not go to another thread?","std.io.read types.class.send",\'\'\'
use std::io::{IoError, Read};
use std::rc::Rc;

struct Repeat { byte: Rc<u8> }
impl Read for Repeat {
    type Needs = ();
    type NeedsMut = ();
    fn read(&mut self, buf: &mut [u8]) -> (r: Result<usize, IoError>)
        needs(&Needs, &mut NeedsMut) gives(@(forall |n: usize| r === Ok(n) ==> n <= buf.len()))
    {
        if buf.len() == 0 { return Ok(0); }
        buf[0] = self.byte.*;
        Ok(1)
    }
}

fn first<R: ?Send + Read>(r: &mut R) -> Result<u8, IoError> needs(&R::Needs, &mut R::NeedsMut) {
    let mut buf = [0u8; 1];
    let n = r.read(&mut buf[..])?;
    if n == 1 { Ok(buf[0]) } else { Err(IoError::UnexpectedEnd) }
}

fn seven(mut r: Repeat) -> Result<u8, IoError> { first(&mut r) }
\'\'\'),
("write-that-makes-no-progress","reject","Can a `write` take nothing and call that a success?","std.io.read",\'\'\'
use std::io::{IoError, Write};

struct Full {}
impl Write for Full {
    type Needs = ();
    type NeedsMut = ();
    fn write(&mut self, buf: &[u8]) -> (r: Result<usize, IoError>)
        needs(&Needs, &mut NeedsMut)
        gives(@(forall |n: usize| r === Ok(n) ==> n <= buf.len() && (n == 0 ==> buf.len() == 0)))
    {
        Ok(0)                                      // `write_all` would never end
    }
}
\'\'\',"buf.len()"),
'''),
("every-order-counts-once",'''
("machine-that-forgets-its-statics","accept","Does a machine of a simulation start again as a new process would?","sim.world sim.repeat",\'\'\'
use std::sim;
use std::sync::{Atomic, Relaxed};
use std::test::TestResult;
use std::time::{sleep, Duration};

static STARTS: Atomic<u32> = 0;

fn boot() needs(&mut Suspend, &Globals, &Clock, &Abort) {
    assert!(STARTS.fetch_add(1, Relaxed) == 0);           // so at each start, on each of the two machines
    let _ = sleep(Duration::secs(1));
}

#[test]
fn starts_afresh() -> TestResult needs(&mut Suspend, &Globals, &Abort) {
    sim::check(100, |world| needs(&mut Suspend, &Globals, &Clock, &Abort) {
        let a = world.machine("a", || needs(&mut Suspend, &Globals, &Clock, &Abort) { boot() });
        let _ = world.machine("b", || needs(&mut Suspend, &Globals, &Clock, &Abort) { boot() });
        a.restart();
        sim::expect(sleep(Duration::secs(2)).is_ok())
    })
}
\'\'\'),
'''),
])
