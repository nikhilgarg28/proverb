DRV='''
use std::fiber::{Driver, Op, OpId, Wake};
use std::time::Instant;

pub struct NoOtherThread {}
impl Wake for NoOtherThread { fn wake(&self) {} }

pub struct OnlyClock { now: Instant }
impl Driver for OnlyClock {
    type Waker = NoOtherThread;
    type Needs = ();
    type NeedsMut = ();
    fn now(&self) -> Instant { self.now }
    fn start(&mut self, op: Op) -> Result<(), Op> needs(&Needs, &mut NeedsMut) { %s }
    fn cancel(&mut self, id: OpId) needs(&Needs, &mut NeedsMut) {}
    fn wait(&mut self, until: Option<Instant>) needs(&Needs, &mut NeedsMut, &mut Suspend) {
        if let Some(t) = until { self.now = t; }
    }
    fn waker(&self) -> NoOtherThread { NoOtherThread {} }
    fn end(&mut self) needs(&Needs, &mut NeedsMut, &mut Suspend) {}   // it opens nothing itself
}
'''
NOEND=DRV.replace("    fn end(&mut self) needs(&Needs, &mut NeedsMut, &mut Suspend) {}   // it opens nothing itself\n",'')
assert NOEND!=DRV
POL='''
use std::fiber::{Policy, Queue, Returned, Runnable};

#[derive(!Discard)]
pub struct UrgentFirst<F: ?Send + ?Discard + Runnable> { urgent: Queue<F>, rest: Queue<F> }
'''
END='''    fn end(self, back: &mut Returned<F>) {
        let UrgentFirst { urgent, rest } = self;
        urgent.end(&mut back);
        rest.end(&mut back);
    }
'''
C=[
("urgent-first","accept","Can a program choose which of its fibers runs next?","rt.policy rt.parts",POL+'''
impl<F: ?Send + ?Discard + Runnable> Policy<F> for UrgentFirst<F> {
    fn ready(&mut self, f: F) {
        if f.priority() > 0 { self.urgent.push_back(f) } else { self.rest.push_back(f) }
    }
    fn next(&mut self) -> Option<F> {
        match self.urgent.pop_front() { Some(f) => Some(f), None => self.rest.pop_front() }
    }
'''+END+'''}
'''),
("policy-loses-a-fiber","reject","Can a policy forget a fiber that is ready to run?","rt.policy",POL+'''
impl<F: ?Send + ?Discard + Runnable> Policy<F> for UrgentFirst<F> {
    fn ready(&mut self, f: F) {
        if f.priority() > 0 { self.urgent.push_back(f) }
    }
    fn next(&mut self) -> Option<F> { self.urgent.pop_front() }
'''+END+'''}
''',"`f`"),
("policy-runs-one-twice","reject","Can a policy put one fiber in two queues?","rt.policy",POL+'''
impl<F: ?Send + ?Discard + Runnable> Policy<F> for UrgentFirst<F> {
    fn ready(&mut self, f: F) { self.urgent.push_back(f); self.rest.push_back(f); }
    fn next(&mut self) -> Option<F> { self.urgent.pop_front() }
'''+END+'''}
''',"`f`"),
("driver-that-only-has-a-clock","accept","Can a driver leave every read and write to std?","rt.driver rt.parts",DRV%'Err(op)'+'''
fn start(clock: OnlyClock) -> u32 needs(&mut Suspend, &Spawn) {
    std::fiber::run_with(std::fiber::Fifo::new(), clock, || 7u32)
}
'''),
("driver-forgets-an-operation","reject","Can a driver take an operation and never finish it?","rt.driver",DRV%'Ok(())',"`op`"),
("driver-without-an-end","reject","Can a driver leave out what it does when its runtime ends?","rt.driver",NOEND%'Err(op)',"`end`"),
("driver-for-two-runtimes","accept","Can one driver serve a second runtime after the first?","rt.own.loop rt.driver",'''
use std::fiber::{Fifo, Runtime, System};

fn one_after_the_other() needs(&mut Suspend, &Spawn, &Host) {
    let first = Runtime::new(Fifo::new(), System::new());
    let driver = first.finish();               // has ended with `first`, and is as new
    let second = Runtime::new(Fifo::new(), driver);
    let _ = second.finish();
}
'''),
("a-loop-of-its-own","accept","Can a game run fibers for two milliseconds in each frame?","rt.own.loop",'''
use std::fiber::{Fifo, Runtime, System};
use std::time::Duration;

fn frames(n: u32) needs(&mut Suspend, &Spawn, &Host, &Abort) {
    let mut rt = Runtime::new(Fifo::new(), System::new());
    let first = rt.start(|| 7u32).or_abort();
    for _ in 0u32..n { rt.run_for(Duration::millis(2)); }
    let _ = rt.finish();
    let _ = first.join();                      // it has ended, so this doesn't wait
}
'''),
("a-loop-that-counts-turns","accept","Can a loop whose clock stands still give its fibers a fair share of a frame?","rt.own.loop",'''
use std::fiber::{Fifo, ReadyFiber, Runtime, System};

fn frame(rt: &mut Runtime<Fifo<ReadyFiber>, System>) needs(&mut Suspend) {
    for _ in 0u32..100 {
        if !rt.run_turn() { return; }              // none of them can run
    }
}
'''),
("a-loop-in-a-lock-block","reject","Can other fibers run while a block has a lock?","rt.own.loop",'''
use std::fiber::{Fifo, ReadyFiber, Runtime, System};
use std::sync::Mutex;
use std::time::Duration;

fn frame(rt: &mut Runtime<Fifo<ReadyFiber>, System>, score: &Mutex<u32>) needs(&mut Suspend) {
    using score.lock() as mut n {
        rt.run_for(Duration::millis(2));
        n.* = 0;
    }
}
''',"Suspend"),
("runtime-in-its-own-fiber","reject","Can a fiber own a runtime, perhaps the one that runs it?","rt.own.loop",'''
use std::fiber::{Fiber, Fifo, ReadyFiber, Runtime, System};

type Frames = Runtime<Fifo<ReadyFiber>, System>;

fn bury(rt: &mut Frames, other: Frames) -> Fiber<Frames> needs(&Abort) { rt.start([other] || other).or_abort() }
''',"Runtime"),
("driver-of-the-system-without-host","reject","Does a function that makes a driver for the system say so?","rt.driver",'''
use std::fiber::{run_with, Fifo, System};

fn start() -> u32 needs(&mut Suspend, &Spawn) { run_with(Fifo::new(), System::new(), || 7u32) }
''',"Host"),
("runtime-not-finished","reject","Can a runtime go out of scope with fibers in it?","rt.own.loop",'''
use std::fiber::{Fifo, Runtime, System};

fn frames() needs(&mut Suspend, &Spawn, &Host) {
    let rt = Runtime::new(Fifo::new(), System::new());
}
''',"`rt`"),
("run-in-a-fiber","accept","Can a library use fibers of its own when its caller is a fiber?","rt.nested",'''
use std::fiber;

fn library(n: u32) -> u32 needs(&mut Suspend, &Spawn, &Abort) {
    fiber::run([n] || needs(&mut Suspend, &Schedule, &Abort) {
        let f = fiber::spawn([n] || n.wrapping_mul(2)).or_abort();
        f.join()
    })
}

fn app() -> u32 needs(&mut Suspend, &Spawn, &Abort) {
    fiber::run(|| needs(&mut Suspend, &Spawn, &Abort) { library(3) })
}
'''),
("one-read-for-both","accept","Is a file read the same call in a thread and in a fiber?","rt.io",'''
use std::fiber;
use std::fs::File;
use std::io::IoError;

fn count(f: &File) -> Result<usize, IoError> needs(&mut Suspend) {
    let mut buf = [0u8; 16];
    f.read_at(&mut buf[..], 0)
}

fn twice(f: File) -> Result<usize, IoError> needs(&mut Suspend, &Spawn) {
    let here = count(&f)?;
    let there = fiber::run([f] || needs(&mut Suspend) { count(&f) })?;
    Ok(here.wrapping_add(there))
}
'''),
("file-closed-after-a-cancelled-read","accept","Is a file closed when the read of a cancelled fiber fails?","std.io.close",'''
use std::fs::File;
use std::io::IoError;

fn first(name: &str) -> Result<u8, IoError> needs(&Fs, &mut Suspend) {
    let f = File::open(&name)?;
    let mut buf = [0u8; 1];
    let _ = f.read_at(&mut buf[..], 0)?;       // `Err(IoError::Cancelled)` leaves here, and closes `f` all the same
    Ok(buf[0])
}
'''),
("file-dropped-in-a-lock-block","reject","Can a file be closed while a lock is held?","std.io.close",'''
use std::fs::File;
use std::sync::Mutex;

fn replace(count: &Mutex<u32>, f: File) needs(&mut Suspend) {
    using count.lock() as mut n {
        let old = f;
        n = n.wrapping_add(1);
    }
}
''',"Suspend"),
("file-dropped-between-two-turns","accept","Can the code that runs a loop drop a file that one of its fibers gave it?","rt.io",'''
use std::fiber::{Fifo, ReadyFiber, Runtime, System};
use std::fs::File;

fn frame(rt: &mut Runtime<Fifo<ReadyFiber>, System>, old: File) needs(&mut Suspend) {
    let _ = rt.run_turn();
    std::mem::drop(old);                       // needs no turn of `rt`, whichever driver opened the file
    let _ = rt.run_turn();
}
'''),
("file-closed-for-its-answer","accept","Can a program see an error that the system has only when it closes a file?","std.io.close",'''
use std::fs::File;
use std::io::IoError;

fn done(f: File) -> Result<(), IoError> needs(&mut Suspend) {
    f.sync()?;                                 // on an error the `drop` closes the file
    f.close()                                  // closes it too, and says how that went
}
'''),
("file-used-after-its-closing-failed","reject","Is a file still there if closing it gave an error?","std.io.close",'''
use std::fs::File;
use std::io::IoError;

fn again(f: File) -> Result<(), IoError> needs(&mut Suspend) {
    match f.close() {
        Ok(_) => Ok(()),
        Err(_) => f.close(),
    }
}
''',"`f`"),
("read-that-does-not-say-it-waits","reject","Can a function read a file without saying that it may wait?","rt.io",'''
use std::fs::File;
use std::io::IoError;

fn head(f: &File) -> Result<usize, IoError> {
    let mut buf = [0u8; 16];
    f.read_at(&mut buf[..], 0)
}
''',"Suspend"),
("one-parser","accept","Can one parser read from a connection and from bytes in memory?","std.io.read",'''
use std::io::{Bytes, IoError, Read};
use std::net::TcpStream;

fn first<R: ?Send + Read>(r: &mut R) -> Result<u8, IoError> needs(&R::Needs, &mut R::NeedsMut) {
    let mut buf = [0u8; 1];
    let n = r.read(&mut buf[..])?;
    if n == 1 { Ok(buf[0]) } else { Err(IoError::UnexpectedEnd) }
}

fn from_memory(bytes: &[u8]) -> Result<u8, IoError> {
    using<k> bytes.lend() as b {
        let mut rest = Bytes::new(b);          // it needs `&Alive<k>`, and nothing to wait with
        first(&mut rest)
    }
}
fn from_the_network(conn: &mut TcpStream) -> Result<u8, IoError> needs(&mut Suspend) { first(&mut conn) }
'''),
("one-parser-on-a-connection-unmarked","reject","Does a generic parser hide that it waits when it reads from a connection?","std.io.read",'''
use std::io::{IoError, Read};
use std::net::TcpStream;

fn first<R: ?Send + Read>(r: &mut R) -> Result<u8, IoError> needs(&R::Needs, &mut R::NeedsMut) {
    let mut buf = [0u8; 1];
    let n = r.read(&mut buf[..])?;
    if n == 1 { Ok(buf[0]) } else { Err(IoError::UnexpectedEnd) }
}

fn from_the_network(conn: &mut TcpStream) -> Result<u8, IoError> { first(&mut conn) }
''',"Suspend"),
("reader-that-stays-on-its-thread","accept","Can a parser read from something that may not go to another thread?","std.io.read types.class.send",'''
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
'''),
("write-that-makes-no-progress","reject","Can a `write` take nothing and call that a success?","std.io.read",'''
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
''',"buf.len()"),
("server","accept","Can a server be written with std alone, without naming a runtime?","std.io.modules",'''
use std::fiber;
use std::io::{IoError, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::Sender;

fn handle(mut conn: TcpStream) -> Result<(), IoError> needs(&mut Suspend) {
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
}
'''),
("sleep-without-a-clock","reject","Does a function that sleeps say that it uses the clock?","std.io.modules",'''
use std::time::{sleep, Duration};

fn pause() needs(&mut Suspend) { let _ = sleep(Duration::secs(1)); }
''',"Clock"),
("wait-for-a-descriptor","accept","Can a library that does its own system calls wait for its descriptor under every runtime?","std.io.ready",'''
use std::os::unix::Fd;
use std::io::IoError;

import c "own.h" {
    trusted "reads what is there and never waits"
    fn own_read(fd: i32) -> i32 needs(&Host);
}

fn next(fd: &Fd) -> Result<i32, IoError> needs(&mut Suspend, &Host) {
    fd.readable()?;
    Ok(own_read(fd.number()))
}
'''),
("wait-for-a-descriptor-without-host","reject","Does the use of a raw descriptor show in a signature?","std.io.ready",'''
use std::os::unix::Fd;
use std::io::IoError;

fn next(fd: &Fd) -> Result<(), IoError> needs(&mut Suspend) { fd.readable() }
''',"Host"),
("ring-with-settings","accept","Can a program set up the driver that uses io_uring?","std.io.linux rt.parts",'''
use std::fiber::{run_with, Fifo};
use std::io::IoError;
use std::os::linux::Uring;

fn start() -> Result<u32, IoError> needs(&mut Suspend, &Spawn, &Host) {
    let ring = Uring::new()?.entries(4096);
    Ok(run_with(Fifo::new(), ring, || 7u32))
}
'''),
("receive-into-a-block","accept","Can a connection wait for bytes without a buffer of its own?","std.io.receive",'''
use std::io::IoError;
use std::net::TcpStream;

fn count(conn: &mut TcpStream) -> Result<usize, IoError> needs(&mut Suspend) {
    using conn.receive()? as data { Ok(data.len()) }
}
'''),
("received-bytes-leave","reject","Can the bytes of a shared buffer be used after their block?","std.io.receive",'''
use std::io::IoError;
use std::net::TcpStream;

fn count(conn: &mut TcpStream) -> Result<usize, IoError> needs(&mut Suspend) {
    let kept = using conn.receive()? as data { data };
    Ok(kept.len())
}
''',"`data`"),
("many-reads","accept","Can one fiber have several reads of a file in flight?","std.io.many",'''
use std::fs::File;
use std::io::IoError;

fn load(f: &File, pages: &mut [[u8; 4096]], offsets: &[u64]) -> Result<(), (usize, IoError)>
    needs(&mut Suspend, @(pages.len() == offsets.len()))
{
    f.read_many(&mut pages, &offsets)
}
'''),
("many-reads-without-as-many-places","reject","Can more reads be started than there are places for?","std.io.many",'''
use std::fs::File;
use std::io::IoError;

fn load(f: &File, pages: &mut [[u8; 4096]], offsets: &[u64]) -> Result<(), (usize, IoError)> needs(&mut Suspend) {
    f.read_many(&mut pages, &offsets)
}
''',"offsets.len()"),
("every-order-counts-once","accept","Can a test run a program under a thousand orders of events, with messages lost?","sim.check sim.world sim.repeat",'''
use std::io::{IoError, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sim;
use std::test::TestResult;
use std::time::Duration;

fn echo(port: u16) -> Result<(), IoError> needs(&mut Suspend, &Net) {
    let mut listener = TcpListener::bind(port)?;
    loop {
        let mut conn = listener.accept()?;
        let mut buf = [0u8; 1];
        let n = conn.read(&mut buf[..])?;
        conn.write_all(&buf[0..n])?;
    }
}

fn ask() -> Result<bool, IoError> needs(&mut Suspend, &Net) {
    let mut conn = TcpStream::connect("echo", 7)?;
    let mut buf = [5u8; 1];
    conn.write_all(&buf[..])?;
    let n = conn.read(&mut buf[..])?;
    Ok(n == 0 || buf[0] == 5)
}

#[test]
fn answers_or_fails() -> TestResult needs(&mut Suspend) {
    sim::check(1000, |world| needs(&mut Suspend, &Net) {
        let server = world.machine("echo", || needs(&mut Suspend, &Net) { echo(7) });
        world.lose_messages(2);
        world.after(Duration::secs(3), [server] || server.restart());
        match ask() { Ok(right) => sim::expect(right), Err(_) => sim::expect(true) }
    })
}
'''),
("machine-that-forgets-its-statics","accept","Does a machine of a simulation start again as a new process would?","sim.world sim.repeat",'''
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
'''),
("simulation-in-a-lock-block","reject","Can a simulation run while a block has a lock?","sim.check",'''
use std::sim;
use std::sync::Mutex;
use std::test::TestResult;

fn wrong(count: &Mutex<u32>) -> TestResult needs(&mut Suspend) {
    using count.lock() as mut n {
        n.* = 1;
        sim::check(10, |world| sim::expect(true))
    }
}
''',"Suspend"),
("simulated-abort-without-the-real-one","reject","Can a simulated program end the process, if its test may not?","sim.check",'''
use std::sim;
use std::test::TestResult;

fn check(n: u32) needs(&Abort) { assert!(n < 9); }

fn small() -> TestResult needs(&mut Suspend) {
    sim::check(10, |world| needs(&Abort) { check(3); sim::expect(true) })
}
''',"Abort"),
("simulated-code-reads-the-real-clock","reject","Can a simulated program read the machine's own clock through C?","sim.repeat trust.import.roots.direct",'''
use std::sim;
use std::test::TestResult;

import c "own_clock.h" {
    trusted "reads the clock of the system"
    fn own_now() -> u64 needs(&Clock, &Host);
}

#[test]
fn later() -> TestResult needs(&mut Suspend) {
    sim::check(1000, |world| needs(&Clock) { sim::expect(own_now() > 0) })
}
''',"Host"),
("import-that-reads-the-clock","accept","Does a C function that reads the clock itself list `&Host` too?","trust.import.roots.direct",'''
import c "own_clock.h" {
    trusted "reads the clock of the system"
    fn own_now() -> u64 needs(&Clock, &Host);
}

fn age(born: u64) -> u64 needs(&Clock, &Host) { own_now().wrapping_sub(born) }
'''),
("import-that-waits-for-the-network","reject","Can a C function that waits for another machine leave out `&Host`?","trust.import.roots.direct",'''
import c "db.h" {
    trusted "waits for the server's answer"
    fn db_wait(n: i32) -> i32 needs(&mut Suspend, &Net);
}
''',"Host"),
("sim-without-a-simulated-world","reject","Can a job of a simulation ask for a process of its own?","sim.world sim.check",'''
use std::sim;
use std::test::TestResult;

fn restart_everything() needs(&Process) {}

#[test]
fn starts() -> TestResult needs(&mut Suspend) {
    sim::check(1000, |world| {
        let _ = world.machine("shop", || needs(&Process) { restart_everything() });
        sim::expect(true)
    })
}
''',"Process"),
("print-after-the-lock-block","accept","How does a program print something that a lock protects?","std.io.print",'''
use std::io::println;
use std::sync::Mutex;

fn report(users: &Mutex<Vec<u32, Malloc>>) needs(&mut Suspend, &Stdio) {
    let n = using users.lock() as u { u.len() };
    let _ = println(f"{n} users");
}
'''),
("print-in-a-lock-block","reject","Can code print while it holds a lock?","std.io.print",'''
use std::io::println;
use std::sync::Mutex;

fn report(users: &Mutex<Vec<u32, Malloc>>) needs(&mut Suspend, &Stdio) {
    using users.lock() as u {
        let n = u.len();
        let _ = println(f"{n} users");
    }
}
''',"Suspend"),
("print-without-suspend","reject","Can a function print without saying that it may wait?","std.io.print",'''
use std::io::println;

fn greet() needs(&Stdio) { let _ = println(f"hello"); }
''',"Suspend"),
("debug-in-a-lock-block","accept","Can code print for debugging while it holds a lock, and without a permission?","text.debug.late",'''
use std::sync::Mutex;

fn clear(users: &Mutex<Vec<u32, Malloc>>) needs(&mut Suspend) {
    using users.lock() as mut u {
        let n = u.len();
        debug!(f"{n} users");
        u.clear();
    }
}
'''),
]
