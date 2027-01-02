DRV='''
use std::fiber::{Driver, NoOtherThread, Op, OpId, OpKind};
use std::time::Instant;

pub struct OnlyClock { now: Instant }
impl Driver for OnlyClock {
    type Waker = NoOtherThread;
    fn now(&self) -> Instant { self.now }
    fn start(&mut self, op: Op) -> Result<(), Op> { %s }
    fn cancel(&mut self, id: OpId) {}
    fn wait(&mut self, until: Option<Instant>) needs(&mut Suspend) {
        if let Some(t) = until { self.now = t; }
    }
    fn waker(&self) -> NoOtherThread { NoOtherThread {} }
}
'''
POL='''
use std::collections::Deque;
use std::fiber::{Policy, Runnable};

#[derive(!Discard)]
pub struct UrgentFirst<F: ?Discard> { urgent: Deque<F, Malloc>, rest: Deque<F, Malloc> }
'''
C=[
("urgent-first","accept","Can a program choose which of its fibers runs next?","rt.policy rt.parts",POL+'''
impl<F: ?Discard + Runnable> Policy<F> for UrgentFirst<F> {
    fn ready(&mut self, f: F) {
        if f.priority() > 0 { self.urgent.link_back(f) } else { self.rest.link_back(f) }
    }
    fn next(&mut self) -> Option<F> {
        match self.urgent.unlink_front() { Some(f) => Some(f), None => self.rest.unlink_front() }
    }
}
'''),
("policy-loses-a-fiber","reject","Can a policy forget a fiber that is ready to run?","rt.policy",POL+'''
impl<F: ?Discard + Runnable> Policy<F> for UrgentFirst<F> {
    fn ready(&mut self, f: F) {
        if f.priority() > 0 { self.urgent.link_back(f) }
    }
    fn next(&mut self) -> Option<F> { self.urgent.unlink_front() }
}
''',"f"),
("policy-runs-one-twice","reject","Can a policy put one fiber in two queues?","rt.policy",POL+'''
impl<F: ?Discard + Runnable> Policy<F> for UrgentFirst<F> {
    fn ready(&mut self, f: F) { self.urgent.link_back(f); self.rest.link_back(f); }
    fn next(&mut self) -> Option<F> { self.urgent.unlink_front() }
}
''',"f"),
("driver-that-only-has-a-clock","accept","Can a driver leave every read and write to std?","rt.driver rt.parts",DRV%'Err(op)'+'''
fn start(clock: OnlyClock) -> u32 needs(&mut Suspend, &Spawn) {
    std::fiber::run_with(std::fiber::Fifo::new(), clock, || 7u32)
}
'''),
("driver-forgets-an-operation","reject","Can a driver take an operation and never finish it?","rt.driver",DRV%'Ok(())',"op"),
("a-loop-of-its-own","accept","Can a game run fibers for two milliseconds in each frame?","rt.own.loop",'''
use std::fiber::{Fifo, Runtime, System};
use std::time::Duration;

fn frames(n: u32) needs(&mut Suspend, &Spawn, &Clock, &Abort) {
    let mut rt = Runtime::new(Fifo::new(), System::new());
    rt.start(|| ()).or_abort();
    for _ in 0u32..n { rt.run_for(Duration::millis(2)); }
    rt.finish();
}
'''),
("runtime-not-finished","reject","Can a runtime go out of scope with fibers in it?","rt.own.loop",'''
use std::fiber::{Fifo, Runtime, System};

fn frames() needs(&mut Suspend, &Spawn, &Abort) {
    let mut rt = Runtime::new(Fifo::new(), System::new());
    rt.start(|| ()).or_abort();
}
''',"rt"),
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

fn head(f: &File) -> Result<u8, IoError> needs(&mut Suspend) {
    let mut buf = [0u8; 16];
    f.read_at(&mut buf, 0)?;
    Ok(buf[0])
}

fn twice(f: File) -> Result<u8, IoError> needs(&mut Suspend, &Spawn) {
    head(&f)?;
    fiber::run([f] || needs(&mut Suspend) { head(&f) })
}
'''),
("read-that-does-not-say-it-waits","reject","Can a function read a file without saying that it may wait?","rt.io",'''
use std::fs::File;
use std::io::IoError;

fn head(f: &File) -> Result<usize, IoError> {
    let mut buf = [0u8; 16];
    f.read_at(&mut buf, 0)
}
''',"Suspend"),
("one-parser","accept","Can one parser read from a connection and from bytes in memory?","std.io.read",'''
use std::io::{IoError, Read};
use std::net::TcpStream;

fn first<R: Read>(r: &mut R) -> Result<u8, IoError> needs(&mut R::NeedsMut) {
    let mut buf = [0u8; 1];
    r.read(&mut buf)?;
    Ok(buf[0])
}

fn from_memory(bytes: &[u8]) -> Result<u8, IoError> {
    let mut rest = std::io::Bytes::new(bytes);
    first(&mut rest)
}
fn from_the_network(conn: &mut TcpStream) -> Result<u8, IoError> needs(&mut Suspend) { first(&mut conn) }
'''),
("one-parser-on-a-connection-unmarked","reject","Does a generic parser hide that it waits when it reads from a connection?","std.io.read",'''
use std::io::{IoError, Read};
use std::net::TcpStream;

fn first<R: Read>(r: &mut R) -> Result<u8, IoError> needs(&mut R::NeedsMut) {
    let mut buf = [0u8; 1];
    r.read(&mut buf)?;
    Ok(buf[0])
}

fn from_the_network(conn: &mut TcpStream) -> Result<u8, IoError> { first(&mut conn) }
''',"Suspend"),
("server","accept","Can a server be written with std alone, without naming a runtime?","std.io.modules",'''
use std::fiber;
use std::io::IoError;
use std::net::{TcpListener, TcpStream};

fn handle(mut conn: TcpStream) -> Result<(), IoError> needs(&mut Suspend) {
    let mut buf = [0u8; 512];
    let n = conn.read(&mut buf)?;
    conn.write(&buf[0..n])?;
    Ok(())
}

pub fn serve(port: u16) -> Result<(), IoError> needs(&mut Suspend, &Schedule, &Net, &Abort) {
    let mut listener = TcpListener::bind(port)?;
    using fiber::group() as mut g {
        loop {
            let conn = listener.accept()?;
            g.spawn([conn] || needs(&mut Suspend) { handle(conn) }).or_abort();
        }
    }
}
'''),
("sleep-without-a-clock","reject","Does a function that sleeps say that it uses the clock?","std.io.modules",'''
use std::time::{sleep, Duration};

fn pause() needs(&mut Suspend) { sleep(Duration::secs(1)).ok(); }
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
''',"data"),
("many-reads","accept","Can one fiber have several reads of a file in flight?","std.io.many",'''
use std::fs::File;
use std::io::IoError;

fn load(f: &File, pages: &mut [[u8; 4096]], offsets: &[u64]) -> Result<(), IoError>
    needs(&mut Suspend, @(pages.len() == offsets.len()))
{
    f.read_many(&mut pages, &offsets)
}
'''),
("many-reads-without-as-many-places","reject","Can more reads be started than there are places for?","std.io.many",'''
use std::fs::File;
use std::io::IoError;

fn load(f: &File, pages: &mut [[u8; 4096]], offsets: &[u64]) -> Result<(), IoError> needs(&mut Suspend) {
    f.read_many(&mut pages, &offsets)
}
''',"len"),
("every-order-counts-once","accept","Can a test run a program under a thousand orders of events, with messages lost?","sim.check sim.world sim.repeat",'''
use std::io::IoError;
use std::net::{TcpListener, TcpStream};
use std::sim;
use std::test::TestResult;
use std::time::Duration;

fn echo(port: u16) -> Result<(), IoError> needs(&mut Suspend, &Net) {
    let mut listener = TcpListener::bind(port)?;
    loop {
        let mut conn = listener.accept()?;
        let mut buf = [0u8; 1];
        conn.read(&mut buf)?;
        conn.write(&buf)?;
    }
}

fn ask() -> Result<u8, IoError> needs(&mut Suspend, &Net) {
    let mut conn = TcpStream::connect("echo", 7)?;
    let mut buf = [5u8; 1];
    conn.write(&buf)?;
    conn.read(&mut buf)?;
    Ok(buf[0])
}

#[test]
fn answers_or_fails() -> TestResult {
    sim::check(1000, |world| needs(&mut Suspend, &Net) {
        let server = world.machine("echo", || needs(&mut Suspend, &Net) { echo(7) });
        world.lose_messages(2);
        world.after(Duration::secs(3), [server] || server.restart());
        match ask() { Ok(n) => sim::expect(n == 5), Err(_) => sim::expect(true) }
    })
}
'''),
("simulated-code-reads-the-real-clock","reject","Can a simulated program read the machine's own clock through C?","sim.repeat trust.import.roots.direct",'''
use std::sim;
use std::test::TestResult;

import c "own_clock.h" {
    trusted "reads the clock of the system"
    fn own_now() -> u64 needs(&Clock, &Host);
}

#[test]
fn later() -> TestResult {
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
("sim-without-a-simulated-world","reject","Can a job of a simulation ask for a process of its own?","sim.world sim.check",'''
use std::sim;
use std::test::TestResult;

fn restart_everything() needs(&Process) {}

#[test]
fn starts() -> TestResult {
    sim::check(1000, |world| {
        world.machine("shop", || needs(&Process) { restart_everything() });
        sim::expect(true)
    })
}
''',"Process"),
]
