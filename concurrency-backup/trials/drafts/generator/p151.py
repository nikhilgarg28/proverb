import re
p='/tmp/gen/t151.py'
s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:90]); s=s.replace(a,b)
def ent(name,new):
    global s
    a=s.index(f'("{name}",'); m=re.compile(r"^'''(,\".*?\")?\),\n",re.M).search(s,a)
    s=s[:a]+new.strip('\n')+'\n'+s[m.end():]
# drivers
r("use std::fiber::{Driver, NoOtherThread, Op, OpId, OpKind};","use std::fiber::{Driver, Op, OpId, Wake};")
r('''pub struct OnlyClock { now: Instant }
impl Driver''','''pub struct NoOtherThread {}
impl Wake for NoOtherThread { fn wake(&self) {} }

pub struct OnlyClock { now: Instant }
impl Driver''')
r('''    fn next(&mut self) -> Option<F> {
        match self.urgent.unlink_front() { Some(f) => Some(f), None => self.rest.unlink_front() }
    }
}''','''    fn next(&mut self) -> Option<F> {
        match self.urgent.unlink_front() { Some(f) => Some(f), None => self.rest.unlink_front() }
    }
'''+"'''+END+'''"+'''}''')
r('''    fn next(&mut self) -> Option<F> { self.urgent.unlink_front() }
}''','''    fn next(&mut self) -> Option<F> { self.urgent.unlink_front() }
'''+"'''+END+'''"+'''}''',2)
r("C=[\n",'''END=\'\'\'    fn end(self, back: &mut Returned<F>) {
        let UrgentFirst { mut urgent, mut rest } = self;
        while let Some(f) = urgent.unlink_front() { back.take(f); }
        while let Some(f) = rest.unlink_front() { back.take(f); }
        urgent.free();
        rest.free();
    }
\'\'\'
C=[
''')
r("use std::fiber::{Policy, Runnable};","use std::fiber::{Policy, Returned, Runnable};")
r("pub struct UrgentFirst<F: ?Discard>","pub struct UrgentFirst<F: ?Send + ?Discard>")
r("impl<F: ?Discard + Runnable> Policy<F>","impl<F: ?Send + ?Discard + Runnable> Policy<F>",3)
ent('a-loop-of-its-own','''
("a-loop-of-its-own","accept","Can a game run fibers for two milliseconds in each frame?","rt.own.loop",\'\'\'
use std::fiber::{Fifo, Runtime, System};
use std::time::Duration;

fn frames(n: u32) needs(&mut Suspend, &Spawn, &Host, &Abort) {
    let mut rt = Runtime::new(Fifo::new(), System::new());
    let first = rt.start(|| 7u32).or_abort();
    for _ in 0u32..n { rt.run_for(Duration::millis(2)); }
    let _ = first.join();
    let _ = rt.finish();
}
\'\'\'),
("a-loop-in-a-lock-block","reject","Can other fibers run while a block has a lock?","rt.own.loop",\'\'\'
use std::fiber::{Fifo, Runtime, System};
use std::sync::Mutex;
use std::time::Duration;

fn frame(rt: &mut Runtime<Fifo, System>, score: &Mutex<u32>) needs(&mut Suspend) {
    using score.lock() as mut n {
        rt.run_for(Duration::millis(2));
        n.* = 0;
    }
}
\'\'\',"Suspend"),
("driver-of-the-system-without-host","reject","Does a function that makes a driver for the system say so?","rt.driver",\'\'\'
use std::fiber::{run_with, Fifo, System};

fn start() -> u32 needs(&mut Suspend, &Spawn) { run_with(Fifo::new(), System::new(), || 7u32) }
\'\'\',"Host"),
''')
ent('runtime-not-finished','''
("runtime-not-finished","reject","Can a runtime go out of scope with fibers in it?","rt.own.loop",\'\'\'
use std::fiber::{Fifo, Runtime, System};

fn frames() needs(&mut Suspend, &Spawn, &Host) {
    let rt = Runtime::new(Fifo::new(), System::new());
}
\'\'\',"rt"),
''')
ent('one-read-for-both','''
("one-read-for-both","accept","Is a file read the same call in a thread and in a fiber?","rt.io",\'\'\'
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
\'\'\'),
''')
r('''    let mut buf = [0u8; 16];
    f.read_at(&mut buf, 0)
}
\'\'\',"Suspend"),''','''    let mut buf = [0u8; 16];
    f.read_at(&mut buf[..], 0)
}
\'\'\',"Suspend"),''')
FIRST='''fn first<R: Read>(r: &mut R) -> Result<u8, IoError> needs(&mut R::NeedsMut) {
    let mut buf = [0u8; 1];
    r.read(&mut buf)?;
    Ok(buf[0])
}'''
r(FIRST,'''fn first<R: Read>(r: &mut R) -> Result<u8, IoError> needs(&mut R::NeedsMut) {
    let mut buf = [0u8; 1];
    let n = r.read(&mut buf[..])?;
    if n == 1 { Ok(buf[0]) } else { Err(IoError::UnexpectedEnd) }
}''',2)
r('''    let n = conn.read(&mut buf)?;
    conn.write(&buf[0..n])?;
    Ok(())''','''    let n = conn.read(&mut buf[..])?;
    conn.write_all(&buf[0..n])''')
r("            g.spawn([conn] || needs(&mut Suspend) { handle(conn) }).or_abort();","            let _ = g.spawn([conn] || needs(&mut Suspend) { handle(conn) }).or_abort();")
r("{ sleep(Duration::secs(1)).ok(); }","{ let _ = sleep(Duration::secs(1)); }")
r('''fn load(f: &File, pages: &mut [[u8; 4096]], offsets: &[u64]) -> Result<(), IoError>
    needs(&mut Suspend, @(pages.len() == offsets.len()))''','''fn load(f: &File, pages: &mut [[u8; 4096]], offsets: &[u64]) -> Result<(), (usize, IoError)>
    needs(&mut Suspend, @(pages.len() == offsets.len()))''')
r("offsets: &[u64]) -> Result<(), IoError> needs(&mut Suspend) {","offsets: &[u64]) -> Result<(), (usize, IoError)> needs(&mut Suspend) {")
ent('every-order-counts-once','''
("every-order-counts-once","accept","Can a test run a program under a thousand orders of events, with messages lost?","sim.check sim.world sim.repeat",\'\'\'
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
\'\'\'),
("simulation-in-a-lock-block","reject","Can a simulation run while a block has a lock?","sim.check",\'\'\'
use std::sim;
use std::sync::Mutex;
use std::test::TestResult;

fn wrong(count: &Mutex<u32>) -> TestResult needs(&mut Suspend) {
    using count.lock() as mut n {
        n.* = 1;
        sim::check(10, |world| sim::expect(true))
    }
}
\'\'\',"Suspend"),
("simulated-abort-without-the-real-one","reject","Can a simulated program end the process, if its test may not?","sim.check",\'\'\'
use std::sim;
use std::test::TestResult;

fn check(n: u32) needs(&Abort) { assert!(n < 9); }

fn small() -> TestResult needs(&mut Suspend) {
    sim::check(10, |world| needs(&Abort) { check(3); sim::expect(true) })
}
\'\'\',"Abort"),
''')
r('''#[test]
fn later() -> TestResult {''','''#[test]
fn later() -> TestResult needs(&mut Suspend) {''')
r('''#[test]
fn starts() -> TestResult {''','''#[test]
fn starts() -> TestResult needs(&mut Suspend) {''')
r('''        world.machine("shop", || needs(&Process) { restart_everything() });''','''        let _ = world.machine("shop", || needs(&Process) { restart_everything() });''')
r('''("sim-without-a-simulated-world",''','''("import-that-waits-for-the-network","reject","Can a C function that waits for another machine leave out `&Host`?","trust.import.roots.direct",\'\'\'
import c "db.h" {
    trusted "waits for the server's answer"
    fn db_wait(n: i32) -> i32 needs(&mut Suspend, &Net);
}
\'\'\',"Host"),
("sim-without-a-simulated-world",''')
open(p,'w').write(s)
