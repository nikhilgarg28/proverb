p='/tmp/gen/t150.py'
s=open(p).read()
open('/tmp/gen/t150.before-turns.py','w').write(s)
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a[:80]); s=s.replace(a,b)
r("use std::task::{select, First, Source, Waiter};","use std::task::{First, Source, Turns, Waiter};")
r("use std::task::{select, First};","use std::task::{First, Turns};",6)
r("match select(&mut left, &mut right)? {","match Turns::new().select((&mut left, &mut right))? {")
r("""fn next(inbox: &mut Receiver<u32>, tick: &mut Interval) -> Result<Option<u32>, Stop> needs(&mut Suspend) {
    match select(&mut inbox, &mut tick)? {""","""fn next(turns: &mut Turns, inbox: &mut Receiver<u32>, tick: &mut Interval) -> Result<Option<u32>, Stop>
    needs(&mut Suspend)
{
    match turns.select((&mut inbox, &mut tick))? {""")
r("""    let mut n = 0u32;
    while n < 100 {
        match select(&mut inbox, &mut tick)? {
            First::A(Some(_)) => { n = n.wrapping_add(1); }
            First::A(None) => { inbox = None; }        // it would be ready each time, and `tick` never have its turn""","""    let mut n = 0u32;
    let mut turns = Turns::new();
    while n < 100 {
        match turns.select((&mut inbox, &mut tick))? {
            First::A(Some(_)) => { n = n.wrapping_add(1); }
            First::A(None) => { inbox = None; }        // it would be ready each time, and the loop never wait""")
r("""fn next(inbox: &mut Receiver<u32>, ticks: &mut Ticks) -> Result<Option<u32>, Stop> needs(&mut Suspend) {
    match select(&mut inbox, &mut ticks)? {""","""fn next(turns: &mut Turns, inbox: &mut Receiver<u32>, ticks: &mut Ticks) -> Result<Option<u32>, Stop>
    needs(&mut Suspend)
{
    match turns.select((&mut inbox, &mut ticks))? {""")
r("    match select(&mut f, &mut limit) {","    match Turns::new().select((&mut f, &mut limit)) {")
r("    select(&mut inbox, &mut n)\n","    Turns::new().select((&mut inbox, &mut n))\n")
r("    select(&mut a, &mut b)\n","    Turns::new().select((&mut a, &mut b))\n")
r("""("drop-that-waits","accept",""","""("select-three","accept","Can a function wait for the first of three things?","select.first",'''
use std::sync::{Receiver, Stop};
use std::task::{First3, Turns};
use std::time::Interval;

fn next(turns: &mut Turns, a: &mut Receiver<u32>, b: &mut Receiver<bool>, tick: &mut Interval) -> Result<u32, Stop>
    needs(&mut Suspend)
{
    match turns.select((&mut a, &mut b, &mut tick))? {
        First3::A(n) => n.ok_or(Stop::Closed),
        First3::B(yes) => Ok(if yes == Some(true) { 1 } else { 0 }),
        First3::C(_) => Ok(0),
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
            First::A(n) => { sum = sum.wrapping_add(n.ok_or(Stop::Closed)?); }
            First::B(n) => { sum = sum.wrapping_sub(n.ok_or(Stop::Closed)?); }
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
            First::A(n) => { let _ = n.ok_or(Stop::Closed)?; }
            First::B(n) => { let _ = n.ok_or(Stop::Closed)?; late = late.wrapping_add(1); }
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
("drop-that-waits","accept",""")
open(p,'w').write(s)
