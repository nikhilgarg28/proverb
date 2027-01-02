def sub(p,pairs):
    s=open(p).read()
    for a,b in pairs:
        assert s.count(a)==1,(p,s.count(a),a[:90]); s=s.replace(a,b)
    open(p,'w').write(s)
sub('/tmp/gen/t134.py',[
('''r("closure-parameter-without-a-list",''','''SEAT="""use std::perm::Fungible;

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
r("closure-parameter-without-a-list",'''),
])
sub('/tmp/gen/t150.py',[
('''("group-handle-leaves","reject",''','''("value-opened-before-its-group","accept","Does a value whose `drop` waits for a group's fiber go after the group, on an error too?","fiber.group drop.waits",\'\'\'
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
\'\'\'),
("group-handle-leaves","reject",'''),
])
sub('/tmp/gen/t151.py',[
('''("read-that-does-not-say-it-waits","reject",''','''("file-closed-after-a-cancelled-read","accept","Is a file closed when the read of a cancelled fiber fails?","std.io.close",\'\'\'
use std::fs::File;
use std::io::IoError;

fn first(name: &str) -> Result<u8, IoError> needs(&Fs, &mut Suspend) {
    let f = File::open(&name)?;
    let mut buf = [0u8; 1];
    let _ = f.read_at(&mut buf[..], 0)?;       // `Err(IoError::Cancelled)` leaves here, and closes `f` all the same
    Ok(buf[0])
}
\'\'\'),
("file-dropped-in-a-lock-block","reject","Can a file be closed while a lock is held?","std.io.close",\'\'\'
use std::fs::File;
use std::sync::Mutex;

fn replace(count: &Mutex<u32>, f: File) needs(&mut Suspend) {
    using count.lock() as mut n {
        let old = f;
        n = n.wrapping_add(1);
    }
}
\'\'\',"Suspend"),
("read-that-does-not-say-it-waits","reject",'''),
])
