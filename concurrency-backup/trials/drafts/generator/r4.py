import textwrap
def sub(p,pairs):
    s=open(p).read()
    for a,b in pairs:
        assert s.count(a)==1,(p,s.count(a),a[:90]); s=s.replace(a,b)
    open(p,'w').write(s)
def cut(p,a,b,t):
    s=open(p).read(); assert s.count(a)==1,(p,a[:60],s.count(a)); i=s.index(a); j=s.index(b,i); open(p,'w').write(s[:i]+t+s[j:])
def w(t,ind=''): return '\n'.join(textwrap.wrap(' '.join(t.split()),98,subsequent_indent=ind,break_long_words=False,break_on_hyphens=False))+'\n'
R='/home/user/proverb/'
p=R+'spec/151-proposed-runtimes-and-io.md'
cut(p,"What is open belongs to the operating system, or to the one driver","Numbers are used again (`std.io.close`)",
w("""What is open belongs to the operating system, or to the one scheduler whose driver opened it with a
number of its own (`rt.driver`). Something of the system's may be opened in a thread and used in a fiber, or
the other way round, and under any driver. Something of a driver's is used by the fibers of its scheduler,
and by those of a scheduler that passes its operations on to it. At every other place, and after its scheduler
has ended, using it gives `IoError::OtherDriver`. std keeps beside the number which scheduler it is.
No two of a program count as one, also if one gets the driver that another had.""")+"\n"+
w("""Where such a thing can't be used it can still be dropped. The `drop` then *returns* it to its scheduler and
waits for nothing. So the code that has to run this scheduler may drop it between two turns, and
so may another thread. The return wakes the driver. The scheduler closes the thing in its next turn, by an `Op` that no
fiber waits for, and it ends only after it has done so with all that was returned to it. What a return needs is
set aside when the thing is opened, so it never fails for want of memory.""")+"\n"+
w("""After its scheduler has ended, dropping such a thing does nothing. What is still open then can't be used by
anyone, and is the driver's to clear away. So each thing is closed at most once, and by no other driver than the one that opened it.""")+"\n")
cut(p,"In a fiber it is an `Op`, which belongs to the driver or to a helper thread until it is finished.","r[std.io.print]",
w("""In a fiber it is an `Op`, which belongs to the driver or to a helper thread until it is finished.
It ends the thing that it was made for, and its result is known by its `OpId`, not by the number.
If no helper thread can be started, the scheduler's own thread closes the thing.""")+"\n"+
w("""All this holds of a number of a driver's own too, which that driver may use again as soon as it has begun
to close the thing. If it hands the closing back, nobody else can do it. Then the `drop` returns, the driver is not asked again, and the
thing is open until its scheduler ends. Outside that scheduler a `drop` only returns the thing to it (`rt.io`).""")+"\n"+
w("""Each of these types has `close(self) -> Result<(), IoError>` as well. It does what the `drop` does, and
gives what the system answered. It reports no request to stop, and whatever it gives, the handle is gone and nothing is tried
again. For something of a driver's it gives `IoError::Unsupported` if the driver hands the closing back, and
`IoError::OtherDriver` where it only returns the thing.""")+"\n"+
w("""So a `drop` says nothing of whether what was written before has arrived. `file.sync()` waits until it is on the disk,
and the `finish` of a buffered writer gives the rest of it to the system (`drop.waits`). These are waits like others, and report a request.
An error that a system has only at the closing, as Linux may for a disk quota or a file on a network, comes
from `close` alone, also after a `sync` that gave none.""")+"\n")
sub(p,[("does, and `rt.start_on<t>(job)` one as `fiber::spawn_on<t>` does. `rt.finish()` runs the rest to\nits end, ends the policy, and gives back the driver.\n",
w("""does, and `rt.start_on<t>(job)` one as `fiber::spawn_on<t>` does. `rt.finish()` runs the rest to
its end, closes what was returned (`rt.io`), ends the policy, and gives back the driver."""))])
sub(R+'spec/150-proposed-waiting-and-fibers.md',[("""In std a type whose cleanup
can fail with an error that matters has no such `drop`. It is linear, and is ended by a function
that gives the error, as a buffered writer is by `finish(self) -> Result<(), IoError>`.
""",w("""In std a type whose cleanup still has something of the program's to write has no such `drop`. It is linear, and is ended by a function
that gives the error, as a buffered writer is by `finish(self) -> Result<(), IoError>`. A file or a connection has
nothing left to write, so it has one, and `close(self)` for who wants the system's answer (`std.io.close`)."""))])
p=R+'spec/134-proposed-threads.md'
cut(p,"- Whatever makes one more of these handles tests the count that it has raised.","- A `Receiver<T>` drops the messages",
w("""- Whatever makes one more of these handles tests what its own atomic step left in the count, not what it reads there later. If that is
half of what the count can hold, or more, the process ends, as when a thread has used up its stack, and no signature says
so. In its thread nothing comes between the step and the test, no wait, no other step up and nothing of the
program's. So each thread has at most one step up that is not tested yet, and there are fewer threads than the
other half, since each has a stack. That is std's one trusted claim here. So no count ever wraps, wherever the handles are kept and
whatever a backend leaves out.""",'  '))
sub('/tmp/gen/rfc/0134.md',[
("`clone` and whatever else makes one more handle test the count that they have raised, as Rust's do. At half of what it can hold the process ends, as with a full stack.",
 "`clone` and whatever else makes one more handle test what their own step left in the count, as Rust's do. At half of what it can hold, or more, the process ends, as with a full stack. \"Or more\" matters: a thread may reach the half and be stopped by the system before its test, while others go on."),
("A small proof in Lean, without axioms, now shows","[A small proof in Lean](../../spikes/atomic-loads/README.md), without axioms, now shows"),
("No handle was wrong in 429,644 states. Without the test, a value was dropped while 8 owners were left.",
 "No handle was wrong in 429,644 states. Without the test, a value was dropped while 8 owners were left. The same happened with two threads and a test for exactly 4, where the thread that reaches 4 is stopped before its test."),
("Step 3 starts with the proof of `mach.atomic.step` in the model, for `Relaxed` steps that take too.",
 """Step 3 starts with the proof of `mach.atomic.step` in the model, where each thread sees the steps in an order of its own. Core gets the rule as it is proved there, and no protocol of std is checked by it before. The proof covers:

- a load, such as a failed `compare_exchange`, that sees a write whose deposit was taken since, also after the same value was written again: it gives the copyable part of that deposit, and nothing that somebody else has;
- a `Relaxed` step that takes what says nothing new, as in `Arc::clone`;
- a `store` that covers a deposit which stays in the books, and what then still allows the block to be freed, or to be used with plain accesses.

The tests of `Arc` have a thread that is stopped between the step that reaches the half and its test, while another one raises the count further. The other one ends the process and never gets a handle."""),
])
sub('/tmp/gen/rfc/0151.md',[
("What the driver itself opened, such as a connection of a made-up network, can be used only with it.",
 "What the driver itself opened, such as a connection of a made-up network, can be used only with it. It can be dropped anywhere: outside, the `drop` doesn't wait, and leaves the closing to the runtime's next turn. Otherwise the code that runs the turns could wait for itself."),
(" An error that a file system reports late comes from `file.sync()?` before.",
 "\n\nA `drop` can't tell whether the closing went well. For that there is `file.close()?`, which closes the file in any case and gives the system's answer. Linux may report a failed write only then, for a disk quota or a file on a network. Whether the data is on the disk is what `file.sync()?` says."),
("The same is tried with a driver's own numbers, and with a file that a thread closes while the driver still has its number registered for events.",
 """The same is tried with a driver's own numbers, and with a file that a thread closes while the driver still has its number registered for events.

Something that a driver opened is also dropped between two turns by the code that runs them, in another thread, after `finish`, and with a driver that hands the closing back. The `drop` must return each time, the thing must be closed once in the first two cases and never in the others, and no other driver may be asked. A made-up file whose `sync` goes well and whose closing fails gives the error from `close`, and none from `drop`. Both close it once."""),
])
sub(R+'issues/runtimes-io-and-simulation.md',[
("23. If a driver doesn't close something of its own, that stays open until the driver ends.",
 "23. If a driver doesn't close something of its own, that stays open until its runtime ends.\n24. Something that a driver opened can be dropped outside its runtime. The `drop` doesn't wait, and the runtime closes the thing in its next turn, or before it ends.\n25. Files and connections have `close(self) -> Result<(), IoError>` beside their `drop`, for errors that a system reports only at the closing."),
])
sub(R+'issues/threads-and-shared-memory.md',[
("32. `Arc`, `Weak` and `Sender` test their count whenever it is raised, and the process ends at half of what it can hold.",
 "32. `Arc`, `Weak` and `Sender` test their count whenever it is raised, and the process ends at half of what it can hold, or more."),
])
s=open('/tmp/gen/t151.py').read()
a='("read-that-does-not-say-it-waits","reject"'
assert s.count(a)==1
new='''("file-dropped-between-two-turns","accept","Can the code that runs a loop drop a file that one of its fibers gave it?","rt.io",\'\'\'
use std::fiber::{Fifo, ReadyFiber, Runtime, System};
use std::fs::File;

fn frame(rt: &mut Runtime<Fifo<ReadyFiber>, System>, old: File) needs(&mut Suspend) {
    let _ = rt.run_turn();
    std::mem::drop(old);                       // needs no turn of `rt`, whichever driver opened the file
    let _ = rt.run_turn();
}
\'\'\'),
("file-closed-for-its-answer","accept","Can a program see an error that the system has only when it closes a file?","std.io.close",\'\'\'
use std::fs::File;
use std::io::IoError;

fn done(f: File) -> Result<(), IoError> needs(&mut Suspend) {
    f.sync()?;                                 // on an error the `drop` closes the file
    f.close()                                  // closes it too, and says how that went
}
\'\'\'),
("file-used-after-its-closing-failed","reject","Is a file still there if closing it gave an error?","std.io.close",\'\'\'
use std::fs::File;
use std::io::IoError;

fn again(f: File) -> Result<(), IoError> needs(&mut Suspend) {
    match f.close() {
        Ok(_) => Ok(()),
        Err(_) => f.close(),
    }
}
\'\'\',"`f`"),
'''
open('/tmp/gen/t151.py','w').write(s.replace(a,new+a))
p='/home/user/rfc0049/'
sub('/tmp/gen49/rfc/0049.md',[("Closing a file or a connection is not such a wait: it is always done, and the `drop` returns after it (RFC 0151, proposed).",
 "Closing a file or a connection is not such a wait: it is always done, and the `drop` returns after it. It doesn't say whether all that was written before has arrived. Who has to know calls `f.close()?`, which closes the file too and gives the system's answer (RFC 0151, proposed).")])
