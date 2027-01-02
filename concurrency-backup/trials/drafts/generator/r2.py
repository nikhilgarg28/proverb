import re
def sub(p,pairs):
    s=open(p).read()
    for a,b in pairs:
        assert s.count(a)==1,(p,s.count(a),a[:90]); s=s.replace(a,b)
    open(p,'w').write(s)
R='/home/user/proverb/'
sub(R+'spec/134-proposed-threads.md',[
("""- Each of these handles may be dropped where a `T` may be, with the permissions that dropping a
  `T` needs, and is linear where `T` is. The last `Arc` drops the value. A `Weak<T>` and a
  `Sender<T>` may always be dropped.
""","""- Each of these handles implements `Drop` where `T: Drop<Gives = ()>` holds, as a container does
  (`mem.containers.drop`), and its `drop` borrows what that of a `T` borrows. The `drop` of the
  last `Arc` drops the value. Where `T` is linear, or its `drop` gives something, the handle is
  linear. No signature could say otherwise what a `drop` gives of which only the last one of
  several drops a value. Then each owner calls `into_inner`, and one of them gets the value. A
  `Weak<T>` and a `Sender<T>` may always be dropped.
"""),
("""- A `Receiver<T>` drops the messages that nobody took. `close(self, f)` calls `f` with each of
  them instead, which is the way for a linear `T`.
""","""- A `Receiver<T>` drops the messages that nobody took, however many there are, so the same holds
  of it. `close(self, f)` calls `f` with each of them instead, which is the way for every other
  `T`.
"""),
])
sub(R+'spec/150-proposed-waiting-and-fibers.md',[
("""the start. A group and its handles are not `Send`.

`fiber::scoped_group""","""the start. A group and its handles are not `Send`.

The locals of the block are dropped before that, as those of every block are
(`values.drop.order`), while its fibers still run. So a `drop` that waits for one of them, where
that one ends only when it is cancelled, waits forever. A value with such a `drop` belongs before
the block. Then it is dropped after the group has ended, on every way out.

`fiber::scoped_group"""),
("""`lock`, `acquire` of a `Mutex`, `join`, `g.wait()` and the exit of a group do not report it, and
wait on. A lock block is short, since nothing in it waits, and `acquire` shows `&Deadlock`. The
other three wait for something that has to be taken or ended in any case, and `join` may be for
one that nobody cancelled.""","""`lock`, `acquire` of a `Mutex`, `join`, `g.wait()`, the exit of a group and what closes something
(`std.io.close`) do not report it, and wait on. A lock block is short, since nothing in it waits,
and `acquire` shows `&Deadlock`. The others wait for something that has to be taken or ended in
any case, and `join` may be for one that nobody cancelled."""),
("""cannot wait, a lock block included. In std a type""","""cannot wait, a lock block included.

A wait in a `drop` is a wait like any other. In a fiber that was cancelled, one that can report
the request does so at once (`cancel.report`), and nothing shields a `drop` from that. So one that
wants to send a last message uses a `shield`, which has a limit of time, and one that only closes
something needs none (`std.io.close`).

In std a type"""),
])
sub(R+'spec/151-proposed-runtimes-and-io.md',[
("""`cancel(id)` asks the driver to finish that operation early, which it may do with the result of
the operation if that has come.""","""`cancel(id)` asks the driver to finish that operation early, which it may do with the result of
the operation if that has come. It is never called for an operation that closes something
(`std.io.close`)."""),
("""r[std.io.print]
""","""r[std.io.close]
The `drop` of a file, a connection, a listener or anything else of std that is open closes it. It
lists `&mut Suspend`. It is not a wait that a request to stop can end (`cancel.report`): it returns
when the system has given the thing up, also in a fiber or a thread that was cancelled before, or
is cancelled meanwhile. It closes the thing once, whatever the system answers, and gives no error.

In a fiber it is an `Op`, which belongs to the driver or to a helper thread until it is finished.
Only then can the system give the number to something new. No other operation of the program uses
the thing by then, since a wait for I/O ends only with its operation. If no helper thread can be
started, the scheduler's own thread closes it.

An error that matters, as a file system may report one late, comes from a function that is called
before: `file.sync()`, or the `finish` of a buffered writer (`drop.waits`). These are waits like
others, and report a request.

r[std.io.print]
"""),
])
# RFC texts
sub('/tmp/gen/rfc/0134.md',[
("""The two counts of an `Arc` can't overflow, so `clone` doesn't test for it. Each handle takes the bytes of an address, and no handle can be forgotten without being dropped. Rust has to test, because `mem::forget` is safe there.

A step that only loads may see an old value, whose claim somebody has taken since. It can still learn from it what stays true for good. That is sound because a thread can't have both: a claim that rules the old value out reached it from whoever took that value's claim away, through a release and an acquire. After that the thread can't read the old value any more. The proof has to hold for every claim that may lie with the value, so a place that goes from A to B and back to A is covered.""",
"""`clone` and whatever else makes one more handle test the count that they have raised, as Rust's do. At half of what it can hold the process ends, as with a full stack. A program with so many handles would need more memory than there is, mostly. But that is an argument about every place where a handle can be, and about every optimization that could leave one out. The test costs one comparison and needs neither.

A step that only loads may see an old value, whose claim somebody has taken since. So its proof can't use that claim as a whole. What it can use is the part of the claim that may be copied. That says what stays true for good, such as that a value was written once and never changes. It stays in the books when the rest is taken, so it fits everything that anyone has later. The proof has to hold for every claim that may lie with the value, so a place that goes from A to B and back to A is covered."""),
("""What is written is the starting value. The static is a handle to storage that the program always has, so nothing is allocated and no
code runs before `main`.""","""What is written is the starting value. The static is a handle to storage that the program always has, so nothing is allocated and no
code runs before `main`. In an array or a struct of locks each lock has its own storage, with its state beside its value, and the static is an array or a struct of handles."""),
("""- A load may see an older write, whose deposit is gone, and a place may hold an earlier value again.
""","""- A load may see an older write, whose deposit is gone, and a place may hold an earlier value again. The case: one thread publishes a value, a second one takes its claim and publishes the value again with another claim, and a third one reads the first write only then. A `compare_exchange` that fails is such a load.
"""),
("""Not tried: the check for circles,""","""The rule for loads was too generous at first: it let a proof assume that the whole claim of an old write is still there. A small proof in Lean, without axioms, now shows for any Corp and any number of steps that what may be copied stays valid beside every claim that a thread can have later, and has an example in which the rest doesn't. It treats one order of all steps. PR 260 has the same fact for the graphs of C++20, where each thread sees steps in an order of its own.

For the counts of an `Arc` I ran every order of the steps of three threads that clone, downgrade, upgrade and drop, with counts that hold up to 7 and end the process at 4. No handle was wrong in 429,644 states. Without the test, a value was dropped while 8 owners were left.

Not tried: the check for circles,"""),
("""- `Arc`, `Weak` and channels: that their counts can't overflow.
""","""- `Arc`, `Weak` and channels: that a process has fewer threads than half of what a count can hold, so that a count which is tested right after each step up never wraps.
"""),
("""Steps 2 and 3 are measured for compile time""","""Step 3 starts with the proof of `mach.atomic.step` in the model, for `Relaxed` steps that take too. Step 6 checks the offsets of an array of two locks, and of a struct whose parts have different alignments, on every backend.

Steps 2 and 3 are measured for compile time"""),
])
s=open('/tmp/gen/rfc/0134.md').read()
i=s.index("`Weak::upgrade` needs an acquire as well, since a `Weak` has no right to the value.")
j=i+len("`Weak::upgrade` needs an acquire as well, since a `Weak` has no right to the value.")
s=s[:j]+"\n\nAn `Arc` may be dropped where its value may, unless the value's `drop` gives something back (RFC 0049). Only the last of several owners drops the value, and which one that is isn't known before. So each owner of such a value calls `into_inner`, as with a linear one, and one of them gets it."+s[j:]
open('/tmp/gen/rfc/0134.md','w').write(s)
sub('/tmp/gen/rfc/0150.md',[
("""The compiler can't warn of a missing `g.wait()`, since it doesn't know what a group is.
""","""The compiler can't warn of a missing `g.wait()`, since it doesn't know what a group is.

The locals of a block go before its end, so a value that is opened in the group's block is dropped while the fibers still run. Its `drop` may use them, to say goodbye through a fiber that writes, for example. If it waits for a
fiber that only ends when it is cancelled, it has to be opened before the group:

```proverb-loose
let s = Session::open(..);            // its `drop` waits until the fiber below is gone
using fiber::group() as mut g {
    g.spawn(..).or_abort();
    let n = inbox.recv()?;            // on this way out too: first the group ends, then `s`
    ..
}
```

Cancelling before the locals are dropped would help the second kind of value and break the first. With this order the program can choose, by where it opens the value.
"""),
("""std doesn't use this where cleanup can fail and that matters. A buffered writer has to be ended by `w.finish()?`.
""","""In a fiber that was cancelled, a wait in a `drop` ends at once with an error, as everywhere else. A goodbye that should still be tried goes into a `using shield(d)`. Shielding every `drop` would keep a cancelled fiber alive for as long as anybody's cleanup likes to wait.

Closing a file or a connection is different, since it can't be left undone: the caller has no handle any more. It doesn't report a request, and returns when the system has closed the thing (`std.io.close` in 0151).

std doesn't use a `drop` where cleanup can fail and that matters. A buffered writer has to be ended by `w.finish()?`.
"""),
])
s=open('/tmp/gen/rfc/0151.md').read()
a=s.index("`debug!` works everywhere and needs nothing, as today."); b=s.index("### io_uring")
s=s[:a]+"""`debug!` works everywhere, needs nothing, and never waits. It gives its line to the system if that can't block. Otherwise the line goes into a queue of a fixed size, and what doesn't fit is dropped and counted. A helper thread empties the
queue, and only it gets stuck when nobody reads.

| System | How it writes |
|---|---|
| Linux | directly, without blocking: `RWF_NOWAIT` for pipes, `MSG_DONTWAIT` for sockets, a second opening of a terminal. The queue is used only when the reader is late |
| macOS, Windows | always through the queue |

A program that ends would take its queue with it, and the last line before a crash is the one that one wants most. So the end waits for the queue, for a second at most: when `main` returns, on `abort`, and in a crash. For a crash std installs a handler
with the first line. In a program whose `main` isn't Proverb's it installs none, and a crash may lose lines.

The price is order. On macOS and Windows a line of `debug!` may come after one that was printed later in another way. In exchange a fiber that writes one never keeps the others of its thread waiting.

The helper thread belongs to the diagnostic path, so starting it needs no `&Spawn`.

"""+s[b:]
a=s.index("For `debug!`, C programs wrote to"); b=s.index("The I/O numbers are from C programs on a Linux")
s=s[:a]+"""For `debug!`, C programs ran on Linux, macOS 26 and Windows Server 2025. Each wrote 1 or 20 lines and then ended: by returning, by `abort`, by a crash or by a full stack. That was done 100 times each, 25 times on Windows:

| | Lines lost |
|---|---|
| queue, and nothing at the end | up to all of them |
| queue, and the end waits for it | none |

With a pipe that nobody read, a program wrote 20,000 lines. The first call took 10 to 120 µs, to start the helper, and all of them 0.13 to 0.2 µs on average. 11,807 lines were dropped, and the program ended after one second. The queue had 8,192 places.

The direct ways failed on macOS and Windows. On macOS (15 and 26), a write still blocked after the pipe was opened again with `O_NONBLOCK`, and on a socket also with `MSG_DONTWAIT`. Windows refused to open a pipe
again, and its mode `PIPE_NOWAIT` also changed the pipe for its other users.

A program has to be able to end while its helper is stuck and another process holds the reading end. It did, at once: on Linux, on macOS with both kinds of processor and on Windows, with a pipe and a terminal or console, and in
every way of ending that was tried.

"""+s[b:]
open('/tmp/gen/rfc/0151.md','w').write(s)
sub('/tmp/gen/rfc/0151.md',[
("""There is one trait `Read` and one `Write`. What differs""","""Closing is the one call that a cancelled fiber still finishes. When a read gives `Err(IoError::Cancelled)` and `?` leaves the function, the `drop` of the file closes it, and returns when it is closed. A driver is never asked to cancel that. An error that a file system reports late comes from `file.sync()?` before.

There is one trait `Read` and one `Write`. What differs"""),
("""Each driver is compared with the others""","""The tests of 2 have a driver and a helper thread that hold each closing back, and cancel the fiber before it and meanwhile. Each descriptor must be closed once, and its number not used for anything new before that.

Each driver is compared with the others"""),
])
