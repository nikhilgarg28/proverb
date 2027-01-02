import sys; sys.path.insert(0,'/tmp/gen')
from edit import *
d=Doc('/home/user/proverb/spec/150-proposed-waiting-and-fibers.md')
d.sub("with an error, the one in progress included, and so does every later one.",
"with an error, and so does the one in progress, unless its event has happened (`cancel.report`).")
d.save()
d=Doc('/home/user/proverb/spec/151-proposed-runtimes-and-io.md')
d.sub("""`start` takes one that the driver will finish, or hands it back. What is handed back is
done as at the place where the scheduler itself runs: by the outer scheduler if that is a fiber,
by the simulation if that is a thread of one, and otherwise as an ordinary call on a helper
thread.""","""`start` takes one that the driver will finish, or hands one back. The scheduler goes by the `Op`
that it gets, which is mostly the one that it gave. What is handed back is done as at the place
where the scheduler itself runs: by the outer scheduler if that is a fiber, by the simulation if
that is a thread of one, and otherwise as an ordinary call on a helper thread. One on something
that belongs to this driver (`rt.io`) can be done nowhere else, and gives its fiber
`IoError::Unsupported`.""")
d.sub("""needs `&Host`, or a number of the driver's own, and std makes the `File` or the `TcpStream` of it.""",
"""needs `&Host`, or a number of the driver's own, and std makes the `File` or the `TcpStream` of
it. `finish` takes the `Op` itself, so it cannot be called while the driver has lent its memory on.""")
a=d.t.index("`cancel(id)` asks the driver"); b=d.t.index("A driver is an open thing, like a file")
d.t=d.t[:a]+wrap("""
`cancel(id)` asks the driver to finish that operation early, which it may do with the result of
the operation if that has come. No two operations of a program have the same `OpId`, so a
`cancel` that comes late finds nothing and does nothing. Until `finish`, the memory of an
operation is the driver's, and the fiber does not run. `Needs` and `NeedsMut` are what the driver
has to be lent for its work, such as the `Current` of the thread whose event loop it uses, or `()`.

`wait` first finishes the operations whose results have come. Then it returns if it finished one,
if `until` has come, or if a `Waker` was used, and otherwise when one of these happens. It may
return without a cause. So a `wait` until a time that has passed only collects what is there. The
scheduler calls it so from time to time while fibers run, and always before it takes it that no
fiber can run.

A `wake()` is not lost: if no `wait` returns for it at the time, because none has begun or one is
just returning, the next one returns at once. What a thread did before its `wake()` happens before
what follows that return. One return may be for several wakes. A `Waker` that is used after its
driver has ended does nothing. The clock of the scheduler is `now`, which never goes back.
""")+"\n"+d.t[b:]
d.sub("""waits as any fiber does. So the inner fibers share the thread and the I/O of the outer ones.""",
"""waits as any fiber does. So the inner fibers share the thread and the I/O of the outer ones, and
use what belongs to an outer driver (`rt.io`).""")
d.sub("""`rt.run_for(d)` runs what can
run until `d` has passed or nothing can, and does not wait for more. `rt.finish()` runs the rest
to its end, ends the policy, and gives back the driver.""",
"""`rt.finish()` runs the rest to its end, ends the policy, and gives back the driver.

A *turn* runs one fiber until it waits or ends. `rt.run_turn() -> bool` collects the I/O that has
come, takes one turn, and says whether a fiber could run. `rt.run_for(d)` takes turns until none
can run or `d` has passed on the driver's clock, and collects I/O before the first and in between.
Neither waits for more. A turn is not cut short, so one of a fiber that computes for long takes as
long as it takes. A program whose clock stands still during a turn counts turns instead.""")
d.sub("""`start`, `run_for` and `finish` borrow what the driver needs. `run_for` and `finish` need `&mut
Suspend`, although `run_for` does not wait.""","""`start`, `run_turn`, `run_for` and `finish` borrow what the driver needs. The last three need
`&mut Suspend`, although only `finish` waits.""")
d.sub("""Outside of these two nothing runs the fibers,""","""Outside of these three nothing runs the fibers,""")
d.sub("""A file or a connection
may be opened in a thread and used in a fiber, or the other way round. One that another driver
opened, which has a network or files of its own, gives `IoError::OtherDriver`.""",
"""

What is open belongs to the operating system, or to the one driver that opened it with a number of
its own (`rt.driver`). Something of the system's may be opened in a thread and used in a fiber, or
the other way round, and under any driver. Something of a driver's is used by the fibers of the
scheduler that has this driver, and by those of a scheduler that passes its operations on to it.
At every other place, and after the driver has ended, using it gives `IoError::OtherDriver`, and
closing it does nothing. std keeps which driver it is beside the number, and no two drivers of a
program count as one.""")
d.sub("""needs(&Needs, &mut NeedsMut) gives(@(forall |n: usize| r === Ok(n) ==> n <= buf.len()));
}
trait Write""","""needs(&Needs, &mut NeedsMut) gives(@(forall |n: usize| r === Ok(n) ==> n <= buf.len()));
}
trait Write""",raw=True)
d.sub("""fn write(&mut self, buf: &[u8]) -> (r: Result<usize, IoError>)
        needs(&Needs, &mut NeedsMut) gives(@(forall |n: usize| r === Ok(n) ==> n <= buf.len()));""",
"""fn write(&mut self, buf: &[u8]) -> (r: Result<usize, IoError>)
        needs(&Needs, &mut NeedsMut)
        gives(@(forall |n: usize| r === Ok(n) ==> n <= buf.len() && (n == 0 ==> buf.len() == 0)));""",raw=True)
d.sub("""A function
that is generic in an `R: Read` lists `&R::Needs` and `&mut R::NeedsMut`, and so may wait only if
`R` may.""","""A function
that is generic in an `R: ?Send + Read` lists `&R::Needs` and `&mut R::NeedsMut`, and so may wait
only if `R` may. Without `?Send` it takes no reader that stays on one thread
(`types.class.send`), so std writes the mark on all of its own.

`Ok(n)` says that the first `n` bytes of the buffer were read or written, and an error that none
were. A `read` into a buffer that is not empty gives `Ok(0)` only at the end of what there is.
With an empty buffer both give `Ok(0)` and do not wait. `write` moves at least one byte of a
buffer that has any or gives an error, so a loop over it ends.""")
d.sub("""For every type with these traits std has `read_exact(&mut buf)`, which fills the buffer or gives
an error, and `write_all(&buf)`.""","""For every type with these traits std has `read_exact(&mut buf)`, which fills the buffer, and
gives `IoError::UnexpectedEnd` if the end comes first, and `write_all(&buf)`. After an error of one
of these a part may have been read or written, and the error does not say how much. A program that
has to know calls `read` or `write` itself.""")
d.sub("""If there is none, it gives an error.""","""If there is none, it gives an error. It never waits for a buffer to become free, so a block may
wait, and may be in another `receive`, without a circle. At the end of the stream the bytes are
empty.""")
d.sub("""Each place
is filled or written whole. The result is `Ok(())`, or the index and the error of the first one in
order that failed, where the end of the file is an error too.""","""Each place
is filled or written whole, in no fixed order. The result is `Ok(())`, or the index and the error of
the first one in the list that failed, where the end of the file is an error too. Those before that
index are done. Those after it may be, in whole or in part.

What `write_many` writes must not overlap, since nothing says which would win. So its offsets are
in rising order, and each write ends at or before the next offset. If not, or if one would pass the
largest offset, it gives an error and writes nothing. Reads may overlap and come in any order.""")
d.sub("""Two runs with one seed do the same, if the closure captured the same, the program was built from
the same source with the same compiler, and its trusted declarations are true. `Random` and what
seeds a hash table come from the seed. If the closure or a job lists `Globals`, each run is in a
new process, so that statics start with their first values. Standard output is the real one, and
standard input is empty. What a program computes from the address of an object may differ from run
to run, and is not covered.""","""Two runs with one seed do the same, if the closure captured the same, it is the same built program
on the same kind of machine, and its trusted declarations are true. `Random` and what seeds a hash
table come from the seed. If the closure or a job lists `Globals`, each run is in a new process, so
that the statics of C code start anew as well. Standard output is the real one, and standard input is
empty.

Not covered is what comes from outside the simulated world all the same: running out of memory or of
threads, an error of the real standard output, what a program computes from the address of an object,
and how long something takes. The time of a `timeout` or an `abort_after` is the simulated one, so
these find what waits too long and not what computes too long.

So that nobody is misled by a seed, a failure names the build that it belongs to beside the seed, and
a number that is worked out from every choice and event of the run. `replay` takes all three. It
gives an error for another build, and says so if its run gives another number.""")
d.sub("""Machines share no value, since their jobs are `Closed` and hold no handle that is `Copy` to shared
data. But they are in one process and see the same statics.""","""Machines share no value, since their jobs are `Closed` and hold no handle that is `Copy` to shared
data. Each machine has its own copy of every static of the program's Proverb code, and so has the
closure of the run, as if each were a process. They start with their first values, and so they do
again after a `restart`. The statics of C code are those of the one process.

Nothing of a machine from before its `restart` acts later: its fibers, threads and helper threads
do not run again, what they had asked the driver for ends without an effect, no timer of theirs
comes, and what they had open belongs to nobody. Their memory is not used for anything else before
the run is over, so nothing that is still lent leads to something new.""")
d.save()
