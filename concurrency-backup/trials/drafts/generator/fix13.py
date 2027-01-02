import sys; sys.path.insert(0,'/tmp/gen')
from reflow import reflow
R='/home/user/proverb/'
class F:
    def __init__(s,p): s.p=p; s.t=open(p).read()
    def r(s,a,b,flow=False):
        assert s.t.count(a)==1,(s.p,s.t.count(a),a[:70]); s.t=s.t.replace(a,reflow(b) if flow else b)
    def para(s,start,new):
        """replace the paragraph or bullet that begins with `start`"""
        assert s.t.count(start)==1,(s.p,s.t.count(start),start[:70])
        i=s.t.index(start); j=s.t.index('\n\n',i)
        s.t=s.t[:i]+reflow(new)+s.t[j:]
    def save(s): open(s.p,'w').write(s.t)

# ---------- chapter 150
c=F(R+'spec/150-proposed-waiting-and-fibers.md')
c.para("A *free* wait is one that returns","A *free* wait is one that returns without its fiber having been set aside, because what it waits for is there, or because it reports a request to stop. After at most 128 free waits in a row, the next wait of a fiber begins by letting the others run. Its fiber then counts as woken, and goes on when the policy has chosen it again (`rt.policy`, chapter 151). The count begins anew each time that a fiber was set aside. So a fiber that finds a message at every `recv` does not keep its thread to itself.")
a=c.t.index("- A function that waits for several things, one after the other"); b=c.t.index("- The others run before the wait has done anything.",a)
c.t=c.t[:a]+reflow("""- A function that waits for several things, one after the other, counts once for each. One that never waits does not count and lets nobody run, whatever it lists: `try_lock`, and the functions of a `LocalMutex`.
- `try_take` and `watch` (`select.source`) do not count themselves. If one of them takes a lock on the state of its source, that is a wait like any other. It counts if the lock was free. If it was not, the fiber is set aside, and the count begins anew.""")+'\n'+c.t[b:]
a=c.t.index("- A program can rely on this for no order."); b=c.t.index("\n\n",a)
c.t=c.t[:a]+reflow("""- A program can rely on this for no order. Any call that may wait may let others run, since std may do so after fewer free waits than 128. How many it takes is fixed when std is built. In a simulation the seed decides before each wait instead (`sim.check`, chapter 151).""")+c.t[b:]
c.para("A scheduler that itself runs in a fiber lets the other fibers","A scheduler that itself runs in a fiber lets the other fibers of the outer one run at the latest after 64 of its own turns (`rt.own.loop`, chapter 151). `run_turn` and `run_for` do not, so a program with a loop of its own calls `yield_now` in it. This limit, that for free waits and the one for collecting I/O (`rt.driver`, chapter 151) are three separate ones.")
c.save()

# ---------- chapter 151
c=F(R+'spec/151-proposed-runtimes-and-io.md')
c.r("""    fn waker(&self) -> Waker;
}
""","""    fn waker(&self) -> Waker;
    fn end(&mut self) needs(&Needs, &mut NeedsMut, &mut Suspend);     // its scheduler has ended
}
""")
c.para("A `wake()` is not lost:","A `wake()` is not lost: if no `wait` returns for it at the time, because none has begun or one is just returning, the next one returns at once. What a thread did before its `wake()` happens before what follows that return. One return may be for several wakes. A `Waker` that is used after its driver is gone does nothing. The clock of the scheduler is `now`, which never goes back.\n\nstd calls `end` once for each scheduler that had the driver, when the last fiber of it has ended and what was returned is closed (`rt.io`). No `Op` is with the driver then. The driver now clears away all that it opened with a number of its own and that is not closed, since nobody can use it any more. Nothing checks that it does. After that it may be given to another scheduler, and use its numbers again.")
c.para("is linear, lacks `Send` and needs `&Spawn`." if False else "`fiber::Runtime::new(policy, driver)` gives a runtime","`fiber::Runtime::new(policy, driver)` gives a runtime to a program that has a loop of its own. It is linear, lacks `Send` and needs `&Spawn`. `rt.start(job)` starts a fiber, as `fiber::spawn` does, and `rt.start_on<t>(job)` one as `fiber::spawn_on<t>` does. `rt.finish()` runs the rest to its end, closes what was returned (`rt.io`), ends the policy, calls the `end` of the driver, and gives the driver back.")
c.para("Where such a thing can't be used it can still be dropped.","Where such a thing can't be used it can still be dropped. The `drop` then *returns* it to its scheduler and waits for nothing. So the code that has to run this scheduler may drop it between two turns, and so may another thread. The return wakes the driver. The scheduler closes the thing in its next turn, by an `Op` that no fiber waits for. What a return needs is set aside when the thing is opened, so it never fails for want of memory.")
c.para("After its scheduler has ended, dropping such a thing does nothing.","When its last fiber has ended, a scheduler closes what was returned until nothing is left, and in the same step in which it finds that, it stops taking returns. Then the `end` of its driver clears away what is still open (`rt.driver`), be it that a handle is left somewhere or that the driver had handed the closing back. From this step on a `drop` of such a thing does nothing, in whatever thread. So each thing is released once, by its closing or by that `end`, and never by another driver or under another scheduler, also if the next one gets the same driver.")
c.para("When it begins, no operation of the program uses the thing any more.","When it begins, no operation of the program uses the thing any more. Its handle is gone, and a wait for I/O ends only with its operation. The handle is used up once, whatever the system answers, and the program never gets it back.\n\nThe system may give the number to something new before the closing returns. After an error or an interruption the number may thus already be that of another file, as on Linux, and then std does not ask again. It does so only on a system that promises that after such an answer the number still belongs to this thing and to nothing else. So a closing never hits anything but its own thing.")
c.para("All this holds of a number of a driver's own too,","All this holds of a number of a driver's own too, which that driver may use again as soon as it has begun to close the thing. If it hands the closing back, nobody else can do it. Then the `drop` returns, the driver is not asked again, and the thing is open until the `end` of the driver (`rt.driver`). Outside that scheduler a `drop` only returns the thing to it (`rt.io`).")
c.r("and gives what the system answered. It reports no request to stop, and whatever it gives,\nthe handle is gone and nothing is tried again.","and gives what the system answered. It reports no request to stop, and whatever it gives,\nthe handle is gone.")
i=c.t.index("Each of these types has `close(self) -> Result<(), IoError>` as well."); j=c.t.index('\n\n',i); c.t=c.t[:i]+reflow(c.t[i:j])+c.t[j:]
c.save()

# ---------- RFC 0150
c=F('/tmp/gen/rfc/0150.md')
c.r("So std counts: after 128 waits in a row that found what they wait for, the next one\nfirst lets the others run.","So std counts: after at most 128 waits in a row that found what they wait for, the next one\nfirst lets the others run.")
c.r("The count is of waits and not of time, so a simulated run (0151) can be repeated.","128 is a limit, which std may lower without changing what a program means. The count is of waits and not of time, so a simulated run (0151) can be repeated.")
c.r("and with a request to stop that comes while a fiber lets the others run. Each wait must end after no more turns of the others than the rules allow.","and with a request to stop that comes while a fiber lets the others run. Each wait must end after no more turns of the others than the rules allow. std is built for this with a limit of 1, 2 and 128 free waits, and with a timer of the outer scheduler. A `try_take` without a lock must not let others run at the limit, and one whose lock is taken by another thread must.")
c.save()

# ---------- RFC 0151
c=F('/tmp/gen/rfc/0151.md')
c.r("""    fn waker(&self) -> Waker;
}                                              // and `Needs`""","""    fn waker(&self) -> Waker;
    fn end(&mut self) needs(&mut Suspend);     // every fiber has ended
}                                              // and `Needs`""")
c.r("Otherwise the code that runs the turns could wait for itself.\n","Otherwise the code that runs the turns could wait for itself.\n- `rt.finish()` gives the driver back, for another runtime. Before that it calls the driver's `end`, which clears away what is still open. By then no fiber is left that could use it.\n")
c.r("A driver is never asked to cancel it. The system is asked only once, even if it reports an error: Linux may give the number of the file to a new one before `close` returns, and a second try would close that one.","A driver is never asked to cancel it. The handle is gone even if the system reports an error. Linux may give the number of the file to a new one before `close` returns, and a second try would close that one. So std tries again only on a system that promises that the number is still that of the old file.")
c.r("B must stay usable. The same is tried with a driver's own numbers,","B must stay usable. In a fourth, an interrupted closing leaves the file open, on a made-up system that promises so, and std has to ask again. The program gets the handle back in neither. The third is tried with a driver's own numbers too,")
c.r("the thing must be closed once in the first two cases and not at all by the `drop` in the others, and no other driver may be asked.","the thing must be closed once in the first two cases and not at all by the `drop` in the others, and no other driver may be asked. In the others it is the driver's `end` that clears the thing away, once. Then the driver gets a second runtime and opens something with the same number, and only now the old handle is dropped. The new thing must stay usable.")
c.save()

# ---------- examples
p='/tmp/gen/t151.py'; s=open(p).read()
a="    fn waker(&self) -> NoOtherThread { NoOtherThread {} }\n}\n'''\nPOL="
assert s.count(a)==1
s=s.replace(a,"    fn waker(&self) -> NoOtherThread { NoOtherThread {} }\n    fn end(&mut self) needs(&Needs, &mut NeedsMut, &mut Suspend) {}   // it opens nothing itself\n}\n'''\nNOEND=DRV.replace(\"    fn end(&mut self) needs(&Needs, &mut NeedsMut, &mut Suspend) {}   // it opens nothing itself\\n\",'')\nassert NOEND!=DRV\nPOL=")
a='''("a-loop-of-its-own","accept",'''
assert s.count(a)==1
s=s.replace(a,'''("driver-without-an-end","reject","Can a driver leave out what it does when its runtime ends?","rt.driver",NOEND%'Err(op)',"`end`"),
("driver-for-two-runtimes","accept","Can one driver serve a second runtime after the first?","rt.own.loop rt.driver",\'\'\'
use std::fiber::{Fifo, Runtime, System};

fn one_after_the_other() needs(&mut Suspend, &Spawn, &Host) {
    let first = Runtime::new(Fifo::new(), System::new());
    let driver = first.finish();               // has ended with `first`, and is as new
    let second = Runtime::new(Fifo::new(), driver);
    let _ = second.finish();
}
\'\'\'),
'''+a)
open(p,'w').write(s)

# ---------- issues
c=F(R+'issues/waiting-and-fibers.md')
c.r("   A function that only counts, as Tokio has, can come later.","""   A function that only counts, as Tokio has, can come later.

### 2026-12-26, from the second reader's fourth look

Settled without asking the owner:

8. 128 is the most free waits that a fiber can have in a row, and std may let others run earlier. The number isn't part of what a program means. The same goes for the 64 turns.
9. `try_take` and `watch` don't count themselves. A lock that one of them takes inside is a wait like any other.""")
c.save()
c=F(R+'issues/runtimes-io-and-simulation.md')
a="25. Files and connections have `close(self) -> Result<(), IoError>` beside their `drop`, for errors that a system reports only at the closing."
c.r(a,a+"""

### 2026-12-26, from the second reader's fourth look

The owner hasn't seen these before:

26. A `Driver` has an `end` too. It is called when its runtime ends, and clears away what the driver opened itself and what is still open. Before, a driver that serves a second runtime
    wasn't told that the first had ended, and could collect things that nobody can close.
27. After an interruption std closes a second time only on a system that promises that the number still belongs to the same file. This replaces "never tried a second time" in 22. The handle is gone in any case.""")
c.save()
