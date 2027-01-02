import textwrap
def add(p,items,start,after=None,subs=()):
    s=open(p).read()
    for a,b in subs:
        assert s.count(a)==1,a; s=s.replace(a,b)
    new="### 2026-12-26, from a second reader's review of the pull request\n\nThe owner hasn't seen these before:\n\n"
    for i,t in enumerate(items,start):
        new+=textwrap.fill(f"{i}. "+' '.join(t.split()),120,subsequent_indent='    ' if i>9 else '   ',break_long_words=False,break_on_hyphens=False)+'\n'
    if after:
        assert s.count(after)==1; s=s.replace(after,new+'\n'+after)
    else: s=s.rstrip('\n')+'\n\n'+new
    open(p,'w').write(s)
I='/home/user/proverb/issues/'
add(I+'threads-and-shared-memory.md',[
"`MayLock<B>` states an order of locks and no ownership, so the check for circles leaves it out. It speaks for the type that has it and not for one that contains that type.",
"The order of locks is worked out from private fields too, like `Send`. A change of one can break a user's `lock_in` at compile time. A type that promises an order writes `MayLock` even where it owns the other type.",
"`Global` has a second type, `State`, for what a lock or a `Once` needs beside its starting value. It starts as zero bytes. A shared static can only be lent with `&`.",
"The counts of `Arc`, `Weak` and channels can't overflow, since each handle takes the bytes of an address. No code tests for it, and std has it as a trusted claim.",
"`Weak::upgrade` is an acquire. A load may see an older write, and the proof covers its deposit. A deposit that a `store` covers stays in the books.",
"Nobody stays asleep in a `lock_when` while the lock is free and the condition holds.",
"Two threads may have each other's handles, and then neither is ever joined. The earlier text said that only a thread with its own handle could be left when `main` returns.",
],23)
add(I+'waiting-and-fibers.md',[
"Each wait has one step in which its event happens. If a request to stop comes before it, the wait took, sent and moved nothing. If it comes after, the wait gives its result and the next one reports the request.",
"What belongs to whom is fixed at the start, and a handle that is passed on changes nothing. A request that has reached a fiber is not taken back.",
"`select` tries all sources, lets each note the waiter, tries all again and then waits. First means first in the list. An `Option<S>` is a source too, and `None` never has anything, so that a loop can leave out a receiver whose senders are gone.",
"Every handle of a group names the group's own block, also in a group for lent data. Before, the handle of such a group named the loan and could outlive the group.",
"A target that can't switch fibers has no `std::fiber`. One thread for each fiber would break `spawn_on<t>` and `LocalMutex`.",
"`&Deadlock` shows for a lock that is built on std's lowest wait, not for one that is made of a channel.",
"The fibers of a pool, and those of a `fiber::run` in one, have a fixed order from one thread to the next, so what they share among themselves needs no atomics.",
"A group that is left without `g.wait()` cancels its fibers, on a normal way out as well. The owner chose this. No warning is planned, since the compiler doesn't know what a group is.",
],14)
add(I+'runtimes-io-and-simulation.md',[
"A driver's `wait` also collects results that are there, and the scheduler calls it while fibers run. A wake is remembered until a `wait` has returned for it.",
"What is open belongs to the system or to one driver. A driver's own things are used only with it, and an operation on one that it hands back gives `IoError::Unsupported`.",
"`rt.run_turn()` takes one turn, for loops whose clock stands still during a frame.",
"Each machine of a simulation has its own statics and gets fresh ones at a restart. Those of C code are shared.",
"A failure names the build beside the seed, and a number that sums up the run, so that a replay which differs is noticed. What memory, real output and addresses do is not covered.",
"A `write` that succeeds takes at least one byte of a buffer that has any. A generic parser takes `R: ?Send + Read`.",
"`write_many` takes offsets in rising order and without overlap.",
"`receive` never waits for a shared buffer to become free.",
],13,"### 2026-12-26, open",[
("7. The machines of a simulation share the program's statics.","7. The machines of a simulation share the program's statics. (Replaced by 16.)"),
("""Does printing list `&mut Suspend`? A terminal or a pipe may stop the thread for a moment. The proposal is no: only reading standard input does. Otherwise
no function could print in a lock block, or without the entry in its signature.""",
"""Does printing list `&mut Suspend`? The proposal is yes. The first one was no, because otherwise no function can print in a lock block, or without the entry
in its signature. But a pipe can stop the thread for good. If its reader then waits for a lock that the printing thread holds, both wait forever, which a lock
block promises not to happen."""),
])
