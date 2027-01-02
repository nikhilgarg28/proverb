p='/home/user/proverb/spec/150-proposed-waiting-and-fibers.md'
s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:70]); s=s.replace(a,b)
r("""is for a loop that computes for long, and reports no request to stop, since it always returns. On
a thread outside a fiber it asks the system to run another thread, which that may decline.

A scheduler that itself runs in a fiber lets the other fibers of the outer one run at the latest
after 64 turns (`rt.own.loop`, chapter 151) of its own. A fiber that computes, and neither waits
nor calls `yield_now`, keeps its thread to itself.
""","""is for a loop that computes for long, and reports no request to stop, since it always returns. On
a thread outside a fiber it asks the system to run another thread, which that may decline, and in
a simulation another one has its turn. A fiber that computes, and neither waits nor calls
`yield_now`, keeps its thread to itself.

A scheduler that itself runs in a fiber lets the other fibers of the outer one run at the latest
after 64 of its own turns (`rt.own.loop`, chapter 151). `run_turn` and `run_for` do not, so a
program with a loop of its own calls `yield_now` in it.
""")
r("""something and takes from that one alone. It gives `Result<First<A::Item, B::Item>, Stop>`, and for
three to eight sources a `First3` to `First8`, each with a variant for every source. If the caller
is cancelled before something was taken, it gives `Err(Stop::Cancelled)` and takes nothing.
""","""something and takes from that one alone. It needs `&mut Suspend` and gives
`Result<First<A::Item, B::Item>, Stop>`, with a `First3` to `First8` in place of `First` for three
to eight sources. Each of these has a variant for every source. If the caller is cancelled before
something was taken, `select` gives `Err(Stop::Cancelled)` and takes nothing.
""")
open(p,'w').write(s)
p='/home/user/proverb/spec/151-proposed-runtimes-and-io.md'
s=open(p).read()
r("""    fn ready(&mut self, f: F);                 // `f` was started or woken
""","""    fn ready(&mut self, f: F);                 // `f` was started or woken, or let the others run
""")
r("""`end(self, back)` ends a queue and gives `back` what is left in it.
""","""`end(self, back)` ends a queue and gives `back` what is left in it. std's own policy keeps no
fiber that can run waiting forever, whatever the others do.
""")
r("""A *turn* runs one fiber until it is set aside, lets the others run (`fiber.yield`, chapter 150) or
ends. `rt.run_turn() -> bool` collects the I/O that has
come, takes one turn, and says whether a fiber could run. `rt.run_for(d)` takes turns until none
can run or `d` has passed on the driver's clock, and collects I/O before the first and in between.
Neither waits for more. A turn is not cut short, so one of a fiber that computes for long takes as
long as it takes. A program whose clock stands still during a turn counts turns instead.
""","""A *turn* runs one fiber until it is set aside, lets the others run (`fiber.yield`, chapter 150) or
ends. `rt.run_turn() -> bool` collects the I/O that has come, takes one turn, and says whether a
fiber could run. `rt.run_for(d)` takes turns until none can run or `d` has passed on the driver's
clock, and collects I/O before the first and in between. Neither waits for more. A turn is not cut
short, so one of a fiber that computes for long takes as long as it takes. A program whose clock
stands still during a turn counts turns instead.
""")
r("""two threads to act at once between two waits. Code that runs until another thread changes an
atomic never ends there.""","""two threads to act at once between two waits. Code that runs until another thread changes an
atomic never ends there, unless it calls `yield_now` meanwhile.""")
open(p,'w').write(s)
