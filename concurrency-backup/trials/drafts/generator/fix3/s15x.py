import sys; sys.path.insert(0,'/tmp/gen/fix3')
from lib import Ch
c=Ch('spec/151-proposed-runtimes-and-io.md')
c.sub("""`end` takes the policy apart when no fiber is left. An `F` that it finds in a queue even so goes to `back.take(f)`, which ends the process, since no policy that got its fibers from `ready` can have one.""",
"""`end` takes the policy apart when every fiber of its scheduler has ended. An `F` that it finds in a queue even so belongs to another scheduler of the thread, which cannot have ended before that fiber has. `back.take(f)` gives it to that one.""")
c.sub("""The types of a job of `rt.start` and of its result lead to no `Runtime` (`types.owner`), where a type parameter or a hidden type without `Send` counts as one that does. Otherwise a runtime could be owned by its own fiber, and be lost with all that its fibers hold.""",
"""The types of a job of `rt.start` and of its result reach no `Runtime` (`types.class.send`), not even by a bare handle, and what a `ThreadLocal` holds reaches none either. A type parameter or a hidden type without `Send` counts as one that does. Otherwise a fiber could come to own the runtime that runs it, and all that its fibers hold would be lost.""")
c.sub("""A run fails if it aborts, as by an `assert!`, or if it can never go on (`sim.world`). The seed is then reported, and `check` ends the process.""",
"""A run fails if its closure gives a failure, if it can never go on (`sim.world`) or if it aborts, as by an `assert!`. `check` does no run after one that failed, and gives a failure that names the seed. An abort ends the process, as everywhere (`ops.abort`), after the seed was reported.""")
c.sub("""In a simulation it runs on the simulation's thread, and time stands still until it returns. If it waits for another thread of the program, it never does, since that one has no turn.""",
"""In a simulation time stands still until it returns, and no other thread has a turn meanwhile. So it never returns if it waits for another thread of the program.""")
c.save()
c=Ch('spec/150-proposed-waiting-and-fibers.md')
c.sub("""`During` and `DuringMut` also have a type `Body`, since their `Held` is that of the key. `enter` gives a `Body` after the `Held`, and `exit` takes it back in that place.""",
"""`During` and `DuringMut` also have a type `Body`, since the permission of their block is that of the key (`ops.using.period`). A `Body` is the first entry that `enter` gives and the first that `exit` needs.""")
c.save()
