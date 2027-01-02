import os
TH='the owner, in the project thread "Design concurrency for Proverb"'
def w(root,slug,title,date,rules,rec,src=TH,audit='—'):
    p=f'{root}/design/decisions/{slug}.md'
    open(p,'w').write(f"""# {title}

- **Aliases:** —
- **Date (UTC):** {date}
- **Rules or area:** {rules}
- **Source:** {src}
- **Serves:** —
- **Recorded in:** {rec}
- **Audit:** {audit}
""")
A='/home/user/proverb'; r4,r5,r6='RFC 0134 (proposed)','RFC 0150 (proposed)','RFC 0151 (proposed)'
D='2026-12-25 '; E='2026-12-26 '
for x in [
('a-borrowed-value-does-not-change','`&x` always means that `x` does not change: a lock or an atomic in a struct is a handle to a block of its own',D+'07:38Z','`types.borrow.still` (proposed)',r4),
('atomics-have-all-orders','Atomics have all orders from the start, and one that is too weak is a compile error',D+'07:41Z','`mach.atomic`, `mach.atomic.step` (proposed)',r4),
('send-is-on-by-default','A type has `Send` unless it holds something that belongs to one thread, and there is no `Sync`',D+'07:54Z','`types.class.send` (proposed)',r4),
('current-is-the-right-to-a-thread','`Current<t>` is the right to do what has to happen on thread `t`',D+'08:06Z','`thread.current` (proposed)',r4),
('threads-are-joined','A thread is joined: its handle cannot be forgotten, and there is no `detach`',D+'08:12Z','`thread.join` (proposed)',r4),
('an-abort-ends-the-process','An abort on any thread ends the process, and nothing unwinds',D+'08:18Z','`thread.start` (proposed)',r4),
('a-thread-has-what-its-job-lists','A new thread has only the permissions that its closure lists, and whoever starts it has to have them; the right to start one is `Spawn`',D+'08:24Z','`thread.start`, `perm.root.spawn` (proposed)',r4),
('roots-are-duplicated-or-lent','`Abort`, `Heap` and the other roots are not `Copy`: a new thread gets its own by `duplicate(&mut self)`, or borrows one until it is joined',D+'21:42Z','`perm.root.duplicate`, `thread.scoped` (proposed)',r4),
('thread-handles-are-two-types','`Thread<R>` and `ScopedThread<k, R>` are two types with a function each to start one, and `spawn` is an ordinary function',D+'22:05Z','`thread.start`, `thread.scoped` (proposed)',r4),
('locks-are-taken-by-a-block-or-a-guard','A lock is taken by a `using` block, or by `acquire`, which gives a value that must be given back with `release`',D+'22:09Z','`std.lock.block`, `std.lock.guard` (proposed)',r4),
('no-type-owns-itself-through-shared-handles','A type cannot lead back to itself through a shared handle to something that can change, so reference counts do not leak',D+'22:23Z','`types.owner.circle`, `types.owner.hidden` (proposed)',r4),
('statics-may-be-shared','A static may be an atomic, a lock, a `Once`, a `Lazy` or a struct of these, written as its starting value, and may hold a type that cleans up after itself',D+'22:35Z','`static.shared`, `static.shared.class`, `static.lazy` (proposed)',r4),
('thread-locals-are-a-type-of-static','A static of type `ThreadLocal<T>` has one value for each thread',D+'22:44Z','`static.thread` (proposed)',r4),
('atomic-instructions-promise-one-std-call','An atomic instruction in asm code promises what one call of std does, its order included',D+'22:54Z','`asm.instr.atomic` (proposed)',r4),
('deadlock-is-a-permission','Whatever may wait while it holds a lock needs the permission `Deadlock`; it may be reconsidered if a proof of lock order turns out to be awkward',D+'10:06Z','`perm.root.deadlock` (proposed)',r4),
('a-lock-block-cannot-wait','Nothing inside the block of a lock can wait or take another lock, because the block keeps `Suspend` borrowed',E+'00:16Z','`std.lock.block` (proposed)',r4),
('lock-order-follows-types','Two locks are held without `Deadlock` by taking both at once, by taking an inner lock of the outer type, or by a field `MayLock<B>`; ranks may be added later',E+'01:39Z','`std.lock.order` (proposed)',r4),
('closures-name-type-parameters-after-the-captures','A closure names the generic parameters of the method that it implements after its captures, `[n]<t> |x| ..`',E+'04:07Z','`fn.closure.generics` (proposed)',r4),
('names-keeps-localmutex-locked','The names are `Keeps<..>`, `LocalMutex<T>`, `Locked<A>`, `MayLock<B>`, `Schedule`, `Policy` and `Driver`',E+'02:09Z','`types.owner.hidden`, `fiber.local`, `std.lock.order`, `fiber.schedule`, `rt.parts` (proposed)','RFCs 0134, 0150 and 0151 (proposed)'),
('one-set-of-functions-that-wait','Threads and fibers share one set of functions that wait, and each lists `&mut Suspend`',D+'23:35Z','`perm.suspend` (proposed)',r5),
('fibers-are-a-library-over-threads','Threads stay, and fibers are a library on top of them',D+'23:42Z','`fiber.run` (proposed)',r5),
('the-lowest-wait-needs-deadlock','The wait below all others needs `&Deadlock` beside `&mut Suspend`, so a lock written outside std shows it; a C function that may wait lists `&mut Suspend`',E+'00:18Z','`suspend.primitive`, `suspend.foreign` (proposed)',r5),
('fibers-have-handles-and-groups','`fiber::spawn` gives a handle that must be joined, a group looks after its fibers, a scope states what its block needs, and schedulers nest without a name in types',E+'00:24Z','`fiber.spawn`, `fiber.group`, `fiber.schedule`, `ops.using.needs` (proposed)',r5),
('pool-fibers-may-move','The fibers of a pool may move between its threads, and those of `fiber::run` stay on theirs',E+'00:30Z','`fiber.pool` (proposed)',r5),
('cancelling-is-an-error-of-the-wait','Cancelling is an error that a wait returns; no fiber or thread is ended from outside, except by `abort_after`, which ends the process',E+'00:36Z','`cancel.request`, `cancel.report`, `cancel.abort` (proposed)',r5),
('leaving-a-group-cancels-it','Leaving a group cancels its fibers and waits for them, and `g.wait()` lets them finish',E+'01:03Z','`fiber.group` (proposed)',r5),
('select-is-a-function','`select` is a function of std, and the first source listed wins',E+'01:06Z','`select.first`, `select.source` (proposed)',r5),
('fibers-of-one-thread-share-without-locks','What the fibers of one thread share is opened by a block in which nothing can wait, with no lock and no check at run time',E+'01:09Z','`fiber.local` (proposed)',r5),
('c-functions-that-wait-run-on-a-helper-thread','A C function that lists `&mut Suspend` runs on a helper thread when a fiber calls it',E+'01:12Z','`suspend.foreign` (proposed)',r5),
('starting-a-thread-or-fiber-can-fail','`spawn` hands the job back if there is no memory; a fiber starts small and grows, and the process ends if it cannot',E+'01:26Z','`thread.start`, `fiber.spawn`, `fiber.memory` (proposed)','RFCs 0134 and 0150 (proposed)'),
('a-read-goes-by-where-it-runs','Reading a file is one function: a system call in a plain thread, and the I/O of the scheduler in a fiber',D+'23:42Z','`rt.io` (proposed)',r6),
('a-runtime-is-a-policy-and-a-driver','A fiber runtime is a `Policy`, which says who runs next, and a `Driver`, which is everything outside the program; std keeps the rest',E+'01:43Z','`rt.parts`, `rt.policy`, `rt.driver`, `rt.own.loop` (proposed)',r6),
('io-uring-is-behind-two-calls','`receive` and `read_many` give what io_uring does well, and work without it; the ring itself needs `trusted`',E+'01:44Z','`std.io.receive`, `std.io.many`, `std.io.linux` (proposed)',r6),
('std-has-what-libraries-must-agree-on','Time, network, files, processes and channels are in std, with one `Read` and one `Write`; TLS and HTTP are not, and anyone can write a timer or another source',E+'01:56Z','`std.io.modules`, `std.io.read`, `std.io.ready`, `select.source` (proposed)',r6),
('simulation-is-in-std','Std has a simulator that replays a run from its seed, and a C function that goes to the operating system by itself lists `&Host`',E+'02:07Z','`sim.check`, `sim.world`, `sim.repeat`, `trust.import.roots.direct` (proposed)',r6),
]: w(A,*x)
B='/home/user/rfc0049'; r9='RFC 0049 (proposed)'
IT='the owner, in the project thread "Review interop RFC against current language"'
for x in [
('borrowed-permissions-are-stated-in-two-types','A trait that leaves borrowed permissions to its implementations states them as `Needs` and `NeedsMut`, not as a list with modes, and `Drop` adds `Gives`','2026-12-10 09:10Z','`gen.trait.perm.modes`, `values.drop.contract` (proposed)',r9,IT),
('mut-tuples-of-permissions-are-found-by-parts','A `&mut` tuple of permissions is found from separate permissions, one for each part','2026-12-10 09:10Z','`perm.tuple.mut`, `perm.tuple.parts` (proposed)',r9,IT),
('drop-impls-may-bound-a-parameter-by-drop','An implementation of `Drop` may bound by `Drop` a parameter that its type marks `?Discard`','2026-12-10 09:42Z','`values.drop.param` (proposed), `core.check.drop-def`',r9,IT),
('permissions-outlive-the-values-of-their-scope','At the end of a scope its values are dropped first, and its permissions are let go after them','2026-12-10 09:42Z','`values.drop.order` (proposed)',r9,IT),
('a-drop-may-wait','A `drop` may list `&mut Suspend`, and std does not use that where cleanup can fail in a way that matters','2026-12-26 01:15Z','`values.drop.contract`, `drop.waits` (proposed)','RFCs 0049 and 0150 (proposed)'),
('one-permission-may-serve-two-parts','Two parts that need the same permission are combined with `Merged<A, B>`, which one permission satisfies','2026-12-26 01:19Z','`perm.merged`, `core.check.merged` (proposed)',r9),
('no-allocator-is-an-exception-for-drop','A container is dropped where its allocator is in scope, and `Malloc` is no exception to that','2026-12-26 04:56Z','`mem.containers.drop`, `values.drop.discard` (proposed)',r9),
]: w(B,*x)
p=f'{B}/design/decisions/drop-impl-bounds-equal-type.md'; s=open(p).read()
if 'Superseded by' not in s: open(p,'w').write(s.rstrip('\n')+'\n- **Superseded by:** [An implementation of `Drop` may bound a parameter by `Drop`](drop-impls-may-bound-a-parameter-by-drop.md)\n')
# the issue of RFC 0049: containers were decided in December already
p='/tmp/gen49/issue.py'; s=open(p).read()
a="- `Vec` and `Box` get a `drop` that borrows their allocator (N1). Since RFC 0090 an allocator is an ordinary entry of a `needs` block, found by its type, so the reason against it is gone;"
if a in s: s=s.replace(a,"- `Vec` and `Box` get a `drop` that borrows their allocator (N1). With RFC 0090 an allocator became an ordinary entry of a `needs` block, found by its type, so the reason against it is gone. The owner had decided on 2026-12-19 that a container's `drop` would [take it so](../design/decisions/containers-take-allocator-through-needs.md);")
open(p,'w').write(s)
