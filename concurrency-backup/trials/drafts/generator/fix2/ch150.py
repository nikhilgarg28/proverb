from lib import Ch
c=Ch('spec/150-proposed-waiting-and-fibers.md')
c.sub('''which is found at run time. In a fiber it sets the fiber aside, and the scheduler of the fiber runs another one. On a thread outside a fiber it stops the thread. The same holds for I/O (`rt.io`, chapter 151). Functions and types are the same for both.''',
'''which is found at run time. In a fiber it sets the fiber aside, and the scheduler of the fiber runs another one. On a thread outside a fiber it stops the thread, or in a simulation it lets another thread have its turn (`sim.world`, chapter 151). The same holds for I/O (`rt.io`, chapter 151). Functions and types are the same for all of these.

A wait with `&mut Locked<A>` stops the thread in a fiber too. The fiber holds a lock, so if it were set aside, another fiber of the thread could wait for that lock while the thread waits for this one.''')
c.sub('''So the types of its parameters and its result have `Send`, and otherwise the declaration is an error.''','''So its parameters, its result, and each entry of its `needs` and `gives` except `Suspend` have types with `Send`, and otherwise the declaration is an error.''')
c.sub('''fn run<J: ?Send + ?Discard + FirstJob>(job: J) -> J::Output needs(&mut Suspend, &Spawn, &J::Needs);''','''fn run<J: ?Send + ?Discard + FirstJob>(job: J) -> J::Output
    needs(&mut Suspend, &Spawn, &J::Needs, &mut J::NeedsMut);''')
c.sub('''type Needs: ?Send + ?Discard + Fungible;       // what the caller has and lends for the whole run''','''type Needs: ?Send + ?Discard + Fungible;       // what the caller has and lends for the whole run
    type NeedsMut: ?Send + ?Discard + Fungible;    // the same, with `&mut`''')
c.sub('''fn run(self) -> Output needs(&Needs, &mut Suspend, &Schedule);''','''fn run(self) -> Output needs(&Needs, &mut NeedsMut, &mut Suspend, &Schedule);''')
c.sub('''by a scheduler to each of its fibers.''','''by a scheduler to each of its fibers, except those of a pool.''')
c.sub('''Two functions differ from it in one thing each:

- `fiber::spawn_scoped<k>(job)` is to `fiber::spawn` what `spawn_scoped` is to `spawn`
  (`thread.scoped`).
- `fiber::spawn_on<t>(job)` needs `&Current<t>` too and lends it to the job, which runs on the
  same thread. The types of the job and of its result may mention `t`, and no other open name.''',
'''`fiber::spawn_on<t>(job)` needs `&Current<t>` too and lends it to the job, which runs on the same thread. The types of the job and of its result may mention `t`, and no other open name.

There is no such function for a job that uses what is lent. A fiber could get its own handle from another fiber of its thread, and then the loan could end before the fiber does. `fiber::scoped_group` (`fiber.group`) is for such jobs, since its block waits for them.''')
c.sub('''`fiber::scoped_group<k>()` is a group whose jobs may use what is lent for a lifetime `k`, as those of `fiber::spawn_scoped` may. It holds `&Alive<k>` until its block ends, so the lifetime cannot end before the fibers have.''',
'''`fiber::scoped_group<k>()` is a group whose jobs may use what is lent for a lifetime `k`, as that of `spawn_scoped<k>` may (`thread.scoped`). Its handles are `ScopedFiber<k, R>`. It holds `&Alive<k>` until its block ends, so the lifetime cannot end before the fibers have.''')
c.sub('''`thread::group()` is the same block for threads, whose jobs are those of `thread.start`.''','''`thread::group()` is the same block for threads, whose jobs are those of `thread.start`. `fiber::scoped_pool<k>(n)` and `thread::scoped_group<k>()` are to these two what `fiber::scoped_group<k>()` is to `fiber::group()`.''')
c.sub('''its fibers and threads, its groups, and the fibers of a `fiber::run` that it is in.''','''its fibers and threads, its groups, and the fibers of a `fiber::run` that it has called and that has not returned.''')
c.sub('''Each says so in its own error type: `Cancelled` itself, `Stop::Cancelled` for channels and `select`, and `IoError::Cancelled`.''','''Each says so in its own error type: `Cancelled` itself, `Stop` for channels and `select`, which is `Closed` or `Cancelled`, and `IoError::Cancelled`.''')
c.set('select.source','''
What can be waited for implements `std::task::Source`:

```proverb
trait Source: ?Send {
    type Item: ?Send + ?Discard;
    fn try_take(&mut self) -> Option<Item> needs(&mut Suspend);   // takes it if it is there
    fn watch(&mut self, w: &mut Waiter) needs(&mut Suspend);      // says what should wake the waiter
}
```

Neither waits for what the source gives. They have `&mut Suspend` because a source may keep its state in a lock or a `LocalMutex`. `watch` changes nothing that `try_take` can see.

The `Item` of a `Receiver<T>` is an `Option<T>`, which is `None` once there is no message and no sender left. That of a timer, a connection, a listener and the handle of a fiber or a thread is `()`: the time has come, a read or an accept would not wait, or the job has ended, after which `join` returns at once with the result.

A source enters the waiter in a `std::task::WaitList`, which has `add(w)`, `wake_one()` and `wake_all()`. When a wait is over, its waiter leaves every list that it is in. If a list had woken it and it took nothing from that source, the list wakes the next one. So nothing is left lying while somebody waits for it.
''')
c.sub('''`During` and `DuringMut` also have a type `Body`, since their `Held` is that of the key. `enter` gives a `Body` and `exit` takes it back. The block keeps it in between as it keeps a `Held` (`ops.using.deed`).

`enter` and `exit` list these after what they have today, in the order given here.''',
'''`During` and `DuringMut` also have a type `Body`, since their `Held` is that of the key. `enter` gives a `Body` after the `Held`, and `exit` takes it back in that place. The block keeps it in between as it keeps a `Held` (`ops.using.deed`), and lends it to the body with `&mut` only.

`enter` and `exit` list the three of the table after what they have today, in the order given here.''')
c.save()

c=Ch('spec/151-proposed-runtimes-and-io.md')
c.sub('''`fiber::run_with(policy, driver, job)` is `fiber::run` with the two that it is given.''','''`fiber::run_with(policy, driver, job)` is `fiber::run` with the two that it is given, and with the permissions that the driver needs.''')
c.sub('''An `F` stands for one fiber that can run. It is linear, and a policy is generic in `F` and cannot make one.''','''An `F` stands for one fiber that can run. It is linear, and only std can make one. The type that std's scheduler uses is `fiber::ReadyFiber`, so a program that keeps a runtime can write its type, as in `Runtime<UrgentFirst<ReadyFiber>, System>`.''')
c.sub('''An `F` that belongs to another scheduler goes to that one.''','''An `F` that belongs to another scheduler goes to that one. `std::fiber::Queue<F>` is a queue for policies, with `push_back`, `push_front` and `pop_front`. It links the fibers through their own memory, so none of these allocates or fails.''')
c.sub('''trait Driver: ?Send {
    type Waker: Wake;
    fn now(&self) -> Instant;
    fn start(&mut self, op: Op) -> Result<(), Op>;
    fn cancel(&mut self, id: OpId);
    fn wait(&mut self, until: Option<Instant>) needs(&mut Suspend);
    fn waker(&self) -> Waker;
}''','''trait Driver: ?Send {
    type Waker: Wake;
    type Needs: ?Send + ?Discard + Fungible;
    type NeedsMut: ?Send + ?Discard + Fungible;
    fn now(&self) -> Instant;
    fn start(&mut self, op: Op) -> Result<(), Op> needs(&Needs, &mut NeedsMut);
    fn cancel(&mut self, id: OpId) needs(&Needs, &mut NeedsMut);
    fn wait(&mut self, until: Option<Instant>) needs(&Needs, &mut NeedsMut, &mut Suspend);
    fn waker(&self) -> Waker;
}''')
c.sub('''`start` takes one that the driver will finish, or hands it back. What is handed back runs on a helper thread as an ordinary call. So a driver may know only some of the kinds of `Op`, and std may add a kind without a change to any driver.''',
'''`start` takes one that the driver will finish, or hands it back. What is handed back is done as at the place where the scheduler itself runs: by the outer scheduler if that is a fiber, by the simulation if that is a thread of one, and otherwise as an ordinary call on a helper thread. So a driver may know only some of the kinds of `Op`, and std may add a kind without a change to any driver.''')
c.sub('''For something that was opened it takes the value that owns it.''','''For something that was opened it takes a raw descriptor, which needs `&Host`, or a number of the driver's own, and std makes the `File` or the `TcpStream` of it.''')
c.sub('''`wait` returns when at least one operation''','''`Needs` and `NeedsMut` are what the driver has to be lent for its work, such as the `Current` of the thread whose event loop it uses, or `()`. `wait` returns when at least one operation''')
c.sub('''It is linear and needs `&Spawn`. `rt.start(job)` starts a fiber, as `fiber::spawn` does.''','''It is linear, lacks `Send` and needs `&Spawn`. `rt.start(job)` starts a fiber, as `fiber::spawn` does, and `rt.start_on<t>(job)` one as `fiber::spawn_on<t>` does.''')
c.sub('''`run_for` and `finish` need `&mut Suspend`, although `run_for` does not wait.''','''`start`, `run_for` and `finish` borrow what the driver needs. `run_for` and `finish` need `&mut Suspend`, although `run_for` does not wait.''')
c.sub('''Outside of these two nothing runs the fibers, so a `join` there of one that has not ended never returns.''','''Outside of these two nothing runs the fibers, so a `join` there of one that has not ended never returns.

The types of a job of `rt.start` and of its result lead to no `Runtime` (`types.owner`), where a type parameter or a hidden type without `Send` counts as one that does. Otherwise a runtime could be owned by its own fiber, and be lost with all that its fibers hold.''')
c.sub('''    type NeedsMut: ?Send + ?Discard + Fungible;
    fn read(&mut self, buf: &mut [u8]) -> (r: Result<usize, IoError>)
        needs(&mut NeedsMut) gives''','''    type Needs: ?Send + ?Discard + Fungible;
    type NeedsMut: ?Send + ?Discard + Fungible;
    fn read(&mut self, buf: &mut [u8]) -> (r: Result<usize, IoError>)
        needs(&Needs, &mut NeedsMut) gives''')
c.sub('''    type NeedsMut: ?Send + ?Discard + Fungible;
    fn write(&mut self, buf: &[u8]) -> (r: Result<usize, IoError>)
        needs(&mut NeedsMut) gives''','''    type Needs: ?Send + ?Discard + Fungible;
    type NeedsMut: ?Send + ?Discard + Fungible;
    fn write(&mut self, buf: &[u8]) -> (r: Result<usize, IoError>)
        needs(&Needs, &mut NeedsMut) gives''')
c.t=c.t.replace('trait Read {','trait Read: ?Send {').replace('trait Write {','trait Write: ?Send {')
c.sub('''`NeedsMut` is `Suspend` for what may wait, such as a file or a connection, `()` for bytes in memory, and that of the inner one for a wrapper. A function that is generic in an `R: Read` lists `&mut R::NeedsMut`, and so may wait only if `R` may.''',
'''`NeedsMut` is `Suspend` for what may wait, such as a file or a connection, `()` for bytes in memory, and that of the inner one for a wrapper. `Needs` is `Alive<k>` for something that is lent for `k`, and mostly `()`. A function that is generic in an `R: Read` lists `&R::Needs` and `&mut R::NeedsMut`, and so may wait only if `R` may.

For every type with these traits std has `read_exact(&mut buf)`, which fills the buffer or gives an error, and `write_all(&buf)`.''')
c.sub('''| `std::time` | `Instant`''','''| `std::io` | standard input, output and error; `Read` and `Write` | `&Stdio` |
| `std::time` | `Instant`''')
c.sub('''If a run fails, or ends the process, the seed is reported first. `sim::replay(seed, ..)` does that run again.''','''A run fails if it aborts, as by an `assert!`, or if it can never go on (`sim.world`). The seed is then reported, and `check` ends the process. `sim::replay(seed, ..)` does that run again.''')
c.sub('''its job a machine''','''its job a machine''',0)
c.sub('''a scheduler of its own, with a name on the network and a disk. A thread that the job starts is a fiber there, with a `Current` and `ThreadLocal`s of its own;''','''a scheduler of its own, with a name on the network and a disk;''')
c.sub('''Machines share no value, since''','''Each thread that a job starts, and each helper thread, is a thread of the process with a `Current` and `ThreadLocal`s of its own. But only one thread of a simulation runs at a time. Each wait of one, outside a fiber too, is a wait for something in the simulated world, and the policy says which runs next.

Machines share no value, since''')
c.sub('''Two runs with one seed do the same, if the program was built from the same source with the same compiler and its trusted declarations are true.''','''Two runs with one seed do the same, if the closure captured the same, the program was built from the same source with the same compiler, and its trusted declarations are true.''')
c.set('trust.import.roots.direct','''
An import, or another trusted declaration outside std, that by itself has the operating system do anything that `perm.root.host` names lists `&Host`, beside the root that it asks for there. That includes using what is open, starting a thread, and waiting for what another process or a device does. Not included are the functions of std, which reach these through the driver, memory from `Heap`, and ending the process. Such a declaration that lists a root of that table other than `Heap`, or `&Spawn`, and not `&Host`, is an error, unless a Proverb function that is passed to it lists that root. So code that lists no `&Host` has no effect on the world that a driver does not see.

An import that lists `&mut Suspend` and no `&Host` waits only for something in its own process. In a simulation it runs on the simulation's thread, and time stands still until it returns. If it waits for another thread of the program, it never does, since that one has no turn.
''')
c.save()
