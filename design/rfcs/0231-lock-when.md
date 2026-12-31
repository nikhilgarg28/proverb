# RFC 0231: `lock_when`, with conditions checked by whoever unlocks

- **Status:** draft
- **Issue:** issues/waiting-for-a-condition.md
- **Supersedes:** none

## Summary

`m.lock_when(c)` waits until the value behind a `Mutex` meets the condition `c`. RFC 0134 has it, and lets
each woken thread check its own condition. This RFC changes three things:

1. Whoever frees the lock checks the conditions of those that wait, and wakes one whose condition holds.
2. The answer of a condition must follow from what proofs know of the value. So a condition that depends on
   something else, such as an atomic, is refused.
3. A closure can be such a condition. The compiler writes the logical side of it from its body.

It changes the rule `std.lock.block`, one sentence of `std.cell.lock`, and adds two rules. Accepting it
authorizes building them, with one new trusted part of std: the ring of those that wait.

Nothing of this is built in Proverb. What has been run is in "What was run".

## Motivation

A queue between threads, with room for a fixed number of tasks:

```proverb
fn take(q: &Mutex<Queue>) -> Result<Task, Cancelled> needs(&mut Suspend) {
    using q.lock_when(|q| !q.is_empty())? as mut q { Ok(q.take_first()) }
}

fn put(q: &Mutex<Queue>, t: Task) -> Result<(), Cancelled> needs(&mut Suspend) {
    using q.lock_when(|q| q.has_room())? as mut q { q.add(t); Ok(()) }
}
```

Under the rule of RFC 0134, freeing the lock wakes a thread that has not looked since the value changed. It
takes the lock, finds that its condition doesn't hold, and has to wake the next one. With several threads
that wait for different things, most of these wakes are for nothing, and each costs a switch between threads.

The rule also has a hole that it names itself: "If `c` reads something other than the value, such as an
atomic, a change of that wakes nobody." A program that does this sleeps for ever, and nothing says so when it
is compiled.

## Design

### Who checks

Those that wait form a ring, in the order in which they came. The lock has one pointer, to the last. Each entry
lies on the stack of the thread that waits, and has a pointer to the condition and a word that says whether it is
*chosen*. The ring and the words are written to only with the lock held.

- **Waiting.** Take the lock. If the condition holds, go on. Otherwise add an entry, free the lock and sleep
  until the entry is chosen. Then take the lock and check again. If the condition holds, take the entry out and
  go on. If not, unmark it and sleep again.
- **Freeing.** Go through the ring from the oldest, passing over chosen entries, up to the first whose condition
  holds. Mark it as chosen, free the lock, and wake its thread.
- **Cancelling.** Take the lock and take the entry out. If it was chosen, ask the others as when freeing. Free the
  lock.

Whoever may have changed the value does this when it frees the lock, however it was taken: by `lock`,
`lock_when`, `lock_in`, `try_lock`, `acquire`, `try_acquire`, or several locks at once. One that only checked its
own condition need not. With nobody in the ring, it costs one more load.

The lock is not handed over. The chosen thread competes for it, and another one may come first and make the
condition false. Then it waits again, in its old place. Handing the lock over would avoid that, but every unlock
would then wait for a thread to wake up: in a first prototype an item took 16,000 to 22,000 ns that way.

One case is worse than with `lock`. If the chosen one is a fiber whose `Runtime` nobody runs, the others wait
until it runs. A `lock` can pass such a wake on, since all sleep at one word. Here each sleeps at its own, and the
runtime would have to know the ring. The rule says so.

### What a condition may depend on

If whoever frees the lock decides who sleeps on, an answer that changes without the lock being taken is a bug.
C++ libraries with this interface state that in a comment. Here it is a contract:

```proverb
pub trait Condition<T: ?Discard> {
    open logic fn answer(c: ModelOf<Self>, v: ModelOf<T>) -> Prop;

    fn holds(&self, v: &T) -> (r: bool)
        gives(@(r === true <==> Self::answer(self, v)));
}
```

The answer depends on two models only. The model of what is behind `&` doesn't change, and that of a cell is
only its id (`cell.id`). So an answer that depends on a load from an atomic can't be proven, and the program is
refused. A value that has an atomic in it, or an `Arc`, is fine as long as the answer doesn't depend on what is in
the cell. If a type's own model leaves a field out, a condition can't depend on that field either.

It is the answer that is fixed, and nothing else:

- The method lists no permission, and it can't wait by `Suspend`, which has no `Send` and is needed with `&mut`.
  But a condition can own a permission, such as an `Abort` or a `Heap`, and use it. Then it can abort or allocate.
- It can write to an atomic, and so count how often it runs. That number is not promised.
- It can run for long, or for ever if it waits for an atomic in a loop. Whoever frees the lock then hangs. Nothing
  checks how long a lock is held today either.

`c` needs `Send`, because other threads run it. It need not be `Closed`: its thread takes the entry out before
`lock_when` returns, so what `c` borrows is still there.

The block knows that the condition held of the value at its entry, by `entered` of the scope (chapter 145). So
after `lock_when(|n| n > 0)`, `n.* - 1` needs no check.

### Closures

A program shouldn't have to write `answer` by hand. The new rule `fn.closure.function` lets a closure stand
for any trait of this form: a method that gives a `bool`, an `open logic fn` that gives a `Prop`, and a contract
that says that they agree. The compiler reads the closure's body as a term of the logic, where a name means its
model (RFC 0218):

| Closure | What the compiler writes for `answer(c, v)` |
|---|---|
| `\|q\| q.len > 0` | `v.len > 0` |
| `[limit] \|n\| n < limit` | `v < c.limit` |
| `\|q\| !q.is_empty()` | `is_empty`'s contract says `r === true <==> q.len === 0`, so `!(v.len === 0)` |
| `\|q\| q.stop.load(Acquire {})` | nothing: an error at `load`, whose contract says nothing of its result |

A function that the closure calls has to say in its contract what it returns. If it doesn't, the error is at
the call and names the function.

The rule is about a form of trait and not about `Condition`, so the language knows no library type, and other
code can use it: a filter whose result is proven, for example.

This only writes what a user could write by hand. The usual check of the method's contract follows, so a
mistake in the reading gives an error and never a false proof.

### `await`

Some libraries can also wait for a condition inside a block, with the lock taken again at the end. That is
left out. It lets other threads change the value in the middle of a block that reads as if it had the lock
throughout. Two blocks do the same, and show it. It can come later on the `Guard` of `acquire()`, as
`wait_until`.

### A condition variable

What a condition variable does can be written with a counter in the value: `notify` adds one to it, and a
waiter uses `lock_when([seen] |v| v.version != seen)`. An exact copy of Rust's, whose `notify` needs no lock,
would be a type of its own on top of `sleep` and `wake`. It isn't part of this RFC.

### What is trusted

The ring crosses threads and links entries on several stacks, whose conditions have different types. Proverb
can't express that today. So three functions of std are trusted: one adds an entry, one chooses the first
whose condition holds, and one takes out a given entry. The reason that they are right:

- the ring and the words in it are written to only with the lock held, and a condition can't get at them: another
  try to take the same lock fails, as its word says that it is taken;
- the thread of an entry takes it out, under the lock, before it leaves `lock_when`. So every entry in the ring is
  alive, and so is what its condition borrows;
- the pointer to a condition and the pointer to its code are written together, for one type;
- the value is only lent to a condition with `&`, by whoever holds the lock;
- the wake comes after the lock is free, when the entry may be gone. It uses the address only as a number. A thread
  that sleeps at the same address for another reason may return without a cause, which every wait allows
  (`suspend.primitive`).

That a sleeper is woken is not a safety property, and the kernel doesn't check it. It rests on the model below,
on tests, and on the contract of `Condition`.

### Cost

- `Mutex<T>` grows by one pointer: `Mutex<u32>` from 8 to 16 bytes, `Mutex<u64>` from 16 to 24 on a 64-bit
  machine. This is an open question.
- Freeing the lock is a loop over those that wait, in the worst case all of them, with the lock held.
- A `Mutex` that nobody waits at with a condition pays one load and one branch when it is freed.

## Rules

| Rule | Examples |
|---|---|
| `std.lock.block` | `litmus-packages/threads/lock-block.accept.json`, `litmus-packages/threads/lock-in-a-lock-block.reject.json`, `litmus-packages/threads/lock-in-a-try-lock-block.reject.json`, `litmus-packages/threads/wait-in-a-lock-block.reject.json` |
| `std.lock.when` | `litmus-packages/lock-when/waits-for-a-value.accept.json`, `litmus-packages/lock-when/condition-with-a-capture.accept.json`, `litmus-packages/lock-when/atomic-beside-what-is-read.accept.json`, `litmus-packages/lock-when/condition-written-out.accept.json`, `litmus-packages/lock-when/condition-loads-an-atomic.reject.json`, `litmus-packages/lock-when/condition-that-waits.reject.json`, `litmus-packages/lock-when/condition-that-stays-on-its-thread.reject.json`, `litmus-packages/lock-when/block-knows-the-condition.accept.json`, `litmus-packages/lock-when/lock-block-knows-nothing.reject.json` |
| `std.cell.lock` | `litmus-packages/cells/mutex-moved-while-locked.reject.json`, `litmus-packages/cells/mutex-on-the-stack.accept.json` |
| `fn.closure.function` | `litmus-packages/lock-when/waits-for-a-value.accept.json`, `litmus-packages/lock-when/condition-with-a-capture.accept.json`, `litmus-packages/lock-when/own-function-that-says-its-result.accept.json`, `litmus-packages/lock-when/condition-with-arithmetic.accept.json`, `litmus-packages/lock-when/block-knows-the-condition.accept.json`, `litmus-packages/lock-when/own-function-that-says-nothing.reject.json`, `litmus-packages/lock-when/condition-loads-an-atomic.reject.json` |

`std.lock.block` loses its text on `lock_when`, which moves to `std.lock.when` with the changes above.
`std.cell.lock` names the pointer.

## What was run

- **Prototype in Rust** of the ring with one pointer, 4 cores, time for one item through a queue behind the lock,
  three runs, in ns:

  | Threads and room | Condition variable | This RFC |
  |---|---|---|
  | 1 puts, 1 takes, 64 | 246 to 334 | 290 to 296 |
  | 2 put, 2 take, 64 | 445 to 728 | 307 to 440 |
  | 4 put, 1 takes, 1,024 | 6,487 to 6,518 | 2,911 to 3,236 |
  | 1 puts, 1 takes, 1 | 17,349 to 17,491 | 18,740 to 18,944 |

- **A model of the protocol** that goes through every order of steps, with up to five threads: some that wait,
  for one condition or for two different ones, some that may be cancelled, some that change the value, and one
  that takes the lock for something else. In every state in which the lock is free and nobody is chosen, nobody
  sleeps whose condition holds. If a cancelled one that was chosen doesn't ask the others, the model finds the
  error. It has no fibers that nobody runs, and no weak memory orders: the steps on the lock's word are those of
  `Mutex`, and the words of the entries are only written with the lock held.
- **The contract of `Condition`**, written by hand: the compiler accepts `v.len < c.limit`, a condition with `&&`
  and one with `+`. It refuses one that loads an atomic, also in one branch only.

The examples of this RFC are not run: neither `lock_when` nor `fn.closure.function` is built.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Condition<T>` is a new trait of std. `Mutex<T>` has one more field, which no program sees. |
| Contracts, logic and proofs | A closure can be given for a trait with a logic function. The compiler writes that function; the check of the contract is the usual one. |
| Ownership and permissions | A condition gets the value with `&` and no permission. It is lent to other threads, so it needs `Send`. |
| Erasure and runtime behavior | The logic function is erased. The ring holds pointers to conditions and to the code that runs them. |
| Modules, compilation and caching | A closure's logic function is part of its body and is not visible in an interface. |
| C interoperability | None. A `Mutex` had no promised layout. |
| Fibers | The same rule, but for a chosen fiber that nobody runs (see above). `lock_when` waits with `sleep` and `wake` (chapter 150), so a fiber gives its thread to others. |

## Alternatives

- **As RFC 0134 has it:** each woken thread checks its own condition. No pointer in the lock and no trusted
  ring, but about 700 ns for an unlock with one sleeper whose condition doesn't hold, against 30.
- **A table for the whole program,** found by the lock's address, as Rust's `parking_lot` has it. `Mutex` stays
  small. The table is more trusted code, and needs locks of its own.
- **The pointer in the lock's word,** as in Abseil, whose `Mutex` is 8 bytes. `Mutex<u64>` would stay at 16 bytes. But
  the sleep call of Linux works on 4 bytes, so those that wait in a plain `lock` would have to be in the list too, and
  the list would need a small lock of its own. That is more trusted code. The layout of a `Mutex` is not promised, so
  this can come later without a change for any program.
- **A separate type** for locks with `lock_when`. `Mutex` stays small, but a program has to know beforehand.
- **Condition variables only.** Forgetting to notify is then a bug that nothing reports, and with several
  kinds of waiters it is slower.
- **Refusing conditions that capture an atomic or a cell, by type.** It would also refuse everything that holds
  an `Arc`, and wouldn't see an atomic inside the value.

## Prior art

Abseil's `Mutex` has `LockWhen(Condition)` and `Await(Condition)`, where the thread that unlocks evaluates the
conditions. Its header asks that a condition be a pure function of state that the mutex protects; nothing checks
it. It also skips waiters whose condition is the same as one that was just false. That can be added here without
a change of the rules. Per Brinch Hansen's conditional critical regions (1972) are the older form of the idea.

## Unresolved questions

- Whether every `Mutex` has the pointer (recommended), or one of the alternatives above.
