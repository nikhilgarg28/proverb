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
authorizes building them, with one new trusted part of std: the list of those that wait.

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

Those that wait form a list, oldest first. Each entry lies on the stack of the thread that waits, and has a
word to sleep on and a pointer to the condition. The list is guarded by the lock.

- **Waiting.** Take the lock. If the condition holds, go on. Otherwise add an entry, free the lock and sleep on
  the entry's word. Once woken, take the lock and check again. If it doesn't hold any more, the entry goes back
  to where it was.
- **Freeing.** Go through the list from the front and stop at the first condition that holds. Take that entry
  out, free the lock, mark the entry's word and wake its thread.
- **Cancelling.** Take the lock. If the entry is still in the list, take it out, free the lock and leave. If
  not, somebody has chosen it: check the others as when freeing, free the lock, and leave only when the
  entry's word is marked, since it is written to until then.

Every way of freeing the lock does this: the end of a `lock()`, `lock_when()` or `try_lock()` block, and
`release()`. An unlock with nobody in the list costs one more load, of the pointer to the first entry.

The lock is not handed over. The woken thread competes for it, and another one may come first and make the
condition false. The woken one then waits again in its old place. Handing the lock over would avoid that, but
every unlock would then wait for a thread to wake up (see the numbers below).

### What a condition may depend on

If whoever frees the lock decides who sleeps on, an answer that changes without the lock being taken is a bug.
C++ libraries with this interface state that in a comment. Here it is a contract:

```proverb
pub trait Condition<T: ?Discard> {
    logic fn answer(c: Snap<Self>, v: Snap<T>) -> Snap<bool>;

    fn holds(&self, v: &T) -> (r: bool)
        gives(@(snap!(r) === Self::answer(snap!(self), snap!(v))));
}
```

The answer is a function of two snapshots. The snapshot of a value behind `&` doesn't change, and that of a
cell is only its id (`cell.id`). So an answer that depends on a load from an atomic can't be proven to be
`answer(..)`, and the program is refused. A value that has an atomic in it, or an `Arc`, is fine as long as the
condition's answer doesn't depend on what is in the cell.

The method lists no permission. So a condition can't wait, take a lock, allocate, abort, or read the clock.
It may run for long. Nothing checks that, as nothing checks how long a lock is held.

`c` needs `Send`, because other threads run it. It need not be `Closed`: an entry is out of the list before
`lock_when` returns, so what `c` borrows is still there.

### Closures

A program shouldn't have to write `answer` by hand. The new rule `fn.closure.function` lets a closure stand
for any trait of this form: one method, one logic function, and a contract that says that the method gives what
the logic function says. The compiler reads the closure's body as a term of the logic:

| Closure | What the compiler writes |
|---|---|
| `\|q\| q.len > 0` | `answer(c, v) = decide!(v.len > 0)` |
| `[limit] \|n\| n < limit` | `answer(c, v) = decide!(v < c.limit)` |
| `\|q\| !q.is_empty()` | `is_empty`'s contract says `r === true <==> q.len === 0`, so its negation |
| `\|q\| q.stop.load(Acquire {})` | nothing: an error at `load`, whose contract says nothing of its result |

A function that the closure calls has to say in its contract what it returns. If it doesn't, the error is at
the call and names the function.

The rule is about a form of trait and not about `Condition`, so the language knows no library type, and other
code can use it: a comparison function for sorting, for example, or a filter whose result is proven.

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

The list crosses threads and links entries on several stacks, whose conditions have different types. Proverb
can't express that today. So three functions of std are trusted: one adds an entry, one takes out the first
whose condition holds, and one takes out a given entry. The reason that they are right:

- the list is only touched with the lock held;
- the thread of an entry doesn't leave `lock_when` before the entry is out of the list and, if someone took it
  out, before its word is marked. That is the last write to it;
- the value is only lent to a condition with `&`, by whoever holds the lock.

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
| `std.lock.when` | `litmus-packages/lock-when/waits-for-a-value.accept.json`, `litmus-packages/lock-when/condition-with-a-capture.accept.json`, `litmus-packages/lock-when/atomic-beside-what-is-read.accept.json`, `litmus-packages/lock-when/condition-written-out.accept.json`, `litmus-packages/lock-when/condition-loads-an-atomic.reject.json`, `litmus-packages/lock-when/condition-that-waits.reject.json`, `litmus-packages/lock-when/condition-that-stays-on-its-thread.reject.json` |
| `std.cell.lock` | `litmus-packages/cells/mutex-moved-while-locked.reject.json`, `litmus-packages/cells/mutex-on-the-stack.accept.json` |
| `fn.closure.function` | `litmus-packages/lock-when/waits-for-a-value.accept.json`, `litmus-packages/lock-when/condition-with-a-capture.accept.json`, `litmus-packages/lock-when/own-function-that-says-its-result.accept.json`, `litmus-packages/lock-when/own-function-that-says-nothing.reject.json`, `litmus-packages/lock-when/condition-loads-an-atomic.reject.json` |

`std.lock.block` loses its text on `lock_when`, which moves to `std.lock.when` with the changes above.
`std.cell.lock` names the pointer.

## What was run

- **Prototype in Rust**, 4 cores, time for one item through a queue behind the lock, in ns:

  | Threads and room | Condition variable | This RFC | Handing the lock over |
  |---|---|---|---|
  | 1 puts, 1 takes, 64 | 244 to 299 | 320 to 324 | 15,900 to 16,600 |
  | 2 put, 2 take, 64 | 728 to 811 | 335 to 350 | 20,700 to 21,700 |
  | 4 put, 1 takes, 1,024 | 6,450 to 6,517 | 2,510 to 2,565 | 21,600 to 21,800 |
  | 1 puts, 1 takes, 1 | 19,400 to 19,700 | about 20,900 | about 20,600 |

  With one thread on each side a condition variable is somewhat faster. With more it is this RFC, by a factor
  of two or more.
- **A model of the protocol** that goes through every order of steps, with up to five threads: some that wait,
  for one condition or for two different ones, some that may be cancelled, some that change the value, and one
  that takes the lock for something else. No thread stays asleep although its condition holds and the lock is
  free, and nobody writes to an entry that is gone. If the cancelled thread leaves at once, or doesn't check the
  others, the model finds the error. It has no weak memory orders: the steps on the words are those of `Mutex`
  and of `sleep` and `wake`, whose orders their own contracts check.
- **The contract of `Condition`**, in a form with a proposition in place of `Snap<bool>` and with `answer`
  written by hand: today's compiler accepts a condition on a field, and refuses one that loads an atomic and one
  that does so in one branch.

The examples of this RFC are not run: neither `lock_when` nor `fn.closure.function` is built.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Condition<T>` is a new trait of std. `Mutex<T>` has one more field, which no program sees. |
| Contracts, logic and proofs | A closure can be given for a trait with a logic function. The compiler writes that function; the check of the contract is the usual one. |
| Ownership and permissions | A condition gets the value with `&` and no permission. It is lent to other threads, so it needs `Send`. |
| Erasure and runtime behavior | The logic function is erased. The list holds pointers to conditions and to the code that runs them. |
| Modules, compilation and caching | A closure's logic function is part of its body and is not visible in an interface. |
| C interoperability | None. A `Mutex` had no promised layout. |
| Fibers | The same rule. `lock_when` waits with `sleep` and `wake` (chapter 150), so a fiber gives its thread to others. |

## Alternatives

- **As RFC 0134 has it:** each woken thread checks its own condition. No pointer in the lock and no trusted
  list, but about 700 ns for an unlock with one sleeper whose condition doesn't hold, against 30.
- **A table for the whole program,** found by the lock's address, as Rust's `parking_lot` has it. `Mutex` stays
  small. The table is more trusted code, and needs locks of its own.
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
