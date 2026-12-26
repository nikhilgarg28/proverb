# What may a place hold that several handles own?

- **Kind:** design
- **Status:** open
- **Blocks:** the first type in std whose contents change while several handles own them (`Mutex`, a channel, a task's result, `Rc<RefCell<T>>`)
- **Rules:** `corp.owns`

## Question

[RFC 0118](../design/rfcs/0118-a-corp-says-who-owns-each-value.md) allows a store
of a value that may not be lost only where nobody else owns a part of the place.
Making a lock and sharing it are fine, but changing its contents afterwards is
not. So a `Mutex<Vec<u8>>` can't be written yet. Which stores there are safe?

A value is lost through a circle: the lock holds a handle to itself, and the
program has none left.

## Directions

- **What the place holds never leads back to it** (recommended). A claim also
  says what kind of value lies at its place, and a store asks that this kind
  never leads back to itself. A kind can be a type, a type and its container, or
  a type with a level. So one rule covers a `Vec<u8>`, a linked list of boxes,
  and handles to locks of a lower rank.
- **A type can say that its values may be lost**, like Rust's proposed `Leak`
  trait. The owner asked on 2026-12-25 why a `Box` should be allowed to leak, so
  this is only for a program that the first direction can't take.

A value that can lead back needs another shape: a weak handle, which owns
nothing, or one owner for all nodes with ids between them.

## What is known

A trial in the Lean model, on the branch `claude/shared-places`, relaxes the
condition of a store to the first direction. A program that ends with nothing in
its hands has still lost no value, for any number of Corps. An example Corp has
cells that several handles own: a value without handles, a linked list and a
handle to a lower level may be stored there while others hold handles. A value
that may hold the handle to its own cell is refused, and the model has the
memory in which it is lost.

## Open

- How the compiler finds out what a type leads to, and what a generic `Mutex<T>`
  asks of `T`.
- Trait values and closures hide what they hold, so they would be refused unless
  their type says more.
- Whether a level in a type's logical parameters is part of the type that memory
  records.
- Deadlocks and threads that never end are a separate question. Their values are
  not lost, but they are not ended either. The model also takes one step at a
  time, so it says nothing about relaxed atomics.

## Log

### 2026-12-25, project thread "Build arenas in std"
The owner asked for the trial and for a direction that also fits channels, task
results and `Rc`. They saw the result, called it good, and accepted RFC 0118.
