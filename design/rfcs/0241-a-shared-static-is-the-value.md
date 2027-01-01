# RFC 0241: A shared static is the value itself

- **Status:** accepted
- **Issue:** issues/shared-static-is-the-value.md
- **Supersedes:** none

## Summary

RFC 0217 stores a `Mutex<T>` and an `Atomic<T>` in place. So a static that holds one can be simpler, and written as in Rust:

```proverb
static NEXT: Atomic<u64> = Atomic::new(0);
static LOG: Mutex<Log> = Mutex::new(Log { lines: 0 });
```

1. `LOG` *is* the `Mutex<Log>`, in writable memory. It is no longer a handle that leads to some storage.
2. A struct, a tuple or an array with locks in it can be a static too, next to plain fields. So can a type of one's own.
3. The trait `Global` goes away, and with it `Start`, `Storage`, `Stored`, `at` and the form `= 0`. No type is special.

RFC 0217 announced point 1 in its table. This RFC gives the rule. It needs functions in constants, `const fn`, which
[RFC 0243](https://github.com/nikhilgarg28/proverb/tree/claude/const-calls) proposes. Accepting this RFC authorizes its part of
the build, and changes to 20 accepted examples, listed under "Examples that change".

## Motivation

Under RFC 0134 an `Atomic<u64>` is a handle to memory somewhere else. A static of this type therefore needed two things: the
memory, and a handle that points to it. `Global` described both, with a function `at` from an address to the handle. For a
struct of atomics the compiler built a second struct for the storage, and a handle with a handle for each field. And since a
constant could call no function, `= 0` stood for the value.

With cells and `const fn` all of this is unnecessary:

```proverb
pub struct Stats { hits: Atomic<u64>, misses: Atomic<u64>, name: Static<str> }

static STATS: Stats = Stats { hits: Atomic::new(0), misses: Atomic::new(0), name: "cache" };

fn hit() needs(&Globals) { STATS.hits.fetch_add(1, Relaxed); }
```

`STATS` takes 32 bytes on a 64-bit target: two words and a text's address and length. `STATS.hits` is a place at a fixed
address, and the call compiles to one `lock` instruction on it.

## Design

### What a static is

`STATS` is a place that can only be lent with `&`, as with every static that isn't `static mut`. Its fields and elements are
places too. Nothing else has to be said for:

- `STATS.hits.load(Relaxed)`, `SLOTS[i]`, `&STATS`, `&PAIR.1`;
- `NEXT.into_inner()`, `LOG.get_mut()`, `let a = NEXT;`, which are errors, since each needs more than `&`.

Naming it needs `&Globals`, as today. A function that is given `&LOG` doesn't need it.

A proof knows nothing of the value but its type. It doesn't know either that two uses of `LOG` give the same lock. Code that
needs this lends it once, `let log = &LOG;`. In particular a proof doesn't learn that an atomic started at 0, since another
thread may have changed it. This holds of the plain fields too. They do keep their first value, but one rule for the whole
static is simpler, and a constant can say the rest. A later RFC can add such facts without breaking anything.

Each cell in a static is a new one, with an id that no other cell has: in each static, in each element of an array, and in each
machine of a simulation. Proofs rely on that (`cell.id`).

### What is written after `=`

An expression of the static's type, as in any other declaration. What it may call, and who checks the result, is the matter of
RFC 0243. This RFC only takes away the older way, where `= 0` was written for an atomic.

`Once::new()` takes the place of `Unset`, and `Lazy::new(table)` of `= table`. A `ThreadLocal<T>` keeps its form (`static.thread`): it is
written as a `T`, of which each thread gets its own.

### In the core

A static may be declared *shared*. Its content is then data that the core checks against the type, and the content of a cell in it is data too.
No term stands for the static, and a proposition can't name it or its address. The one way to it is a function without a body that lends its place and needs
`&Globals`. Otherwise a proof would learn that an atomic still has its first value.

When the program is compiled, a call of this function is the static's own address. It costs nothing.

## Rules

| Rule | Examples |
|---|---|
| `types.borrow.still` | `litmus-packages/cells/field-beside-a-cell.accept.json`, `litmus-packages/cells/content-from-the-cell-alone.reject.json` |
| `static.shared` | `litmus-packages/threads/static-atomic.accept.json`, `litmus-packages/threads/static-array-of-locks.accept.json`, `litmus-packages/threads/static-struct-with-plain-fields.accept.json`, `litmus-packages/threads/static-lock-moved-out.reject.json`, `litmus-packages/threads/static-atomic-copied-out.reject.json`, `litmus-packages/threads/static-of-another-handle.reject.json`, `litmus-packages/threads/static-storage-of-ones-own-form.reject.json`, `litmus-packages/threads/second-handle-to-a-storage.reject.json` |
| `static.shared.globals` | `litmus-packages/threads/static-atomic.accept.json`, `litmus-packages/threads/static-atomic-unmarked.reject.json` |
| `static.shared.class` | `litmus-packages/threads/static-lock-around-a-vec.accept.json`, `litmus-packages/threads/static-of-a-local-handle.reject.json`, `litmus-packages/threads/static-holds-a-thread.reject.json`, `litmus-packages/threads/static-holds-a-permission.reject.json`, `litmus-packages/threads/static-with-a-way-to-an-abort.reject.json` |
| `static.lazy` | `litmus-packages/threads/lazy.accept.json`, `litmus-packages/threads/lazy-without-suspend.reject.json`, `litmus-packages/threads/lazy-that-reads-a-global.reject.json` |
| `asm.instr.atomic` | `litmus-packages/threads/asm-exchange.accept.json`, `litmus-packages/threads/asm-half-of-an-atomic.reject.json` |

`types.borrow.still` only stops calling an `Atomic` and a `Mutex` handles. The text of `asm.instr.atomic` stays. It is listed because the chapter's table of revised rules, which changes, stands right
after it.

### Examples that change

Each stays accepted or refused as it is.

- **16 write the value with `new`** in place of the older form, and test what they did. In `threads`: `static-atomic`, `static-atomic-unmarked`, `static-array-of-locks`,
  `static-lock-around-a-vec`, `static-lock-moved-out`, `static-holds-a-permission`, `static-holds-a-thread`, `static-of-a-local-handle`,
  `static-with-a-way-to-an-abort`, `lazy`, `lazy-without-suspend`, `lazy-that-reads-a-global`. In `cells`: `static-with-a-cell`,
  `static-array-of-atomics`. Also `fibers/pool` and `runtimes/machine-that-forgets-its-statics`.
- `references-with-lifetimes/borrow-of-an-atomic-static` (RFC 0227) writes `Atomic::new(0)` already. It named the static without
  `&Globals`, against the rule of RFC 0134, and imported `Atomic` from a module that doesn't exist. Both are put right.
- `threads/static-storage-of-ones-own-form` stays refused. The expected message named `Stored`, and now names `Global`, which no
  longer exists. So it only shows that the older way is gone.
- `threads/second-handle-to-a-storage` stays refused, since an `Atomic` has no `at`. It no longer imports `Global` and `Stored`.
- `threads/static-of-another-handle` gets a new question and comment. `static ANSWER: Arc<u32> = 42;` is now refused because 42 is no `Arc`.

### What was run

The examples have not run, since the compiler has neither `const fn` nor the source form of shared statics yet. The core's part is
built, in the Lean model and in the compiler. Both give the same answer on 13 programs, of which 12 are refused. The accepted one
ran with the same result in the model and on every backend.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Global` and `Stored` go away. |
| Contracts, logic and proofs | The value of a shared static is unknown to proofs, at each use anew. |
| Ownership and permissions | The permissions inside a lock in a static are those that `new` made. |
| Erasure and runtime behavior | No handle and no load of an address. The static lies in writable memory, aligned as its type. |
| Modules, compilation and caching | The initializer is data, as for other statics. An edit of it changes only that data. |
| C interoperability | An `Atomic<u64>` in a static has the address and the layout of an `_Atomic uint64_t`. Exporting one is left to chapter 115. |
| Diagnostics | `static NEXT: Atomic<u64> = 0;` gets the advice to write `Atomic::new(0)`. |
| Trust model and Lean model | The three claims for each implementation of `Global` go. `trusted.statics` adds that a shared static's name leads to one place for the whole run, as for any static. That the data is what the function returns is the matter of RFC 0243. The proof kernel gets nothing. The Lean model comes first. |

## Alternatives

**Keep `= 0` for std's own types.** An earlier draft did, until `const fn` exists. It needs a mark on four types of std, covers no type of a
program's own, and all of it would be thrown away. The owner decided to build `const fn` first.

**Let every type say what its starting value is,** with a function `start` in `Global`. It needs rules for what such a function may
contain, which are those of `const fn` under another name.

**Let proofs know the plain fields.** See above. It can be added later.

## Prior art

Rust's statics are the value itself, and interior mutability puts them in writable memory. They need `Sync`, where we need
`Send` (`types.class.send`), and no permission to name them. `Mutex::new` is a `const fn`. C++ has `constinit` with
`constexpr` constructors. Zig evaluates any initializer at compile time. In all three the lock's own state is ordinary data,
and no permission has to be accounted for.

## Unresolved questions

[The issue](../../issues/shared-static-is-the-value.md) asks for the owner's acceptance.

The rest of the build: the type checker's rule for naming a shared static, and `Atomic` and `Mutex` in std as they are needed for it, with programs
that use them from several threads on all three backends. `Once` and `Lazy` follow with their own types. The content comes from the
build of RFC 0243.
