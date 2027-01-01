# RFC 0241: A shared static is the value itself

- **Status:** draft
- **Issue:** issues/shared-static-is-the-value.md
- **Supersedes:** none

## Summary

`static LOG: Mutex<Log> = Log { lines: 0 };` stays as it is written today. What it means changes, because RFC 0217 stores a
`Mutex<T>` and an `Atomic<T>` in place:

1. `LOG` *is* the `Mutex<Log>`, in writable memory. It is no longer a handle that leads to some storage.
2. So a struct, a tuple or an array with locks in it can be a static too, next to plain fields.
3. The trait `Global` goes away, and with it `Storage`, `Stored` and `at`.

Writing `= 0` for an atomic is the form for now. `= Atomic::new(0)`, as in Rust, is the goal, and replaces it once constants
can call such functions. This RFC keeps what depends on `= 0` small, so that little is thrown away then.

RFC 0217 announced the change in its table. This RFC gives the rule. Nothing of it is built. Accepting it authorizes the
build, and changes to three accepted examples, listed under "What was run".

## Motivation

Under RFC 0134 an `Atomic<u64>` is a handle to memory somewhere else. A static of this type therefore needed two things: the
memory, and a handle that points to it. `Global` described both, with a function `at` from an address to the handle. For a
struct of atomics the compiler built a second struct for the storage, and a handle with a handle for each field.

With cells all of this is unnecessary:

```proverb
pub struct Stats { hits: Atomic<u64>, misses: Atomic<u64>, name: Static<str> }

static STATS: Stats = Stats { hits: 0, misses: 0, name: "cache" };

fn hit() needs(&Globals) { STATS.hits.fetch_add(1, Relaxed); }
```

`STATS` takes 32 bytes on a 64-bit target: two words and a text's address and length. `STATS.hits` is a place at a fixed
address, and the call compiles to one `lock` instruction on it.

## Design

### What is written

What stands after `=` has to be a constant expression, and a constant expression calls no function (RFC 0138). `Atomic::new`
is one. So four types of std have a *starting value*, which is written in place of a value of theirs:

| Type | What is written |
|---|---|
| `Atomic<T>`, `Mutex<T>` | a `T` |
| `Once<T>` | `Unset` |
| `Lazy<T>` | a `fn() -> T` |

It stands for what the type's `new` returns for it. The rule is like the one by which a text becomes a `Static<str>`
(`types.static.form`). It goes for the whole initializer and for each part of it:

```proverb
static NEXT: Atomic<u64> = 0;
static SLOTS: [Atomic<u64>; 64] = [0; 64];                      // 64 atomics, not one that is copied
static PAIR: (Atomic<u32>, Mutex<Option<u8>>) = (1, None);
static BOTH: Mutex<Stats> = Stats { hits: 0, misses: 0, name: "" };      // atomics in a lock
```

It holds only in a static. In a function `let a: Atomic<u64> = 0;` stays an error, because `Atomic::new(0)` says it there. A
constant can't have such a type at all (`cell.bytes`).

### What a static is then

`STATS` is a place that can only be lent with `&`, as with every static that isn't `static mut`. Its fields and elements are
places too. Nothing else has to be said for:

- `STATS.hits.load(Relaxed)`, `SLOTS[i]`, `&STATS`, `&PAIR.1`;
- `NEXT.into_inner()`, `LOG.get_mut()`, `let a = NEXT;`, which are errors, since each needs more than `&`.

Naming it needs `&Globals`, as today. A function that is given `&LOG` doesn't need it.

A proof knows nothing of the value but its type. It doesn't know either that two uses of `LOG` give the same lock. Code that
needs this lends it once, `let log = &LOG;`. In particular a proof doesn't learn that an atomic started at 0, since another
thread may have changed it. This holds of the plain fields too. They do keep their written value, but one rule for the whole
static is simpler, and a constant can say the rest. A later RFC can add such facts without breaking anything.

Each cell that comes into being this way is a new one, with an id that no other cell has: in each static, in each element of
`[0; 64]`, and in each machine of a simulation. Proofs rely on that (`cell.id`). A bare `PrimitiveCell` has no starting value,
because its right would have nowhere to be.

### A type of one's own

A struct whose fields its user can see is written as a struct literal, like `Stats` above. A type with private fields can only
be a static in the module that declares it. Today its author could implement `Global` for it, with a `trusted` claim. That
falls away, and returns in a better form with `new` in constants: `static DOOR: Gate = Gate::new(true);`.

### How std says it

An atomic and a lock have fields that no program stores: the ids of their cells, the claim to the word, the permission that
rests in a free lock. For a static no code makes them, so std vouches that the data is what `new` would return. std marks one
field of each of the four types as the one that the starting value fills. The other fields are zero, or have no bytes. The
mark is not part of the language, and the compiler reads it from the declaration, without knowing the types by name.

### What goes when `Atomic::new(0)` comes

The table above, the mark in std, and the step of the type checker that looks for a starting value. What stays is the larger
part: a static that is the value, its place in writable memory, new cells, `&Globals`, and the form of data in the core, which
a function in a constant needs as well. Changing a program is mechanical, from `0` to `Atomic::new(0)`.

### What changes elsewhere

- `static.shared.globals` speaks of a shared static, in place of a static whose type implements `Global`.
- In the core, the content of a static is the term of its initializer. Naming a shared one is there a call of a trusted
  accessor without a body, as `static_get` is today, so only the type is known. Otherwise a proof would learn that an atomic
  still has its first value.
- A `static mut` may be written with starting values too. It keeps its own rules for everything else.
- `ThreadLocal<T>` keeps its rule (`static.thread`): it is written as a `T` and isn't a shared static. What is written may hold
  starting values, and each thread's copy has cells of its own. `static.lazy` stays.

## Rules

| Rule | Examples |
|---|---|
| `static.shared` | `litmus-packages/threads/static-atomic.accept.json`, `litmus-packages/threads/static-array-of-locks.accept.json`, `litmus-packages/threads/static-struct-with-plain-fields.accept.json`, `litmus-packages/threads/static-mut-with-an-atomic.accept.json`, `litmus-packages/threads/static-lock-moved-out.reject.json`, `litmus-packages/threads/static-atomic-copied-out.reject.json`, `litmus-packages/threads/static-made-by-new.reject.json`, `litmus-packages/threads/static-of-another-handle.reject.json`, `litmus-packages/threads/starting-value-in-a-function.reject.json`, `litmus-packages/threads/static-bare-cell.reject.json`, `litmus-packages/threads/static-storage-of-ones-own-form.reject.json`, `litmus-packages/threads/second-handle-to-a-storage.reject.json` |
| `static.mut.init` | `litmus-packages/threads/static-mut-with-an-atomic.accept.json`, `litmus/static-mut-cell/initializer-calls.reject.prvb` |
| `static.shared.globals` | `litmus-packages/threads/static-atomic.accept.json`, `litmus-packages/threads/static-atomic-unmarked.reject.json` |
| `static.shared.class` | `litmus-packages/threads/static-lock-around-a-vec.accept.json`, `litmus-packages/threads/static-of-a-local-handle.reject.json`, `litmus-packages/threads/static-holds-a-thread.reject.json`, `litmus-packages/threads/static-holds-a-permission.reject.json`, `litmus-packages/threads/static-with-a-way-to-an-abort.reject.json` |
| `asm.instr.atomic` | `litmus-packages/threads/asm-exchange.accept.json`, `litmus-packages/threads/asm-half-of-an-atomic.reject.json` |

The text of `asm.instr.atomic` stays. It is listed because the chapter's table of revised rules, which changes, stands right
after it.

### What was run

Nothing. The compiler has no shared statics yet, and the examples are on paper. What the rule builds on does run: atomics
and locks stored in place, and statics of plain types in read-only memory. The backends already put a static that holds a
cell into writable memory.

Three accepted examples have to change:

- `static-storage-of-ones-own-form` stays refused. The expected message named `Stored`, and now names `Global`, which no
  longer exists.
- `references-with-lifetimes/borrow-of-an-atomic-static` (RFC 0227) writes `= Atomic::new(0)` and names the static without
  `&Globals`. Both contradict the rules of RFC 0134 that stood when it was written. It becomes `= 0` with `needs(&Globals)`.
  What it tests, the lifetime of the borrow, stays.
- `second-handle-to-a-storage` stays refused, since an `Atomic` has no `at`. It no longer imports `Global` and `Stored`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Global` and `Stored` go away. Four std types have a starting value. |
| Contracts, logic and proofs | The value of a shared static is unknown to proofs, at each use anew. |
| Ownership and permissions | The permissions inside a lock in a static exist from the start, as if `new` had made them. |
| Erasure and runtime behavior | No handle and no load of an address. The static lies in writable memory, aligned as its type. |
| Modules, compilation and caching | The initializer is data, as for other statics. An edit of it changes only that data. |
| C interoperability | An `Atomic<u64>` in a static has the address and the layout of an `_Atomic uint64_t`. Exporting one is left to chapter 115. |
| Diagnostics | `Atomic::new(0)` in an initializer gets the advice to write `0`. |
| Trust model and Lean model | std vouches for four types, in place of three claims for each implementation of `Global`. The core gets two more forms of a static's data, for a cell's content and for a part without bytes. The proof kernel gets nothing. The Lean model comes first. |

## Alternatives

**Wait for `Atomic::new(0)`.** It reads as in Rust and needs no starting values. But it needs functions in constants, which
RFC 0138 left out, and `new` would also have to make permissions there. That is a design of its own, and locks in statics would
wait for it.

**Accept the spelling `Mutex::new(..)` without running it.** The compiler would have to know that this one call stands for
data, and a function with the same look would be an error.

**Let every type say what its starting value is.** An earlier draft had a trait for this, `Global` with a function `start`. It
needed rules for what such a function may contain, and a new form of struct literal. All of that would be thrown away when
constants can call `new`.

## Prior art

Rust's statics are the value itself, and interior mutability puts them in writable memory. They need `Sync`, where we need
`Send` (`types.class.send`), and no permission to name them. `Mutex::new` is a `const fn`. C++ has `constinit` with
`constexpr` constructors. Zig evaluates any initializer at compile time. In all three the lock's own state is ordinary data,
and no permission has to be accounted for.

## Unresolved questions

[The issue](../../issues/shared-static-is-the-value.md) asks for the owner's acceptance.

The build has three steps, each with the Lean model first: the new form of data in the core; the type checker's rule for
starting values; `Atomic` and `Mutex` in std, with programs that use them from several threads on all three backends. `Once`
and `Lazy` follow with their own types. std's `Atomic` holds its content in an inner form of a cell today, and becomes a struct
with a `PrimitiveCell`.
