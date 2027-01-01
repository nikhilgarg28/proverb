# RFC 0241: A shared static is the value itself

- **Status:** draft
- **Issue:** issues/shared-static-is-the-value.md
- **Supersedes:** none

## Summary

`static LOG: Mutex<Log> = Log { lines: 0 };` stays as it is written today. What it means changes, because RFC 0217 stores a
`Mutex<T>` and an `Atomic<T>` in place:

1. `LOG` *is* the `Mutex<Log>`, in writable memory. It is no longer a handle that leads to some storage.
2. So a struct, a tuple or an array with locks in it needs no implementation of `Global` of its own.
3. The trait `Global` loses `Storage` and `at`. One associated type stays: what is written after `=`.
4. A type outside std can take part. Its author marks the field that gets the written value, and the compiler fills in the
   rest with zeros.

RFC 0217 announced the first and the third point in its table of changes. This RFC gives the rule. Nothing of it is built.
Accepting it authorizes the build, and the change of two examples that test `Storage` and `at`.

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

One problem stays. What stands after `=` has to be a constant expression, and nothing runs when the program is compiled. An
`Atomic<u64>` is made by a function, `Atomic::new`, and its fields are private. So the language needs a way to say "the
atomic whose first value is 0".

## Design

### The starting value

`Global` says what may be written for a value of a type:

```proverb
pub trait Global { type Start: ?Discard; }

// in std
impl<T: Atom + Copy> Global for Atomic<T> { type Start = T; }
impl<T: ?Discard> Global for Mutex<T> { type Start = T; }
impl<T: ?Discard> Global for Once<T> { type Start = Unset; }
impl<T: ?Discard> Global for Lazy<T> { type Start = fn() -> T; }
```

The rule is like the one by which a text becomes a `Static<str>` (`types.static.form`). In the initializer of a static,
where a value of a type with `Global` is expected, a constant expression of its `Start` is written. This goes for the whole
initializer and for each part of it:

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

A proof knows nothing of the value but its type, and that it is the same at each use. In particular it doesn't learn that an
atomic started at 0, since another thread may have changed it. This holds of the plain fields too. They do keep their
written value, but one rule for the whole static is simpler, and a constant can say the rest.

### A type of one's own

The author of a type marks the field that gets the written value. Every other field starts empty:

```proverb
pub struct Gate {
    #[attr(Start)]
    open: Atomic<bool>,
    passed: Atomic<u64>,
}

impl Global for Gate { type Start = bool; }

static DOOR: Gate = true;       // `open` starts as `true`, `passed` as 0
```

*Empty* is 0 for an integer, `false`, `None`, the empty value of `Start` for a type with `Global`, and for a
`PrimitiveCell` the empty value of its content. A struct, a tuple or an array is empty if its parts are. Any other type has no
empty value, and a field of such a type is an error at the `impl`. A `Ptr` is one of those. The author writes
`Option<Ptr<T>>`.

The marked field has the type `Start`, or `PrimitiveCell<Start>`, or a type with `Global` and the same `Start`. It may also be
a struct with a marked field of its own, which is how std's `Mutex` is built. If `Start` has no bytes, as `Unset`, no field
needs the mark.

`Gate` could also do without the `impl`. Its user would then write `Gate { open: true, passed: 0 }`, which works only where
the fields are visible.

### Fields without bytes

A lock also has fields that no program stores: the ids of its cells, the claim to its word, sometimes a proof. In
`Mutex::new` these come from `PrimitiveCell::new` and from a step that puts the right into the lock. For a static no such code
runs, so somebody has to vouch for them. An `impl` of `Global` for a struct that has such a field of its own is `trusted`:

```proverb
trusted "A free word with the right to the value lying at it is what `new` makes"
impl<T: ?Discard> Global for Mutex<T> { type Start = T; }
```

Its one claim is: *for every starting value, the fields without bytes that `new` would give exist, and go with the written
value and the empty fields.* An implementation without `trusted` is an error if the struct has such a field. `Gate` has none,
since those of its atomics are covered by `Atomic`'s own implementation.

RFC 0134 asked for three claims from every implementation outside std: that the handle is the only way to the storage, that
`at` always gives the same one, and that zero bytes are a good state. The first two go away with the handle, and the
compiler now checks a good part of the third.

A bare `PrimitiveCell` can't be a static, and has no `Global`. Its right would have nowhere to be.

### What changes elsewhere

- `static.shared.globals` and `static.shared.class` speak of a type that holds a cell, in place of a type with `Global`.
  Nothing else in them changes.
- `static.lazy` stays. `Lazy` and `Once` keep their starting values.
- A static whose type holds no cell stays what it is, in read-only memory. `Global` plays no part in it unless its type
  implements it.
- A `static mut` may use the same starting values. `static mut` gives `&mut`, so its locks are of little use, but a struct
  with an atomic in it may well lie in one.

## Rules

| Rule | Examples |
|---|---|
| `static.shared` | `litmus-packages/threads/static-atomic.accept.json`, `litmus-packages/threads/static-array-of-locks.accept.json`, `litmus-packages/threads/static-struct-with-plain-fields.accept.json`, `litmus-packages/threads/static-lock-moved-out.reject.json`, `litmus-packages/threads/static-atomic-copied-out.reject.json`, `litmus-packages/threads/static-made-by-new.reject.json`, `litmus-packages/threads/static-of-another-handle.reject.json`, `litmus-packages/threads/starting-value-in-a-function.reject.json`, `litmus-packages/threads/static-bare-cell.reject.json` |
| `static.shared.start` | `litmus-packages/threads/static-of-ones-own-type.accept.json`, `litmus-packages/threads/static-field-without-empty-value.reject.json`, `litmus-packages/threads/static-two-marked-fields.reject.json`, `litmus-packages/threads/static-permission-not-vouched-for.reject.json`, `litmus-packages/threads/static-storage-of-ones-own-form.reject.json`, `litmus-packages/threads/second-handle-to-a-storage.reject.json` |
| `static.shared.globals` | `litmus-packages/threads/static-atomic.accept.json`, `litmus-packages/threads/static-atomic-unmarked.reject.json` |
| `static.shared.class` | `litmus-packages/threads/static-lock-around-a-vec.accept.json`, `litmus-packages/threads/static-of-a-local-handle.reject.json`, `litmus-packages/threads/static-holds-a-thread.reject.json`, `litmus-packages/threads/static-holds-a-permission.reject.json`, `litmus-packages/threads/static-with-a-way-to-an-abort.reject.json` |

### What was run

Nothing. The compiler has no shared statics yet, and the examples are on paper. What the rule builds on does run: atomics
and locks stored in place, and statics of plain types in read-only memory. The backends already put a static that holds a
cell into writable memory.

Two accepted examples stay refused, for another reason than before. `static-storage-of-ones-own-form` was refused because its
storage isn't a `Stored`, and now because `Global` has no `Storage`. `second-handle-to-a-storage` was refused because nobody
may call `at`, and now because neither `at` nor `Stored` exists. The text that they expect in the message changes with that.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Global` has one member. `Stored` goes away. |
| Contracts, logic and proofs | The value of a shared static is unknown to proofs, and the same at each use. |
| Ownership and permissions | The permissions inside a lock in a static exist from the start, by the `trusted` reason of its type. |
| Erasure and runtime behavior | No handle and no load of an address. The static lies in writable memory, aligned as its type. |
| Modules, compilation and caching | The initializer is data, as for other statics. An edit of it changes only that data. |
| C interoperability | An `Atomic<u64>` in a static has the address and the layout of an `_Atomic uint64_t`. Exporting one is left to chapter 115. |
| Diagnostics | `Atomic::new(0)` in an initializer gets the advice to write `0`. |
| Trust model and Lean model | One claim for each `impl` in place of three. The core gets one more form of a static's data: a value made from its start. The Lean model comes first. |

## Alternatives

**Run `Mutex::new` when the program is compiled, as Rust does.** A Rust program writes
`static LOG: Mutex<Log> = Mutex::new(Log { lines: 0 });`, and `new` is a `const fn`. It needs no `Global` and no mark. But we
decided that no function runs at compile time (RFC 0138), and this one would also have to make permissions there.

**Accept the spelling `Mutex::new(..)` without running it.** It would read as in Rust. But the compiler would have to know
that this one call stands for data, and a function with the same look would be an error.

**Let the author write the whole value as a pattern,** such as `Gate { open: start, passed: 0 }`. It is more general, since a
field could start as 1. It is also a small language of its own for what so far is always zero. It can be added later, and
the mark then stands for the pattern with zeros.

**Implement `Global` for each struct and array, as RFC 0134 does.** It was needed because their handles had to be built. Now
it would only forbid structs that mix locks with plain data.

## Prior art

Rust's statics are the value itself, and interior mutability puts them in writable memory. They need `Sync`, where we need
`Send` (`types.class.send`), and no permission to name them. C++ has `constinit` with `constexpr` constructors. Zig evaluates
any initializer at compile time. In all three the lock's own state is ordinary data, and no permission has to be accounted for.

## Unresolved questions

[The issue](../../issues/shared-static-is-the-value.md) asks for the owner's acceptance.

The build has three steps, each with the Lean model first: the new form of data in the core; the type checker's rule for
starting values and the checks at an `impl`; `Atomic` and `Mutex` in std, with programs that use them from several threads on
all three backends. `Once` and `Lazy` follow with their own types.
