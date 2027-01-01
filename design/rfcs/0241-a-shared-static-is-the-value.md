# RFC 0241: A shared static is the value itself

- **Status:** draft
- **Issue:** issues/shared-static-is-the-value.md
- **Supersedes:** none

## Summary

`static LOG: Mutex<Log> = Log { lines: 0 };` stays as it is written today. What it means changes, because RFC 0217 stores a
`Mutex<T>` and an `Atomic<T>` in place:

1. `LOG` *is* the `Mutex<Log>`, in writable memory. It is no longer a handle that leads to some storage.
2. So a struct, a tuple or an array with locks in it needs no implementation of `Global` of its own.
3. The trait `Global` loses `Storage` and `at`. What is written after `=` stays, and a function says which value it stands for.
4. A type outside std can take part, and needs `trusted` only if its value contains permissions or proofs that nothing made.

RFC 0217 announced the first and the third point in its table of changes. This RFC gives the rule. Nothing of it is built.
Accepting it authorizes the build, and changes to three accepted examples, listed under "What was run".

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
pub trait Global {
    type Start: ?Discard;
    fn start(s: Self::Start) -> Self;
}
```

`Atomic<T>` and `Mutex<T>` have `T` as their `Start`, `Once<T>` has `Unset`, and `Lazy<T>` has `fn() -> T`.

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

A proof knows nothing of the value but its type. It doesn't know either that two uses of `LOG` give the same lock. Code that
needs this lends it once, `let log = &LOG;`. A later RFC can add the fact without breaking anything. In particular a proof doesn't learn that an
atomic started at 0, since another thread may have changed it. This holds of the plain fields too. They do keep their
written value, but one rule for the whole static is simpler, and a constant can say the rest.

### A type of one's own

`start` is written like an ordinary function. Its body is one constant expression with a hole, the parameter:

```proverb
pub struct Gate { open: Atomic<bool>, passed: Atomic<u64> }

impl Global for Gate {
    type Start = bool;
    fn start(s: bool) -> Gate { Gate { open: s, passed: 0 } }
}

static DOOR: Gate = true;
```

Nothing runs when the program is compiled. The data of `DOOR` is the body with `true` in place of `s`. Inside the body a
starting value works as in a static, so `open: s` stands for an atomic that starts as `s`.

The body is checked where it is written. So it can only fill in fields that its author may see, and a private field of
another module's type stays out of reach. No other code may call `start`, as only `using` calls `enter`.

Three limits keep this a description of data. `s` stands exactly once in the body unless its type is `Copy`, so no value is
doubled or lost. `Start` is another type than the one it is for. And no `start` may need itself: with
`fn start(s: bool) -> Gate { s }`, `s` would stand for `start(s)` again, without end.

`Gate` could also do without the `impl`. Its user would then write `Gate { open: true, passed: 0 }`, which works only where
the fields are visible.

### Fields without bytes

A lock also has fields that no program stores: the ids of its cells, the claim to its word, sometimes a proof. In
`Mutex::new` these come from `PrimitiveCell::new` and from a step that puts the right into the lock. For a static no such code
runs, so somebody has to vouch for them. In a `trusted` implementation `..` leaves them out, and a cell may be written as its
content. With simplified fields:

```proverb
trusted "`new` takes the same value and no permission, and makes the same lock"
impl<T: ?Discard> Global for Mutex<T> {
    type Start = T;
    fn start(s: T) -> Mutex<T> { Mutex { word: 0, value: s, .. } }
}
```

Its one claim is: *for every `s`, a function that takes `s` alone, needs no permission and makes new cells could return this
value.* So a type whose `new` takes a permit can't make permits out of statics. The `..` is new syntax, and is allowed nowhere else. Rust has the same spelling, still unstable, for fields that take their
default value. Without `trusted`, both `..` and a cell
written as its content are errors. `Gate` needs neither, since its atomics are covered by `Atomic`'s own implementation. The `..` leaves out only fields that
the author may see.

Each cell that comes into being this way is a new one, with an id that no other cell has: in each static, in each element of
`[0; 64]`, and in each machine of a simulation. Proofs rely on that (`cell.id`).

RFC 0134 asked for three claims from every implementation outside std: that the handle is the only way to the storage, that
`at` always gives the same one, and that zero bytes are a good state. The first two go away with the handle. The state is now
written out in `start`.

A bare `PrimitiveCell` can't be a static, and has no `Global`. Its right would have nowhere to be.

### What changes elsewhere

- `static.shared.globals` speaks of a shared static, in place of a static whose type implements `Global`. So a struct with an
  atomic needs `&Globals` although it has no `impl`.
- In the core, the content of a static is the term of its initializer. Naming a shared one is there a call
  of a trusted accessor without a body, as `static_get` is today, so only the type is known. Otherwise a proof would learn that an atomic still has its first value.
- A static whose type holds no cell stays in read-only memory, also where its type implements `Global`.
- A `static mut` may be written with starting values too. It keeps its own rules for everything else.
- `ThreadLocal<T>` keeps its rule (`static.thread`): it is written as a `T` and isn't a shared static. What is written may hold
  starting values, and each thread's copy has cells of its own. `static.lazy` stays.

## Rules

| Rule | Examples |
|---|---|
| `static.shared` | `litmus-packages/threads/static-atomic.accept.json`, `litmus-packages/threads/static-array-of-locks.accept.json`, `litmus-packages/threads/static-struct-with-plain-fields.accept.json`, `litmus-packages/threads/static-mut-with-an-atomic.accept.json`, `litmus-packages/threads/static-lock-moved-out.reject.json`, `litmus-packages/threads/static-atomic-copied-out.reject.json`, `litmus-packages/threads/static-made-by-new.reject.json`, `litmus-packages/threads/static-of-another-handle.reject.json`, `litmus-packages/threads/starting-value-in-a-function.reject.json`, `litmus-packages/threads/static-bare-cell.reject.json`, `litmus-packages/threads/static-storage-of-ones-own-form.reject.json`, `litmus-packages/threads/second-handle-to-a-storage.reject.json` |
| `static.shared.start` | `litmus-packages/threads/static-of-ones-own-type.accept.json`, `litmus-packages/threads/start-of-a-generic-type.accept.json`, `litmus-packages/threads/start-called-by-hand.reject.json`, `litmus-packages/threads/start-that-needs-itself.reject.json`, `litmus-packages/threads/start-repeats-its-value.reject.json`, `litmus-packages/threads/start-with-a-cell.reject.json`, `litmus-packages/threads/start-with-a-private-field.reject.json`, `litmus-packages/threads/static-permission-not-vouched-for.reject.json` |
| `types.struct.literal` | `litmus/type-numeric/permission-field.accept.prvb`, `litmus-packages/threads/static-permission-not-vouched-for.reject.json` |
| `static.mut.init` | `litmus-packages/threads/static-mut-with-an-atomic.accept.json`, `litmus/static-mut-cell/initializer-calls.reject.prvb` |
| `static.shared.globals` | `litmus-packages/threads/static-atomic.accept.json`, `litmus-packages/threads/static-atomic-unmarked.reject.json` |
| `static.shared.class` | `litmus-packages/threads/static-lock-around-a-vec.accept.json`, `litmus-packages/threads/static-of-a-local-handle.reject.json`, `litmus-packages/threads/static-holds-a-thread.reject.json`, `litmus-packages/threads/static-holds-a-permission.reject.json`, `litmus-packages/threads/static-with-a-way-to-an-abort.reject.json` |

### What was run

Nothing. The compiler has no shared statics yet, and the examples are on paper. What the rule builds on does run: atomics
and locks stored in place, and statics of plain types in read-only memory. The backends already put a static that holds a
cell into writable memory.

Three accepted examples have to change:

- `static-storage-of-ones-own-form` stays refused. The expected message named `Stored`, and now names `Storage`, which
  `Global` no longer has.
- `references-with-lifetimes/borrow-of-an-atomic-static` (RFC 0227) writes `= Atomic::new(0)` and names the static without
  `&Globals`. Both contradict the rules of RFC 0134 that stood when it was written. It becomes `= 0` with `needs(&Globals)`.
  What it tests, the lifetime of the borrow, stays.
- `second-handle-to-a-storage` stays refused, since an `Atomic` has no `at`. It no longer imports `Stored`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Global` has a type and a function. `Stored` goes away. |
| Contracts, logic and proofs | The value of a shared static is unknown to proofs, at each use anew. |
| Ownership and permissions | The permissions inside a lock in a static exist from the start, by the `trusted` reason of its type. |
| Erasure and runtime behavior | No handle and no load of an address. The static lies in writable memory, aligned as its type. |
| Modules, compilation and caching | The initializer is data, as for other statics. An edit of it changes only that data. |
| C interoperability | An `Atomic<u64>` in a static has the address and the layout of an `_Atomic uint64_t`. Exporting one is left to chapter 115. |
| Diagnostics | `Atomic::new(0)` in an initializer gets the advice to write `0`. |
| Trust model and Lean model | One claim for each `impl` that needs one, in place of three. The core gets two more forms of a static's data, for a cell's content and for a part without bytes. The proof kernel gets nothing. The Lean model comes first. |

## Alternatives

**Run `Mutex::new` when the program is compiled, as Rust does.** A Rust program writes
`static LOG: Mutex<Log> = Mutex::new(Log { lines: 0 });`, and `new` is a `const fn`. It needs no `Global` and no mark. But we
decided that no function runs at compile time (RFC 0138), and this one would also have to make permissions there. It could be
added later beside `= 0`, and `start` shows what such a function may contain.

**Accept the spelling `Mutex::new(..)` without running it.** It would read as in Rust. But the compiler would have to know
that this one call stands for data, and a function with the same look would be an error.

**Mark the field that gets the written value, and start the others with zeros.** An earlier draft had this. It needed a table
of what "zero" is for each type, and it made values of other modules' types behind their authors' backs.

**Implement `Global` for each struct and array, as RFC 0134 does.** It was needed because their handles had to be built. Now
it would only forbid structs that mix locks with plain data.

## Prior art

Rust's statics are the value itself, and interior mutability puts them in writable memory. They need `Sync`, where we need
`Send` (`types.class.send`), and no permission to name them. C++ has `constinit` with `constexpr` constructors. Zig evaluates
any initializer at compile time. In all three the lock's own state is ordinary data, and no permission has to be accounted for.

## Unresolved questions

[The issue](../../issues/shared-static-is-the-value.md) asks for the owner's acceptance.

The build has three steps, each with the Lean model first: the new form of data in the core; the type checker's rule for
starting values and for `start`; `Atomic` and `Mutex` in std, with programs that use them from several threads on
all three backends. `Once` and `Lazy` follow with their own types. std's `Atomic` holds
its content in an inner form of a cell today, and becomes a struct with a `PrimitiveCell` so that its `start` can be written.
