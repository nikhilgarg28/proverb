<!-- claude-projects-attribution: {"github_login":"nikhilgarg28"} -->
_Requested by **Nikhil** · [project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAH8aNCHJaftovLzH1ktouyw2)_

## Kind

build

## What authorizes it

- [RFC 0217](https://github.com/nikhilgarg28/proverb/blob/main/design/rfcs/0217-cells.md) (`std.cell.lock`, `std.cell.atomic`) and [RFC 0230](https://github.com/nikhilgarg28/proverb/blob/main/design/rfcs/0230-phantom-unions-and-parameters.md) (`types.class.phantom`), both accepted on 2026-12-31.
- [RFC 0231](https://github.com/nikhilgarg28/proverb/blob/main/design/rfcs/0231-lock-when.md) (`std.lock.when`, `std.lock.block`), accepted on 2027-01-01.

## What it does

Three parts, which build on each other and can be read in this order.

### 1. `Mutex` with its value in place

- **`std::sync::Mutex<T>`** holds its word and its value in place, so it can be a local, a field or part of an `Arc`'s block, and `new` can't fail. It has `lock()` and `try_lock()` for `using` blocks, `get_mut` and `into_inner`. Nothing in a block can wait.
- **Rules at an atomic word.** A `Protocol` says which permission lies at a word for which value. Atomic steps hand that permission over: `take`, `take_if`, `put` and `leave` in `std/cell.prvb`. `Mutex` uses them, with the right to its value lying there while the word is 0.
- **`Phantom` for unions, type parameters and associated types.** A union of permissions takes no bytes, and the bound `T: Phantom` is now really checked: a `u32` given for it is an error.

To review, start with `std/sync/lock.prvb` and `std/sync/mutex.prvb`, then `std/cell.prvb`. The checkers' part is small: `core/src/chapter13/check.rs`, `types/src/queries.rs` and `lean/Proverb/CoreSpec/Kernel.lean`.

### 2. Atomic links between nodes

- **`Atomic<T>` takes pointers:** `Ptr<T>`, `Ref<k, T>` and an `Option` of either, which is still one word. So a node can hold its links in place:

```rust
struct Node<k: Lifetime> { key: u32, next: Atomic<Option<Ref<k, Node<k>>>> }
```

- **Orders.** `load` of a link needs `Acquire` or more, and `store` needs `Release` or more. `Relaxed` there is an error that names the type and the order.
- Two messages that looked like compiler bugs are ordinary errors now: a union dropped with a cleanup of its own, and an erased function whose body does something.

To review, start with `std/sync/atom.prvb`.

### 3. `lock_when`

```rust
let w = jobs.lock_when([limit] |q| q.len < limit);
using w as q {
    let mut q = q?;
    q.push(job);
}
```

- **Who unlocks asks the conditions** of those that wait, in the order in which they came, and wakes the first whose condition holds. `lock` and `try_lock` blocks do this at their end too.
- The block knows that the condition held of the value it got, captured values included.
- The block gets a `Result` with `std::task::Cancelled`, as the RFC says. Nothing in std cancels a wait yet, so it is always `Ok` today.
- Each `Mutex` has one more pointer, to those that wait.
- **Proof search** opens an `open` member of a trait also where a generic `open` function calls it and the implementation is known. Without this the block knew nothing of a captured `limit`.

- **Two fixes in how a struct's model is made** (`elab/src/from_typed/logic.rs`), since a condition reads the locked value by its model. Conditions were refused on a struct with a `Vec` field (P0200), and on one that holds nodes which contain themselves (P0907 or P0300).

To review, start with `std/sync/lock.prvb` and `std/sync/ring.prvb`, then `open_bodies.rs` and `logic.rs`.

## Expectation and trust changes

No example changes. New trust in std, all of it accepted with the RFCs:

- **`std/cell.prvb`:** the start of sharing a word (`share`), the four steps `take`, `take_if`, `put` and `leave`, and `get_mut`'s access to the value. The last rests on this: whoever has the `Mutex` with `&mut` knows that nobody holds the lock.
- **`std/lifetime` and `std/thread.prvb`:** the loan that `lock()` uses inside its block, and the wait for a lock, which says that a block holds only locks that come before.
- **`foundation/corp/atomic.prvb`:** the trusted atomic steps also cover one-word types other than integers.
- **`std/sync/ring.prvb` and `std/lifetime/api.prvb`:** reading and writing the entry of one that waits through its address, while the lock is held, and that what a condition borrows is alive while it is asked.

One of the RFC's examples, `lock-block-knows-nothing`, is refused at the right place, but its expected text `_known` stands only in the quoted source line, so the driver's test leaves it out. `std-refusals/mutex.prvb` tests the same.

A limit: what the block knows is about `model!(q)`. What it reads through `q.len` isn't tied to that yet, because std says nothing of the value behind a `RefMut`. The change to Rust's references will remove this limit.

Not in this PR: a check that a hand-written deposit type with a `drop` is refused, and `show`, which reads a word's permission without taking it.

## Verification

**`Mutex`**

- All test programs of the compiler's crates pass, apart from what is red on main.
- New: four run-time programs with threads on every backend, 15 refusals of the lock and the protocols, six examples in `litmus/perm-struct`, seven cases in the corpus shared with the Lean model.
- The Lean kernel and exporter agree on the programs about permission structs, and `lean-compare types`, `instances` and `erase` on the affected ones. The full Lean suites were not run; they run on main.
- Speed against Rust's `std::sync::Mutex`, 4 cores, release, 5 million locks per thread: 2 threads 0.57 to 0.84 s (Rust 0.76 to 0.90), 4 threads 0.97 to 1.10 s (Rust 2.0 to 2.3).

**Links**

- All test programs of the compiler's crates pass, apart from what is red on main.
- `lean-compare erase` and `types` agree on the affected programs. The full Lean suites were not run; they run on main.

**`lock_when`**

- All test programs of the compiler's crates passed, apart from what is red on main and the recorded lists, which are re-recorded.
- The RFC's examples come out as ruled, except for the one named above. Two programs with threads, a bounded line and taking turns, run on C, Cranelift and LLVM, in dev and release builds.
- `lean-compare types` and `resolve` agree on the programs about logic functions. The full Lean suites were not run; they run on main.
- Clippy, `cargo fmt --check`, `xtask check` and `pr-check` pass.
- Speed of a bounded line with two threads that put and two that take, 4 cores, release, ns per item:

| Room in the line | Proverb, C | LLVM | Cranelift | Rust `Mutex` with two `Condvar`s |
|---|---|---|---|---|
| 2 | 6,810 to 6,829 | 6,924 to 7,152 | 6,473 to 6,866 | 5,814 to 8,871 |
| 64 | 344 to 423 | 336 to 360 | 768 to 775 | 133 to 183 |
| 1,024 | 126 to 144 | 117 to 139 | 400 to 470 | 133 to 180 |

  At 64 it takes about twice as long as Rust's, and its threads sleep about 60,000 times against 3,000. These are waits for the conditions, not for the lock: looking at the lock's word 100 times before sleeping, as Rust does, changed neither number, so it isn't in this PR. Why Rust's threads sleep so much less often there is open.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01YG3dWppMFkBmPzKu8mJWT1
