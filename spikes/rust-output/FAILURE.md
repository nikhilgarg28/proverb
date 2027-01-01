# Abort, test assertions and one edit

Rust 1.101.0 on the Mac. These are follow-ups to [the hook trials](DIRECTION.md)
and [Cargo feature trials](FOLLOWUP.md). Use the environment in the
[README](README.md#reproduce-on-this-mac).

## A process abort under an unwinding host

`RUST_MIN_STACK=33554432 python3 pure_assert.py` builds the checked
dependency-free program through C and prints the same source as Rust.
The [printer](src/code.rs) now emits this operation and imports the helper
from a generated module.

```rust
use crate::runtime::assert;

fn replace(x: &mut u32, ok: bool) {
    *x = 0;
    assert(ok);
    *x = 1;
}
```

```rust
pub(crate) use std::process::abort;
pub(crate) fn assert(ok: bool) {
    if !ok {
        abort()
    }
}
```

The script replaces only the launcher with a Rust caller that tries
`catch_unwind`. Both Cargo profiles are overridden to unwind.

| Call | Dev | Release |
|---|---|---|
| `replace(&mut x, true)` | `caught=false x=1` | Same |
| `replace(&mut x, false)` | SIGABRT, no return from catch | Same |
| Damage the assertion to `assert!(ok)` | `caught=true x=0` | Same |

The C program on false also exited by signal 6. A no-std panic handler
could loop. The recommendation is to require std for the helper or
refuse if the target or requested ceiling excludes std.

`python3 failed_operations.py` uses [the printed helper](samples/leveldb/runtime.rs)
after `output.py leveldb`. In an unwinding host, with and without `-O`,
one byte reserved successfully. Reserving `usize::MAX`, a conflicting
`try_borrow_mut` and an explicit `Err` all produced SIGABRT without a
catch. The control using `Vec::with_capacity(usize::MAX)` printed
`caught=true`. The migration now reserves before its aborting vector
inserts. The spike still assumes the fixture's allocator and `Box::new`
behavior. It has no general proof for all library operations or drops.

## Marked assertions

`python3 marked.py` runs the [supplied helper](marked/src/original.rs)
and [revised helper](marked/src/testing.rs) under `rustc --test`, debug
and optimized, with warnings denied. Each row ran in a separate test
process except the indicated pair. Both helpers gave the same results.

| Case | Result |
|---|---|
| Valid operation | Pass |
| Failed assertion then another test on one thread | 1 failed, 1 passed |
| Dependency panic directly, on a worker or caught internally | SIGABRT |
| Production operation in the test file, or `#[track_caller]` | SIGABRT |
| Dependency panic after catching a marked failure on the same thread | SIGABRT |
| Panic evaluating the condition | SIGABRT |
| Marker inside a callback | Dependency caught the panic and printed `callback x=0` |
| Aborting assertion in the same callback | SIGABRT |
| Resume the test panic inside a callback | `rethrow x=0` |
| Replace the global hook or run without it | `x=0` |

[The dependency](marked/dep/src/lib.rs) writes zero, calls the closure
and restores one. A marker is safe for reporting a direct test assertion
only when no checked call is on the way back to the harness. The printer
disables marking in closure bodies. Only mark after evaluating the
condition. The revised helper accepts a static string and consumes the
bit before calling the reporting hook. It never delegates unmarked panics.

The revised fixture also ran through local qcargo with the self
dev-dependency. In both profiles a normal build passed, an ordinary
unwinding build failed, and `test -- --test-threads=1` printed
`2 passed; 1 failed` and ran `zlast`. The deliberate failure was the
marked test. See [the generated test](samples/packages/src/main.rs).
`cargo-nextest` was absent. No installation or nextest run.

## One warm LevelDB rebuild

`python3 edit_cost.py` warmed the single implementation of the migration
and its C++ test doubles with each command. It changed one hexadecimal
digit of `m` in `util/hash.rs`, ran these commands once in order and
restored the original. The restored release hash test exited 0.

| Command via local qcargo, offline and locked | Wall time | Cargo reported |
|---|---:|---:|
| `check` | 0.247 s | 0.14 s |
| `build` | 0.488 s | 0.36 s |
| `build --release` | 0.576 s | 0.46 s |

`CARGO_INCREMENTAL=0`, warnings denied. No Cargo lock wait was reported.
This is one observation on a shared Mac. The code was already printed.
No split build, larger corpus, Gravel cache or Jitter measurements.

## Calling the generated library from C

`python3 cabi.py` used the header from `proverb build --emit header` on
[cabi/input.prvb](cabi/input.prvb) with today's spelling. It built a
[hand-written adapter](cabi/lib.rs) from the coordinator's trial, with
the safety comments expanded. The printer does not emit this module yet.

The declaration was `uint32_t sum_bytes(const uint8_t *data, size_t data_len, uint32_t seed);`.
With the feature off the C link failed for missing `sum_bytes`. With it on
the [C caller](cabi/m.c) printed `16 7`, including the null, zero-length
case. Forcing a panic inside the call in an unwind build gave status
`-6` (SIGABRT). The C boundary stops a panic that reaches it. A catch
inside the call or a panic on a different thread can still matter.
