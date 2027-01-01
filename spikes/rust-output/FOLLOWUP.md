# Which Cargo invocations run guarded code?

Follow-up to [the first results](RUST.md). Mac, Rust 1.101.0. As in
the first round all Cargo commands went through the local qcargo wrapper.
The scripts write the manifests and Rust inputs as well as running them.

## A feature isn't confined to tests

[feature_guard.py](feature_guard.py) gives `genlib` a dev-dependency
on itself enabling `unwinding-tests`. It tries this guard.

```rust
#[cfg(all(panic = "unwind", not(any(test, feature = "unwinding-tests"))))]
compile_error!("requires abort");
```

I used a virtual workspace with a normal client member and abort profiles.
“Override” sets `CARGO_PROFILE_DEV_PANIC=unwind` and
`CARGO_PROFILE_RELEASE_PANIC=unwind`. No command in the first four rows
explicitly enables any feature. Initially **only the library** has a
dev-dependency. Exit 101 here means the guard fired.

| With override | Resolver 3 | Resolver 2 | Resolver 1 |
|---|---:|---:|---:|
| `build --workspace` | 101 | 101 | 0 |
| `build --workspace --bins --tests` | 0 | 0 | 0 |
| `build --workspace --all-targets` | 0 | 0 | 0 |
| `run -p client` | 101 | 101 | 101 |
| `build --workspace --all-features` | 0 | 0 | 0 |
| `run -p client --features genlib/unwinding-tests` | 0 | 0 | 0 |

The last line printed `client test=false unwind=true feature=true x=0`.
The ordinary executable caught a callback panic after a write in the
generated library. Without the override the resolver 3 library's `test`
and `test --release` passed one unit, one integration and one doc test
each. Its all-target check and Clippy passed. `test -p client` failed
at the dependency, while `test --workspace` passed.

Then the consumer also requested the feature as a dev-dependency.
With all three resolvers the workspace and consumer tests, workspace
all-target Clippy and `check --workspace --message-format=json --all-targets`
passed. With the override, `run -p client` and its release form still
failed under 2 and 3, but both ran with 1. The example `run -p client
--example demo` ran under **all three** and printed the same `x=0`.
A second run added a marker that fails only in a normal, non-test binary
compiled for unwind. Both `build --workspace --all-targets` and
`build -p client --bins --tests` hit the marker under all three resolvers.
This confirms that ordinary client code compiled past the library guard.

[Cargo's resolver](https://doc.rust-lang.org/cargo/reference/resolver.html#feature-resolver-version-2)
unifies features when the dev targets participate. [Test profiles](https://doc.rust-lang.org/cargo/reference/profiles.html#panic)
don't solve this. In an unwinding test, cleanup can see partially updated
state, a thread can survive another's panic and a later test can observe
a violated invariant. Even a proof of memory safety may depend on that
invariant at the next foreign call. A warning about tests would leave
ordinary binaries exposed as well.

## Pure code

[pure.py](pure.py) has no Cargo dependencies. In both profiles
`catch_unwind` observed `x=0` after each of five operations between
`x=0` and `x=1`. These are Rust probes of possible mappings. They don't
imply Proverb accepts a corresponding operation with these inputs.

| Operation | Observation and documented contract |
|---|---|
| `Vec::<u8>::reserve(usize::MAX)` | Caught capacity panic. `try_reserve` returned an error. [Push](https://doc.rust-lang.org/std/vec/struct.Vec.html#method.push) also has a capacity limit |
| `RefCell::borrow_mut` with a live shared borrow | Caught panic. [`try_borrow_mut`](https://doc.rust-lang.org/std/cell/struct.RefCell.html#method.try_borrow_mut) failed normally. No such mapping is in the printer |
| `format!` with a faulty `Display` | [Formatting](https://doc.rust-lang.org/std/macro.format.html#panics) panicked on `fmt::Error`. This implementation is local |
| Explicit `drop` | A local destructor panicked. Include implicit drops when auditing callers |
| [Scoped worker](https://doc.rust-lang.org/std/thread/fn.scope.html#panics) | A worker panic propagated through scope exit. A separate [spawn](https://doc.rust-lang.org/std/thread/fn.spawn.html) with a checked join returned an error and the process survived. OS spawn failure is documented, no resource exhaustion attempted |

The [allocation API](https://doc.rust-lang.org/std/alloc/fn.handle_alloc_error.html)
permits abort or panic. With std the default null-allocation trial in
[allocation.py](allocation.py) aborted. Without std the panic handler
applies. See the no-std executable in [pure.py](pure.py).

In the `#![no_std]` executable, a deliberately failing global allocator
gave exit 0 for a checked `try_reserve(1)` error and 74 for `push(42)`,
the test panic handler's exit code. Both profiles agreed. This was a Mac
probe with System and a sentinel for the personality symbol referenced
by the shipped alloc library. The sentinel never ran (exit 75). This
says nothing about a bare-metal panic handler or allocator.

### A checked Proverb counterexample

[pure_assert.py](pure_assert.py) builds and prints a package with **no
Rust crate or caller callback**. Here is the printed function, laid out
for reading.

```rust
fn replace(x: &mut u32, ok: bool) {
    *x = 0;
    assert!(ok);
    *x = 1;
}
```

The source calls [`std::ops::assert`](../../std/ops.prvb), which calls
`abort` on false. The C executable built with `--backend c --profile
release` died on SIGABRT (status −6). I replaced only the Rust launcher
with a `catch_unwind` caller using the same inputs (1, false), and set
the panic profile to unwind. The unchanged printed function left
`caught=true x=0` in both dev and release. The first run overflowed
the compiler daemon stack. I reran with `RUST_MIN_STACK=33554432`.

This is an actual wrong translation under unwind. It rules out relying
solely on proved bounds and arithmetic to excuse pure code from a guard.
The scope decision goes back to Nikhil. An audit would have to include
explicit aborts, failure paths in library operations and support code,
even across threads. A panic before this function's first write could
also unwind past an earlier write in its caller.

### A narrower test trial

[test_shape.py](test_shape.py) kept a proxy `#[test]` in its module and
the child in the same Cargo package. The test compilation omits the
payload. Enabling `test-child` can build the guarded worker and cannot turn
the guard off. With the default abort profiles, `build`, `test`,
`test --release`, all-target JSON check and all-target Clippy passed.
A worker panic failed the test. With a dev unwind override, `build`,
`build --all-features`, `build --all-features --all-targets` and
`build --lib --tests` all failed at the guard.

Limits matter here. `test --all-features --all-targets` also failed at
the guard even with abort profiles. The trial turns off doc and automatic
integration tests and does not solve testing a downstream crate that
depends on the guarded library. It costs a child per case. It is evidence
for a single layout, not a general solution. Rust-analyzer itself was
not run. Its own analysis of `cfg(panic)` remains unchecked.

## Forgetting

A Rust caller used [`mem::forget`](https://doc.rust-lang.org/std/mem/fn.forget.html)
on two `#[must_use]` values with warnings denied. An owned buffer became
unreachable. A ticket containing only a number left a registration busy.
The test printed `forgot buffer and ticket, busy=true`. Field shape and a
lint do not establish the release contract. A useful positive test needs
closed ownership, checked construction and ending effects, and no fact
outside the value that relies on its end.


## How the samples were made

All sample `.rs` files went through rustfmt (edition 2024). I made no
hand edits to the Rust after generating it. The following paths are
relative to [samples](samples).

| Files | Origin and other edits |
|---|---|
| `floats/src/main.rs`, `words/src/main.rs` | Printer |
| `words/helpers/src/lib.rs` | Handwritten local Rust dependency copied by the printer |
| `packages/src/main.rs`, `packages/src/shapes/{lib,area,side}.rs` | Printer. The original `#[test] fn areas` stays in place. Removed the Python rewrite of the attribute and the command-line dispatch in `main` |
| `proof/src/lib.rs`, `proof/examples/index.rs` | Python adds `#![no_std]` to printed code and writes the whole example |
| `native/src/main.rs`, `native/build.rs` | Printer inlines [answer.rs](adapters/answer.rs). Python writes the build script for the fixture archive |
| `leveldb/table/block_builder.rs`, `leveldb/util/hash.rs` | Printer. Visibility for the reviewed builder operations is specific to this fixture. It does not decide which `!Discard` results qualify |

Outside the published subset the printer inlines [three more adapters](adapters)
into the log writer, write batch and filter block. Python adds the test
module and entry point to `leveldb.rs`, copies [checks.rs](tests/leveldb.rs)
and writes `build.rs`. Python creates the external test crates and supplies
native archives. Damage tests edit temporary files and restore them before
the byte comparison. [inputs.py](inputs.py) edits derives in a scratch
copy of the migration before checking the Proverb sources.

## Comment audit

[comments.py](comments.py) compares source comments to the paired formatted
Rust file, counting duplicate text separately. It uses the Proverb lexer
on the line-comment forms in these fixtures. This is a check on these
files, not a Rust lexer for arbitrary generated text. Each missing occurrence
goes to a file with its location and exact text. Removing the restored
documentation on `counter` increased the count by exactly one. The script
also checks the documentation sits immediately above that field.

| Input | Files | Source comments | In Rust | In report |
|---|---:|---:|---:|---:|
| LevelDB | 16 | 122 | 122 | 0 |
| proof | 1 | 5 | 5 | 0 |
| packages | 4 | 2 | 2 | 0 |
| floats | 1 | 2 | 2 | 0 |
| words and native | 2 | 0 | 0 | 0 |
| Total | 24 | 131 | 131 | 0 |

**Zero unaccounted for.** The printer retains the declarations and
documentation of [HEADER](samples/leveldb/db/log_writer.rs) and
[DONE](samples/leveldb/db/write_batch.rs). The displacement report is empty.
[testing.rs](samples/packages/src/testing.rs) is a copied helper from
`marked/src/testing.rs`. The printer adds the test hook and assertion
import. It also writes [runtime.rs](samples/leveldb/runtime.rs) for
aborting operations. The two additional database modules are printer
output with the same hand-written foreign adapters described above.

The rerun with optimization disabled overflowed the Proverb daemon stack.
With the repository's usual optimized dev profile, all six inputs checked,
`test areas ... ok` printed, and the runs in [the results table](README.md#what-ran)
passed again. The compiler still warned about `gravel::hint`.
