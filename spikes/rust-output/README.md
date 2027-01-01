# Can we print a checked package as readable Rust?

The [outside Rust client trials](cross/README.md) test the revised
one-crate-per-crate design. They supersede the earlier sharing and panic
recommendations below. The original samples still show the earlier design.

Yes for these six packages, with some hand-written adapters. The source
tree keeps the names and loops. It does **not** tell us enough on its own
to publish a safe API or to tell that the Rust means the same thing.

| [Proverb](tests/proof/src/lib.prvb) | [Printed Rust](samples/proof/src/lib.rs) |
|---|---|
| `pub fn at(bytes: &[u8], i: usize) -> u8 needs(@(i < bytes.len()))` | `pub(crate) fn at(bytes: &[u8], i: usize) -> u8` |
| `bytes[i]` | `bytes[i]` |
| `pub fn byte(bytes: &[u8], i: usize) -> Option<u8>` | `pub(crate) fn byte(bytes: &[u8], i: usize) -> Option<u8>` |
| `if i >= bytes.len() { return None; }` | `if i >= bytes.len() { return None; }` |
| `// Here the proof is available.` | `// Here the proof is available.` |
| `Some(at(&bytes, i))` | `Some(at(bytes, i))` |
| `pub extern fn lookup(bytes: &[u8], i: usize) -> u32` | `pub fn lookup(bytes: &[u8], i: usize) -> u32` |

A different crate can call `lookup(b"", usize::MAX)` and gets 999. Calling
either `at` or `byte` directly failed with E0603.

Read [abort, test markers and one edit](FAILURE.md), [the previous trials](DIRECTION.md) for external entries, shared types
and panic hooks, [the self-printing files](SELF.md) for the four checks on
each module, and [the first follow-up](FOLLOWUP.md) for mixed Cargo builds,
the comment audit and how the samples were produced. The latest trials revise the first report.

The first report for RFC 0248 has three parts.

* [C builds, printed C, stripped sizes, launch times and two archives](C.md).
  Two independently packaged Rust bridges linked and quietly returned
  the wrong value. The fixes stand on their own.
* [Panic, Cargo tests, core, alloc, std and allocation failure](RUST.md).
  A normal test dependency compiled with unwinding even under an abort
  profile. Moving the checked code into a child process worked.
* [Initial options in order of impact](CHOICES.md).
  RFC 0248 depends on the pending RFC 0249 for access to Rust's std.

## More of the output

| Proverb | Printed Rust |
|---|---|
| [LevelDB](../leveldb-migration/leveldb/util/hash.prvb) `let mut h = seed ^ u32::truncate(n).wrapping_mul(m);` | [util/hash.rs](samples/leveldb/util/hash.rs) `let mut h = seed ^ (n as u32).wrapping_mul(m);` |
| `h = h.wrapping_add(fixed32(&data, i)).wrapping_mul(m);` | `h = h.wrapping_add(fixed32(data, i)).wrapping_mul(m);` |
| [Block builder](../leveldb-migration/leveldb/table/block_builder.prvb) `restarts.push(0).or_abort();` | [table/block_builder.rs](samples/leveldb/table/block_builder.rs) `or_abort(restarts.try_push(0));` |
| [Crates](tests/words/src/main.prvb) `use rust::memchr::memchr;` | [src/main.rs](samples/words/src/main.rs) `use memchr::memchr;` |
| `Some(i) => answer(u32::truncate(i)),` | `Some(i) => answer(i as u32),` |
| [Dependency](tests/packages/shapes/src/lib.prvb) `pub fn square(n: u32) -> Area needs(@(n <= 1000))` | [shapes/lib.rs](samples/packages/src/shapes/lib.rs) `pub(crate) fn square(n: u32) -> Area` |
| [C](tests/native/src/main.prvb) `trusted "returns a number" fn native_answer() -> u32;` | [Private wrapper](samples/native/src/main.rs) `unsafe { ffi::native_answer() }` |
| [Bits](tests/floats.prvb) `let f = f64::from_bits(b); f.to_bits()` | [src/main.rs](samples/floats/src/main.rs) `let f = f64::from_bits(b); f.to_bits()` |

The LevelDB `push` is a special case. The source explicitly aborts on
error. [Returning the element on failure](RUST.md#allocation-failure)
needs different Rust. [Samples](samples) has the four complete Rust-only
outputs and selected files of the two native examples. `output.py` makes
the runnable trees including native inputs and separate test runners.

## What ran

Apple silicon, `aarch64-apple-darwin`, Rust 1.101.0, Proverb
`f3cf2441e5`. [inputs.py](inputs.py) ran the real driver's `check --offline`
on every package. All six passed. `proverb test --manifest-path
…/app/Proverb.toml --offline --aot -- --require-match` printed
`test areas ... ok`. [output.py](output.py) built the printed packages
offline with `--locked` and `RUSTFLAGS=-Dwarnings`. The in-file Rust test `areas` ran directly.
The other 11 checks used child processes, first dev, then release.

| Input | Checks in each profile | Change to the release output that made a test fail |
|---|---|---|
| LevelDB migration | 6 covering hash, CRC, Bloom filter, numbers, block builder and foreign calls | hash addition to subtraction |
| words | 1, `memchr` finds offset 2 and local `answer` adds 40 | needle 12 to 11 |
| proof | 1, valid, one past the end and empty with maximum index | add one to the byte |
| packages | 2, source test `areas` and app result 13 | multiply to add in `square` |
| native | 1, C archive returns 42 | subtract one at the call |
| floats | 1, exact bits and an integer cast, exit 7 | `f.to_bits()` to `f as u64` |

**12 passed in each profile.** Each of the six changes still compiled.
Its selected test printed `0 passed; 1 failed` and exited 101. Restoring
it passed. A second print had identical files apart from binary archives,
which the comparison excludes. The generated Rust had no compiler
warnings. Building the Proverb driver separately warned about the unused
`gravel::hint`. This is behavioral evidence for these calls only.

[compare.py](compare.py) then built each executable from Proverb with
`--backend c --profile release --emit exe`, ran it and ran the restored
printed Rust with `run --release --locked --offline`. It printed

```text
floats C 7 Rust 7
native C 42 Rust 42
packages C 13 Rust 13
words C 42 Rust 42
all sample files agree
```

The last line compares the sample files byte for byte with the new output,
excluding the LevelDB license. These small exit codes fit in one byte.
No comparison of large platform-specific process results was made.

## How far the experiment goes

I ported the [typed printer and tests from PR 1203](https://github.com/nikhilgarg28/proverb/pull/1203)
(`ceda20cbda`) here. [world.rs](src/world.rs) reloads a host package and
its path dependencies. [packages.rs](src/packages.rs) joins typed items
to parsed source and comments. [bridge.rs](src/bridge.rs) reads two
re-exports of the generated Proverb bindings rather than parsing the Rust
shim. Only `leaf` from the shared source printer is used here. There is
no compiler change and nothing outside the spike needs it.

* The migration on this base gives P0339. In the scratch copy only,
  `inputs.py` removes 15 redundant `Discard` derives. All 16 Proverb
  files became Rust, including all three C++ callers. The driver builds
  them together as a test binary, with [C++ test doubles](tests/leveldb.cc)
  compiled against the migration's headers and [four hand-written
  adapters](adapters) selected by header. This checks calls into C++.
  It does not preserve the reverse C ABI of the exported LevelDB functions
  or run the upstream database. The [test vectors](tests/leveldb.rs)
  include exact hashes and block bytes.
* The earlier square body `n * n` gave P0312. This fixture explicitly
  uses `wrapping_mul` and retains the bound. The two Proverb packages
  share one crate. The Rust crate example copies one small path crate
  and transfers the registry resolution from [Proverb.lock](tests/words/Proverb.lock)
  to [Cargo.lock](samples/words/Cargo.lock). See the
  [generated manifest](samples/words/Cargo.toml).
* The printer binary alone checks names and types. The Python steps do the
  full input check, fixture packaging, native linking, choice of `no_std`
  for the proof library, test harnesses, the comment audit and formatting. The spike guesses
  some erasures and conversions, can skip items or comments, moves imports,
  and restricts visibility for some signatures only. It has no general
  check of layouts, lawful implementations, C prototypes, drops, generic
  Rust calls or correspondence with checked core. Do not publish its
  output as a checked library.

## Reproduce on this Mac

Use the repository toolchain with rustc-dev, Clang, the local wrapper
and the cached crates including `memchr 2.8.4`. From this directory run

```sh
export CARGO_INCREMENTAL=0 JOB_LOCAL=1 CARGO_BUILD_JOBS=4
export CARGO_TARGET_DIR="$PWD/.work/target" CARGO_PROFILE_DEV_DEBUG=0
RUSTC_BOOTSTRAP=1 /Users/nikhil/.local/bin/qcargo build --locked --manifest-path ../../compiler/crates/rust_bridge/Cargo.toml
python3 c_matrix.py
python3 cold.py
python3 boundary.py
python3 runtime.py pair
python3 runtime.py
python3 panic.py
python3 isolated.py
python3 harness.py
python3 tiers.py
python3 printed_tiers.py
python3 allocation.py
python3 feature_guard.py
python3 pure.py
RUST_MIN_STACK=33554432 python3 pure_assert.py
python3 test_shape.py
python3 inputs.py && python3 output.py && python3 compare.py
RUST_MIN_STACK=33554432 python3 shared.py
python3 hooks.py
python3 marked.py
python3 failed_operations.py
python3 edit_cost.py
RUST_MIN_STACK=33554432 python3 cabi.py
RUST_MIN_STACK=33554432 python3 selfprint.py
RUST_MIN_STACK=33554432 python3 obstacles.py
```

[trials.py](trials.py) sets `PROVERB_RUST` from the installed compiler.
`proverb` in the notes stands for `/Users/nikhil/.local/bin/qcargo run
-q --locked -p proverb-driver --` from `compiler/`. The driver finds
the bridge beside it. The wrapper runs locally for these trials.
`.work/commands.log` records commands, statuses and combined output.
Some experiments deliberately abort children. The timing loop records
individual observations in `.work/runtime/times.json`. Run with Python
assertions enabled. Scratch packages include their own driver caches
under `.work`, which can be removed after a run.

## Checks outside the experiments

The spike passed `qcargo fmt --all -- --check` and `rustfmt --edition 2024
--check` on adapters, support and the LevelDB test driver. In `compiler/`,
local `qcargo xtask check` reported 1,384 rules, 2,978 examples, 447 issues,
0 errors, 3 warnings and 0 diagnostic vocabulary leaks. The warnings were
325 RFC fixture sources with pending syntax, example coverage for
`ops.loop.label.unused` in RFC 0097 and 146 rules without a decided example.

No full kernel or type comparison, cross build, upstream LevelDB suite,
rust-analyzer session or system installation. These are Mac measurements.
The generated bindings of generic Rust, accepted reference rules, const
evaluation and blanket implementations were design inputs, not tested
implementations of the new printer.
