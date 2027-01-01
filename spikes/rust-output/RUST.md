# What rustc and Cargo actually accepted

This is the first round. [The follow-up](FOLLOWUP.md) tests the narrower guard,
feature unification and a single-package test layout.

All results are for the [same Mac and toolchain](README.md#what-ran).
Commands named `cargo` below went through `JOB_LOCAL=1
/Users/nikhil/.local/bin/qcargo`. No toolchain changes.

## Where the guard fires

[panic.py](panic.py) put this in target code, splitting the guard into
`test` and `not(test)` arms with different error strings to identify
which compilation failed.

```rust
#[cfg(panic = "unwind")]
compile_error!("Proverb requires panic = abort in the workspace root");
```

“Abort profiles” means `panic = "abort"` under both `[profile.dev]` and
`[profile.release]`. “All-target check” is the exact command
`cargo check --workspace --message-format=json --all-targets`.
**rust-analyzer itself was not run. Its own analysis of `cfg(panic)`
is unchecked.** The command tests the Cargo diagnostics it would receive.

| Package and profile | Commands | Status and observation |
|---|---|---|
| Binary, abort profiles | `build`, `build --release`, `check`, `clippy`, `run` | 0, `child: ok` |
| Same | `test`, all-target check, `clippy --all-targets` | 101, `guard: test unwind` |
| Same with `CARGO_PROFILE_DEV_PANIC=unwind` | `build` | 101, `guard: ordinary unwind` |
| Same, own panic, dependency panic, dependency worker panic with ignored join | `run --release -- own`, `dep`, `thread` | SIGABRT in each process |
| `#![no_std]` library, abort profiles | `build --release`, then `test --lib` | 0, then 101, test guard |
| Same library with the test guard removed | `test --lib`, then `test` with an integration test | 1 passed, then 101, ordinary guard |
| Another workspace depends on that library, default profiles | `build`, `build --release`, `check`, `clippy`, all-target check | 101, ordinary guard in the dependency each time |
| Same consumer sets abort profiles at its root | `build`, `run --release`, `check`, `clippy` | 0 |
| Same | `test`, `test --release`, all-target check | 101, ordinary guard in the dependency each time |
| Build script in the first binary | `build` and `build --release` | 0, reported `host: unwind=true target=unwind` even though target guard passed |
| Guarded library as a build dependency, abort profiles | `build` | 101, ordinary guard |

A library's own profiles don't control its consumer. A dependency of a
test was built for unwind without `cfg(test)`. Even the `no_std` library
needed the guard. The build script read `CARGO_CFG_PANIC` and its own
`cfg!`. Neither was reliable evidence of the actual program's strategy.
The guard must be compiled in the payload. It cannot police a different
final linker, prebuilt foreign runtime, C++ exception, edited source or
a custom panic handler that loops instead of aborting.

### Why a test exemption matters

The unguarded witness in [panic.py](panic.py) ran this sequence.

```rust
fn replace(x: &mut u32) {
    *x = 0;
    leaf::fail();
    *x = 1;
}
```

A caller used `catch_unwind(AssertUnwindSafe(...))`. It also ignored a
worker's failed join. Both panics printed and the process exited 0 with
`caught, x=0`. This is a Rust model of a temporary violation. If a proof
relies on restoring a nonzero field before the exclusive loan ends, the
caller can now observe the forbidden value. Skipped linear obligations
and a destructor running with a broken invariant are related risks.
A catch at a public entry cannot prevent cleanup, interior catches or
independent workers. Correction after [trying hooks](DIRECTION.md#hooks):
the hook runs **before** unwinding, with gaps described in that trial.

### Two ways I tried to run tests

[isolated.py](isolated.py) gave libtest a separate workspace with
`#[cfg(test)]` and `#[test]` functions. Each launched a guarded executable
in an abort profile and checked its exit. The runner's all-target check
passed. `test healthy` passed. `test background` failed with 101 when
the child's worker panicked. Overriding the child's profile also failed
with 101. This is the scheme used for 11 of the 12 [printed checks](output.py).
The runner links no checked code.

[harness.py](harness.py) also tried a joint workspace with a runner
and a checked binary marked `test = false`.

| Trial | Result |
|---|---|
| Ordinary `build`, `check`, `clippy`, `test` and `test --release` | 0, the proxy test ran under both profiles |
| All-target check, `clippy --all-targets` and `test --all-targets` | 101, test guard even with `test = false` |
| Make the **entire** binary empty in test mode via `#![cfg(not(test))]` | All three passed, the proxy still ran. Normal build forced to unwind still failed |
| Add a guarded `no_std` library dependency | Ordinary `test` passed. All-target check failed with 101 in the dependency |

Compiling no payload for a test target is distinct from running an
unguarded payload. It still doesn't solve the dependency case. The
recommended contract is a separate runner, strict guards and a documented
`cargo check --lib` or `--bins` for the payload as appropriate. Editors
using the default all-target check on the payload can show a real error.

## How much of Rust's library is needed

[printed_tiers.py](printed_tiers.py) ran the real Proverb check and
printer on **six libraries**, built each with `--lib --release --locked
--offline` and `-Dwarnings`, then ran a hosted example calling a fixed
test entry. The script selects the crate prelude and appends the test
entry. All six built without warnings and the examples exited 0.

| Printed payload | No Rust dependency | Calls a tiny Rust dependency |
|---|---:|---:|
| `#![no_std]`, add 40 to 2 | 42 | 42 |
| `#![no_std]` with alloc, push that value, read length, clear, release | 1 | 1 |
| Hosted, including an explicit `std::process::abort()` branch at zero | 42 | 42 |

The hosted example supplies the final runtime. The third row measures
the spike's choice of abort implementation. An abort alone needn't force
std on a target with another approved abort primitive. A `no_std` Rust
dependency can also require permissions in Proverb even when the printed
call needs core only. This is why the library tier and permission to
publish a function are separate questions.

[tiers.py](tiers.py) makes six small **Rust library probes**, independent
of the printer. These tests intentionally omit the guard to observe how
libtest builds. Each variant computes 42 from 41, once alone and once
calling a local `#![no_std]` dependency. Each passed `build --release` and
`test --lib` with `RUSTFLAGS=-Dwarnings`. All six tests saw
`cfg!(panic = "unwind")`. Ordinary libtest needs std even for a core library.

A separate `#![no_std]` staticlib probe in an abort profile supplied a
panic handler but no allocator and forced a call. This tests runtime
requirements at archive construction, not an executable for a bare board.

| Library body | Alone | With the tiny Rust crate |
|---|---|---|
| `#![no_std]`, `Option<u32>` | built | built |
| `#![no_std]`, `extern crate alloc`, `vec!` | 101, no global memory allocator | same |
| `std::thread::current()` | 101, duplicate `panic_impl` | same |

A `#![no_std]` facade re-exporting the std case also built as a library
and failed the staticlib probe with duplicate `panic_impl`. A crate
attribute, manifest spelling or presence of a Rust dependency cannot
classify the linked program. Inspect the actual target dependencies,
enabled features and runtime support separately from host tools. A
library should leave the panic handler and allocator to the final program.
The loop in this probe is only a detector for a second handler.

### Allocation failure

[allocation.py](allocation.py) installed a test-only allocator delegating
to `System` and returning null once. With an empty vector and an owned
string already in hand, dev and release both gave

| Operation | Result |
|---|---|
| [`TryPush::try_push`](support/src/lib.rs), reserve one then push | exit 0, original string returned, vector empty, retry succeeded |
| Direct `v.push(item)` | SIGABRT, `memory allocation of 96 bytes failed` |

On this installed Rust, `Vec<u32, System>::new_in(System)` and a generic
`A: std::alloc::Allocator` both compiled and ran. `Vec::try_push` as an
inherent method gave E0599 and `Box::try_new` gave E0658
(`allocator_ext`). This trial covers a null allocation in one vector.
It proves nothing about exact growth, capacity, stateful allocators,
fallible cloning, ZSTs, failure of boxing, identity of a global allocator,
or the order in which values are destroyed.

### Missing target support

Only `aarch64-apple-darwin` was installed. [cold.py](cold.py) asked
`proverb check pkg --offline --target thumbv7em-none-eabi` with the Rust
helper and `PROVERB_RUST` set. Exit 1, P0903, “the Rust in PROVERB_RUST
has no standard library for thumbv7em-none-eabi”. It suggested installing
the target or unsetting the variable. This checks a missing target on
this Mac. It does not distinguish a missing installation from a target
which supports core only. No cross build or installation was attempted.

Before emitting a target-specific package, check the actual required
components and graph, then the final executable's entry, allocator and
abort implementation. An example proposed message is
“`src/lib.prvb:8` uses `std::thread` through `helpers`. Target
`thumbv7em-none-eabi` has no Rust std. Choose a target with std or remove
that dependency.” An absent target installation needs a different
diagnostic. A core library should not require std just to print or build.
Run its tests on a compatible std host only when the target assumptions
agree, otherwise report them as unrun.
