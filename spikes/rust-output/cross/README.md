# Can an outside Rust caller break a checked library?

A hidden name is callable. Marking a proof-taking call `unsafe` closes
that route. I could still get a wrong value from a **safe** client by
changing one feature in the calling workspace. The fix in this model
checks the callee's actual bound at compile time. The other hard case
was seeing an invalid value **before** a panic aborts.

These are hand-written models of candidate Rust output on an Apple
silicon Mac with Rust 1.101.0, edition 2024. An outside client has
`#![forbid(unsafe_code)]`. Invalid results are ordinary booleans and
integers. No experiment depends on undefined behavior.

From `spikes/rust-output`, with the installed Rust on `PATH`, run

```sh
ulimit -c 0
python3 cross/trial.py
python3 cross/graph.py
```

The first uses rustc directly. The second uses local `qcargo` offline,
with one target folder under `.work` and incremental builds disabled.
Set `QCARGO` to the queue wrapper if it lives elsewhere. Both deny
warnings. Some children must abort. Each script checks the result of
each case and exits unsuccessfully on a mismatch.

## Two changes needed for calls between crates

[graph.py](graph.py) writes a library, its binary and integration test,
two libraries using that library, and a safe client. The proof-taking
entry and the checked caller look like this.

```rust
#[doc(hidden)]
/// # Safety
/// The caller proved i < CAPACITY for this build.
#[inline(always)]
pub unsafe fn cursor(i: usize) -> Cursor { Cursor(i) }

// In the producer crate
pub fn start() -> cursors::Cursor {
    // SAFETY: 6 < 8. This relies on the callee's configuration.
    unsafe { cursors::cursor(6) }
}
```

1. **Check the caller.** `qcargo test --workspace` passed the integration
   test. The binary also ran with `c-api` enabled. Both used the hidden
   unsafe operation at index one and a hidden safe identity function.
   A direct safe call to `cursor(99)` failed with E0133. Access to the
   `pub(crate)` helper failed with E0603.
2. **Check the callee the caller actually got.** Both users of the
   library shared the address of one static. Using a different version
   in the reader gave E0308. In the same version, enabling `compact`
   from the client changed the bound to four. Both `run -p client`
   and its `--release` counterpart went from
   `same static, cursor valid=true` to `same static, cursor valid=false`
   with `--features compact`. Adding the line below to the producer
   kept the original run green and rejected the latter graph with
   `changed contract`.

```rust
const _: () = assert!(cursors::CAPACITY == 8, "changed contract");
```

The example checks one constant. A generated call must also agree on
any relevant configuration, traits, assumptions and erased facts, or be
refused. This test requests inlining. It does not inspect machine code.

## Which operations can the caller combine?

[trial.py](trial.py) uses a fresh external program for each operation.
It compiles [model.rs](model.rs) twice. The weaker model (`--cfg loose`)
gave `invariant=false` in 32 programs. The remaining two programs saw
zero from a panic hook and a destructor. With the restricted model the
same 34 programs gave the following results.

| Client operation | Restricted result |
|---|---|
| Construct, update with `..old`, assign, bind `ref mut` by pattern | Private fields, E0451 or E0616 |
| Copy, clone or create the default | E0382, E0599, E0277 |
| Exchange keys via `Cell::swap`, `mem::swap`, `replace` or `take` | No mutable key accessor, E0599 |
| Forget or leak a ticket, obtain one through a mutable slot or callback | No safe entry, E0425 |
| Close twice using a handle inferred from a hidden return type | First close consumes it, E0382 |
| Release a sealed right or mix two erased origins | E0133 |
| Move or share a thread-local handle, or move a closure capturing just its thread ID | E0277 |
| Supply a lying impl directly or via a sealed blanket impl | E0277 |
| Coerce `Record<fn(&())>` to `Record<fn(&'static ())>` | Exact type required, E0308 |
| Replace a pinned key via `Pin::set` or write through a shared `Cell` | E0599 |
| Drop or forget a pending future, or re-enter during a callback | Three valid results |
| Ordinary panic, `resume_unwind` or panicking destructor | Three SIGABRTs |
| Inspect shared state in a hook or a destructor | Both saw one on this run. Rust can omit the destructor |

A fresh reviewer wrote separate models. The variance, pinned key, shared
cell, pending future and observer cases here adapt their counterexamples.
Other tests from that review also rejected method shadowing and direct
construction of hidden enum variants. These finite checks cannot prove
the interface safe.

## Why the panic hook cannot enforce the guarantee

[observer.rs](observer.rs) replaces the hook, re-enters the library
and starts a worker. The model writes zero through an exclusive loan,
calls the client inside a private `extern "C"` function, then commits
one. Publishing zero to the shared getter as well made the hook, getter
and worker all read zero before SIGABRT. Keeping it private closed
that hole. Removing the non-unwinding call boundary separately let
the outer catch see zero in [trial.py](trial.py).

In [graph.py](graph.py) a plain unwind build failed with
`Proverb requires panic = abort in the workspace root`. The other
three commands each ran seven cases under an unwinding profile.

```sh
qcargo run -p client --all-features
qcargo test -p client --test abort
qcargo test -p client --all-features --test abort
```

All six direct and internally caught calls printed `caught=false x=1`.
An escaping panic, catch and rethrow, capture drop panic, `resume_unwind`
and direct abort gave fifteen SIGABRTs. No observer saw zero. The
independent review also tried an abort profile. A hook could still see
a deliberately published zero before death. A barrier protects the
continuation. The separate visibility check protects observers.
