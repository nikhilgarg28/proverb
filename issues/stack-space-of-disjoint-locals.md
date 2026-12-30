# Let locals that are never live together share the stack

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Labels:** lowering, llvm, perf

## Goal

LLVM gives two stack slots one place if it knows that they are never in use
together. The LLVM backend does not tell it, so every local has its own.

```proverb
fn three(n: u32) -> u32 {
    let mut s = n;
    { let mut a = [0u8; 2048]; s = s.wrapping_add(work(&mut a, n)); }
    { let mut b = [1u8; 2048]; s = s.wrapping_add(work(&mut b, n)); }
    { let mut c = [2u8; 2048]; s = s.wrapping_add(work(&mut c, n)); }
    s
}
```

This takes 6 KB of stack, where Rust takes 2 KB.

## Approach

1. **Say where a local starts.** The runtime IR has `End` and nothing for a
   start. Erasure adds a `Start` statement where Core declares the local
   (`Var`). It does so only for a local that also has an `End` in the function.
   The Lean model of erasure adds it too; it does nothing in the model's run.
2. **Tell LLVM.** Lowering writes `llvm.lifetime.start` for `Start` and
   `llvm.lifetime.end` for `End`, in release builds, for locals that are larger
   than a register. LLVM does the sharing.

The start must come from the declaration. The first assignment is not good
enough: a local may be written on each of two branches, and the block that holds
its `End` may lie inside a loop or a branch that the declaration is outside of.

## Required behavior

- Nothing reads, writes or lends a local outside its lifetime on any path,
  including `break`, `continue`, early `return`, `?` and drop at an exit. A path
  that leaves without an `End` is allowed: the slot is then in use for longer.
- A local declared in a loop starts again in each round.
- A place that is held or borrowed past the statement keeps its local alive.
- Cranelift, C and Jitter ignore `Start`.
- A parameter, and a local that stands for the function's result (see
  [large moves](large-moves-without-copies.md)), has no markers.

## Out of scope

Temporaries that lowering makes for one statement; development builds, where
Cranelift would need slot sharing of its own; and shared generic bodies, which
are in [another issue](stack-slot-reuse.md).

## How it is verified

- A test on the machine code or on LLVM's frame size: `three` above needs less
  than 4 KB, with a recursive `work` that is not inlined.
- New programs in `source-runs` for each kind of exit in the first point, with
  large locals before and after it whose contents are checked. A wrong marker
  shows as a wrong value only when slots are shared, so the test also asserts
  that the frame got smaller.
- A verifier check in `codegen/src/verify.rs`: a local with a `Start` is not used
  before it on any path, nor after its `End`. Weakening the erasure must
  make it fail.
- `cargo xtask lean-compare erase`, `cargo xtask diff-run` and
  `cargo xtask diff-run --fuzz 2000`.
- The markers are more text for LLVM to read. Report release build times and
  `cargo xtask bench` before and after. Raise the size limit if small locals
  cost more than 1%.

## Log

### 2026-12-30, comparison with Rust 1.101

Measured on ARM macOS with LLVM 23.1.8: a frame of 6,144 bytes against 2,048 in
Rust 1.101, which writes these markers in every optimized build.
