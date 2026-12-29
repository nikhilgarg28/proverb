# Faults in the erased interpreter outside the soundness assumptions

- **Kind:** decision
- **Status:** open
- **Blocks:** the domain of the erasure simulation and the treatment of raw faulting inputs
- **Rules:** `core.dyn.stuck`, `core.sound.statement`, `mach.model`

## Question

When a Core program intentionally violates a memory primitive's preconditions,
must the Lean interpreter of the erased IR report the same fault? This is
about the reference interpreters. It would not justify running faulting
programs on native backends.

The [Core soundness statement](../spec/13-core.md#soundness) depends on
trusted contracts and a valid initial state. It separately requires that
there be no stuck steps under those assumptions. The [IR interpreter's
introduction](../lean/Proverb/CoreSpec/IRRun.lean) says that the two runs
must end the same way. The [comparison](../compiler/xtask/src/runtime.rs)
skips a run that gets stuck in Core. These leave the intended scope of the
reference model on raw inputs unclear.

## Example

The [alignment example](../litmus-chapter13/memory-runs-a-store-into-a-block-aligned-for-less-is-stuck.accept.core)
allocates eight bytes with alignment four, stores a `u64`, frees the block
and returns zero. The [fixture generator](../lean/Proverb/CoreSpec/MemRunLitmus.lean)
explains that the memory operations deliberately omit the contracts
provided by foundation.

With the imports built, run the following from `lean/` and inspect the
row for that example.

```sh
lake env lean --run CoreRunMain.lean ../litmus-chapter13 32
```

`Run.machineRange` rejects a store requiring greater alignment than the
block promises. The erased model checks the alignment argument to
`aligned_alloc`, then calls `alloc` with just the size. All three erasure
policies produce a run returning zero. This example does not establish a
violation of soundness for code satisfying the memory contracts.

## Options

1. Require the simulation on executions satisfying the contracts. Prove
   the absence of faults there. Document the separate limitations of
   raw IR execution, including the information discarded about alignment.
2. Additionally require matching fault classes on specified invalid
   operations in the two Lean interpreters. Define which faults, carry
   the required metadata and test the negative cases independently.

I recommend the first scope for the language theorem. If the second is
useful for the reference interpreters as debugging tools, give it its
own explicit requirements.

## Log

### 2026-12-27, PR #933

Reproduced while comparing the Core machine with the three Lean erasure
policies. The case remains visible in the review of proof domains. No
fault handling or comparison policy changed.
