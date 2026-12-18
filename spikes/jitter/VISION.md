# Jitter and the compiler

**Goal.** After an edit, the time to reach the changed code in a selected test should depend primarily on what changed and what executes. A developer should be able to close the editor, start a fresh CLI and benefit from the previous build. This is a design proposal for development builds. The standalone implementation and its limitations are documented in [DESIGN.md](DESIGN.md).

## The execution model

The compiler owns an immutable revision. Jitter takes a handle to that revision and an entry point. It creates a stable call target for each symbol as it becomes referenced. The first call asks the host for a relocatable native object. The host checks the native cache, then the erased IR cache, then requests the missing compiler work. A bounded worker pool runs code generation. LLVM ORC resolves relocations and installs the resulting code. Subsequent calls use the populated target. A branch can need a target for relocation without ever requesting its body.

Start with a disk-backed CLI. While the compiler validates the revision, a separate single-threaded process can initialize the execution image. Prefetch likely calls when their inputs are ready. **Start guest code only after all required checks pass.** A failed edit must surface the current diagnostic even if the last successful image is still available.

Fork one child per test under a concurrency limit. On a first use, the host can also send the successfully linked object to the clean parent. Future children inherit the additional code. No child sends live process addresses or mutable test state back. A future daemon can retain several templates, each pinned to one revision. A watcher can warm artifacts without running guest code.

## What to preserve during compiler refactoring

| Compiler interface | What the consumer needs |
|---|---|
| Checked revision | An immutable view of declarations, validation results, generated entry points and selected test metadata. Point lookups and batched import checks should work without rebuilding a global manifest. |
| Runtime instance identity | Stable names for definitions, concrete instantiations, shared bodies, adapters, witness tables, drop glue and statics. Dense numeric indices can remain local to a compilation. |
| Incremental validation | Small receipts for successful checks and the dependencies they observed. Include negative lookups, logical definitions, implementation choices and relevant global checks. A valid hit should often avoid decoding the full value. |
| Per-instance lowering | From a checked instance, produce erased code, referenced types, callees, tables and data. Chapter 13's local lowering result is a useful starting point. AOT can collect all required instances through this same interface. |
| Native emission | One relocatable object plus its imports, using the same ABI, layout and lowering rules as dev AOT. Prepare shared target state once. Code generation should avoid rescanning every declaration per object. |
| Scheduling | Accept demand and prefetch work, coalesce identical requests and allow a waiting call to raise the priority of a queued job. No compiler-wide lock across an asynchronous wait. |

For a private, non-inlined leaf with an unchanged calling convention, callers should normally keep their existing objects. Include embedded callee content when inlining, and track changes to layouts, runtime bindings and specialization decisions. A proof-only edit can require checking while leaving the erased content identical. Keep the revision ID separate from per-artifact keys so unaffected code survives edits and reverts.

## A concrete first integration

1. Keep package selection, production and test validation, diagnostics, test bridges and filtering in the driver. Preserve the cached AOT runner fast path. Use the current whole-program erasure and IR verifier for the first comparison.
2. Add an opt-in execution path for a small supported ABI. Adapt the numeric test report explicitly. Preserve output capture, working directory, timeouts and exit behavior. Resolve address-taken functions and the function references inside static tables. Select the AOT fallback before execution for unsupported features.
3. Move lowering and verification behind per-instance queries when equivalent checks are available. Use immutable records and atomic revision publication in [the storage interface](STORAGE.md). LMDB is the initial implementation. Gravel could implement the same contract.
4. Compare incremental results with clean builds and run identical programs through dev AOT and Jitter. Include failed proofs, edits during execution, recursion, changes in generic implementations, crashes and reverts.

## How to judge it

Track save to first guest instruction, save to entering the edited function, time blocked per symbol, first result and entire suite time. Report both median and tail latency, reused and recomputed work, bytes decoded and peak memory. Compare fresh processes, a resident host and watcher-assisted runs separately.

For a 10,000-function package, initial **targets** for a warm disk cache are under 50 ms to test entry and under 75 ms to the changed leaf. For a resident host, aim for 10 ms and 15 ms respectively. No integrated Proverb run has demonstrated these targets. The [compiler measurements](studies/pipeline/report.md) show why frontend work has to improve as well.
