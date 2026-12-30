# Check LLVM's output once in release compilers

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Labels:** llvm, perf, compile-time

## Goal

`LLVMPassBuilderOptionsSetVerifyEach` makes LLVM verify the module after
every optimization pass, in every build that uses the LLVM backend. rustc
does not do this by default. Release builds get faster without it, and
produce the same machine code.

## Required behavior

- `compile` in [llvm.rs](../compiler/crates/backend_llvm/src/llvm.rs) always
  verifies the parsed module and the optimized module, as today. An error is
  still reported as a compiler bug.
- It verifies after each pass only in a compiler built with
  `debug_assertions`. The backend tests in continuous integration run such
  a compiler, so a pass that breaks a module is still found there and named.
- The backend's README says which compiler checks what.

## Out of scope

Any change to the pass pipeline, and a new command line option.

## How it is verified

- The code of every program in `testkit/tests/source-runs`, built as an
  executable for release before and after the change, is the same. `--emit obj`
  is no use here: it drops what no export reaches.
- `llvm_rejects_malformed_ir_without_aborting_the_compiler` passes in a debug
  and in a release build of the compiler.
- `llvm-optimize` and `total` from `--timings` are reported before and after,
  on an idle machine, for the whole set and for `arena-on-static.prvb`.

## Log

### 2026-12-30, comparison with Rust 1.101

On an M5 Pro with LLVM 23.1.8, release builds of 70 programs from
`source-runs` took 12.6 s in total, and 9.7 s with the option off, seven at a
time. `arena-on-static.prvb` alone went from 452 to 209 ms. The code of all 70
was the same.
