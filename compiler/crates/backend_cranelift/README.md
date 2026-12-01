# Cranelift prototype

`emit` verifies erased IR through `proverb-codegen` and produces an ELF object
on Linux x86-64. `emit_prepared` reuses shared preparation. The object is PIC
and can be linked into an executable or shared library by the system linker.
Code generation does not invoke a C compiler. The object imports libc for
allocation, freeing, abort messages and bulk memory copies. Unknown trusted
calls still require explicit, signature-checked bindings.

The input is the current core-v0 fragment, the same as the C backend. Lowering
uses stack storage for mutable locals, scalar register values, and explicit
basic blocks for structured control flow. Aggregate values in private calls
use addresses and a result destination; callee parameters are copied on entry.
Only approved extern adapters implement the public System V C ABI. Functions
and private extern adapters use local ELF linkage. Standalone extern type
validation and header rendering use the shared preparation and C header tools.

The initial SysV classifier handles the integer-class layouts in core v0:
scalars, pointers in explicit trusted bindings, structs and internal enums.
Small aggregates use one or two INTEGER eightbytes. Larger aggregates or
aggregates that cannot wholly fit the remaining argument registers use the
stack; large results use the ABI's result pointer. Packing small fields uses
padded temporary storage, avoiding reads beyond their allocation. Qualified
extern structs retain C field order and padding. Ordinary layout remains an
internal implementation choice. New core types must extend this classifier;
there is no fallback that guesses another ABI.

Per-function lowering and machine-code compilation run in parallel against
immutable declarations; objects and relocations are assembled in declaration
order. Output is deterministic across thread counts. `Output` reports
nonoverlapping code-generation and object-assembly wall times; optional retained
Cranelift IR helps investigate failures. Native frames retain frame pointers.
This prototype emits neither source-level debug information nor unwind tables;
abort never unwinds. It does not provide an incremental compilation cache or
cross-compilation. The target ISA is selected from the host.

Both profiles preserve overflow checks, assertions and explicit aborts.
Cranelift's own verifier runs in both profiles. The testkit compares every
accepted fixture and random executions with Lean and sanitized C, observes
expected aborts as SIGABRT, exercises separate C callers and shared libraries,
and checks symbol privacy. Native memory operations are not sanitizer-
instrumented; C sanitizer results are reported separately.

The reproducible `cargo xtask bench-backends` workload records C compilation
and linking separately in `perf/backends.jsonl`. On the recorded four-core
host, the 1,000-function development workload had median full backend times
of 1,725.56 ms through C and 161.66 ms through Cranelift (three samples).
Those are compilation measurements for that synthetic workload, not claims
about generated-program speed. One-time test binding compilation is reported
separately. The release default can continue to use C for optimization quality.

`emit_executable_prepared` accepts the sealed entry selected from checked
original core and adds a public host `main`; the Proverb definition remains
local. Library emission never selects an entry from an erased signature.
The CLI supplies this adapter for `build --emit exe` and `run`.
