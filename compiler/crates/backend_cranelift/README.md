# Cranelift prototype

`emit` verifies erased IR through `proverb-codegen` and produces an ELF object
on Linux x86-64. `emit_prepared` reuses shared preparation. The object is PIC
and can be linked into an executable or shared library by the system linker.
Code generation does not invoke a C compiler. The object imports libc for
allocation, freeing, abort messages and bulk memory copies. Unknown trusted
calls still require explicit, signature-checked bindings.

The input is the represented core fragment, the same as the C backend: fixed-width
integers, structs and enums, arrays and slices, function pointers and immutable
scalar/array statics. Lowering uses stack storage for mutable locals, scalar register values, and explicit
basic blocks for structured control flow. Aggregate values in private calls
use addresses and a result destination; callee parameters are copied on entry.
Zero-sized locals, fields, array elements, arguments and results have no storage
or ABI payload. Their calls and other effects remain; no runtime ownership flags
or logical cell identifiers are added. Slices retain a pointer and a u32 length.
Function addresses use internal adapters, including for explicitly bound trusted
functions, so indirect calls share the ordinary calling convention.
Only approved extern adapters implement the public System V C ABI. Functions
and private extern adapters use local ELF linkage. Standalone extern type
validation and header rendering use the shared preparation and C header tools.

The SysV classifier handles integer-class layouts: fixed-width scalars, pointers
in explicit trusted bindings, structs, arrays, slices and internal enums. The
public foreign-entry policy still admits only u32, bool, unit results and
qualified extern structs; private runtime support does not expand that policy.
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

Whole-program release builds can lower an internal scalar write helper
to a single store. The function must pack the scalar into an untagged
variant, assign the temporary to its entire mutable parameter, end
the temporary and return unit. The shared layout analysis must identify
the variant as the sole payload occupying the entire representation.
An additional assertion, another destination or a tagged layout keeps
the normal call. The [builder comparison](../../../perf/runtime/SLOTS.md#scalar-write-helpers)
checks the generated code and runtime cost.

The [local placement analysis](src/placement.rs) handles straight-line
release bodies. A scalar whose address is never observed can stay in a
register. An untagged scalar wrapper must have only full definitions and
be used solely as a whole array element for this optimization. The
analysis omits chains of simple copies whose results are never observed.
It keeps calls, cleanup and reads used as indices. An aggregate can
transfer storage on its last use if its address has stayed private. An
earlier borrow restricts sharing to a fresh destination read immediately
as scalar arguments, before a call can modify the input. The [borrowed
controls](../../../perf/partial/README.md#borrowing-full-storage) compare
the resulting release code with the corresponding ordinary operations.

Both profiles preserve overflow checks, assertions and explicit aborts.
Remainder and shifts use unsigned instructions; the core proves nonzero
divisors and counts below 32 before erasure. Bitwise instructions preserve
the input width, including boolean values.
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
separately. The release default is LLVM at O3; C and Cranelift remain explicit options.

`emit_executable_prepared` accepts the sealed entry selected from checked
original core and adds a public host `main`; the Proverb definition remains
local. Library emission never selects an entry from an erased signature.
The CLI supplies this adapter for `build --emit exe` and `run`.

Integer arithmetic uses signed/unsigned overflow instructions at the operand
width, including 64-bit multiplication. Signed division guards MIN / -1
before issuing the native instruction. Division/remainder truncate toward
zero; signed right shift uses `sshr`, unsigned uses `ushr`. Core establishes
nonzero divisors, bounded u32 shift counts and the signed remainder exclusion.

The backend represents 128-bit scalars in Cranelift's I128 type. Checked
multiplication accounts for both 64-bit limbs and cross-product carries.
Wide division and remainder call the compiler runtime routines supplied
by the system C linker driver. Wide values do not extend defined extern
signature eligibility.
