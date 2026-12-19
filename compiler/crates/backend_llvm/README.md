# LLVM backend

This backend lowers verified runtime IR directly to LLVM IR and emits PIC
ELF objects for Linux x86-64. It does not translate through C. Install the
LLVM 19 shared library (`libllvm19` on Debian/Ubuntu); compilation loads
`libLLVM-19.so` lazily. `PROVERB_LLVM_LIBRARY` can select an absolute path to
a compatible LLVM 19 or 23 shared library. LLVM 23 is opt-in. The
selected library must export the LLVM C API and the x86 target.
Other backends and `check` do not load LLVM. The version is checked before
initializing the target. Rust builds need neither LLVM development headers
nor `llvm-config`; the small C API boundary is isolated in `src/llvm.rs`.

`emit` performs shared backend preparation; `emit_prepared` reuses it.
`emit_executable_prepared` additionally requires the sealed entry token from
checked core. Both compilation profiles accept the same concrete runtime IR,
including generic specialization and dictionary callbacks. Supported forms
match Cranelift: fixed integers, bool, unit, structs, tagged enums, arrays,
slices, borrowed arguments, function pointers, immutable statics and the five
explicit model memory bindings. Unknown trusted calls require an explicit
binding. Publication eligibility remains shared backend policy.

Development uses LLVM's `default<O0>` pass pipeline and no machine optimization;
release uses `default<O3>` and aggressive machine optimization. There is no
fast math, LTO, source debug information, unwind
information, incremental cache or cross compilation. The x86-64 baseline CPU
makes output independent of the build machine's optional instructions.
Use `--target-cpu x86-64-v2`, `x86-64-v3`, or `x86-64-v4` for a fixed
deployment level. `--target-cpu native` asks LLVM for the build host's CPU
and feature overrides. Those binaries can require instructions unavailable
on other machines. Both the target machine and retained IR use the selection.
Objects retain frame pointers. Core target assumptions must match the host.

Signed/unsigned overflow intrinsics preserve checked addition, subtraction
and multiplication at every supported width. Division/remainder use signed
or unsigned instructions; signed MIN / -1 is guarded. Shifts use `shl`,
`lshr` or `ashr` without no-overflow flags; bitwise operations retain operand
width. u32 counts are converted to the instruction width after core proves
they are below the operand width. Core also proves nonzero divisors. Assertions, explicit aborts and allocation failures print a
message and call libc `abort`, including at O3. Division retains a nonzero
guard before LLVM `udiv`; checked core already requires that fact. No lowering
adds `nsw`, `nuw`, `inbounds` or alias promises to object accesses. Aggregate
copies use `memmove`, including overlapping storage. Literal integer zero
repeats use one `memset` of the array temporary's entire layout. Repeats
of nonzero and runtime values retain the element-store and copy path. Temporaries are allocated
in the function entry, so loops do not accumulate stack allocations.
Zero-sized values consume no storage or ABI payload; effects still execute.

Native layouts are shared with Cranelift in `proverb-codegen::native_layout`.
Private aggregate calls use addresses with callee copies and an explicit result
destination. Function pointers use this internal convention. Extern adapters
implement the Linux x86-64 System V integer-class C ABI: aggregate eightbytes,
whole-argument register exhaustion, stack arguments, and memory results.
Eightbyte marshaling uses padded storage rather than out-of-bounds loads.
Only named exports have external linkage; ordinary functions and private
extern adapters are internal. The C backend renders the common public header.
Internal representations make no public ABI stability promise.

Text lowering runs in parallel per function with deterministic assembly order.
A single LLVM module permits optimization across private functions. Each
emission owns a separate context and target machine; only API pointers and
once-only target registration are shared. LLVM verifies the input module,
each optimization pass and the resulting module before object generation.
`Output` reports lowering, LLVM setup/verification, optimization and machine
code/object emission separately. `--emit llvm-ir` retains the verified module
after the selected optimization pipeline; like `--emit clif`, this still runs
object generation. C compilation is zero for this backend; executable linking
uses `CC` and is timed separately by the driver.

`cargo xtask diff-run --fuzz 200` compares sanitized optimized C, both Cranelift
profiles and LLVM O0/O3 with Lean. `--backend llvm` runs just the LLVM pair.
The testkit also executes the accepted Lean fixtures, rejects invalid inputs,
compares generic source in both compilation strategies, checks separate C
callers and shared-library symbols, exercises C aggregate register/stack
boundaries, and checks deterministic output across worker counts. Native
objects are not sanitizer-instrumented. These are differential regression
tests, not a proof of backend equivalence.

The same lowering handles 128-bit internal scalars using LLVM `i128`,
including the signed and unsigned overflow intrinsics. Linking may need
the system compiler runtime for wide division and remainder.
