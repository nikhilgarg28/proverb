# Runtime comparison support

This crate is test tooling, not linked into generated programs or the
compiler driver. It checks core, erases it, emits C or a Cranelift native object with explicit test
bindings for `mint` and `redeem`, adds a harness, compiles, and observes the
result. The harness observes scalar and unit returns, which cover the
current litmus and random entry functions; it never equates host pointer
addresses with the model's block identifiers.

Set `CC` to a C compiler executable. Tests require that compiler and fail
when it is absent. C is compiled with strict C11 warnings, and with address
and undefined-behavior sanitizers when requested. A timeout, sanitizer
report, unexpected signal or compiler failure fails the comparison.
Artifacts are removed on success and retained under `compiler/target/runs`
on failure. Runtime expected aborts must actually terminate with SIGABRT,
not merely print an abort-shaped line.

The test entry's original signature is validated before erasure: no logical
requirements or permission results may be silently dropped to create a
host call. Separate C translation-unit tests compile generated headers and
callers, check shared-library exports with `nm`, and require linking to an
internal function to fail. Standalone types, aliases, nested layouts and
void results are covered.

`run_cranelift` checks the original test entry before creating a private test
copy with a unit-returning export that calls the original entry and passes its
result to a separately bound C observer. This observes every represented integer
width without widening public foreign-entry eligibility. Test mint/redeem
bindings take and return no payload for zero-sized tickets. Native
objects are not sanitizer-instrumented. The C path stays sanitized independently.
`cargo xtask diff-run --fuzz 200` compares optimized sanitized C and both native
profiles with Lean; `--backend c` or `--backend cranelift` narrows that selection.
The native tests cover aggregate register/stack boundaries, large memory results,
trusted C aggregate returns, shared-library visibility and deterministic output.
