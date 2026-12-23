# Runtime comparison support

This crate is test tooling, not linked into generated programs or the
compiler driver. It checks core, erases it, emits C or a Cranelift/LLVM native object with explicit test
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

`run_cranelift` and `run_llvm` check the original test entry before creating a private test
copy with a unit-returning export that calls the original entry and passes its
result to a separately bound C observer. This observes every represented integer
width without widening public foreign-entry eligibility. Test mint/redeem
bindings take and return no payload for zero-sized tickets. Native
objects are not sanitizer-instrumented. The C path stays sanitized independently.
`cargo xtask diff-run --fuzz 200` compares optimized sanitized C and both Cranelift profiles plus LLVM O0/O3 with Lean; `--backend c` `--backend cranelift` or `--backend llvm` narrows that selection.
The native tests cover aggregate register/stack boundaries, large memory results,
trusted C aggregate returns, shared-library visibility and deterministic output.

LLVM tests require the shared library of LLVM 23 or 19 (see the backend README).
Generic execution tests compare LLVM at O0 and O3 for both dictionary and
specialized inputs, alongside C and Cranelift. Native ABI and visibility tests
use separate C translation units with each native backend.

Compilation strategy is selected explicitly with `Specialized::new` for the
release cases; the `optimized` arguments to runtime helpers only control backend
optimization. `ExecutionProfiles` checks that its release input has no remaining
generic declarations, so an optimized dictionary run cannot substitute for it.

Wide integer fixtures also run with `PROVERB_FORCE_PORTABLE_INT128` in both
optimization modes under sanitizers. Source tests exercise carry and borrow,
wide products and division, signed rounding, and shifts across the two-word
boundary. The C observer prints high and low words for Rust to decode,
independently of the generated wide division routine.

`cargo xtask diff-proof-plan --fuzz 2000` compares straight-line runtime proof
contexts with `lean/.lake/build/bin/proof-plan`. It compares exact predicate and
obligation terms, binder domains, current locals/readability, immutable entry
values, models and evidence. The independent adapter rejects unsupported
declaration collections and runtime control flow explicitly. Source-to-core
binding maps are covered separately by source regressions and mutations; this
comparison is not a proof of source preservation.

Package fixture tooling exposes the syntax observations used by the repository
checker and can materialize an already described virtual tree in a fresh scratch
directory for compiler tests. The integration test exercises the existing source
resolver with an accepted source and a deliberate unresolved name.

## M1 source parity

Run `cargo test --release -p proverb-testkit --test source_parity` from
`compiler/`. The frozen input rows in `tests/parity/inputs.jsonl` contain the
first 20 hex digits of SHA-256 of the exact UTF-8 source, the legacy outcome
(`ok` or first failing stage), originating tests and source text. At
8e4faff245899abbce03b2d9c947da96e91b0ac2 the 1,459 distinct inputs comprised
616 legacy successes and 843 rejections. Legacy checking included source
fact scopes. The initial checked-Core replay differed on 269 successes and
35 rejections. Each difference is identified separately in `differences.txt`.
Remove a row only after checking why its outcome changed.

Use `-- --nocapture` for the summary by original test. Each distinct
positive source belongs to the first recorded origin in its row. All
positive variants assigned to that origin must check unchanged for the
test to count. This gives 426 primary origins. Counting every alias
would give 483. The report measures acceptance only. Runtime suites
check execution separately.

Sources were captured at the example loader and generics helper in the
logical, generics and generic_execution integrations, supplemented with 13
charter inputs and 80 recorded litmus positives from 81091682. The capture
includes inputs reached before the shared-reference model test failed.
Hand-built Core is outside this sample. Agreement on rejection does not
establish a matching cause. Keep diagnostic and execution tests separately.
