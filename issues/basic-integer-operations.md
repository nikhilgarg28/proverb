# Basic integer operations through execution

- **Kind:** task
- **Status:** closed
- **Closed by:** the basic integer operations implementation and its model/backend tests
- **Blocks:** source benchmarks using shifts, bitwise operations and remainder
- **Rules:** `ops.int.bits`, `ops.int.div`, `ops.split`, `ops.result-facts`, `core.check.prim`, `core.dyn.erasure`

## Scope

Implement the accepted RFC 0005 semantics for all represented integer types: `%`, `<<`, `>>`, `&`, `|`, `^`, unary `!`, and compound assignments.
Boolean bitwise operations evaluate both operands and return bool.
Arithmetic/comparisons and signed runtime negation also cover every width.
Integer library methods remain separate work.

Remainder requires a nonzero divisor; shifts require a u32 count below the operand width.
Signed remainder also excludes MIN % -1.
Discarding high bits in a left shift is defined. A written assertion can
establish either precondition. No implicit assertions, new trusted bindings
or foreign entry exceptions are introduced. Remainder supplies its strict
result bound, so `1u32 << (n % 32)` is admitted.

RFC 0003 (#46) and its build (#50) own the migration of checked arithmetic to
proved operators and assurance methods. This task leaves the current checked
addition, subtraction and multiplication unchanged. The generic/proof work
in #66 is independent, with overlapping elaboration files to reconcile on merge.

## Implementation

The Lean checker, interpreter and closed-term computation precede the Rust
checker and normalization, both erasure paths, shared IR verification, C,
Cranelift and LLVM. Runtime tests exercise dictionaries and specialization at
both optimization levels, with sanitized C as well as native execution.

Source inequality uses the already modeled `ne` primitive, preserving its
fact for later division/remainder. New binary and compound operations capture
the left operand before right-hand effects. P0312 reports missing bounds,
including multiple candidate sites without inventing statement provenance.

Existing implementation snapshots advance one boolean-bitwise acceptance,
replace a loop's branch-shaped inequality with `ne`, and advance the now
implemented signed arithmetic examples. No decided source program or outcome
changes; new core fixtures are exported from Lean.

## Validation

Final validation and paired performance results are recorded in the PR.
The focused `small` compile-time workload and backend pipeline measurements
retain before/after records in `perf/log.jsonl` and `perf/backends.jsonl`.
The general baseline benchmark encountered the existing parser rejection of
the combined litmus corpus; it was stopped, and the focused workload was used.

Mutation checks remove the shift precondition independently in Lean and Rust,
and emit a right shift in place of a left shift in C. The tests detect each;
all mutations are restored before validation.

## Log

### 2026-12-03

Owner requested a separate implementation PR after the runtime benchmark
comparison. Read the accepted numeric RFC and the open contracts/generic PRs.
The existing proof machinery supports this slice without temporary checked
semantics or a specification change.

### 2026-12-04

Owner requested the extension to all supported fixed and target integer widths.
The model, both checkers, elaboration, both erasure strategies and all backends
now retain width/sign semantics. Tests include negative odd right shifts,
signed remainder exclusions, runtime negation, overflow in both profiles,
32/64-bit target selection, malformed operands and eager evaluation order.

The extension's mutation checks independently remove the signed remainder
exclusion in Lean and Rust, and break negative signed right shift in C.
Each makes its regression suite fail; all are restored before validation.
