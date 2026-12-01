# C11 backend

`emit` accepts the typed IR produced by `proverb-erase`. It emits one C11
translation unit, with dense generated names, declarations before bodies,
and bodies generated independently in parallel. No source identifier is
inserted into C syntax. The output is deterministic across thread counts.

The internal representation is C structs in runtime field order, enums
with a `uint32_t` tag and payload union, and pointers for references and
borrowed arguments. Unit and empty runtime aggregates have a one-byte
placeholder. Logical fields have no C member. These are internal core-v0
representations, not an exported ABI or a decision about public empty-type
layout. C11's fixed-width types must exist on the target.

`Options::model_memory` supplies explicit bindings for the five one-cell
memory primitives. Each binding checks its complete erased signature.
`External` bindings name functions the caller must supply; they are trusted
implementations of the core declaration's contract. The production backend
has no implementation of the fixtures' `mint` and `redeem` functions and no
fallback for unknown trusted calls. The integration tests supply those two
bindings in their C harness. Unused trusted declarations need no binding.

Arithmetic checks are present in every build mode. Division has no check:
its nonzero divisor was proved before erasure. Assertion failure, explicit
abort, overflow and allocation failure terminate via C `abort`, without
unwinding. Runtime messages identify the failed operation; core v0 contains
no source locations to report.

Generated code contains no host `main`, printing, or process-return policy.
The test harness calls the core entry function and observes its result.
This avoids assigning a surface entry-point convention to the core format.
Foreign exports, imported-header validation and public symbol mangling wait
for a core format that carries those declarations.
