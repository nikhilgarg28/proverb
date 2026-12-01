# M1: erasure and C generation choices

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's choices in the M1 conversation on 2026-11-30
- **Blocks:** implementation of M1
- **Rules:** `core.dyn.erasure`, `core.dyn.steps`, `core.check.prim`, `trust.layout`, `compile.c`, `compile.overflow`

## Question

Which implementation choices should the first erasure and C generation
milestone use? The owner requested confirmation of each choice before
implementation. The accepted compiler and performance records fix the
stage boundary and parallelism; the choices below refine those boundaries.

The starting point is `main` at `e4202e6`. Its serialized core is version 0,
the fragment of the Lean model, rather than every form in chapter 13.
There are 52 exported fixtures, of which 20 are accepted.

## Choices

1. **Deliverable and base — decided.** Implement checked core to erased IR
   to C, with execution compared against Lean, on a branch from `main`
   independent of the frontend PRs. The owner selected full M1 rather than
   stopping at erased IR.
2. **Erased IR — decided.** Use a typed, structured runtime IR
   mirroring the present core, in `erase`, with C confined to `backend_c`.
   Use dense identifiers and per-function parallel work. Check core before
   erasure, and expose both stage outputs through the CLI. Alternative:
   introduce basic blocks and explicit control-flow edges immediately.
   Structured IR keeps this milestone smaller; blocks prepare the shape a
   direct machine-code backend will eventually need.
3. **Existing model forms — decided.** Cover the current Lean
   fragment, including references, lending and returning references, and
   the already-modelled forms tracked by open core issues. This does not
   decide or close those language-design issues. Alternative: exclude the
   disputed forms, which leaves some accepted fixtures uncompiled. See
   [core-rules-for-using](core-rules-for-using.md),
   [core-key-is-a-logical-variable](core-key-is-a-logical-variable.md), and
   [core-struct-holding-permission](core-struct-holding-permission.md).
4. **C representation — decided.** C11, C structs with logical
   fields omitted, a `uint32_t` tag plus a union for enums, and pointers for
   borrowed parameters and runtime references. Represent an empty runtime
   struct such as `Ticket {}` with a one-byte internal placeholder. This
   is not storage for its logical fields. Version 0 has no layout queries
   or foreign exports; this provisional representation does not settle
   the language's public empty-type layout or ABI. Alternative: GNU C
   zero-sized empty structs, at the cost of portability. Generic
   `Option<Ptr<T>>` is not represented in version 0, and must gain the
   required nullable-pointer layout when that part of core exists.
5. **Primitive checker defects — decided.** Repair the
   existing primitive signatures, result types and `u32` literal bounds
   in the Lean model, then both Rust checkers, before lowering, with
   regression and mutation tests. Keep this a focused prerequisite commit
   in the build PR. Alternative: keep the fixes separate and make M1
   reject unsupported input. Reproducers are in
   [core-primitive-signatures](core-primitive-signatures.md).
6. **Trusted runtime bindings — decided.** Explicit,
   signature-checked implementations of the model's five one-cell memory
   primitives, `alloc`, `init`, `read`, `take`, and `free`; C allocation
   aborts on failure. Supply `mint` and `redeem` only in test support.
   Unknown trusted runtime calls fail generation; do not inherit the
   interpreter's catch-all unit result. Alternative: design a general
   foreign binding mechanism now, which would require core information
   that version 0 does not carry.

## Verification proposed

Compare compiled return values and aborts with Lean for every accepted
fixture and generated executable programs. Preserve rejection before
code generation. Exercise overflow, assertions, effects of unit-returning
calls, aggregate field erasure, borrowed arguments, references, and nested
loop exits. Use C sanitizers, deterministic output across thread counts,
mutation checks, the repository checks, and measurements of the new stages.

Source-level locations and imported-header declarations are not present in
core version 0. Explicit defined-extern and type-publication metadata is now
provided under the separate accepted
[conservative extern decision](conservative-extern.md). The source elaborator now preserves the boundary metadata; its successful
core output can be passed to the backend commands.

## Log

### 2026-11-30, owner conversation about erasure and lowering

The owner asked for work below core while another agent implements typing
and elaboration, with questions before implementation and delivery by PR.
After repository and specification inspection, the owner selected:
"Full M1: erased IR and C generation (recommended)". Choices 2 through 6
were presented in the same conversation and await answers.

### 2026-11-30, owner answers

The owner selected every recommendation: structured erased IR; the
current Lean fragment, including its provisional forms; the proposed
internal C11 representations; prerequisite fixes to the core primitive
checks; and explicit memory bindings with test-only ticket bindings.
Public empty-type layout remains open in
[empty-runtime-layout](empty-runtime-layout.md). The work proceeds as a
build PR, without changes to the specification or trust model.

### 2026-11-30, conservative extern implementation

Following the owner's separate specification decision in PR #24, M1 now
checks all defined extern interfaces before erasure and preserves explicit
function/type qualification. The C backend emits only named public extern
entries, with headers for published types and their dependencies. Ordinary
representations remain internal. No automatic boundary validation is added.
Source syntax and eligibility diagnostics are present. Function-pointer
lowering is not connected by this PR.

### 2026-12-01, integration with the merged frontend references

The owner authorized updating both Rust and Lean extern checking in this
PR, as an explicit exception to the separate-author provision of
`design/lean-references.md`. The references consume the same source cases;
new P0221/P0222 diagnostics participate in the comparison. Elaboration now
preserves source visibility, extern qualification and published alias
targets through to core and the generated C header.

An end-to-end test exposed an incomplete core deduction: the false branch
of `b == 0` knew `not(eq(b, 0))`, but could not discharge `ne(b, 0)`.
The model and both Rust searches now recognize that implication. The
programmer-written guard remains the only runtime validation; the zero
branch is still rejected if it attempts division. New accepted/rejected
core examples and separate C callers exercise both cases.

### 2026-12-01, review corrections

Publication validation moved out of the Lean/core checkers into the C
backend. Five publication fixtures moved from the model corpus to backend
regressions, which require both Rust core checkers and erasure to accept
before C/header generation rejects. Runtime IR preserves Copy/Discard
properties and the presence of erased fields for this decision. Entry
signature checks still inspect complete core types. Source and Lean
frontend checks now reject elided extern contracts. Negative separate-C
callers exercise unpublished function/type names. Function-pointer
lowering remains outside core v0; the corrected callback source examples
are syntax/type-reference inputs, not native callback execution tests.
