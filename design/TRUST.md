# Trust model

What must be believed for a checked Proverb program to mean what its
contracts say. This page changes only with an accepted
[design record](README.md).

## Not trusted

The parser, name resolution, type checking, elaboration and proof search.
Whatever they produce is a core program with proof terms, and the core
checker and the kernel examine all of it. A mistake in them yields a
program that is rejected, or one that is safe and not what was meant.
Name resolution, type checking and elaboration are each compared with a
second implementation in Lean, and the parser with property tests
([lean references](lean-references.md)), to find mistakes of the second
kind.

Package discovery, dependency resolution, and source fetching likewise do
not discharge any program obligation. All selected source is checked under
the existing rules. A source checksum establishes content integrity, not a
proof of correctness; a registry's metadata does not authorize unchecked
code or trusted declarations. The compiler receives explicit package
instances so that names from different dependencies remain distinct.
[Package management](package-management.md) distributes source initially;
remote native artifacts and remotely supplied verification caches need a
separate trust design. Authenticating source origins and retaining releases
are acquisition properties, not new axioms of the proof logic.

Dependency acquisition can nevertheless enlarge the concrete trusted base:
every selected package can contribute imported C contracts whose behavior
is assumed. The `assumed.c-contracts` report must enumerate these across the
whole graph, grouped by canonical package identity and selected revision or
release, with declarations, contracts, frame assumptions, source locations,
and the written reasons. Dependency-update reports identify additions,
removals, and changes. Successful core checking is not evidence that this
inventory stayed unchanged. Root admission of such packages is tracked
separately from reporting. The privileged `std` instance is toolchain- or
explicit root-command-selected; no dependency manifest selects it.

## Trusted components

| ID | Component | What it must get right | What would detect a violation | Discharged by |
|---|---|---|---|---|
| `trusted.core-checker` | The compiler's core checker | Accepting a core program only when the rules of chapter 13 do | Comparison with the Lean checker on the corpus, on random and mutated programs and on all small programs; the litmus examples that must be rejected | Tested. A proof exists only for a smaller language (`lean/Proverb/MemSound.lean`) |
| `trusted.kernel` | The independent Rust proof kernel | Accepting a proof term only if it proves its proposition | Verdicts compared with Lean on the same terms, claimed types and logical environment; every accepted term in the comparison checked again by Lean | Design accepted: [compiler](compiler.md#who-is-trusted). Implementation and comparison remain M5 work; correctness is not proved |
| `trusted.core-format` | Reading and writing the core | That the program checked is the program compiled | Round trips; one schema for both sides | Tested |
| `trusted.erasure` | Erasure | Removing permissions, proofs and logical values without changing what runs, and preserving checked foreign-entry classification and the type properties needed for backend publication checks | The compiled program against the model's interpreter | Not proved |
| `trusted.backend` | Code generation, the C compiler and the linker | Preserving the meaning of the erased core, selecting executable entries from checked original signatures before erasure, and exposing only approved foreign entries and type layouts | Run results against the interpreter; sanitizers | Not proved |
| `trusted.model` | The Lean model | That it states the rules the specification intends | Review; the litmus examples | The specification is the authority; a disagreement is a defect in one of them |

## Trusted rules

Rules the checker assumes. Each is a function with a contract and no checked
body.

| ID | Rules | What they assert | What would detect a violation | Discharged by |
|---|---|---|---|---|
| `trusted.tokens` | Create, Split, Join, Update, Validate, Validate-two (`perm.rules`) | Each preserves the invariant on tokens | – | `Resource.step_inv`, `validate`, `validate_two` in `lean/Proverb/Ledger.lean` prove the existing nonempty-ledger formulation. The empty-validity law and unconditional invariant of [resource-empty](resource-empty.md) await [reconciliation](../issues/core-semantics-reconciliation.md) |
| `trusted.memory` | The memory primitives (`mem.trusted`) | Each, given the permission for the matching logical cell or region, preserves its holdings, physical storage agreement and provenance | Random programs run by the interpreter | Proved for the existing one-cell blocks: `alloc_ok`, `init_ok`, `read_ok`, `take_ok`, `free_ok` in `lean/Proverb/Memory.lean`. Ranges, fractions, `Raw` and the revised zero-sized cell identities await reconciliation. Origin creation reuses Create; no new primitive is trusted |
| `trusted.lifetimes` | The eleven rules of the lifetime library (`life.rules`), trusted declarations of `std::lifetime` (`mod.std.trusted`). The core has no rule for them | That a reference is usable exactly while its lifetime's token exists, and that each run of *New*, or of a lending scope's `enter`, gives a lifetime distinct from every existing one; given that a hold lasts until its `release` and a scope's token reaches `exit` before it (`core.check.hold`, `core.check.enter.token`) | Litmus examples and random programs with lifetimes | Assumed |
| `trusted.statics` | `acquire` and `release` of a `static mut` (`static.mut`) | That the permission is given out at most once at a time | Litmus examples | Assumed |
| `trusted.static-fact` | `Static` for literals, and `debug` | That literal data lives for the whole run; that `debug` changes nothing a contract can see | – | Assumed |

## Assumptions

| ID | Assumption | Why it is needed | What would narrow it |
|---|---|---|---|
| `assumed.c-contracts` | Every imported C function does what its declared contract says, and touches nothing else the program owns | C code is not checked | Listing every such contract in a build's report; testing bindings against the library |
| `assumed.c-headers` | An import block agrees with its header | A wrong prototype or layout is undefined behaviour | The generated assertions of `trust.import.check` |
| `assumed.target` | The target's C types, alignment and calling convention are as the compiler believes | Layout and ABI are computed by the compiler | Assertions compiled against the target's headers |
| `assumed.logic` | Lean's type theory, with the axioms the logic uses, is consistent | Every proof rests on it | – |

## Open questions about soundness

Recorded as [issues](../issues/README.md) of kind `soundness`.
