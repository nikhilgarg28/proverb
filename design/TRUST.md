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
| `trusted.deeds` | Create, Split, Join, Update, Validate, Validate-two (`perm.rules`): the erased trusted functions of `std::perm::Deed` (`perm.struct`, `fn.erase`) | Each preserves the invariant on deeds | – | `Charter.step_inv`, `validate`, `validate_two` in `lean/Proverb/Ledger.lean` prove the existing nonempty-ledger formulation. The empty-validity law and unconditional invariant of [charter-empty](charter-empty.md) await [reconciliation](../issues/core-semantics-reconciliation.md) |
| `trusted.memory` | The memory primitives (`mem.trusted`) | Each, given the permission for the matching logical cell or region, preserves its holdings, physical storage agreement and provenance | Random programs run by the interpreter | Proved for the existing one-cell blocks: `alloc_ok`, `init_ok`, `read_ok`, `take_ok`, `free_ok` in `lean/Proverb/Memory.lean`. Ranges, fractions, `Raw` and the revised zero-sized cell identities await reconciliation. Origin creation reuses Create; no new primitive is trusted |
| `trusted.lifetimes` | The eleven rules of the lifetime library (`life.rules`), trusted declarations of `std::lifetime` (`mod.std.trusted`). The core has no rule for them | That a reference is usable exactly while its lifetime's deed exists, and that each run of *New*, or of a lending scope's `enter`, gives a lifetime distinct from every existing one; given that a hold lasts until its `release` and a scope's deed reaches `exit` before it (`core.check.hold`, `core.check.enter.pinned`). Shared reference creation and projection capture the model of the exact place. Read produces a place or copy with that model while the shared hold and capability are valid (`life.shared-model`) | Litmus examples and random programs with lifetimes | Assumed |
| `trusted.statics` | `acquire` and `release` of a `static mut` (`static.mut`) | That the permission is given out at most once at a time | Litmus examples | Assumed |
| `trusted.roots` (RFC 0003) | The grant at an entry (`fn.entry.roots`) | That the launcher or test harness creates one of each root an entry lists, and nothing else creates one | The examples of `fn.entry.roots` and `trust.import.roots.give` | Accepted, not implemented; assumed |
| `trusted.static-fact` | `StaticAt` for literals, placed constants and statics, and `debug` | That a value of a `Literal` type placed by the compiler lives for the whole run at its address, in the layout of its type and with the model the fact states, valid text included for `str`; that `debug` changes nothing a contract can see | – | Assumed |

## Assumptions

| ID | Assumption | Why it is needed | What would narrow it |
|---|---|---|---|
| `assumed.source-sites` (RFC 0011) | Each explicit proposition assumed in an admitted trusted body holds for every admitted instantiation and valuation satisfying the logical context and path facts at its site, including erased proofs | Its proof can be exported directly or used to establish an ordinary public contract | The site-level report, review of its stated reason and replacing it with a checked proof |
| `assumed.c-contracts` | Every imported C function does what its declared contract says, touches nothing else the program owns, and performs no operation of a root its `needs` block does not borrow (`trust.import.roots`, RFC 0003) | C code is not checked | Listing every such contract in a build's report; testing bindings against the library |
| `assumed.c-headers` | An import block agrees with its header | A wrong prototype or layout is undefined behaviour | The generated assertions of `trust.import.check` |
| `assumed.foreign-callers` (RFC 0003) | Whoever calls an exported function from outside checked code holds what its `needs` block lists | Foreign code is not checked | A designated foreign entry that is granted its roots |
| `assumed.target` | The selected target's integer/pointer widths, byte order, C types, alignment and calling convention are as the compiler believes | Numeric bounds, proofs, concrete-width lowering, layout and ABI must agree; cached artifacts retain these assumptions | Target-specific checks and assertions compiled against the target's headers |
| `assumed.logic` | Lean's type theory, with the axioms the logic uses, is consistent | Every proof rests on it | – |

## Open questions about soundness

Recorded as [issues](../issues/README.md) of kind `soundness`.

## Type and numeric reconciliation obligations

[RFC 0005](rfcs/0005-type-and-numeric-decisions.md) adds no trusted rule or
proof shortcut. Tuple comparisons (library implementations for up to 12
components, [RFC 0064](rfcs/0064-tuple-comparison-arity.md)) and accessor
restoration are checked; address comparisons must retain the distinction between physical
addresses and erased cell identity, including zero-sized cells and reuse.
The existing backend obligation includes defined C address ordering and
finite-bit operations without undefined shifts or remainder. The target
assumption above applies before proofs and remains part of artifact/cache
identity. Logical signed division/remainder use explicit checked definitions
corresponding to Lean `Int.tdiv`/`Int.tmod`, not ambient notation or a new
axiom. Differential tests are evidence, not a preservation proof. These
obligations are not claimed discharged by the specification PR.

## Generic reconciliation obligations

RFC 0007 adds no trusted operation or axiom. Generic bodies, laws, logical
members and defaults are checked under declared evidence; indirect dispatch
must not let a law justify itself. Independent frontend/core coherence and
termination checks remain implementation obligations. Intrinsic metadata
validates the binding to an already authorized primitive and its contract;
it is not a global admission table for explicitly trusted assumptions.
Dictionary lowering and specialization are post-check transformations in
the existing trusted compiler/erasure preservation boundary; this record
does not claim them proved or production-rechecked. Both strategies must preserve
contracts, logical equalities, declaration identity and runtime layouts.
Proof erasure and agreement on differential tests do not prove preservation.
These obligations remain open in core-generics-reconciliation.md.

## Partial initialization (RFCs 0075–0077)

The owner approved these rules on 2026-12-13. As with other rules, acceptance
does not imply an implementation. The checked structural relation is closed.
The kernel must establish fullness at elimination, including borrows and
cell conversions. It admits only identity, the standard slot, arrays,
tuples and designated companions subject to the original visibility and
constructor restrictions. An empty value may be forgotten only in the
absence of remaining destruction, permission or linear obligations. No
source implementation, generated code or matching layout supplies evidence.

Erasure and each backend must preserve the storage layout, active payloads
and order of the checked conversion. An empty slot has no readable payload.
In particular a move cannot load an inactive scalar as a value of its type.
The logical resource transfer is exact, even at size zero.

In the chapter 9 heap charter, the trusted accessors become
`storage_ref`, `storage_mut`, `storage_slice` and `storage_slice_mut`.
Their contracts connect the logical identities and fractions to the same
physical slots, returning the exact final state on exclusive restoration.
The initialized accessors, init and take then follow from slot operations.
Retyping a full cell requires the checked structural relation and exclusive
authority with no surviving loans. Reservations introduce no extra trusted
operation. Commit must account for the entire suffix.
