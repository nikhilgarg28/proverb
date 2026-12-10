# Spike: proofs in derive macros, checked once

Question (macros RFC 0016, decision M2): can the proof a derived
implementation needs be written once in the macro, checked once where the
macro is defined, and put together for each type with no proof search?

Answer: yes, at the level of the proof kernel. Both kernels (the
compiler's Rust kernel and Lean's, through `Proverb.ProofKernel`) accept
the assembled proofs and reject a wrong assembly.

This is a spike. It tests the kernel step only. It does not run a macro,
the type checker or elaboration, and nothing here is a design decision.

## What was tested

`Spike.lean` holds seven definitions over the kernel's fixed vocabulary
(702 nodes in all). They stand for what a macro's proof templates would
check to at the macro's definition:

| Fragment | Says |
|---|---|
| `eq_nil` | `true` holds exactly when the empty conjunction does |
| `eq_step` | from "`r` holds exactly when `P`" and "`rest` holds exactly when `Q`": "`r && rest` holds exactly when `P` and `Q`" |
| `pair_ext` | a pair built from a copy of the first part and a copy of the rest is the pair |
| `ff_ne_tt`, `Iff'`, `IsTrue`, `band` | helpers |

A template with holes is a definition with a parameter for each hole. A
`require` on a field's type is a parameter that is the field's law. The
step fragments take the rest of the fields as one abstract parameter
(`rest`, `Q`, `R`), which is what lets them be checked before any struct
is known.

For a struct with `n` fields the assembler writes one application of the
step fragment per field:

- `derive(PartialEq)`: given each field's result `r_i` and law
  `r_i <==> P_i`, prove `r_1 && (.. && true) <==> P_1 /\ (.. /\ True)`.
- `derive(Clone)`: over the compiler's own snapshot encoding (nested
  `PSigma` ending in the type's marker, as `RuntimeModel.productType`
  builds it), given copies `c_i` equal to the fields of `x`, prove `x`
  equals the value built from the copies.

Each was checked in three forms: assembled from the fragments; with the
fragments' bodies written out at each use (what is checked per type when
nothing is checked once); and, for `Clone`, with the type of each tail of
the struct named by a definition.

## Results (Rust kernel, release build, best of 30, per type)

Admitting the seven fragments once: 0.47 ms.

| Fields | `PartialEq`, assembled | `PartialEq`, fragments written out | `Clone`, snapshot type as written today | `Clone`, tail types named |
|---|---|---|---|---|
| 1 | 10 us | 56 us | 42 us | 34 us |
| 2 | 24 us | 86 us | 93 us | 53 us |
| 4 | 45 us | 187 us | 283 us | 116 us |
| 8 | 121 us | 312 us | 1.2 ms | 291 us |
| 16 | 403 us | 960 us | 8.2 ms | 838 us |

Raw output: `rust-output.txt`, `lean-output.txt`. Timings are from one
shared cloud machine and are indicative only.

## Findings

1. **No search is needed.** The per-type proof is a chain of
   applications. The kernel checks the chain, not the fragments again.
   Swapping two fields' laws is rejected by both kernels.
2. **Checked once is 2.4 to 5.6 times cheaper at the kernel** for
   `PartialEq` than writing the fragment out per field.
3. **The fold needs an abstract tail.** A per-field proof template can be
   checked once only if it speaks of "the rest of the fields" as a
   parameter. The macro language needs a fold whose accumulator has a
   stated type over that parameter. This is the one thing M2 adds to the
   macro design.
4. **The snapshot encoding is the larger cost.** Today every projection
   and every pair writes the type of the rest of the struct, so a proof
   about all fields grows with the cube of the field count (8.2 ms at 16
   fields). Naming each tail type with one definition per struct brings
   it to 0.8 ms. This is a compiler change that helps written code as
   much as macros.
5. **`let` in the Rust kernel is slow.** Binding each partial result once
   with `let` makes the term linear in size, but the Rust kernel then
   takes 21 ms at 64 fields, where the written-out tree would take about
   6 ms (extrapolated from 16 fields, not measured). Lean's kernel does not show this. Worth an issue against
   the kernel; the assembler should not rely on `let` until it is fixed.
6. **The kernel's eta rules are used and both kernels have them**: for
   pairs, functions and the unit type (the marker at the end of a
   snapshot).

## Not covered

- The runtime half: the generated function's Core, its joins, and tying
  each `h_i` to the fact a field's `eq` or `clone` call gives.
- `P_i` is abstract here. In `std` it is the model type's equivalence,
  and the type's own equivalence is a logic function the same macro
  would generate; unfolding it once per type is not measured.
- Enums (a tag and `cases`), generic types and their dictionaries.
- The macro itself: nothing parses or type-checks a template.

## Running it

```
cd lean && lake build proof-kernel
lake env lean ../spikes/macro-proofs/Spike.lean          # Lean kernel; writes requests.txt
cd ../compiler && cargo run --release -p proverb-core --example macro_proofs -- ../spikes/macro-proofs/requests.txt
```

Lean 4.36.0. The harness for the Rust kernel is
`compiler/crates/core/examples/macro_proofs.rs`.
