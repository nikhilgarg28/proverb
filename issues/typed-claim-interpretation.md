# How should source claims denote semantic stakes?

- **Kind:** decision
- **Status:** open
- **Blocks:** source admission of typed records, heterogeneous Heap and user Corps
- **Rules:** `mach.model`, `mach.value`, `corp.trait`, `place.trait`, `heap.grant`

## Question

How should source libraries declare the meaning of a small permission
without being able to store the entire semantic aggregate as data?

## Evidence

The [first spike](https://github.com/nikhilgarg28/proverb/pull/324)
proves a diagonal obstruction. A fixed interpretation of one small
stake type S cannot cover exact claims for all predicates on S. The
second constructs a two-encoding Corp, stores its permission inside
Heap, replaces a Heap box inside that Corp and proves readback. The
[build](https://github.com/nikhilgarg28/proverb/pull/329) keeps unrestricted
semantic books and provides a typed mutable interface.

## Provisional choices for review

1. Keep the proof-only domain of books separate from ordinary values.
   A small permission describes its index, e.g. a location, fraction and
   typed slot. A compiler-checked interpretation supplies its holdings.
   Merely observing that index supplies no live authority. Preserve D164
   and D166 by counting each directly owned claim once, with no descent
   through snapshots or through cells it points to.
2. Keep the ordinary type of the write argument in the setter. Prove
   agreement with semantic replacement on all admitted arguments. An
   unconditional setter accepting every semantic value would reintroduce
   the diagonal obstruction even for one small initialized permission.
3. Check the descriptor for each type against its fields. Cross-module
   linking must retain fresh Corp identities and prove the interpretation
   of imported declarations is stable. A closed enumeration of types in
   the executable is insufficient as an interface for separate compilation.
4. Keep raw reinterpretation restricted to representations without erased
   resources until an explicit conversion proof is available. Require
   destination validity, provenance, alignment for references and mutable
   writeback. A byte view of a boolean must not admit writing 2 back.

The small encoding from December 19 imposed global function-domain and
model restrictions. The owner's December 21 direction removes it. Full
source universe polymorphism would add obligations at generic boundaries
and still needs a small representation for nested claims. A source language
of general spatial formulas is another option if the typed interface
cannot express a library protocol.

## Remaining acceptance tests

Exercise typed claims in separately compiled libraries, including a
foreign Corp's permission, nested containers, mutation, zero-sized cells,
overlapping ranges and invalid descriptors. The Lean spike's explicit
descriptors and one block per cell do not settle these cases. The owner
has not approved a particular source syntax or a new trusted rule.

## Log

### 2026-12-21

Opened for follow-up review while the build proceeds.
