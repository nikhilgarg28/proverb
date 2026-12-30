# Typed storage without a small universal encoding

Research spike against Proverb's sequential machine model. Run `./check.sh`
with Lean 4.36.0 on PATH. No mathlib, package fetch or project checkout
is needed. The script builds in a fresh temporary directory, checks the
four experiments with warnings as errors, prints dependencies of selected
proofs and checks that three damaged implementations fail at the expected
theorems. The borrowed machine modules have existing lint/deprecation
warnings. The machine sources are shared with the hetero spike.

## Decision

Keep Corp books and frame quantification. Try **small typed claims with
large semantic meanings**. Do not replace every Share by an untyped ID.
Keep RFC 0085 as the fallback until a user-defined Corp is elaborated
through this boundary. This is a semantic experiment, not a language change.

The tension is between three requirements.

1. One ordinary storable stake type S describes every Heap cell exactly.
2. A runtime object's ghost fields may contain arbitrary predicates on S.
3. The interpretation of a stake alone determines the exact read result.

Boundary.lean’s no_small_stake (in namespace Spike) rules out all three together.
For any proposed interpretation of S, demand whole claims for just one
address holding each predicate on S. Agreement forces distinct meanings.
Choosing a representative per predicate gives an injection into S.
Diagonalization contradicts that injection. The counterexample does not
need recursion, concurrency, fractions or large runtime layouts. It
concerns a fixed, world-independent interpretation. A world-relative ID
with an additional typed witness changes the premise.

## What changed

Option B fails if only the footprint is passed to the existing reads rule.
It then has no evidence that distinguishes two erased bits. A distinct
typed witness must participate in that rule. The successful variant of C
uses the existing semantic HStake as the meaning of such a witness.
No general syntax of separating connectives was needed.

    small snapshot          Box<A> = block × A
    small source claim      Grant<A,i> with slot x and authority
    semantic meaning        cellS A i fraction (some (pack d x))
    books                   View → SemanticStake → Prop

Snapshots alone confer no authority. The proof precondition includes the
claim in world ownership and requires Inv. Do not expose a function from a
snapshot to a live Share. Desc describes how the compiler interprets a
snapshot, including directly owned children. It is a mathematical input,
not an implementation of compiler descriptor generation.

The large dependent Record packages any small Lean type, its snapshot and
a finite list of immediate child cells. This is still heterogeneous
semantic storage. There is no injection into a small Val, no trusted
decode axiom, and no recursive Plain/Store classification. The inherited
Values.plain field describes byte fill, unrelated to RFC 0085 Plain.
The spike sets it to none. Claims and Box/Vec snapshots do not contain
Record or HStake. Nested holdings are shallow at each record, so storing
a Box that points at another Box transfers just the immediate grant and
block token. The deeper grant is already counted by the child's record.

## Reading and evidence

* Spike.lean defines the descriptor, machine, resources and read rules.
  typed_init, typed_take and exact_read use the actual Heap proofs. halves,
  agree and Boundary.lean's exclusive check fractional agreement and exclusion.
  move_one and grow use triple_step, take_reply and concrete Step constructors.
  grow constructs a trace for every list length and frame, leaving vacancies
  behind. It does not assume that a move operation works.
* Witness.lean starts from Inv.initial, uses successful births, carves,
  stores an arbitrary small ghost, boxes that box, and moves its outer
  cell as a singleton vector. This demonstrates satisfiable premises.
* Boundary.lean gives the diagonal argument, a small PlaceImpl, generic
  framed exchange and stress_grow for Vec<Box<Box<History>>> elements.
  History contains a predicate on Box Nat and an arbitrary Nat → Nat.
  Spike.related proves observations for two different descriptors and an
  arbitrary relation on their values.
* Cast.lean defines exact byte codecs, verifies a raw read, proves successful
  casts preserve bytes, size, reverse decoding and framed rights, and checks
  regrouping a two-byte pair into two byte elements. The exact byte sequence
  includes provenance. The negative cases cover an invalid bool, a pointer
  interpreted as an integer, uninitialized bytes, width, alignment, and
  irreversible ghost erasure. No general copy of linear resources is allowed.

## How much Corp power survives?

At the semantic level Corp books are still arbitrary relations on the
entire local view and aggregate stake. The original Corp laws, Triple,
step_flow, adequacy and no_fault recheck. interpret merely curries books.
exchange is parametric over any Setting and retains the full semantic
frame. The concrete params instance uses Heap for all tags and records
only tag-zero child grants. The heterogeneous relation example is a client
of this Heap, not a new non-Heap Corp.

Source-level completeness is **open**. In particular a library expecting
to store, case-analyse or quantify over the large aggregate directly as a
small runtime field does not get that operation. An RFC would need to
distinguish a proof-only aggregate from storable typed claim indices,
provide checked rules for generating their meanings, and show that an
independent Corp can implement these without compiler privileges.
A good next acceptance test is a two-replica Corp over unrelated layouts
with its own update law, sharing a program with Heap, including a stored
foreign Share. Prove both directions of its exchange and a counterexample
to one-sided update. Then test a mutable Place with typed writeback.

## Scope of the memory and casting evidence

The upstream Heap gives each cell one block. The spike's runtime field is
one abstract byte (including symbolic pointer bytes). Vec is a snapshot
of an initialized sequence. Growth assumes vacant target cells and models
successive cell transfers. It does not verify allocator behavior, contiguous
layout, overlapping memmove, spare-capacity arithmetic, destructors, zero-size
identity or a native Vec header. The Step rules are exercised with canonical
packed values. The example decoder checks the tag, not that all possible
bytes and children match a canonical descriptor. No adequacy theorem for
source typing, erasure or arbitrary foreign writes follows. The experimental
copy test checks for no child grants only. Other linear resources would
require their own accounting.

For transmute, use one shared raw carrier from the beginning for eligible
types. Codec is a view on initialized representation bytes. It cannot
extract an arbitrary typed Record into raw storage. Exclude permissions,
erased data and implicit drop obligations unless a separate resource
conversion proof is provided. Require valid destination decoding for the
actual bytes, exact provenance, and alignment for references. For mutable
views require all writes to decode back or an explicit close proof. Buffer
regrouping requires the exact byte image and separate length and allocation
checks. Padding, unions with erased active tags, native alignment,
physical writeback and compiler lowering remain unverified. No claim is
made that equal sizes alone justify a cast.

## Provenance

../hetero/Proverb/Machine contains standalone copies from nikhilgarg28/proverb
lean/Proverb/Machine on the default branch. Bytes is unchanged. Charter
is generalized over universes. Values fields, Family stakes and Heap
parameters use Type 1. Place's P is universe-polymorphic. The proof bodies
are unchanged. These copies are for reproduction only. The spike imports
no RFC 0085 branch code and changes no live repository or trusted prelude.
