# 187. Proposed proof-directed reinterpretation (RFC 0187)

> **Status: accepted.** [RFC 0187](../design/rfcs/0187-proof-directed-reinterpretation.md)
> was accepted on 2026-12-31 and lists the shapes that a later change covers.

This chapter adds an explicit route alongside
[chapter 111](111-proposed-fixed-layouts.md). The existing methods, derives,
diagnostics and visibility rules keep their current requirements.

## Values

r[reprchange.image]
For runtime types `A` and `B`, `foundation::mem` supplies the sealed proposition
`reinterprets<A,B>(x: Snap<A>, y: Snap<B>)`. Its introduction requires the
authorities below, well-formed snapshots, equal byte extents, preserved protected
parts and the following implication for **every** storage image `m` of that extent.

```text
decode(A, m, ghost(x)) = some(x)  implies  decode(B, m, ghost(y)) = some(y)
```

All image laws require recursively fitting layouts on the selected target.
For sized operands require `layout_fits` on both types, including every
part and inactive payload. For unsized operands require fitting parts
and a representable live extent at the actual metadata. Realization,
decomposition, transport and uniqueness all carry these guards. A built
runtime operation supplies them from layout checking. A generic proof may
be uniform over fitting instantiations. Such a proof transports source fit to
target fit, including recursively at a composition boundary. Knowing the
relation alone does not establish that its source fits. The empty list assigned to an oversize
value by `bytes.value` supplies no image. Within these bounds every
well-formed source has at least its encoded image. A data byte requires
the exact byte, a pointer fragment the exact provenance and fragment index.
Padding accepts any content, including uninitialized storage. One may forget a
byte into padding. A hole in the source alone establishes no target byte.
The active variant supplies its payload, with padding for inactive storage.
A stored tag is data. An erased choice must be supplied by the witness.

The following new function consumes the source once and returns the specified
target. `y`, the proof and any logical record change erase. It performs no
validation, allocation, byte transformation or call to a destructor. An ordinary
value move may copy storage into a suitably aligned destination.

```proverb
fn reinterpret<A: ?Discard, B: ?Discard>(x: A, y: Snap<B>) -> (z: B)
    needs(@(reinterprets<A, B>(snap!(x), y)))
    gives(@(snap!(z) === y));
```

r[reprchange.parts]
A representation includes an ordered sequence of protected occurrences.
The compiler determines the sequence independently for each type. Concatenate
in field and element order, including zero-size elements. Use only the active
alternative. Preserve the sequence exactly, including type, value, identity,
multiplicity, loan scope and mode. An embedded pointer or reference retains
its full `Loc`, including origin and logical cell (`mem.cell.identity`,
`mem.deeds`). Two slots may have the same address. Only a separately
certified loan projection or owner operation can change the slot mapping.
Protect a field that is a thread or effect marker, including `OneThread`,
even when erased. A class that a record declares for itself, as with
`#[derive(!Send)]`, is no part of its value. A conversion keeps it only when
the type stays the same, and otherwise requires every field to be visible.
An obligation may contribute no holding.
The sum of all contributions must agree with the holdings in the record.
A nominal barrier adds its own duty while accounting for nested holdings once.

Preserve each grant, claim, borrow, destruction obligation and opaque linear
value under its own identity. An opaque parameter can pass unchanged. A
declaration of `!Discard` and every `impl Drop` each seal the whole value,
even with public fields, no bytes, no stake or an empty destructor body.
This operation cannot end such a duty by destructuring. Ordinary explicit
destructuring remains governed by `values.open.owned`. Preserve `Held<T>`
and the enclosing obligation of `types.logical.held` throughout. An empty
protected sequence never confers `Copy` (`types.class.copy`).
Location-sensitive, pinned, interior-mutable, atomic and foreign representations require independent
access rules. Reject changes through such boundaries in their absence.
The usual move, discard, copy, effect, lifetime and permission rules still apply.

A field classified as pure logical data has zero bytes and no protected
occurrence. Its new value may be supplied explicitly, including an arbitrary
logical history or proposition. Every proof field must type-check at its
actual dependencies. Erasure alone never establishes purity. A snapshot of a
permission describes it and cannot supply it.

r[reprchange.authority]
Only compiler-issued layout and protection facts may introduce an elementary
representation proof. Public rules include identity, transitivity, composition
at equal offsets, array repetition, holes, typed leaves, refinement by a
checked proof and the active variant. A representation can be decomposed only
where the corresponding fields are visible and can be constructed or taken
apart legally. Fixed layout supplies offsets, without granting field access.
For an opaque type use identity on the intact leaf or a theorem proved and
exported by the defining module. An exported theorem can authorize exactly the
relation it proves, including its preconditions. Returning a target snapshot
alone conveys no constructor authority. Preserve any existing author opt-in
for the chapter 111 APIs. User code cannot define the decoder, declare a new
protection classification, or add a trusted introduction rule.

Use five local rules for a proof on a region of the original storage.
Each step preserves extent, every admissible image and the ordered
obligations. The two endpoint descriptions must each follow from their
own layout, decoder and typing rules.

1. Preserve an equal snapshot at the same type, even an unknown parameter.
   This law is parametric in the fitting layout and proves no layout fact.
2. Join proofs of adjacent pieces of visible fixed records. Check equal
   offsets and widths, including intervening gaps and trailing padding.
   Equal layout expressions suffice without evaluating their parameters.
   Otherwise two field layouts may be equal by proof, as below.
3. Repeat a proof pointwise at equal count, with fitting element layouts
   and equal strides. Check both count and element layout independently
   of total size. The element layouts may be equal by proof, as below.
   Regrouping still requires its separate count proof.
4. Add, replace or omit a pure field. Require the actual target witness
   and check its type and proofs. Only a duty-free erased field qualifies.
5. Forget initialized plain data into target padding of the same width.
   This step has no inverse.

Two layouts that the checker can compute are compared directly, and
unequal ones are refused whatever the program proves. When a type
parameter leaves either one open, three proofs establish that `T` and `U`
have equal layouts:

```text
layout_size<T>() === layout_size<U>()
layout_align<T>() === layout_align<U>()
layout_fits<T>() ==> layout_fits<U>()
```

An explicit proof may discharge any child premise. Composition uses the
same intermediate type, arguments and snapshot with a fitting layout.
Neither operation grants access to hidden fields.

For the representation premises of `needs`, the standard library's `check`
strategy (`logic.prove.strategy`) dispatches to the corresponding library
lemmas. The checker supplies layout and protected-part facts scoped to the
caller. Any step must produce independently checkable evidence. At the
head `reinterprets`, use the following library strategy. Use an exact fact first, then identity of identical typed
snapshots. Otherwise decompose accessible fixed layouts, following fields
in order and stopping at opaque or protected leaves. Match offsets and
extents, compare protected occurrences, prove fixed tags, ignore target
holes and ask for equality of corresponding data or intact typed leaves.
Use ordinary proof steps for the resulting equalities and refinements.
Descend only into strict sublayouts, using one indexed proof for a repeated
element. Stop at an unknown layout or ambiguous alternative. There is no
search for intermediate types, witnesses, arbitrary theorems or setters.
To use composition or an exported proof, supply it as a fact explicitly.
This adds no general search step to `logic.hole.principle`.

## Places

The unsized exception of `coerce.match` also covers the two type
arguments of the representation relation, shared and mutable view
operations and their logical certificates. Use the same unsized forms
as chapter 111. A consuming call still requires sized operands.
Derive target metadata from the runtime source metadata, target layout
and constants by a proved rule. An erased witness cannot choose the
runtime length. Reject when that computation is unavailable, ambiguous
or not representable. A zero byte extent never determines a count.
A borrowed slice keeps its count of elements under pointwise repetition.
When both elements have a known size other than zero, the byte extent
determines the target count. Otherwise the two elements must hold equally
many parts. Count through arrays and through every transparent field, also
one that the caller can't see, since a count shows nothing of the value. An
array of length zero ends the count. So does a type that isn't known yet,
which must then be the same on both sides. A union with exactly one variant
that has a payload, and a single field in it, counts as that payload.

r[reprchange.borrow]
`view_as<A,B>(&A, Snap<B>) -> &B` requires the same proposition on the borrowed
snapshot and the target witness. The source loan covers the full live range
and permits every target read. Require the actual address to satisfy target
alignment, bounds, provenance, correct metadata and a valid shared access mode.
The source record stays at its original type. The view borrows that place for
at most the input loan. Its yield has `gives(@(snap!(b) === y))` for
result `b` and witness `y` under `fn.accessor.yield`. It grants no additional
ownership. Exclude unstable shared storage unless a separate rule maintains the
view under every allowed change. Before issuing a view, justify all uses
available at its type, including reborrows, lifetime projection and
`with_cell` or `with_raw` where available. Preserve the parent origin,
restore its typed record and do not leak a grant at the alternate type
(`mach.type`, `mem.lend`, `life.rules`). If one such use lacks a valid
translation, reject the view. A by-value unaligned load requires a bounded
initialized copy into suitable storage and the normal right to copy.

r[reprchange.shared]
A shared view records the source identity and its projection for the
whole loan. A reborrow composes projections and retains that identity.
Two views of one location may use different logical witnesses, even for
the same type. Equality of location never suffices to identify those
witnesses. A permission or handle whose agreement law refers to the
stored record requires a proof of agreement with the original record
and the ordinary right to obtain it. Neither follows from the view.
Under `life.project`, a projected `Ref` captures the view model. Copies,
generic returns and escaping loans retain the projection. Issuing
`PointsTo` or `Range` at the original location requires the exact stored
type and snapshot and the original grant. Matching ghost fields alone
is insufficient. Before exposing a shared slice operation prove the
translation for every supported use, including `with_raw` if applicable.
When a legal use of the result type would bypass this rule, refuse issuance.

r[reprchange.write]
`view_mut_as<A,B>(&mut A, Lens<A,B>) -> &mut B` also requires exclusive access.
`Lens` is a logical certificate with a source domain `D`, `get: D → Snap<B>`
and `put: D × Snap<B> → D`. Check membership initially. For every `x` in `D`
require a permitted reinterpretation to `get(x)` with identical representation
masks and protected sequences. Require authority in both directions.
The loan fixes the view's typed metadata and slot partition at entry.
For all well-formed replacement values `y` and `z` admissible at this
same typed place, including the same element count for a slice, require

```text
put(x, get(x))     = x
get(put(x, y))     = y
put(put(x, y), z)  = put(x, z)
```

Foundation offers three forms. `view_mut_from(&mut a, start, write)` takes
`write = put(a, _)` fixed at entry. It asks that `write(start)` is the
owner, that `write` never maps two targets to one owner, that both
alignments are equal, and for images in both directions at every
replacement. `view_mut_with(&mut a, read, write)` takes a getter and
`read(write(y)) === y` in place of `start` and the uniqueness.
`view_mut_as` with `field_lens` is the structural case. For a value whose
proof excludes some numbers no `write` covers them all, so a loan of its
plain integer is refused by every form.

The owner after a write of `y` is `put(x,y)`. This specifies entry and final
snapshots for the accessor. Materialize no callback. Compose nested getters in
loan order and setters in reverse order. A subfield update requires the proved
decomposition into left context, field and right context. Exchange just that
field's obligations and update the original record. These judgments apply
to whole snapshots. Opening the target suspends whole-owner observation.
Track the initialized fields, moves, fixed dependency indices and remaining
duties under the exclusive parent hold (`values.open.dependent`). Recheck
dependencies on close, then apply the setter to the whole result. Require
all child loans ended and every field present before restoration
(`values.open.borrowed`, `values.open.sound` and `fn.accessor.restore`).
Reject issuance of an ordinary mutable view unless the implementation
supports every legal edit of its target, including such open states.
Simultaneous disjoint loans require disjoint byte and protected ranges,
valid loan identities and permission to split. Otherwise
borrow the whole place exclusively. `field_lens<A,B>()` synthesizes this
certificate for a visible transparent single payload, retaining other pure
fields and proving all dependent fields again for every replacement. Failure
to restore the source rejects the lens. General certificates are introduced
by supplying pure logical functions for the domain, getter and setter and
proofs of all the above laws, including access in both directions. These
functions take snapshots only. The law proofs quantify over typed values,
so the certificate grants no rights to manufacture an input.

## Derived operations

r[reprchange.derived]
A checked structural proof of `same_parts` at the required extent supplies
the image and occurrence facts from the same nominal leaf representations.
Retain the ordinary `coerces` and `takes` premises and require `returns` at
reachable extents for a mutable structural view. The existing structural
entry points retain their stronger postconditions.

The library handles `needs` ending in these predicates under `forall`
and implication as in `coerce.match`. Use the exact fact first. Otherwise
try identity, a literal type-ID equality in either direction, element
comparison, visible transparent chains in source-major order, then one
join or cut, then a literal `coerces` fact
in either direction. Retry the later steps on a failed comparison.
A suggested step cannot introduce its own premises. Check its proof
and the result postcondition independently. A mismatch still reports
P0312 at the differing pair.

Use one internal form of the consuming operation with a logical result
predicate `post` on `Snap<B>`. For source snapshot `a`, require

```text
exists |b: Snap<B>| reinterprets<A,B>(a,b) && post(b)
    && (forall |c: Snap<B>| post(c) ==> b === c)
```

The operation guarantees `post(snap!(result))`. The explicit `reinterpret`
above uses `post(b) = (b === y)`. For structural conversion use
`post(b) = same_parts<A,B>(a,b)`. Under `coerces<A,B>()`, the library must
prove that `takes<A,B>(a)` entails existence of such a `b` and derive
uniqueness by `parts_one`. For bytes, prove existence of `reads` from
`valid` and `fits` and use `reads_one` with its layout guard. The library
matches the existence proof only to build another proof
(`logic.prop.match.proof`). No choice operator is required. The operation
consumes its argument once. It cannot compute bytes or metadata from a
proof or synthesize a value based on existence alone.

Two different records are never `coerces` of each other because their
field lists match. At a call of `coerce`, `coerce_ref` or `coerce_mut`
the elaborator instead proposes a library call with two logical maps,
one for each direction, built from the fields in declaration order.
Every field of both records must be visible to the caller. A field of the same
type passes whole. A field of a different type needs its own pair of
maps, through a record, a transparent wrapper or an array of known
length. The call owes both round trips and an image proof in both
directions, for the value at hand or, under an exclusive loan, for every
replacement. Its result is known through the maps: `b.id === a.id` for a
field that passes whole. The checker trusts none of the proposed terms.

Over a borrowed slice the maps apply at every index, and the count stays.
The proposal does not cover an exclusive slice, an array of arrays outside
a slice, or the contents of a `Box` or `Vec`. Those calls are refused with
P0312 at the differing pair. An explicit image proof is still accepted
wherever `reinterpret`, `view_as` or `view_mut_with` applies.

A caller whose contract names `coerces`, `takes` or `same_parts` at the
pair of types keeps the structural rule and its postcondition. A record
declared `!Discard` converts by value only, as the ordinary pattern and
constructor that take its fields out and put them back. This needs every
kept field at its exact type and position.

For bytes, an output witness requires a complete initialized data image and
an empty protected sequence. An input witness must accept the actual data
image and require no protected occurrence. Validity is existence of such a
witness. An API promising a unique result needs uniqueness or a specified,
proved selection function. A runtime test must establish the successful
branch and, if it claims completeness, the converse. Rejection by the test
must preserve the caller's promised resources. No executable decision
procedure follows from an arbitrary proposition. These facts can be proved
by users or derived. The existing byte classes retain their contracts.

r[reprchange.owner]
An allocation change additionally consumes the exclusive owner and all
affected typed permissions. `partition_fits<A,B>(n,c,m,d)` is a logical
predicate of natural counts. Its introduction checks the four following
arithmetic obligations with the existing size and natural-number rules.
Concrete counts reduce directly. For symbolic counts supply the equalities
and bounds as proof facts.

```text
n ≤ c  and  m ≤ d
n * size(A) = m * size(B)
c * size(A) = d * size(B)
```

Require this predicate for the old and new live counts and capacities,
representable counts, and a representation proof for the live prefix. Keep
spare storage unavailable as live data. Preserve allocation identity, allocator
and deallocation contract, including alignment. Retain the original allocation
record when access alignment differs. Keep the positive-stride requirements of
`recast`. For structural operations on zero-sized parts, obtain counts from
typed metadata and retain every logical occurrence. Reissue exactly the
destination permissions once. Any remaining aliases, including shared owners,
preclude this exclusive operation.

## Scope of the exceptions

Read `ops.no-reinterpret` with just the additional operations of this
chapter. For `mem.retype` only the exclusive owner transition changes
the type recorded for a live cell. A borrowed view uses its parent.
The `mach.value` change is to reason over all images admitted by the
decoder and to permit the witnessed logical record change. Target layout
and ordinary whole-value load and store rules remain in force. The new
signatures specify checked Core operations. They grant no permission to
introduce an assumed, bodyless declaration or a user-defined primitive.
