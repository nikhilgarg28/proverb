# 75. Partial initialization

These rules refine chapters 2, 3, 6, 7, 9 and 13. Parameters for stored values admit
linear types. All arguments and results are whole values of their declared types.

## Inline values (RFC 0075)

r[partial.slot]
The standard library declares `union Slot<T: ?Discard> { Empty, Full(T) }`.
The variant is logical. `write(x)` requires Empty and leaves Full(x).
`get` and `get_mut` require Full and lend its payload, retaining Full with
the final payload on restoration. `take` requires Full and transfers the
payload out, leaving Empty. A shared access cannot change the variant.
A slot has its payload's size, alignment and payload offset zero. Empty
requires no store. No operation may read uninitialized payload bytes as
a T, including when passing, returning or moving a slot.

r[partial.finish]
`A: FinishesTo<B>` is decided structurally with both types given. A source
implementation of this class is forbidden. The cases in priority order are

1. Identical types. Full always holds and both conversions are the identity.
2. The standard Slot<B> to B. Full selects Full(b), finishing projects b
   and opening constructs Full(b). This step removes exactly one layer.
3. Tuples of equal arity and arrays of equal length with corresponding
   components in the relation.
4. A designated companion to its declaring product. Its designation must
   come from the product's defining scope. The checker verifies the pair,
   field names, order, visibility, types recursively and identical layout.
   Neither declaration may have dependent, permission or proof fields,
   user destruction or an independent linear obligation. Linear children
   retain their own obligations. Designation cannot expose a private
   constructor. A use that would observe or construct inaccessible fields
   requires the original field visibility, including zero-sized and empty
   fields. Snapshot projection, conversion lemmas and diagnostics obey it.
   An unrelated structural lookalike fails.

For products and arrays fullness is pointwise, including vacuous fullness
at length zero. Both conversions recurse in order. This defines the exact
logical functions fin and opened. `finish` consumes a full A to yield B
with snapshot fin(a). `open` consumes B to yield A with snapshot opened(b).
Both round trips are identities on their domains. The source order is A, B for
finish, open, finish_cell and open_cell. Fix both types as required by
fn.contract.determined before selecting permissions. No conversion through
transitive closure or by byte size alone is admitted. No user-supplied
predicate, macro output or type name is evidence for this judgment.

All cases preserve storage, alignment, active payloads, order, ownership
and permission identities. Erasure must establish representation equality
for each use, including dictionary calls, before erasing the conversion.
The conversion itself executes no operation. Normal argument and result
placement rules still apply. A full A may lend B in the same mode,
including elementwise full slices. Exclusive restoration records opened
of the final B in A and preserves the original slot identities. A mutable
borrow of B cannot be weakened into a borrow of A that permits holes.

r[partial.partible]
`Partial<T>` is the associated type `<T as Partible>::Partial`. The bound
`type Partial: ?Discard + FinishesTo<Self>` must be checked at each
implementation. `T::uninit()` constructs a whole, empty companion.
The compiler selects Slot<T> for an opaque leaf after checking the declaration
for a designated companion. This closed default creates no blanket
implementation and participates in no specialization. Tuples and arrays
distribute
over their children. `#[derive(Partible)]` designates and generates a
product companion at its declaration, preserving field visibility.
Structural derivation is rejected outside the product case. Generic uses
rely on checked evidence. No implementation can supply its own fin,
opened, full or empty. Sequential Filling stores an array of slots and
a length, with a full prefix and empty suffix. A consuming array map
opens the source as slots and takes and writes in index order, exactly
once per element, preserving the step's contract and observable effects.

r[partial.empty]
A slot is empty exactly in Empty. A composite built from child conversions
is empty when every child is empty. An identity component can be treated
as empty only if ending it requires no destruction, permission transfer or
linear consumption. Independent linear obligations must still be discharged
even at zero size. This is a narrow exception to values.drop.union,
ops.union, core.ctx.drop and core.check.end. It permits an explicit or
implicit end of a known empty conditional payload. It never removes an
independently declared linear obligation or changes the rules for reads. The
checker may end or overwrite a proved empty
representation, including an array proved empty throughout, only when
these conditions hold. Constructing an array of empty slots constructs
each independently without copying a non-Copy value. Empty and full need
not be complements. Unknown tags allow disposal only for a plain union
whose every payload is plain and which has no separate obligations. A slot
with a nonplain payload cannot
supply unconditional Discard evidence, including through dictionaries
and aggregates. Ending it requires a known tag and the corresponding
cleanup or explicit consumption.

## Heap storage (RFC 0076)

r[partial.storage]
In place of the primitive init, take and initialized accessors of
mem.trusted, use the storage accessors below. A single heap charter
maps logical cell identities to location, fraction and typed slot state.
Combination requires the same location and stored state, with fraction
sum at most one. Frac::half() denotes one half. Only exclusive authority can
change the stored state.
The internal linear Storage<T>(id,a,f) has state Snap<Slot<T>> over the
heap deed of that cell. StorageRange has a list of these states in slot
order with the exact range length. Both include origin and logical slot
identities. Uninit and UninitRange wrap exclusive storage with all tags
Empty. PointsTo and Range wrap storage with all tags Full and the matching
payload snapshots. They retain the public names and indices in chapter 9.
The public snapshot of a stateful record includes its state. Agreement
at a common identity follows from the heap charter, including agreement
of tag and payload between read fractions. Equal addresses do not suffice.

Trusted storage_ref and storage_slice lend the corresponding slots through
any positive fraction. storage_mut and storage_slice_mut require exclusive
storage and restore its exact final snapshot. The initialized accessors
derive by projection and restore Full including the final payload.
init and take derive by write and take on a slot. Only the stored value
holds its resources. The storage record describes them. Abandon returns
the holdings of a Full cell and leaves Empty. UninitCells remains a
set-indexed stake of empty cells. Absorbing and recovering a range preserves
the exact identities and empty states. Retyping empty storage, move_range,
allocator blocks, freshness, coverage and deallocation follow chapter 9.

r[partial.cell]
As the only exception to the initialized retyping ban in mem.retype, the
checked structural rule for finish_cell consumes a full PointsTo<A> at
fraction one, with A finishing
to B, and yields PointsTo<B> of the same id and location with snapshot
fin(a). open_cell is its inverse using opened. No outstanding fraction or
loan may survive the change. These permission steps are erased. Range
conversions follow pointwise. An empty slot containing no T and a full
slot containing an empty partial T are distinct states.

## Vector spare capacity (RFC 0077)

r[partial.reserve]
Following RFC 0003, Vec<a,T> is the allocator-taking VecIn of chapter 9.
reserve_spare consumes Vec<a,T>, preserving its block, address, initialized
prefix, length and capacity. Reserve owns the exclusive StorageRange of
the remaining slots. slots lends those as a mutable slice with exact
initial and final states. commit(n) consumes Reserve and returns the vector.
It requires n within spare capacity, a full prefix of length n and an
empty suffix. The new prefix appends exactly those n payloads and length
increases by n. An empty suffix proof may instead follow from vacating
plain discardable payloads without holdings. No resource is silently
lost. A reservation with cleanup or linear obligations is linear.
A reservation for Vec<a,T> carries a linear allocator block even for plain
elements and requires explicit commit or deallocation with the matching
allocator. Only an owner with an actual means to end the allocation may
implement Drop for plain payloads. The public spare_len observer gives
capacity minus length on the vector snapshot. The slots accessor yields
exactly this many slots and restores the ordered list of final states. A
moved-out mutable caller must always be
restored, even when cleanup would otherwise be possible. A zero-sized
element still occupies a distinct logical slot.
