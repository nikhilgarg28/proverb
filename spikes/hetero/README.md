# Can a library-defined Corp coexist with Heap without Val, Plain or Store?

Yes for the tested protocol and for the generic semantic rules below. A
translation of every Proverb Corp into small source claims remains open.
This is a standalone Lean research spike. Run `./check.sh` with Lean 4.36.0
on PATH. No external libraries are required. Run both sibling check scripts to reproduce the experiments.

## What changed since typed-storage

The seven files in Proverb/Machine are unchanged from the first spike.
They are universe-adjusted copies of the sequential machine model from
nikhilgarg28/proverb. No trusted kernel extension, new machine operation
or Corp-specific case in those files was needed. Registry.link in
Bridge.lean takes any family of semantic stake types and their Charters,
a lawful Corp at each nonzero tag, and a function from a small claim type
to holdings across that family. The caller chooses the small claim language.
This instance uses Ticket. A different finite family could use a sum.

The large Record still exists in the semantics. It stores arbitrary small
typed snapshots and lists of direct child cells and claims. The first list
is interpreted at tag 0 and the second by the supplied claim interpretation.
The machine-derived gst_copy obligation requires both lists to be empty
for copyability. The spike models linearity only through those lists.
A snapshot is data. Its authority comes from the invariant and holdings,
never from being able to construct the snapshot.

## The protocol

Heap is tag 0. Tag 1 is Twin. The unused successor tags get separate
instances of Twin. A small Ticket has two block numbers and a bit.
One cell stores Bool as 0 or 1, the other UInt8 as 170 or 85 respectively.

Ledger.lean defines a separate Charter, stake type, books and all Corp
obligations. Its stake partitions the physical claims into editing and
sealed parts. A proof of Matched restricts the sealed part to compositions
of whole pairs with matching codes. Books delegates physical checking to
hbooks on the sum. This is a protocol built on reusable physical cell
accounting. The matching constraint resides in the construction of sealed
stakes. There is no global requirement that all cells match at every step.

Twin.openClose proves both exchanges in arbitrary frames. Twin.update
opens, writes twice through actual PlaceMutImpl instances, and closes.
Between writes the client owns editing claims. Twin.reject_partial rules
out a closed claim for either Boolean at those addresses even with a
different frame if the code is wrong. The client may abandon or retain
editing rights. The model does not guarantee eventual repair, crash
atomicity or isolation from concurrent observers.

## Where to look

| File | Evidence |
| --- | --- |
| Bridge.lean | Parameterized semantic records and the link function |
| Ledger.lean | Two encodings, matched ledger, Charter, Corp and setting |
| Places.lean | Physical initialization and mutable replacement at tag 1, adapted from HeapOps |
| Protocol.lean | Framed opening and closing, both reads, rejected mismatch, update |
| Containers.lean | Heap transfers, arbitrary-length grow and framed allocation |
| Live.lean | Fresh births at tag 1, independent cells, acquisition and recovery of the ticket |
| EndToEnd.lean | Twin.run and Twin.migrateTickets |
| Surface.lean | The small-state obstruction and reverse ownership test |
| Checks.lean | No duplication, no copy, actual storage of a vector header |
| TypedWrite.lean | Generic typed alternative and verified specialization |

Twin.run constructs witnesses from Inv.initial for both initial bits.
It allocates the two replicas, boxes their combined authority in Heap,
stores that box as an element, moves it to a new cell, pops and unboxes
it, then flips the bit. Its conclusion includes the actual move and take
steps, both replacements, rejection of any matched ticket in the middle,
the final invariant and both observations. Allocation uses the successful
birth branch. The theorem is an existence result and assumes no starting
client resources. The construction proves the intermediate invariants
rather than exporting a single machine Run for the entire lifecycle.

Twin.boxedVec separately stores and extracts a Box<Vec<Box<Ticket>>> header.
Twin.migrateTickets proves the migration loop for arbitrary initialized
lists with vacant targets and an arbitrary frame. The loop uses one block
per element, not a contiguous allocator or optimized byte copy.

Twin.reverse starts at empty memory too. A Twin editing cell holds a Heap
Box<A>. Replacement deposits a different live box, recovers the old box's
grant, then reads the old content through it. A is any small Lean type,
including predicates over Box snapshots. This proves the opposite direction
of ownership transfer. The matched pair itself contains only the Bool and
its code. The reverse test uses a separate editing cell.

## A limit and a repair

The inherited PlaceMutImpl.set_value is quantified over every semantic
value, even one with an unrelated tag. For inhabited small state P,
set s would encode every predicate on P into P. Reading it back proves
injectivity, contradicting diagonalization. Twin.impossibleSmallMut proves
this for the experimental setting. The first version used a large internal
state, which remains fine inside the semantic model.

Small.Mut changes the replacement argument to a typed A and keeps state P
small. Small.via proves existence of replacement, recovery of the exact
old value, invariant preservation with its holdings returned and readback
of the new value. It is generic over the machine setting, Corp, frame,
type and location. Small.restrict lifts any existing semantic place whose
chosen small representation is closed under the selected typed writes.
Twin.typedReadback applies it to the second Corp. The closure condition is
a real proof obligation. No surjection onto all possible semantic states
is assumed. The typed interface preserves the other Corps' stakes in the
place across writes. It does not model general source-level frame syntax.

## What remains to decide

Keep the semantic books unrestricted. Let a library expose indexed small
claims whose meanings are proof-only. Check typed mutations on that
representation. Test compiler-generated descriptors and compositional
linking before dropping RFC 0085. The descriptors and interpretations here
are supplied in Lean. There is no proof of descriptor generation,
independent compilation, generic existential claim packaging, or source
expressibility of every semantic stake. In particular, a library cannot
assume the entire large aggregate is freely storable as a small field.
The concrete setting uses a closed family with one custom ticket language.

The example decoder checks type tags and reuses the semantic record.
It does not validate arbitrary bytes against a canonical descriptor.
Only the intended typed operations and linked claims were tested.
The machine uses one symbolic byte per slot. Native layout, erasure,
destruction, zero-sized arrays and raw casts are outside this follow-up.
The previous spike's codec experiments are separate.

## Reproducibility

The script builds modules in a temporary directory, promotes warnings in
the experimental files to errors and reports selected axiom dependencies.
Upstream machine warnings are suppressed on success. Five negative controls
alter two encoding/copy assertions, the mismatch premise, the ticket's
resource list and the opening proof's expected code. Each altered proof
must fail near its named theorem. No sorry or new axioms were used.
