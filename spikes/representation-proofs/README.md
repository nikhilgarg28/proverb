# Can one proof justify structural and bit reinterpretation?

**Yes for the modeled sequential fragment.** A value change needs universal
image inclusion and preservation of protected occurrences. An arbitrary
logical witness can change the erased record. A mutable loan needs a lawful
way to restore the owner after every permitted write. Changing an exclusive
allocation requires its own permission transition. The [Rust audit](audit/README.md)
identifies cases where the missing input lies outside this proposition.

This is a disposable Lean experiment against the machine in PR 914. No
production module imports it. It supplies neither a compiler extension nor
a library implementation.

## Reproduce

From the repository root with Python 3, Git and Lean 4.36.0 on `PATH`, run

```sh
git cat-file -e 5a13be68c76833cbc39d58c9bcb639cf65bd3cf6^{commit} ||
  git fetch origin 5a13be68c76833cbc39d58c9bcb639cf65bd3cf6
python3 spikes/representation-proofs/verify.py --mutants
```

Use `--repo PATH` to read the pinned commit from another local checkout.
[verify.py](verify.py) reads the 22 transitive production modules from Git
and builds them and the 12 experimental modules in a fresh temporary
directory. It checks every local `theorem` and 15 named imported results
using `#print axioms`. The run checked 115 local theorems. Only Lean's
`propext`, `Quot.sound` and `Classical.choice` occurred. There are no new
axioms or admitted proofs. Classical choice constructs specification-level
inverses and witnesses. It makes no executable search or validation claim.

The optional negative controls ask Lean to turn a hole into data, lose a
grant, invent a stored history, and read a different first byte from a padded struct. Each invalid
proof attempt failed with a mismatch. The independent impossibility
theorems below are stronger evidence. The controls alone only check that
those particular proof terms fail.

## M1. Separate the representation from the logical witness

[Transport.lean](Transport.lean) works first over the existing `Values` and
`Setting` interfaces. `ReadsAs` quantifies over every actual image of the
source. `old_iff` identifies the old `GhostCast.Accepts` for a typed source
with this condition plus equal records. `Carries` adds source typing, size
and equal ordered tokens from a fixed `Policy`. Its `target`, `trans`,
`holdings`, `move` and `read` prove the corresponding machine facts. `viaBorrow`
derives a raw read and the target decode from the source place permission,
alignment and relation, leaving the typed record intact. A
`Policy` must explain all holdings. It is a parameter of the machine.

[Histories.lean](Histories.lean) constructs two same-type views of one
concrete location with histories zero and one. The original observation
still has history zero. `noBlanketPromotion` refutes a general rule that
the view describes the cell's stored record. `agrees_iff` characterizes
agreement for a same-type view with a known source observation. Its
conclusion grants no access right.

`Example.strict` changes a natural while preserving a full Heap cell
stake. `noDuplicate` and `noForge` reject two copies of that grant or its
creation. `noLossEvenWithoutStake` shows the failure of comparing aggregate
holdings alone. A zero-stake ticket can disappear from that comparison.

## M2. Construct layouts and their decoder

[Layout.lean](Layout.lean) assigns each snapshot a fixed length mask.
`none` permits any storage, including an uninitialized cell. `some v`
requires the actual `AByte`, including provenance for pointer fragments.
`realized` prevents vacuous inclusion. `split` and `merge` support arbitrary
padded compositions. `Code` proves width, accounting on ghost records and
uniqueness given one image and record. Constructors cover injectively
encoded scalars, pointer fragments, pure data, tokens, pads, products,
arrays, alternatives, physical tags, refinements and nominal protection.

[Decode.lean](Decode.lean) builds `Table.machine` and a partial inverse over
a dependent sum of types. `Table.bridge` proves both directions between
mask inclusion plus equal parts (`Maps`) and `Carries` for this machine.
No per-cast decoder law is assumed. `Table.moves` instantiates the framed
move. The table uses typed records throughout and sets `plain` to `none`.
The separate `fromBytes` theorem bridges actual chapter 111 byte readers
and writers when both sides have no protected parts.

The compiler would have to prove its translation into this algebra. It
must ensure disjoint, injective nominal marks, account for each nested
holding once, preserve all zero-stake duties and prevent opaque values
from being opened without authority. `Code.protect` accepts a marking
function. `sameSealed` requires injectivity. An arbitrary instantiation
does not enforce global freshness or classify a source language destructor.

## M3. Recover the two API families

* [Structural.lean](Structural.lean) takes a `BasisKit` with one code and an
  injective, width-correct representation per nominal base. `run` constructs
  a code for **any** existing `Shape` at a given part count. `determine`,
  `account`, `same`, `sized` and `flatten` handle variable extents, zero
  sentinels and generic regrouping. No `Copy` premise is used.
* [Mutable.lean](Mutable.lean) derives `BasisKit.structural` from `Takes`
  and `ReturnsAt` at reachable extents. [Recovery.lean](Recovery.lean)
  derives `emit`, `parse`, `zeroed`, `viaBytes` and `byteLens`. The last
  needs determined reads, complete output images and every input pattern
  valid at the owner. `twoHistories` refutes unique reconstruction of an
  arbitrary natural. `noRetarget` prevents changing a
  logical cell at the same address. `noThreadEscape`, `noExtend`,
  `noUpgrade`, `noDrop` and `noCopy` are negative results in a nominal
  model. The table conservatively sets `copyable` only when the stored
  list is empty. A move cannot duplicate a lease. A separate source
  `Copy` rule may duplicate a shared `Ref`. Copy equivalence with the
  source language is outside this experiment.
* `Transport.encodingGap` constructs a countermodel to deriving live
  image inclusion from `PartEncoding.Realizes` alone. Even matching
  canonical bytes and ghost records are insufficient. `ofSame` states
  the missing image laws for an abstract machine. `BasisKit.run` supplies
  a concrete compositional construction.
* [Cases.lean](Cases.lean) exercises padded narrowing and forbidden widening,
  output holes, word packing, bounded unaligned copy, a user refinement,
  impossible mutable widening, active union choice and physical tags.
  [Sites.lean](Sites.lean) adds arbitrary-length checked mutable slices,
  validated regrouping, address and capacity counterexamples and a proof
  that one root byte cannot establish a relative target's bounds.

## M4. Account for reads, writes and owners

`Lens` requires equal masks and parts on read, identity on writing back
the current view, readback of any replacement and last-write consistency.
`compose`, `hide`, `edits`, `commute` and `writable` prove closure under
nesting, arbitrary hidden data and finite edit traces. `Transport.replace`
uses the existing typed mutable-place interface. `Example.putGet` uses
the replacement history and preserves a hidden low bit. A constant
history fails `fixedWriteImpossible`.

[Patch.lean](Patch.lean) proves a contiguous subfield edit, framing
untouched storage even when padding differs from its canonical encoding.
`Apart` tracks byte and protected ranges. `physicallyIndependent` proves
commutation of disjoint physical writes. [HeapPatch.lean](HeapPatch.lean)
proves `Table.fieldWrite`. From a full typed root cell, incoming field
holdings and an arbitrary frame, it obtains one raw byte-range write,
the new owner observation, the displaced field holdings and the heap
invariant. `refreshBooks` handles a different admissible padding image.
The raw step uses byte alignment. Issuing a typed view still requires
the target and projection alignment checks.

[Owned.lean](Owned.lean) proves `Table.owned` for one exclusive cell with
unchanged raw storage and equal allocation alignment. `capacity`,
`eachCell` and `changeStride` model a live prefix and spare bytes as one
extent. `originalCells` treats subrange observation with the same ghost
record. PR 914 proves its existing `OwnedCast` operations separately.
These theorems leave generalized multi-cell ghost changes, allocator
contracts, temporarily open fields, typed reborrows, source-to-machine
elaboration, concurrent access and custom loan protocols open. They do not certify a Rust allocator, code generator
or an arbitrary foreign memory provider.

## Measuring migration cost

[The by-value pilot](compile_time.md) records a repeatable regression
on distinct array lengths, including the paired CPU and Core samples,
the isolated cause and the results of reusing successful proposals.
The cache is scoped to a worker and a program. Reusing a suggestion
across local stores requires keys independent of local terms and type
parameters. Core checks every answer in the caller's context.

Run `python3 spikes/representation-proofs/compile_time.py OLD NEW --samples 5`
with two release `proverb` binaries, the first built from the commit pinned
above. Both drivers check the same generated programs with one thread.
The first workload contains 1,000 independent by-value coercions of a
word to a transparent record. The second uses ordinary constructors.
Both use fresh item caches and a warm standard library. The third
rebuilds the embedded host library from scratch and checks an empty
main. Its process and cache are fresh for every sample. The script
alternates order and reports process CPU seconds and median ratios.
The absolute clock times depend on the host.

## Production checks after the experiment

The fixed-input study above stays pinned. The modules on this branch
test the proposed compiler boundary against current Core and the machine.

* [Protection](../../lean/Proverb/CoreSpec/Protection.lean) proves the
  [kernel classifier](../../lean/Proverb/CoreSpec/Kernel.lean) complete
  on record fields after substitution. Unit has no subobjects. Every
  other tuple remains intact, even if all its elements have size zero. A nominal or abstract field remains
  one whole slot. The proof quantifies over an arbitrary ordered list of
  duties inside each slot, including duplicates.
* [ProtectedMove](../../lean/Proverb/CoreSpec/ProtectedMove.lean) compares
  two independently realized records. It derives framed preservation in
  every Corp from equality of the issued sequences. The inputs must justify
  the field translation, its ordinary Copy law and the accounting of the
  original whole record. There is no assumption that the issued subset
  accounts for the record.
* [RecordTranslation](../../lean/Proverb/CoreSpec/RecordTranslation.lean)
  constructs that realization. The physical carrier must be neutral and
  each field obeys the ordinary machine Copy law. Assembly attaches a
  component ghost for every declared field. It has no access to the
  selected positions. `certified_fields` derives the stake total and
  ordered duties for every plan that `record` returns. A skipped leaf
  must pass the ordinary Copy and Plain checks. An intact leaf carries
  a typed seal even in the absence of a stake. A raw pointer may keep
  its own seal during a copy when its underlying value is copyable.
  An additional mark forbids copying it. This is a conditional result.
  Raw and pure fields are constructed without extra duties. It does
  not establish the translation for a new kind of marked type.
* [ImagePieces](../../lean/Proverb/CoreSpec/ImagePieces.lean) proves
  identity, field concatenation, pointwise repetition, insertion and
  removal of a neutral witness, and forgetting data into a gap. The
  proofs retain the starting offset and never normalize an uninitialized
  byte to zero. A uniform proof transports fit forward. A local decoder
  law is required to embed a whole-value proof under a prefix. A decoder
  theorem at offset zero alone does not permit that step.
* [PieceCoerce](../../lean/Proverb/CoreSpec/PieceCoerce.lean) derives
  `Coerces`, `Takes` and `Returns` from two total presentations of the
  same canonical part. It derives the directional image law separately,
  using both presentations' storage proofs. `Whole.history` rules out
  using the first projection of a pair with an arbitrary `Nat` as its
  structural key. The compiler still has to justify each presentation.
  In particular the original flat classifier seals a named wrapper as
  one slot. `Expand.keeps` and `PieceProof.nested` justify opening a
  visible child when the parent records its actual type, value and
  every duty of that child. They retain the original holdings in any
  frame. A separate nominal duty or hidden constructor blocks the step.
  Producing this description from every compiled type and checking
  the correspondence to generated code remain separate obligations.
* [RepresentationImage](../../lean/Proverb/CoreSpec/RepresentationImage.lean)
  checks layout bounds recursively and requires decoding on every source
  image. Its consuming request uses a unique result predicate. The
  [Proverb prototype](Witness.prvb) checks the direct, structural and byte
  proof construction without extracting a value from a proposition.
* [Consuming](../../lean/Proverb/CoreSpec/Consuming.lean) derives a
  request for realized records from the structural parts of chapter 111
  and from an initialized writer paired with a reader. The latter must
  have empty protected sequences on both sides. A reader alone cannot
  identify every admitted source image with its encoding. For a bare
  scalar, `DataView.scalar` uses one typed field at offset zero.
  `transport_parts` extends the original encoding result to arbitrary
  padding with a separate decoder law for each operand. Every typed
  part contributes its own sequence of marks, even at size zero.
  In Foundation, the private byte entry still checks size and validity
  and now also checks the proof that the two class laws imply a unique
  move. These laws are reader completeness for a fitted layout and
  transport from a writer to that reader for this extent. The argument
  is conditional. Retain the private entry while checking how the class
  dictionaries establish those laws. In particular, `sound` goes from
  `reads` to `valid`, and cannot prove the converse.
* [SharedProjection](../../lean/Proverb/CoreSpec/SharedProjection.lean)
  composes projections and proves each read from the original live place,
  its stakes and a frame. The raw read preserves the memory. At a fixed
  address and cell, another authoritative observation has exactly the
  original type and value. A projection with a different logical history
  cannot furnish that observation, even through another reborrow.
* [RecordProjection](../../lean/Proverb/CoreSpec/RecordProjection.lean)
  takes each decoder's own field law. Equal runtime fields and layout
  imply agreement on all images, including noncanonical padding, and
  preservation of the protected list. The source place then supplies
  bounds and alignment for a read of the target. At power-of-two
  alignments the proof allows weakening, including at a nonzero byte
  offset. A single read through the parent can justify two projections
  without equating the witnesses. Only two original observations have
  to agree. The executable `projectFields` also permits forgetting
  an ordinary data field in target padding. `project_reads` proves
  the one-way implication for every byte fill. An empty array still
  participates in the ordered protected sequence.
* [LoanCount](../../lean/Proverb/CoreSpec/LoanCount.lean) derives the
  result length from the ordered parts of a checked slice loan. A join
  multiplies by an integral ratio and a cut divides without remainder.
  Both conclusions use the positive count per element even for empty
  arrays and zero-sized values. The interpreter uses natural numbers.
  Erasure cancels matching factors before multiplication, so large
  intermediate products need not fit in a machine word. Neither
  calculation decides whether the caller may construct a view.
* [WriteProjection](../../lean/Proverb/CoreSpec/WriteProjection.lean)
  composes lenses and proves that a completed replacement of a whole
  record lowers to a raw read and write. The owner receives the new
  holdings and the borrower receives the displaced holdings. The proof
  requires every legal target replacement to be in the lens domain and
  both encoders to write the same bytes. It derives stake equality even
  when the source and target carry different ghosts. Closing after
  several replacements keeps the result of the last one.
  `recordLens` derives both directions of transport and the encoding
  equation from the individual field codecs, equal layout and ordered
  fields, and the three user equations on the getter and setter.
* [ReleaseGuard](../../lean/Proverb/CoreSpec/ReleaseGuard.lean) proves
  that the existing executable release checker excludes live children
  and checks the initialized components of a yield. An open tuple of
  components can pass that test with a parent obligation still outstanding.
  Restoring a single record requires the reassembled, typed whole value.
  Both implementations check that a single loan has a whole value.
  Only separate yields may use a list of components. The theorem
  `restore_single` assumes the usual typing invariant for whole values.
  `released_snapshot` extracts the exact value supplied to the
  final contract from a successful run of `releases`. It also proves
  that child loans are gone and all owner writes succeeded. A mutation
  substituting the entry variable for the final value must fail.
  General setters must still preserve the typing invariant.
* [FieldLens](../../lean/Proverb/CoreSpec/FieldLens.lean) characterizes
  a one-field wrapper's restoration obligation. A setter uses the
  replacement's dependent proof. It preserves the exact typed parts
  and the set of accepted images in both directions.
* [OwnerPartition](../../lean/Proverb/CoreSpec/OwnerPartition.lean)
  proves preservation of live cells, empty cells, unrelated records,
  holdings and storage. The proof for structural owners uses the actual
  bytes of a field even when its representation allows several paddings.
  It keeps logical indices when a cell occupies zero bytes. The
  per-slot proof permits holes between live cells and identifies
  the unique result at each initialized index. The byte
  recast uses a positive stride and an exclusive carve of both grids.
* [ByteCertificate](../../lean/Proverb/CoreSpec/ByteCertificate.lean)
  relates a successful machine decoder to a witness and proves transport
  from a common data image with empty protected sequences. A one-way
  soundness proof for a validator is insufficient. `request_common`
  applies the result selector to the exact source and destination
  readings. `checked_reading` discharges its conditional version from
  the borrowed extent and the exact input that was tested. This covers
  the reading obligation for a whole aligned middle once the cuts have
  been justified. It cannot certify the cuts or the address. For an exclusive
  byte view, `byte_replacement` uses the owner's total reader to find
  a unique restoration for each replacement. The owner's writer law
  gives identical stored bytes, hence a read through the view recovers
  that replacement. The theorem requires the complete representation
  of each endpoint. It supplies no permission to write.
* [MoveForwarder](../../lean/Proverb/CoreSpec/MoveForwarder.lean)
  checks the complete runtime shape of a library wrapper with two type
  parameters, a moved argument and one returned temporary. The call must
  forward both type parameters in order to a checked consuming primitive.
  The theorem identifies the inner primitive. Erasure can reuse its lowering
  for a concrete call when the wrapper, body and primitive all belong to
  the same immutable prefix. There is no inference from the method name
  or its signature alone. This test says nothing about proof validity.
  The original checks on both calls must have succeeded already.

From the checkout root, with the repository toolchains installed, run

```sh
python3 spikes/representation-proofs/verify_production.py --mutants
(cd compiler && cargo test -p proverb-core --lib chapter13::protection)
proverb check spikes/representation-proofs/Witness.prvb --offline --threads 1
proverb check spikes/representation-proofs/Headers.prvb --offline --threads 1
```

The production check audits each public theorem and tries 33 changes
in temporary files. The local-rule controls break round trips, the
intermediate fit guard, field widths, occurrence equality, rebasing,
the data/padding distinction and the treatment of pointer duties.
Two further changes ignore the field offset and allow forgetting
protected fields. Others drop the capacity equality, discard a replacement,
change a length ratio, reject a legal erased argument, drop the mandatory
seal, shift a ghost to the next field, permit copying a loan,
omit opaque objects from field correspondence, remove the incoming
holding, make the first write win, bind the wrong final value, allow a
component list to stand in for a whole record, weaken the source writer
to a reader, substitute a different byte list for the checked input or
permit a move wrapper to return a different local. A proof of composition
alone did not catch the first-write-wins change. The theorem about the
owner on close after a list of writes does.

The generator uses seed 187 and the same 64-bit recurrence and cases in
Lean and Rust. Each checks 1,024 accepted lists against the expected
indices and 1,024 refusals after insertion of an unsupported type. Lean
also exercises oversized elements inside zero-length arrays and inactive
variants on 32-bit and 64-bit targets. Replacing the direct `repr(y)`
premise with `y === y`, or substituting a reflexivity proof for the byte
layout bound, must fail with P0312.

[Headers.prvb](Headers.prvb) checks the two padded records using the
compiler's actual sizes, alignments and field offsets. The image lemma
quantifies over arbitrary typed read predicates on a common image. It
proves existence, uniqueness and transport of both fields without reading
the gap. Reordering the target fields breaks the placement proof. Setting
the target ID to zero breaks the witness proof. Both fail with P0312.
The compiler still has to issue the correspondence between those projected
reads and the record decoder. The file makes no cast or loan.

The production proof covers declarations returned by `fieldsOf` after
substitution with their ordinary field values and a neutral physical
carrier. It treats unsupported nested types as indivisible or rejects
them. There is no decomposition of an enum, a union, a foreign object
or a nominal owner. Its claims are about Core and the machine. They
depend on faithful Rust lowering, per-record decoder laws and the
original place protocol. The theorems give no authority to open foreign
memory or other protected protocols. A general escaping lens still needs
a proof for temporarily uninitialized fields and nested loans. The owned
transition requires the entire exclusive carve and the original receipt.

## Local proofs and reversible conversions

The revised [draft](../../design/rfcs/0187-proof-directed-reinterpretation.md)
separates two obligations. The [image rules](../../lean/Proverb/CoreSpec/ImagePieces.lean)
prove that a particular target can inhabit the same storage. The
[structural laws](../../lean/Proverb/CoreSpec/PieceCoerce.lean) require
a unique value on **both** sides. The following clients of the release
compiler on this branch return 42 without any trusted declaration.

* [FieldProofs](FieldProofs.prvb) supplies a theorem about a nested
  field and chooses a history of 99. The caller still knows that
  history after projecting the owner. The slice operation returns
  one element.
* [SliceView](SliceView.prvb) projects the whole slice, including the
  empty case. Foundation's `map_slice` constructs the logical result.
  `slice_image` applies the supplied image proof to every in-bounds
  index. `view_as` borrows the original storage. The count is preserved
  and the history remains on the owner. A constant projection can
  construct a list of the right length but cannot justify the view.
* [CanonicalParts](CanonicalParts.prvb) uses the snapshot of
  `Local<T>` as a common key. The source has the identity presentation.
  The destination projects an `Id` and rebuilds it. Foundation's
  `select_key` proves that each key has exactly one result from the two
  round trips. Both moves use `coerce_with`. The proof works for an arbitrary prefix `T`. To move
  either way the caller also proves the field image. A bijection on its
  own says nothing about offsets or the preservation of obligations.

Run the following with a release driver on this branch.

```sh
for example in FieldProofs CanonicalParts SliceView
do
    file="spikes/representation-proofs/$example.prvb"
    proverb check "$file" --offline || exit 1
    for backend in c cranelift llvm
    do
        for profile in dev release
        do
            code=0
            proverb run "$file" --offline --backend "$backend" --profile "$profile" || code=$?
            test "$code" = 42 || exit 1
        done
    done
done
```

The driver tests check that losing a logical history prevents both
`coerce_with` and `coerce_ref_with`. A layout proof cannot supply the
missing round trip. A slice view also needs the element proof and cannot
regroup empty elements even when all offsets are zero.
A driver test replaces just the child evidence in an otherwise valid
export. Replaying the original succeeds and replaying the edit fails
with `core.check.call`.

These clients supply the typed projections by hand. The compiler still
uses its own structural matcher and generates conditions for `coerce`.
The [issue](../../issues/proof-directed-reinterpretation.md) records the
remaining differences and the [measurements](compile_time.md) compare
the implementations.
