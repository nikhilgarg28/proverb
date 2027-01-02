# Who may prove a change of representation?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0187, accepted 2026-12-31
- **Blocks:** a user proof route for representation changes and a shared justification for the RFC 0111 APIs
- **Rules:** `reprchange.image`, `reprchange.parts`, `reprchange.authority`, `reprchange.borrow`, `reprchange.shared`, `reprchange.write`, `reprchange.derived`, `reprchange.owner`

## Question

Should the author of two padded headers be able to prove their conversion
without deriving either byte class? [RFC 0187](../design/rfcs/0187-proof-directed-reinterpretation.md)
recommends option 2.

1. Keep RFC 0111 alone. Byte derives and structural coercion remain the only
   routes. This has the smallest implementation but excludes the two headers.
2. Add an explicit target snapshot and a checked proof. Keep `coerce`,
   `transmute`, derives and their contracts. Give the two families a common
   semantic proof. Move matching and its automatic proofs into the library.
   Keep access, loans and exclusive allocation changes as distinct machine operations. Validate the compiler's translation for each
   supported constructor before exposing it. Block unsupported constructors.
3. Also remove the existing classes and automatic APIs. That costs source
   compatibility and requires another decision about inference and diagnostics.
4. Add just a compiler rule for same-layout padded records. This addresses
   the shared-slice example but leaves matching and logical witnesses open.

Option 2 changes the exclusivity of
[the derive decision](../design/decisions/transmute-needs-a-derive.md).
It keeps author control through construction rights and exported theorems.
It preserves the [separate conveniences](../design/decisions/coerce-apart-from-transmute.md)
and [one checked transmute](../design/decisions/one-transmute-that-always-needs-the-proof.md).
The additional explicit operation always requires proof.

The decision covers the eight proposed rules together, including the
restriction to lawful mutable projections. It would authorize a subsequent
model-first build, subject to the RFC's verification gates. It would leave
changes to current syntax, shared ownership, pinning, lifetime recovery,
atomic protocols, arbitrary wide pointers and ABI promises for separate
decisions. A smaller first release may expose moves and shared reads alone
until the checked mutable and allocation paths are ready.

## Log

### 2026-12-29, Lean experiment and source audit

The design study recovered the two proof families over a common model.
It also found why equality of canonical encodings is insufficient and why a
mutable loan needs a restoration law. The independent Rust audit found
several operations whose key premise lies outside representation. The RFC
remains a draft for review. No decision has been recorded.


### 2026-12-29, direction after review

The [review](https://github.com/nikhilgarg28/proverb/pull/994#pullrequestreview-6544767438)
suggested option 4. Nikhil's [follow-up](https://github.com/nikhilgarg28/proverb/pull/994#issuecomment-8192459417)
prefers the library approach. Nikhil asked to use the existing build as
the base of #994 and to evaluate the gates before the full migration.
The two gates are compile time on identical inputs and production evidence
for protected parts. The common proof does not promote a shared view to
an authoritative observation.

### 2026-12-29, build probes on #994

Nikhil requested landing the combined work through #994, leaving
#914 unmerged. Its last implementation commit remains the control for
the measurements. This does not record an RFC decision.

* [The Core model](../lean/Proverb/CoreSpec/RepresentationImage.lean)
  derives preservation for a by-value request on two realized records.
  Unknown leaves pass intact or block the plan. Constructor authority,
  legal operations on a borrowed place and the translation from a real
  field to the machine remain separate obligations.
* [The witness prototype](../spikes/representation-proofs/Witness.prvb)
  discharges the result selection for an explicit target, structural
  parts and bytes. Keep the witness inside a proposition. The compiler
  has no implementation of choice and this approach needs no new axiom.
* [The header example](../spikes/representation-proofs/Headers.prvb)
  proves the concrete placement, unique target and field projections.
  A checked bridge to the decoder is still required.
* The by-value pilot moves the method body and dispatch priority to
  Foundation. The compiler still forms candidates and obligations,
  including visibility and the equations after a call. It still has the
  original consuming operation. Measuring the pilot cannot by itself
  establish the cost of replacing all of that machinery with lemmas.

### 2026-12-29, complete candidate selection

The second pilot replaces the seven-flag selector with a checked recursive
[Foundation definition](../foundation/mem/mod.prvb). Core quotes exactly
the accessible field, array and slice spines, using local keys for type
and length equality and supplying in-scope evidence. Foundation chooses
a complete route, with the common-wrapper cutoff, regrouping in either
direction and fallback to the caller's fact. It supplies no authority.
[Replay](../compiler/crates/core/src/chapter13/coerce/route.rs) checks
every suggestion, including access at each field. This pilot also checks
the resulting route against the original comparison as an independent
control. Erasure, construction of goals, the exact-fact shortcut and
postconditions are still the original compiler's responsibility. The
new strategy runs on structural obligations shared by several methods.
Only the by-value method body moved.

The [stored library test](../compiler/crates/sysroot/tests/coerce_policy.rs)
compares all 23 by 23 input pairs under three environments, including
symbolic arrays, overflow, private fields, joins and cuts. An independent
temporary library returning identity unconditionally was rejected on a
different pair by replay. Re-run the cost comparison before removing the
control or migrating another operation.

### 2026-12-29, hold the wider migration

The [release comparison](../spikes/representation-proofs/compile_time.md)
found a repeatable cost in the by-value pilot. A thousand calls converting
arrays of distinct lengths cost 435 ms on #914 and 1,273 ms on the pilot.
The ratio repeated at 2.91 times. Repeating one scalar conversion hid a
34% increase in the Core check behind nearly unchanged end-to-end time.

The requested performance review now blocks expansion. The recommendation
is to keep the budget, test sharing the strategy's work across flat arrays
and address the scalar overhead within this pilot. A test-only reduction
in the supplied length information isolated the cost. Applying it to
nested arrays indiscriminately lost an existing proof path. Neither the
optimization nor any exemption is part of the build. The separate
protected-parts gate remains open.

### 2026-12-29, field accounting for the admitted record fragment

Nikhil kept the 5% budget and requested both gates before expansion.
[RecordTranslation](../lean/Proverb/CoreSpec/RecordTranslation.lean)
now builds the machine record from every field of the substituted
declaration. The constructor does not consult the selected positions.
It uses the ordinary Copy law at each leaf and a neutral physical carrier.
The proof of `certified_fields` supplies the actual list from Core's
`fieldsOf` and accounts for the whole holding and ordered marks without
assuming an equation for the record total.

This covers only the fragment that `record` opens. A whole opaque slot
preserves its type, payload, any nested holdings and any loan, thread,
destruction or external duties. A tuple, array or enum in such a slot is
kept intact, including the active payload. At the root, reject unsupported
constructors, inaccessible and unfixed records, foreign declarations,
destructors, linear or phantom types. Every omitted field must also pass
Core's ordinary Copy and Plain tests. A place-specific operation still
needs its own protocol. No declaration of an admissible decoder, raw
memory access or new thread operation follows from this theorem.

### 2026-12-29, reusing successful library suggestions

Only the suggestion can cross calls. All evidence and the verdict come
from the caller. The first fix removed the repeatable cost of varying
lengths for elementwise conversions, while preserving the group's inner
stride and every numeric count used to rule out an impossible regroup.
The [release measurements](../spikes/representation-proofs/compile_time.md)
also show noisy results on fixed lengths and cold std. Repeat with
other jobs paused before deciding whether to expand.

Each body in the parallel checker has a local store. A regression found
362 extra terms in a sibling store on the first fix. The second fix
reuses keys independent of terms and type parameters across bodies
within a worker. Both sibling stores then added zero terms. The test
still checks each result against the original comparison.

### 2026-12-29, release and protected-part gates

Nikhil retained the 5% budget. The [repeat on 8908b9c9](../spikes/representation-proofs/compile_time.md)
covers one and two workers. Forwarding a checked move during erasure
removed the repeated specialization. Varied lengths now take 5.56%
less CPU with one worker and 6.68% less with two. The largest Core
increase was 4.93%. Cold std stayed within budget as well. The stage
profile includes small increases in generic growth and backend preparation.
Keep those visible when repeating the measurements after migration.

Continue with consuming proofs for the admitted fragment. The gate on
protected parts covers the records described above. Each additional
decomposition still needs its own justification. The result gives no
authority to open a protected value or to change a live place.

### 2026-12-29, shared witnesses, mutable fields and owned runs

After the two pilot gates the explicit move and the structural move
began using the same checked selector. The shared projection works
the same way. A regression test on an ordinary function taking a slice
caught a broader use of the byte bound. Enforce the source, destination,
accessor mode and input snapshot together. Check the bound outside all
quantifiers.

The structural field certificate requires a proof for every replacement.
A byte can replace the field of a wrapper with an upper bound of 255.
A bound of 100 fails at the call even when the original byte is small.
The implementation enters the existing exclusive structural loan and
keeps its open-place and release checks. General user-defined setters
remain outside this implementation.

The two owned paths pass explicit extent proofs to the existing exclusive
heap operations. The first keeps all cell counts, even at zero stride.
The second uses a positive target stride and proves two independent
equalities. The spare suffix stays unavailable for reads. The machine
theorems still require an exclusive carve and an admissible read of the
live prefix. The arithmetic cannot establish either of those facts.

The library now proposes the structural route and the pair to show on
failure. The Rust version of the old search lives in the differential
test. Rust still replays the selected steps and builds side conditions
and strengthened result types. Replacing those rewrites with checked
proofs of both premises and results remains work for this draft.
For byte moves, the reader's uniqueness and meaning and the writer's
encoding law can be applied in Foundation. A derived validator still
needs a proof from success to a witness. Its present soundness theorem
goes the other way. No new trusted declaration fills that gap.

### 2026-12-29, integration with main

A merge preview of the combined branch with main at `d136334a` reported
136 paths in conflict. Of those, 61 are exported Chapter 13 examples
and 39 are typed snapshots. Reconcile the compiler and model before
regenerating or comparing these fixtures. Keep the approved
expectations from the RFC 0111 build. Nikhil plans to rebase or
squash before landing through #994 and keep #914 unmerged.

Main has added thread and atomic operations since the control commit.
On the integrated tree, recheck the type keys with interned names,
the `?Send` bounds of the layout functions, and the new access rules
on claims. Test `Current<t>`, `Atomic<T>`, `Arc<T>` and `Weak<T>` at their
actual declarations. A private field, a phantom duty, a thread restriction
or a nominal ownership protocol must stay intact or block a route. Check
the order markers in Core and the machine together. The tests of a
nominal barrier on this branch cannot certify a later implementation of
those types. Repeat the CPU comparison and the CI instruction gate on
the integrated tree.

### 2026-12-30, checking supplied proofs

A quantified proof of `takes<A, A>` used to fail when supplied explicitly.
Replay simplified the requirement to a quantified truth and checked the
argument against that different type. Keep the declared type for `takes`
and `returns`, including all outer binders. Replay can offer a local
implication from the side conditions. A supplied proof can ignore that
implication. A filled hole uses an ordinary application that Core checks
again. Only a sealed declaration of the expected arity and the exact
type arguments can receive this introduction.

For two image proofs, transitivity needs one and the same middle endpoint.
Compare all eight arguments of its type as well as the snapshot. The rule
from `Transport.trans` takes the conjunction of both facts as a premise.
It requires no access to the fields of the middle type. A generic caller
can use the two proofs for a single move without constructing a runtime
intermediate. Both the positive and negative programs are in
[the driver tests](../compiler/crates/driver/tests/coerce.rs).

The single-loan release rule now requires the entire record. A list of
whole fields can still represent separate yields. It cannot establish
that one dependent record has been reassembled. The executable Lean
check implies that distinction. The typing part of `restore_single`
still depends on the invariant for whole locals.

### 2026-12-30, from a validator result to a witness

The [Foundation proofs](../foundation/mem/mod.prvb) now cover two scalar
readers and a generic slice. `valid_u8_reads` finds the byte by splitting
a list of length one. `valid_bool_reads` also uses the digit bound to
choose between the two boolean encodings. These lemmas have the converse
direction to `TryFromBytes.sound`.

`valid_slice_reads` takes validity, the bound on the element count and
the corresponding law for one element. `collect_reads` proves a proposition
by induction on an erased list of the required length. It uses the
witness for each element inside the proof and prepends that witness to
the tail. The list yields a slice snapshot via `slice_of_list`. No
choice function, new trusted declaration, runtime allocation or claim
about a place is involved.

This is still a partial set of laws. A scalar or derived reader must supply
its own existence proof. The implication from a common byte image to a
permitted move must separately account for construction authority and
the protected occurrences. The conditional byte selector still needs
both premises for a general `transmute`.

### 2026-12-30, directional field matches and restoration

A target may forget ordinary data in its padding. In the driver example
the source has a tag at 0, flags at 1, a code at 2 and a number at 4.
The target keeps the tag and number. In the reverse direction there is
no readable field at 1. A target witness containing zero cannot supply
the missing initialization.

Foundation sees a local type key and byte offset for each accessible
field. It can propose which fields to forget. Core checks coverage,
offset, exact type, equality at each retained position and the absence
of protected obligations at every skipped position. Both the slot and
the type of an empty array matter. The rule applies only to the explicit
move and shared read. The symmetric structural key remains unchanged.

The machine proof uses the executable projection algorithm on actual
field values. Arbitrary contents of target holes are permitted. Changing
the offset test or letting the planner forget a protected part breaks
that proof. For mutable records, the individual field codecs and equality
of the ordered fields give transport both ways and equality of the stored
images. This still requires the lens equations and all legal edits of the
target. A one-way projection is insufficient.

For a structural loan the count on entry fixes which replacements are
reachable. `structural_restore` uses `ReturnsAt` to obtain a unique reverse
witness at that count, with its exact protected occurrences, encoding and
holdings. On a single release, `released_snapshot` tracks the reassembled
snapshot through the actual checker into the final contract.

### 2026-12-30, fixed counts and the exclusive structural method

`valid_array_reads` takes an element law and the layout guard for the
entire array. The proof constructs a list of the declared count, then
pairs it with its length equation using the same checked constructor as
an array literal. The projection lemma returns exactly the chosen element.
`valid_unit_reads` supplies the element law at zero stride. The combined
source-to-Core run checked and replayed an arbitrary number of booleans
and a fixed count of seventeen units. No element count is recovered by
dividing a byte size by zero.

The public `coerce_mut` now calls a private structural loan with a result
predicate. Foundation proves both selectors. On entry, `parts_certificate`
gives a unique target. At each reachable replacement, `restore_parts`
uses that theorem in reverse. `reverse_request` proves uniqueness with
the predicate in the original order. The machine keeps the `coerces` and
`returns` guards for this loan, including the fixed part count and the
existing checks for closing an open value. This does not yet expose
arbitrary getter and setter certificates. The combined Foundation build
and a client with two successive exclusive loans passed checking and
replay. Execution on the backends is a separate test.

### 2026-12-30, explicit structural proofs and the setter domain

A supplied proof may have the type in the signature even when the
structural comparison selects a different premise. Check that proof
in the original caller scope. A proof that uses a local introduction
still has to check against the goal for which that introduction was
built. The driver case passes `coerces_back` directly and checks that
changing just the result type rejects it. The array reader tests also
refuse an absent layout guard and a zero-length witness for seventeen
zero-sized elements.

For a particular loan, fix the initial owner in the setter. Write
`w(y) = put(original, y)`. The owner domain is the set of `x` such that
`w(read(x)) = x`. The first law establishes membership for the actual
owner. The second, `read(w(y)) = y` for every replacement, gives both
closure and injectivity. Applying the same setter to the last replacement
now yields the same answer after any number of intermediate edits.
[The Lean construction](../lean/Proverb/CoreSpec/WriteProjection.lean)
uses this domain for the existing lens and whole-value replacement
theorem. No proof chooses a runtime address or a slice count.

The replacement theorem needs equal store images. The definition of
`CanonicalImage` states a condition on one codec at a time. For every
accepted image each position of the encoding either agrees with that
image or is uninitialized. Two-way acceptance then fixes both encodings
point by point, including provenance. Dropping one direction fails the
proof. This law still needs to be established for each admitted codec.
The audit at `30209dc9` checked 78 public theorems and rejected 17
mutations. The 22 representation packages and all 15 trusted-memory
tests passed on the preceding driver. The structural run passed 41
of 42 tests. Projecting a record returned by a quantified getter failed.

### 2026-12-30, whole-value setters and primitive readers

The quantified getter now substitutes a literal function's argument
before projecting a field of the result. The regression checks that
substitution still respects a binder in the record expression. The
setter API in `1fe4805e` uses the initial owner to close over erased
history. Its caller proves both directions of transport and the two
equations for a whole-value getter and setter. Only a unique witness
of that contract may be returned. The source example writes 27 then 42
through the view, proves the epoch is unchanged, and returns 42 on
C, Cranelift and LLVM in both profiles. A constant setter fails. One
proof-search limitation remains visible. Stating the whole owner as
the result of the setter works where inferring three separate field
equations in the accessor's guarantee failed.

The checked inverse of signed encoding in `5e424137` covers exactly
the input codes below twice the sign bit. Lean exported one additional
prelude definition. All 438 existing definitions were identical.
The new cases at width eight include 127, 128, 255 and the first
out-of-range code 256. Both pointer-width readers use the target's
bound. Floating-point readers preserve the bits, including NaN payloads.

The character reader in `34b3f1ae` reverses the check of the three high
digits. It reconstructs the scalar from all four bytes, rules out
surrogates and proves the upper bound before forming the snapshot.
The text reader pairs the original byte list with a length bound and
the proof of the UTF-8 recurrence. The kernel checks the dependent
pair in each case. A 64-bit big-endian run of the compiler front end
and Core checker checked and replayed the integer, float, character and
text proofs. This run does not exercise a big-endian machine backend.

### 2026-12-30, checking the actual bytes of a loan

A named `same_parts` result can now be passed directly to `parts_back`.
The checker retains that result and adds the equations from a successful
visible projection separately. The regression at `6812ab59` previously
failed. All 45 structural tests then passed together.

At `46e8646c`, `TryFromBytes::complete` constructs an existential witness
given validity and a fitting layout. Primitive, slice and array proofs
supply the witnesses for the corresponding implementations. Record
derives open each field's existential, prove the erased fields in order
and build the record inside the proof. A tagged union opens just the
selected case. An enum with a writer additionally needs the digits of
the tested tag to agree with the writer. Rewriting the two known tag
equalities explicitly avoids unbounded reduction of a symbolic word.
These pieces do no work in the runtime validator.

The byte selector uses this witness, the reader's meaning and uniqueness
laws and the writer's exact image. The carve change takes a reading for
the live prefix. Spare capacity still has a separate extent proof.
`request_common` and `checked_reading` in
[ByteCertificate](../lean/Proverb/CoreSpec/ByteCertificate.lean) explain
where the machine uses the exact same byte list. The production audit
checked 84 theorems and rejected 22 mutations. Two of the mutations
substitute an empty list for the actual input.

The reference paths at `b6cc2a5a` pass a conditional reading at the loan's
extent. A checked reference uses the validator on the exact byte slice.
An aligned middle uses the universal reader given its length. On release
an exclusive reference requires the owner's universal reader for the
replacement's image. An isolated standard library check admitted the
proofs and rejected replacing the call to `B::check` by `true` with
P0312. This work leaves the existing trusted address, extent, split
and lifetime rules in place. No trusted declaration was added.
An ordinary helper over a type parameter did not carry the byte count
rule for unsized receivers. Keeping the proof at the actual view or
slice retains the correct rule.

The first release comparison after extending the pilot found a repeatable
regression for 1,000 distinct array lengths. All nine alternating pairs
missed the budget, with a median CPU increase of 17.47%. Cachegrind
measured 1,993,479,636 instructions against 1,772,649,958 on the control.
The change at `6440fa99` checks the exact type arguments once and supplies
the conclusion directly when no condition remains. Replacing each of the
16 arguments in turn still fails the test. The pilot results do not
establish the performance of this expanded build.

### 2026-12-30, owners and exported authority

`1d5c7807` applies the structural certificate to every initialized
slot of an exclusive owner. Empty slots need no witness. The sparse
grid argument in `OwnerPartition.structural_slot` preserves the slot
index even when the stride is zero. The proof audit checked 85 public
theorems and rejected all 23 mutations, including suppressing the
validity premise. The standard library check rejected substituting
a reflexive equality for the slot proof with P0312.

The test at `279a8ff9` exports a construction proof for a private
record. An outside caller can use the proof and cannot create it by
presenting a snapshot. The positive and negative cases passed together.

On an intermediate release the trusted memory tests passed (15 of 15).
Eight byte tests and three vector recast tests failed. Adding the
existence method moved the position of validity in a reader dictionary.
`7c63eb71` updates the lookup. A dynamically sized field and a repeated
generic field also exposed separate proof generation issues. The live
and scheduling tests passed (69 of 69) on the earlier build.

### 2026-12-30, projection from structural results

The focused programs for `43830235` check and replay through Core.
They cover slice and string tails, records of repeated generic fields,
numeric tags, zero-sized payloads, extraction of a field from bytes and
the spare-byte vector recast. The tail proof carries the actual element
type through elimination of an existential. The repeated-field proof
uses equality of the field offset and the element stride times its index.

At `aefb8895` the additional fact for a structural result is only an
implication. Its premise is the opaque forward relation, under the
original binders and instantiated at both exact types. To use it,
the elaborator applies the Foundation lemma `parts_related` to the
named result. The kernel checks the application on replay. In a
source-to-Core experiment this worked for a named proof and for a
borrowed slice with length and indexed equality guarantees. Substituting
a lemma returning the original conjunction for the projection failed
with `proof argument proves another proposition`. A separate goal
about a single literal array index failed on both the earlier release
and the experiment.

At `c192bdd7` a pointer field can travel intact. Its type includes
the pointee, its value includes the whole location and its protected
position cannot disappear into a hole. The six Rust protection tests
and the Lean representation tests passed. The latter include false
arguments at each position of the instantiated relation, missing and
transparent definitions, a quantified result and refusal to replace
a pointer by an integer or a different pointer type.

The four signed decoding programs increased the exported corpus from
1,506 to 1,510. The earlier Rust tests still expected 1,506. Comparing
the filenames against the control showed all four additions and no
removals. The independent count was updated at `6be542ea`.

### 2026-12-30, measuring the expanded compiler

The corrected 1,510-program count passed all four comparisons with
the exported model, including parallel checking. All 162 tests passed
in the optimized Core test binary with debug assertions at `d1b84ec4`.
The earlier unoptimized suite also hit its five-second let-chain
limit under load. The identical binary passed that test in isolation
in 2.86 seconds. No limit was changed.

The intermediate compiler over `1d5c7807`, with the six-field reader
fix, took 18.28% more median CPU than the RFC 0111 control on the
1,000 different array lengths in 31 alternating pairs. Cachegrind
counted 1,972,033,137 instructions against 1,772,649,958. The fixed
array workload was 6.20% slower by CPU. Scalar moves were 2.71%
slower, ordinary functions 5.28% faster and the derived reader 7.01%
slower. These measurements predate the substitution, layout and
result changes. They do not clear the 5% gate.

At `2c9090c2` an argument's layout follows the same scope, store and
evidence discipline as its exact type. Associated bindings keep their
own normal form. One test requests the same array layout 100 times,
then changes the count and then the store. The temporary introduction
now extends the owned context in place and is removed before testing
any alternative or checking the next argument.

At `02db3034` element replay first tries to derive the empty list of
obligations without constructing a value. A supplied relation, a
guarded target or a slice count can force it to take the indexed path.
Two controls require P0312 for an unproved target guard and for a
generic caller with only the layout relation. A direct return with
no proof arguments can omit the unused field equations for one final
guarantee. The call still checks all its inputs, the declared guarantee
and the freshness of its binder. The optimization requires identical
concrete types and a direct move or copy of the local.

At `e418a66e` the signed word reader compares the actual target-width
codes by computation. In isolation the six distinct ordered pairs of
the example proved the contradiction. Equating a tag with itself
instead failed with P0312 at the disequality. The read-only derive
still needs the integrated run. At `56466a2e` member lookup reads the
parameter count and constructor arity of the declared byte interface.
The combined client with a generic tail, a text tail, a repeated field,
an enum with a writer, empty payloads and the vector recast checked
and replayed in the source-to-Core harness.

### 2026-12-30, the compatibility premise

At `98f1370e` a route no longer changes a `coerces` premise into
its side conditions. It supplies a fact for this argument only, or
an implication from the remaining conditions, using the same path
as `takes` and `returns`. A caller may also supply the declared fact.
For example, the previous release emitted `True.intro` for the call
of a function requiring just `coerces<u32, Id>()`. It accepted that
term on replay. The new regression checks that exported Core has a
proof of the stated compatibility and that restoring `True.intro`
fails at the call.

There is an important restriction on this rule. The law of a
structural route is a particular proposition. A definition named
`coerces` must not get to choose what it means. The
[Lean interface](../lean/Proverb/CoreSpec/PartsContract.lean)
specifies the formulas over their binders, the opaque relations, the
existential constructor and the two checked bridge theorems for list
operations. The compiler checks the interface once per immutable
program and worker. It records reads of the transparent definitions
even when that check is shared. Changing the implementation of an
opaque theorem does not change the statement used here.

Run `lake env lean --run PartsContractMain.lean` in `lean/` to check
both generated inputs, or append `--write` to regenerate. A change to
the privileged formulas needs review of this interface and its
justification. The strategy and the proofs that consume the facts can
change independently. This is a compatibility boundary. It does not
prove that every machine transition implements those laws.

The interface matched the actual 32-bit and 64-bit stored libraries
in the standalone experiment. Both rejected a width swap and changes
to all eleven memory definitions. Thirteen focused Core tests passed.
At `d8785f10` matching a supplied fact compares the complete application.
Nine focused tests passed, including one that changes each hidden
argument in turn. The integrated release checks remain outstanding.

### 2026-12-30, integrated proof replay

The release at `998082e8` passed all 51 conversion, 69 byte-class,
15 trusted-memory and six policy tests. The 22 proof clients also
gave their expected verdicts. These include exporting a structural
argument at the declared proposition, refusing the earlier proof on
replay and deriving a reader for negative signed-word tags. The 166
Core tests with debug assertions include the 1,510-program reference
set in both serial and parallel. The production Lean audit checked
the axioms of 85 theorems and refused all 23 changes to their premises
and conclusions. The standard-library comparison recorded 12,573
judgments with only the [13 known unfinished arithmetic
declarations](lean-unfinished-judgements.md).

At `169ce57b` each worker may reuse its term store across up to 64
jobs. It resets the scope for each job and moves only the terms of
the solutions to the parent store. Dependency recording retains
separate stores. A regression compares the exported proof terms with
one and two workers, then appends a caller missing its required fact.
At `998082e8` repeated requests for an array's shape and model share
the answer for that exact type in the same scope. The kernel drops
an argument prefix when the remaining telescope is closed. Subsequent
binders can still refer to each other.

At `43aa345f` the search for a missing snapshot type skips kernel
subtrees that cannot contain one. Local annotations are still inspected.
All 231 elaborator tests passed. At `13361c48` the walk over holes in
a proof remembers the relation applications in the context they share.
It forgets those of a binder as soon as the walk leaves its body. Each
goal gets its own scan and its own evidence lookup. The regression
changes the application in a sibling scope and checks the order when
a goal and a hypothesis use the same relation.

The expanded implementation still needs a fresh performance verdict.
On 1,000 different array lengths the single-worker instruction count
fell from 1,960,441,748 at `75619bef` to 1,878,161,177 at `998082e8`
and 1,807,367,126 at `43aa345f`. The #914 control used 1,772,649,958.
The last run was within 2% by instructions, but its median process CPU
was 444.77 ms against 386.99 ms in 31 alternating pairs. The original
5% budget applies.

### 2026-12-30, bounded stores and judgment export

The 232 elaborator tests passed at `13361c48`. At `114a8acb` a serial
check with many distinct instantiations can use the same bounded stores
as a worker once it has added 8,192 term slots. A pass tracking
dependencies keeps its store. The regression checks proof terms from
one and two workers and the refusal of a final call with a missing fact.

The 167 Core tests, 51 conversion, 69 byte, 15 memory and six policy
tests and 22 proof clients passed. The five timing workloads exported
the same Core programs and proofs as `13361c48` after excluding the
library identity. Lean accepted all 18,381 judgments from 1,019 source
programs. In the separate standard-library comparison Lean rejected
one judgment in `foundation::mem::run_advance`. The recorder had
remembered the common parent of two stores after copying terms from
the first child. It could mistake a term in the second child for one in
the first if they used the same number. At `0a4a28ac` the recorder
remembers the latest store it copied from. Its regression distinguishes
the two different applications given the same local number.

The [release samples](../spikes/representation-proofs/compile_time.md#expanded-build-2026-12-30)
include the first 31 pairs and the repeat of 101 pairs. For varied
lengths, process CPU rose 6.83% with one worker and 11.00% with two
in the repeat. The other four warm cases and the 11-pair cold library
comparison stayed within 5% for process CPU. The bound still applies.

### 2026-12-30, checking applications and measuring the repeat

All 69 live build and cache tests and the 35 incremental scenarios
passed on the bounded-store build. The corrected recorder brought the
library back to 12,573 judgments. Lean accepted them, including
`foundation::mem::run_advance`, and rejected both deliberate errors.
The 13 known arithmetic declarations remain unfinished.

At `7c9ad17f` the kernel reuses an unchanged stored call after checking
each part and computing its scope requirements. A regression checks
loose binders in either argument across repeated reads. A successful
search in the original context defers the scan for missing snapshots
until the kernel rejects the candidate. The proof still has to check.
The [release comparison](../spikes/representation-proofs/compile_time.md#validating-stored-terms-once-2026-12-30)
includes both sets of measurements. The largest increase in median
process CPU in the repeat was 4.93%. The elapsed Core timer for varied
lengths with two workers was 14.91% higher than #914.

All 169 Core and 232 elaboration tests passed, as did workspace Clippy,
the 141 byte, memory, conversion and policy tests and the 22 proof
clients. Lean again accepted the 12,573 library judgments with the same
13 unfinished declarations and the 18,381 judgments from 1,019 source
programs. Instance selection agreed on 894 Core and 260 source programs.
Erasure agreed on 854 programs including specialization, shared bodies
and the size threshold.

### 2026-12-30, serial tails and the two controls

At `b40568d1` a serial pass continues directly when fewer than 64 jobs
remain. The long-function instruction count fell from 888,106,547 to
685,131,624. The Core suite passed all 169 tests again, including
serial and parallel replay. All 141 conversion, byte, memory and
policy tests and 22 proof clients passed. The five timing workloads
retained their proofs. The library, source, instance and erasure
comparisons with Lean repeated with the same results. The separate
80-test type suite finished, including agreement across worker counts.

The [new samples and instruction counts](../spikes/representation-proofs/compile_time.md#short-serial-tails-2026-12-30)
supersede the marginal CPU result above. With two workers, 1,000
distinct array lengths took 6.03% more CPU than #914 in 101 pairs and
6.99% more in a further 201 pairs. The other ten comparisons stayed
within 5%. The repository instruction gate compares with an older
commit, `6537054e`. Name resolution and type checking exceeded that
baseline by 32.59% and 19.19%. Against #914 on identical generated
files the corresponding increases were 3.83% and 2.37%. Both
performance checks remain open. No exception was applied to #994.

### 2026-12-30, five rules and the structural pilot

The [review](https://github.com/nikhilgarg28/proverb/pull/994#pullrequestreview-6563350999)
and [landing clarification](https://github.com/nikhilgarg28/proverb/pull/994#issuecomment-8227756087)
keep this work on #994, with #914 unmerged. The RFC is a draft.
[ImagePieces](../lean/Proverb/CoreSpec/ImagePieces.lean) checks the
five local rules. Their conclusion is directional. Identity does not
inspect a type parameter. Joined prefixes fix the next offset. Element
count remains observable even for empty cells. A logical field needs
a well-typed witness and no duties. A hole accepts data in one direction.
The intermediate layout must fit in a composition. Conditional fit on
both sides would incorrectly make an impossible intermediate sufficient.

A second review found two missing hypotheses. A proof about a whole
value must also describe a window at an arbitrary offset to be used
inside a record. A child can be opened only if the parent accounts
for the same value and every duty of the child. The new proofs state
both requirements. A pointer's typed seal can survive a copy of the
underlying copyable pointer. An extra mark still prevents duplication.
The production audit checked 109 public theorems and rejected 33 mutations.
This is a conditional result. The supplying codecs and the translation
of raw and pure fields still have to meet `WellFormed`. Revisit shared
claims, thread markers, atomics and owners when integrating main.

**Decision for Nikhil.** Should `&[Log]` project to `&[u32]` by
`coerce_ref` when `Log` also holds an arbitrary logical history?
The recommendation is to keep the reversible API unchanged and add a
directional element projection for slices. Two one-element slices with
the same number and histories 1 and 2 project to the same slice. The
current postcondition, `parts_back` and `parts_one`, would prove the
histories equal. [Whole.history](../lean/Proverb/CoreSpec/PieceCoerce.lean)
shows the contradiction. Changing the postcondition of `coerce_ref`
would require a separate compatibility decision and changes to every
client relying on that implication. A directional projection needs the
runtime source count, a pointwise witness and stable read permission.

The size comparison uses the five Rust sources under
`compiler/crates/core/src/chapter13` below. Stop at the first
`#[cfg(test)]`, then exclude empty lines and lines whose first token
starts with `//`. This reproduces both review totals.

| File | #914 | Reviewed #994 | Local rule pilot |
|---|---:|---:|---:|
| `coerce.rs` | 175 | 136 | 148 |
| `coerce/rules.rs` | 537 | 632 | 687 |
| `coerce/route.rs` | 0 | 239 | 246 |
| `protection.rs` | 0 | 430 | 474 |
| `protection/contract.rs` | 0 | 47 | 47 |
| Total | 712 | 1,484 | 1,602 |

The prototype misses the size target. The five image rules cannot
by themselves prove a reversible structural relation. The structural
pilot still checks a route, generates conditions and checks the stored
contract. Deleting those checks in isolation would allow a hand-written
Core definition to choose what a successful comparison proves.
[PieceCoerce](../lean/Proverb/CoreSpec/PieceCoerce.lean) derives the
stronger laws from two round trips through canonical parts plus an
independent correspondence to storage. The next experiment should give
Foundation the typed projection and constructor for each endpoint and
have it construct these two proofs. Measure that replacement against the
same baseline before migrating another operation.

[CanonicalParts](../spikes/representation-proofs/CanonicalParts.prvb)
tests the mathematical part of that experiment in Proverb. One endpoint
is its own key. The other supplies an ordinary projection and constructor.
The two round trips imply existence and uniqueness. A separate proof of
`reinterprets` for the changed child justifies a move at an arbitrary
generic prefix. Both directions run on all three backends. No new trust
is needed for these proofs. The missing part is supplying these typed
operations to a generic Foundation strategy with the proper visibility
and layout evidence, and connecting its result to the public contracts.

[FieldProofs](../spikes/representation-proofs/FieldProofs.prvb) shows the
other case. A directional projection can keep the original history with
the owner. The driver rejects the reversible slice claim above. All 107
rejection cases in the five affected topics still failed at their expected
diagnostics, including the package cases. Both new examples exported
and replayed. Replacing just the nested field proof with `True.intro`
in a separate accepted Core program failed at `core.check.call`.

**Integration checks still needed.** A trial with `git merge-tree` against
`219220a7` reported 186 conflicted paths here and 180 on #914 alone.
No merge was made. The signatures on that revision give concrete tests
for the second gate. This is a source inventory, not a test result.

* Use two projections with the same bytes and different histories.
  Try to promote each through `Grant::get`, `Grants::get`, `Box::get`
  and `StaticCell::get`. A projection gives no new grant. Exercise
  `StaticMut::acquire` and `release` with the wrong location as well.
* Follow `Arc::get`, `clone`, `downgrade`, `Weak::clone` and successful
  `upgrade`. Check that each new handle keeps the original claim and
  the original value. Include a copied reference, a generic forwarder
  and a reborrow. The history inequality in `agreement.reject` alone
  cannot test this.
* Refuse to replace an `Atomic` protocol with a plain read or write.
  Check that a projected `Current<t>` cannot change its thread or lose
  `OneThread` even at size zero. Repeat with `?Send` through an unknown
  field. Test ordinary use of each accessor as a positive control.

[The measurements](../spikes/representation-proofs/compile_time.md#local-field-proofs-2026-12-30)
show why varying the type matters. Repeating one transparent pair took
8.60% less CPU with two workers. For 1,000 distinct wrappers the same
compiler took 12.55% more. The additional one-worker profile still took
5.82% more CPU, with a 34.97% increase in elapsed Core checking time.
Keep the 5% limit. Do not expand the migration on these results.

With the release driver at `521d656f` and tests through `fe03b9b0`,
the 59 coercion, 69 byte, 15 memory and six policy tests passed. The
driver suites were built with `rustc --test` against the release binary.
The 169 `proverb-core` library tests passed under Cargo. Clippy with
warnings denied for the workspace and all targets, Rust formatting
and Proverb formatting of the changed sources passed.

The Lean comparison of the library accepted 5,027 definitions, 353
inductive types and 12,573 judgements, with 13 declarations unfinished.
It rejected the two deliberately wrong definitions. The program
comparison accepted the 1,019 examples that checked with 18,381
judgements. It excluded 1,788 that did not check. The independent
rejection tests above covered the affected topics. Instance comparison
agreed on 894 Core and 260 source programs. Erasure agreed on 854
programs under all three policies.

### 2026-12-30, owner decision on the slice projection

Nikhil [confirmed](../design/decisions/coerce-ref-stays-reversible.md)
that `coerce_ref` stays reversible. A shared projection from `&[Log]`
to `&[u32]` that discards the visible history is directional. The loan
keeps its source and count. Each element needs an image proof. The
result gives neither an inverse nor permission to change the owner's
history. The rest of RFC 0187 remains under review.

Nikhil retained the 5% compile-time budget. The architectural goal
is to move structural proof construction out of Core into Foundation.
The earlier line count is useful for comparison but does not decide
whether the migration can proceed.

### 2026-12-30, library proofs for keys, result selection and whole slices

[Foundation](../foundation/mem/mod.prvb) now proves `select_key` from
the two round trips. A key determines a unique value, and rebuilding a
key and projecting it again returns that key. `coerce_with` and
`coerce_ref_with` require independent image evidence in both directions.
The shared operation also checks alignment. [CanonicalParts](../spikes/representation-proofs/CanonicalParts.prvb)
supplies the projections, constructors and proofs at the two endpoints.
The existing structural and byte request functions now both call the
same `select_result` proof. Neither a user-selected bijection nor a
directional image proves the canonical `same_parts` relation.

[SliceView](../spikes/representation-proofs/SliceView.prvb) instead uses
`map_slice`, `slice_image` and `view_as`. It checks the empty slice and a
two-element slice. The second number is 42, and the proof can still read
99 as the second history from the owner. The pointwise slice rule requires
matching layouts and preserves the count, even at zero stride. The erased
array and wrapper cases must also agree about that count. A missing
element proof, a constant projection and regrouping zero-size cells are
rejected. The reversible API continues to refuse the lost history.

Both examples returned 42 on C, Cranelift and LLVM in dev and release.
Their exported Core checked independently. The targeted suites passed
62 coercion, 69 byte, 15 memory and 6 policy tests. All 107 negative
examples retained their diagnostics. The Lean audit covered 109 public
theorems and rejected 33 mutations. No trusted declaration was added.

The library route evaluator can share a result for identical closed
constructor inputs. It caches only the proposed sequence of constructors.
Each caller replays that proposal with its own types, scope and evidence.
The automatic API still depends on structural condition generation in
`coerce/rules.rs`, replay and the stored parts contract. The replacement
must construct the canonical equations and proofs for that path as well.
The explicit examples alone do not authorize removing those checks.

### 2026-12-30, two independently presented records

[CommonKey](../spikes/representation-proofs/CommonKey.prvb) exercises
the other case of `PieceCoerce`. Each record projects to a third type
and has its own builder. The client composes the round trips by
congruence and uses Foundation's `coerce_with` at the original endpoints.
The key contains a u32 and an erased Nat. Both image directions go
through the very same key snapshot. It proves that a history of 99 is
preserved even though only 42, the u32 field, is returned. Changing
the history projection to zero failed at the first reconstruction law
(P0200). Removing the backward image premise and its argument failed
at the reverse composition (P0312).

The new example passed the same six backend and profile combinations
and its exported Core checked. In the C release output the conversion
copies one payload. I added an external wrapper to the generated C that
takes a variable u32 and returns the converted field. GCC 14.2 with
`-O2` on x86-64 emitted `movl %edi, %eax` and `ret`. This check does
not measure the cost of unspecialized generic calls or other backends.

### 2026-12-30, repeat after changing snapshot checking

The [release comparison](../spikes/representation-proofs/compile_time.md#checking-snapshot-equations-in-one-store-2026-12-30)
at `a3e1adb6` passed all 13 comparisons in the first sweep. A longer
repeat with two workers measured +2.16% on varied array lengths but
+6.01% on distinct nominal wrappers. The repository instruction
comparison still fails against the common base for resolution (+32.63%)
and types (+19.32%). The 5% gate remains open. Keep automatic proof
construction, removal of the stored contract and the rest of the
migration pending. No exception was applied.

The bindings build passed 170 Core tests. The snapshot build passed
171, including incorrect equations for two fields of the same type,
an opaque body, incorrect or missing constructors and a duplicate
inductive. Serial and parallel model comparisons passed. The 152
targeted tests and 107 rejections passed again. Workspace Clippy and
formatting passed. Lean accepted 5,034 definitions and 353 inductive
types, with 12,596 library judgments and the 13 previously unfinished
arithmetic declarations. It accepted 18,381 judgments in 1,019
checking programs. The program comparison leaves out 1,788 inputs
that did not check. Lean ran on `81871a7a`. Regenerating the inputs
on `a3e1adb6` produced identical declarations and term stores for both
the standard library and program comparison.

### 2026-12-30, whole-image assumptions and linear fields

The elaborator now checks for a convertible proof in the caller's scope
before pursuing a proposed image introduction. The array, same-type
array and slice examples from review pass exported Core replay. A fact
about a different target snapshot still fails with P0312. This change
added no Core rule.

[The owner test](../compiler/crates/driver/tests/coerce/move-owner.prvb)
uses ordinary destructuring followed by construction. This consumes the
source record's nominal obligation, moves a generic field once and
establishes the destination's obligation. It proves equality of the
owner snapshots and of the numeric fields. The erased history is lost
only in this direction. Instantiating the field with a heap box gave
42 on C, Cranelift and LLVM in both profiles. Exported Core checked.
Moving the generic field again fails with P0310.

In Lean, `rebuild_fields` accounts for the interval between these two
operations. For a common ordered selection and the same typed source
values it preserves both the total stake and the sequence of marks.
It says nothing about authority to destruct or construct, layout or
the contents of copyable fields. The example still spells out the
move. Opening every linear record for an arbitrary image proof would
bypass the enclosing obligation, including for an empty record.

### 2026-12-30, composing two keys in Foundation

`coerce_via` accepts two projections and two builders. Foundation
composes both round trips and uses the caller's four image facts at
one intermediate snapshot. The result exposes equality of the two
projections. It makes no claim about other choices of key, or about
`same_parts`. No new Core rule or trusted declaration is needed.

[CommonKey](../spikes/representation-proofs/CommonKey.prvb) now
supplies the four functions and two explicit image checks. Proof
search supplies the round trips. The driver test with two wrappers
of u32 needs no explicit checks and fails with P0312 if the second
builder silently initializes an arbitrary history to zero. Both
CommonKey and the owner example passed Core replay and returned
42 on C, Cranelift and LLVM in both profiles with this library.

Lean checks `Whole.via_unique` and `Presents.via`. Replacing the
destination's storage interpretation of the key with an unrelated
one broke both image compositions. The production audit checked 112
public theorems and rejected 34 mutations. Automatic discovery of the
projections and the removal of the structural contract remain open.

### 2026-12-31, producing both maps at an implicit call

The [driver example](../compiler/crates/driver/tests/coerce/presentations.prvb)
calls `coerce` and `coerce_ref` without writing any projections. It
changes a nested record, wraps a field twice and unwraps it, and checks
a function whose field is a reference at a lifetime parameter. The
caller proves equations down to the innermost fields. The test returned
42 in both profiles on C, Cranelift and LLVM. Exported Core replayed.

The elaborator walks visible record declarations in order. At equal
field types it keeps the whole value. At different field types it
proposes child maps and checks both directions of each child image.
The generated calls go to Foundation's existing `certify_image`,
`coerce_with` and `coerce_ref_with`. Core still checks the field accesses,
inverse laws, image proofs, ownership and shared alignment. No extra
Core cases or trusted declarations. The conversion suite has 70 passing
tests, including controls for a private inner constructor and a lost
history. The explicit structural assumptions test failed before the
elaborator preserved the caller's structural contract.

This is a partial migration. The proposal is limited to plain records
and scalar leaves, with a 128-node search limit. The caller receives
equations for the specific builders. These cannot prove the opaque
`same_parts` relation for an arbitrary pair of projections. Explicit
proof arguments and direct uses of the structural contract for the same
type pair still go through the original method. The selection happens
before proof search and does not yet handle arbitrary indirect facts.
Moving the selection into Foundation, unifying the result relation,
and replacing the existing Core contract remain open.

### 2026-12-31, record costs and arrays

The last revision before the array changes, `640dc1fa`, compared with
the #914 control using `compile_time.py --threads 2 --samples 21 --timings`.
Each cell is the median of the paired changes with alternating order.
The check column measures elapsed time for chapter13-check alone.

| Workload | CPU | Check |
| --- | ---: | ---: |
| distinct | +7.08% | +13.48% |
| varied | +3.72% | +2.05% |
| coerce | −3.78% | −31.79% |
| ordinary | −1.86% | +0.19% |
| fixed | −20.60% | −50.86% |
| reader | +0.22% | −19.82% |

The 1,000 distinct transparent wrappers still exceed the target in 12
of 21 CPU pairs. The varied case changes the array length.
These are interim numbers. The later workloads overlapped with some
local testing and the results do not measure array field synthesis.

`Whole.array` and `Presents.array` lift both directions through fixed
length lists. The proof uses actual elements, including those of zero
size. It preserves their order. The production audit now checks 113
theorems and rejects 35 mutations including reversing the source list.

Foundation's `map_array` acts entirely on snapshots. Its indexing and
inverse laws follow from list projection and array extensionality.
`array_presentation` requires both element inverses and both image
directions for the same pair, even for an empty field. It supplies two
array inverse laws and two pointwise proofs. `lift_roundtrip` transports
a component equality through an arbitrary enclosing constructor, once
per changed field. Actual layout and borrowing checks remain at the
request. The proposal currently covers literal counts and element
maps with directly provable inverse and image laws. It does not recurse
through another changed array within the element.

The array-field client checks a move and a shared loan, plus a second
pair with two fields, one of length zero. All six backend/profile runs
returned 42 and exported Core replayed. All 73 conversion tests passed.
Negative controls change the length, substitute an incompatible empty
element, or add a history without supplying an inverse. The new mutable
tests reject a setter that ignores replacements and a record that
exposes a proof-constrained field for unrestricted writes.

### 2026-12-31, consuming an owned linear record

For two visible fixed records declared `!Discard`, a by-value call
may now elaborate to the same `destruct`, field operands and struct
constructor as an explicit by-value pattern. The original owner is
consumed and a new one is constructed. This is a checked rebuild, not
a new way to prove `reinterprets` or to transfer a seal through a loan.
It does not promise that a backend elides every copy of the record.

Every retained field must have exactly the same type and ordinal.
Only an explicit directional target can omit trailing logical data.
The target must equal the actual constructor applied to source
projections. These restrictions specialize the common plan in
`RecordTranslation.rebuild_fields`, which accounts for the field
holdings between the two operations. Ordinary Core checks still
authorize each operation. The proposal requires a moved local, no
outer Drop, no proof fields, no custom alignment, and a nonempty
target. It cannot change an inner pointer, split an opaque field,
open a hidden constructor or authorize a shared or exclusive loan.

The generic test moves one box through both forms, consumes it once
and returns 42 in six backend/profile runs. Exported Core replayed.
75 conversion tests passed. Negative controls cover a forged result,
a second move, erasing history through the reversible API, a shared
loan, and a destructor. All 107 rejection fixtures matched. The
selector still lives in elaboration. It does not establish the old
opaque `same_parts` contract or replace the Core matcher.

### 2026-12-31, an exclusive loan without a total getter

`view_mut_from` takes a starting target snapshot and a setter fixed
at entry. Writing that starting value must recover the original owner.
Injectivity then gives uniqueness. Both directions of image evidence
still quantify over every replacement, and the same alignment proof
is required. The older `view_mut_with` derives injectivity by applying
its getter to the two equal setter outputs. It uses the new API with
the getter's initial result. The new operation alone cannot establish
that a slot is full or open a protected part.

In `WriteProjection`, `Setter.range` indexes the owner's reachable
states by target values. Injectivity makes this an exact domain. The
old lens proof applies within it. `Setter.place` keeps the read
protocol and precomposes the original owner's write operation with
the setter. `Setter.replace` then proves the machine replacement,
including the returned holdings, raw steps and restored observation.
This still assumes complete target coverage, byte agreement and
transport in both directions. No default target or global getter
is required. The production audit checked 115 theorems and rejected
36 mutations.

The counter example preserves the original epoch through two writes.
It returned 42 on all three backends in both profiles. Its exported
Core checked. A wrong initial value and a constant setter are both
rejected with P0312. The conversion suite passed all 76 cases, the
policy suite passed all six, and the repository check reported no
errors and three existing warnings.

### 2026-12-31, rebuilding every replacement

For an exclusive record loan, the proposed inverse must rebuild the
owner for every possible destination value. In particular, a child
proof at entry cannot justify a write. The elaborator supplies the
child projections of an arbitrary replacement to Foundation's erased
`replacement_images` helper. Search can assemble a pointwise conjunction
from proofs for that same binder. Core checks the resulting term and
the call to `view_mut_with`. The move, read and write in
[write-fields](../compiler/crates/driver/tests/coerce/write-fields.prvb)
use the same two builders. Array maps under an exclusive loan still
need a universally quantified lifting proof.

The write followed by the move and read returned 42 in dev and
release on C, Cranelift and LLVM. The exported Core replayed.
At the preceding setter commit the library comparison accepted
5,039 definitions, 353 inductives and 12,648 judgements with 13
unfinished declarations and rejected two wrong definitions. The
program comparison accepted 1,019 programs (18,381 judgements).
Instances agreed on 894 Core and 260 source programs, and erasure
agreed on 854 programs under all three policies.

### 2026-12-31, dropping the record rule

The Rust and Lean structural checkers no longer have a record step.
Foundation's route language no longer contains a record constructor.
Matching names or field lists alone cannot introduce a canonical
`coerces` proposition, including beneath a slice. The policy test
and Lean's `recordsNeedEvidence` check this independently. A caller
with an explicit structural assumption retains its declared result.
For a fresh pair of records the automatic call instead proves the
equations of its selected builders.

[The slice test](../compiler/crates/driver/tests/coerce/record-slices.prvb)
uses a record containing three bytes and another containing three
units. Each view has two elements even though the latter occupies
zero bytes. `Whole.slice` packages the length with a fixed array.
Foundation obtains a bound before mapping the actual source, checks
both element inverses and their images, and carries the proved count
through the shared loan. A changed element width is refused.

This does not authorize a change of descriptor convention. The
erased structural primitive still scales by array factors, so the
pointwise path must reject incompatible factors. These tests use a
record on **both** sides. They do not demonstrate `[Slot<T>]` to
`[T]` for arbitrary `T`. Nor do these changes retire the separate
canonical contract used by transparent refinements, generic structural
proofs, regrouping and container operations.

The first run without the record step exposed a regression on
`&[L<T>]` to `&[W<T>]`. The mapper now takes the actual element
dictionaries at the borrow. For symbolic element layouts the premises
include equality of the full layout terms, which carry the fit
condition as well as stride and alignment. Two unknown dimensions do
not suffice. The new rejection supplies the element image and the
alignment bound but has unrelated prefix types. It fails at the
proposed view. Concrete layouts still have their recursive limit
checks. Neither path skips the count check.

For a record containing an array, `array_replacements` proves both
round trips and both images at the projection of **any** enclosing
value. `array_presentation` specializes it to one array. The same
universal proof works for a mutable borrow and for an element inside
a slice. `view_mut_iso` specializes the first round trip to the owner
at entry, retaining the other obligations for every replacement.

The array-field and record-slice examples returned 42 on C, Cranelift
and LLVM in dev and release. Both exported programs replayed. The
79 conversion tests and six policy tests passed. The 107 rejection
examples retained their diagnostics. The Lean audit covered 117
theorems and rejected 37 mutations. Workspace Clippy passed with
warnings denied. The repository check had no errors and three warnings.

### Transparent fields and indexed results

The differential runs on fe0d2e35 compared 894 Core and 260 source
programs for instances, and 854 programs under three erasure policies.
There were no disagreements. Lean accepted 12,703 library judgments
(13 unfinished declarations) and 18,381 judgments from 1,019 checking
programs. The latter comparison excludes 1,788 programs that do not
check. The two deliberately wrong definitions failed. The optimized
Rust suites passed 232 elaborator and 171 Core tests.

For a visible transparent wrapper with one ordinary payload, 0177d9d3
uses construction or projection for a move. Shared and exclusive
loans use Foundation proofs. The first attempt at routing sequences
through the same proof strategy lost the indexed equation at the
caller. It also made repeated array conversions expensive. See
`spikes/representation-proofs/compile_time.md` for the measurements.

For shared slices the elaborator now applies `slice_projections`
**after** obtaining the loan. Foundation specializes the map law
to the actual result and proves the inverse equation by the round
trip. This keeps both indexing directions available even when the
two bounds use different proof terms. The caller test requires the
inverse direction and checks the exported proof call. Fixed arrays
of transparent elements still use the structural contract.

### 2026-12-31, joined with main, and what other work needs

Claude took the branch over at Nikhil's request and joined main at
`6537054edd`.

- **Unknown layouts.** The kernel compared the whole layout terms of two
  elements, so a caller could not state what was missing. It now asks for
  equal `layout_size`, equal `layout_align` and that `layout_fits` carries
  over. Equality of the whole term would refuse a slot of a pointer, whose
  layout says that it is no pointer.
- **Counts.** A view of a slice was refused when the array factors of the
  two elements differed, although their sizes settle the count. The byte
  extent decides now wherever both sizes are known and not zero. Without
  bytes the parts decide, and a union with one payload counts as it, so
  `&[Slot<T>]` can be lent as `&[T]`. Erasure and the Lean interpreter
  compute the same count.
- **Nanos.** Four examples hold the rule that a value whose proof excludes
  some numbers is never lent as its plain integer, neither with the
  caller's own setter nor as a field of a larger struct.
- **Owners.** A struct with a field that has a destructor already moves
  and lends. It has examples now.

Refused still, for a following change: an exclusive slice of records, an
array of arrays of records, and records inside a `Box` or `Vec`.

### 2026-12-31, RFC 0187 accepted

Nikhil [accepted](../design/decisions/rfc-0187-accepted.md) option 2, with
the shapes above left for a following change.
