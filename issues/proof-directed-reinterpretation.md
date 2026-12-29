# Who may prove a change of representation?

- **Kind:** decision
- **Status:** open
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

The owner decision covers the eight proposed rules together, including the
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
suggested option 4. The [owner follow-up](https://github.com/nikhilgarg28/proverb/pull/994#issuecomment-8192459417)
prefers the library approach. The owner asked to use the existing build as
the base of #994 and to evaluate the gates before the full migration.
The two gates are compile time on identical inputs and production evidence
for protected parts. The common proof does not promote a shared view to
an authoritative observation.

### 2026-12-29, build probes on #994

The owner requested landing the combined work through #994, leaving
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

The owner kept the 5% budget and requested both gates before expansion.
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

The owner retained the 5% budget. The [repeat on 8908b9c9](../spikes/representation-proofs/compile_time.md)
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
