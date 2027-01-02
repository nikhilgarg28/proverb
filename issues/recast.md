# Should conversions between types be values that combine?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0258 and the scope of any later build
- **Rules:** `reprchange.borrow`, `reprchange.write`, `reprchange.owner`, `cell.bytes`, `recast.lends`, `recast.exact`, `recast.aligned`, `recast.slots`

## Question

Should [draft RFC 0258](../design/rfcs/0258-recast.md) replace the
structural and byte conversion APIs with library values? Its working
direction is `Recast` with a domain, map and proof, separate functions
for moves and borrows, a separate check, `Vec::transmute_by` and a run
operation. None of these is accepted. Keeping chapters 111 and 187
unchanged remains an alternative.

## Choices before a build

1. **Scope.** Defer part 8 to separate interop review (recommended), or
   consider it with this RFC. The latter blocks acceptance on the
   outstanding representation and trust questions. Neither choice
   follows from the proofs for parts 1–7.
2. **First API milestone.** [Use current primitives first](../design/decisions/recast-api-first.md).
   Address proof fields and integer snapshot facts together before the
   first usable API (recommended), or start with maps that apply to
   every value and defer branch-dependent conversions. The latter
   exposes fewer cases to early callers. The detailed gates and start
   of implementation still need approval.
3. **Protection and alignment.** Use `lent` on each conversion for an
   ordered subsequence, require `keeps` for exact uses and prove
   `aligned` at the place (recommended). Alternatively put both
   protection proofs at call sites. That makes a byte-only map easier
   to construct but requires repeating the lending proof on projection.
   Requiring equality everywhere would rule out a prefix omitting a
   protected suffix. Either directional design replaces the reversible
   structural API of [0111](../design/decisions/coerce-apart-from-transmute.md).
   The conversion never supplies an access right.
4. **Corp vocabulary.** Use *slot* and `transmute_slots_by` in a
   separate mechanical change (recommended), or use *place* and
   `transmute_places_by`. The latter overlaps the existing `Place`
   interface. Retaining *cell* leaves the collision with chapter 217.
   This blocks names only.

## Further boundaries

- **Mutable history.** Keep [0187](../design/decisions/rfc-0187-accepted.md)'s
  lens laws (recommended), or specify that even an untouched loan can
  replace pure logical history by `back(map(x))`. A true logical flag
  mapped to unit and restored as false distinguishes the two. This
  blocks the final mutable contract. Byte and holding proofs give no
  equation on erased history.
- **Cell evidence.** Use the same hidden loan identity across fragments
  and preserve the whole set of writable cell images with a separate
  access proof (recommended), or keep these leaves opaque except for
  identity. The second defers changes of pointee and content type.
  Neither option relaxes [0217](../design/decisions/rfc-0217-accepted.md)'s
  right or protocol checks.
- **Vector capacity.** For regrouping, return the input on a capacity
  mismatch via `Result<Vec<U,A>,Self>` (recommended), or expose capacity
  in contracts and ask for a partition proof. The latter changes the
  vector abstraction. Neither can infer spare capacity from live length.
- **Disjoint runs.** Try composing individual transitions for a container
  with holes (recommended), or require a simultaneous list when only
  the final state satisfies the books. This blocks such containers,
  not the uniform run rule. Retain `common` until there is proof for
  all active arms, or separately design an all-arm projection.
- **Proof cost.** Require an indexed proof for repetition and measure
  a large array before enabling automatic search (recommended), or
  require an explicit library lemma for repetition. Both leave the
  evidence independently checked.

## Log

- 2027-01-02: written from a design discussion. Small programs tried the `Recast` struct; nothing of `bytes` is built.
- 2027-01-02: added conversion of whole runs of slots, and checks at run time as functions that return a `bool` and a fact, in
  place of conversions that check.
- 2027-01-02: added Rust's `Vec` and `Box`, `repr(Rust)` and a command that shows layouts (part 8). Proposed, not agreed. The
  trial programs are in `spikes/recast`.

### 2027-01-02, draft chapter and evidence

Added proposed rules and paired examples. The sequential proof experiment
distinguishes exact restoration of storage and duties from the mutable
lens laws. The choices above are open.

### 2027-01-02, implementation order

Exercise the library APIs over current primitives before changing the
compiler's representation primitives. This settles the order only.
