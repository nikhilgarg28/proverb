# When must a combination of traits supply another implementation?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0173, accepted 2026-12-27
- **Blocks:** acceptance of RFC 0173 and implementation of conditional trait obligations
- **Rules:** `gen.trait.condition`, `gen.trait.omission`, `gen.trait.super`

## Question

Should [RFC 0173](../design/rfcs/0173-whenever-traits.md) require the
owner of each anchor implementation to supply every conditional
implementation enabled by its guard? For example, should a borrow between
two hashable representations require a checked trace agreement even
before anyone calls a lookup function?

The first version requires explicit use. A generic consumer writes
`Q: Hash, K: BorrowHash<Q>`. Separate bounds on `K` and `Q` do not supply
the law. The obligation remains mandatory even without a consumer.
The alternative of ordinary optional traits allows missing proofs until
a call asks for them. Automatic use and general evidence inversion are
outside this draft.

## Scope of the proposal

Keep a nested prerequisite symbolic when a match would specialize a
region variable. Public anchors require publicly nameable conditional
traits and guards. Adding an obligation or activating one upstream can
break a downstream provider. Handle that in release policy. The language
still checks each selected graph, without prohibiting changes between
versions. Keep RFC 0044's occurrence check. Extending counted search to
additional bounds remains separate work.

The open decision is whether to accept the proposal as a whole.

## Log

### 2026-12-27, std borrowing laws discussion

The owner requested a draft with `whenever`, an anchor and explicit
generic coverage. Recorded the proposal, its open choices and package
examples for review. No language rule has been accepted by this request.

### 2026-12-27, PR #920 review

The owner chose [explicit use for v1](../design/decisions/explicit-whenever-use.md)
after the [initial review](https://github.com/nikhilgarg28/proverb/pull/920#issuecomment-8109735255)
and [follow-up](https://github.com/nikhilgarg28/proverb/pull/920#issuecomment-8109993878).
Revised the draft and examples. Recorded the separate
[method-bound compiler failure](trait-method-where-on-impl-parameter.md).
The RFC as a whole remains open.

### 2026-12-27, PR #920 second review

The [review of 15506aca](https://github.com/nikhilgarg28/proverb/pull/920#issuecomment-8110861772)
found that refusing every index in a header would stop arrays from
implementing an anchor such as `Borrow`. Narrowed `gen.whenever.domain`
to indices that can narrow a head, and added three examples.

### 2026-12-27, PR #920 proposal

The owner chose the uniform-index restriction, including indirect
equalities from repeated type parameters, conservative nested coverage,
public names and release-level compatibility policy. Moved RFC 0173
to proposed. The owner requested a separate implementation PR while
the RFC awaits acceptance.

### 2026-12-27, PR #920
The owner [accepted RFC 0173](../design/decisions/rfc-0173-accepted.md)
after review clarified class reduction and the limit on a guard whose
argument comes from an associated binding. Implementation follows in
[PR #926](https://github.com/nikhilgarg28/proverb/pull/926).

### 2026-12-28, PR #920

RFC 0183 replaces the conditional trait rules. Ordinary compiler-checked
supertraits remain in chapter 7. Earlier decisions and examples are
retained in the history of this branch at fb631cfd9.
