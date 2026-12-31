# RFC 0223: Linear parts left in place

- **Status:** accepted
- **Accepted:** [31 December 2026, 18:16 UTC](https://github.com/nikhilgarg28/proverb/pull/1154#issuecomment-8261998756)
- **Issue:** issues/linear-parts-in-place.md
- **Supersedes:** none

## Summary

A wildcard or rest pattern may ignore a linear part that remains
available for use. Its owner still owes that use. This revises the
linear-field row in [RFC 0207](0207-ignored-fields-stay-in-let-places.md)
and the restriction in the Interactions section of
[RFC 0209](0209-ignored-fields-stay-in-match-places.md).
The other rules of both RFCs continue to apply.

## Motivation

```proverb
let (a, _) = p;
eat(a);
eat(p.1);
```

Both tickets have a consumer. Refusing the pattern prevents the second
call even though the wildcard leaves the second ticket in the tuple.
The same problem arises when a function inspects the tag of a result
before returning the result intact.

## Design

First determine what the pattern moves. For an owned struct or tuple,
an ignored field stays in its place even if a sibling moves. A tag test
can also leave an enum intact. In either case ordinary ownership rules
require consumption of the remaining linear value on every exit.

For a temporary or a loop item there is no surviving place for the
ignored part. A move out of one variant consumes a nonplain enum
in every arm. Even `E::B(_)` and `_ => {}` lose their payloads in that
match. A pattern that moves nothing and leaves the scrutinee in place,
including a tag test in `if let`, `let ... else` or `matches!`, preserves
the obligation. Losing a linear part is an error. Matches by shared or exclusive borrow keep their current
meaning.

## Rules

| Rule | Examples |
|---|---|
| `ops.pat.linear` | `litmus-packages/linear-parts-in-place/tag-and-return.accept.json`, `litmus-packages/linear-parts-in-place/tag-and-forget.reject.json`, `litmus-packages/linear-parts-in-place/payload-move.reject.json`, `litmus-packages/linear-parts-in-place/temporary.reject.json`, `litmus-packages/linear-parts-in-place/nested-rest.accept.json`, `litmus-packages/ignored-let-fields/ignored-linear.accept.json`, `litmus-packages/ignored-match-fields/linear-field.reject.json`, `litmus-packages/linear-parts-in-place/unused-variant.reject.json`, `litmus-packages/linear-parts-in-place/catch-all.reject.json`, `litmus-packages/linear-parts-in-place/if-let.accept.json` |

Two existing cases change. The tuple in
`ignored-let-fields/ignored-linear` passes because both parts are
consumed. In `ignored-match-fields/linear-field`, the remaining ticket
is never consumed. That program fails at exit with P0311.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A parameter marked `?Discard` follows the same rule under `types.param.discard`. |
| Contracts, logic and proofs | No new premise or proof term. |
| Ownership and permissions | The existing open-place rules track each remaining part. |
| Erasure and runtime behavior | A retained field stays in its slot. No drop runs for it at the pattern. |
| Modules, compilation and caching | No new interface data. |
| C interoperability | No representation change. |
| Diagnostics | P0245 marks immediate loss. P0311 marks an outstanding obligation at exit. |
| Trust model and Lean model | No new trust. Pattern checking needs the fate of the original place. |

## Alternatives

Keeping the blanket prohibition rejects the tuple above and would
require special treatment of generic tag tests in the standard library.
Allowing every wildcard would lose a ticket in `let (_, n) = make();`.

## Prior art

Proverb already distinguishes places and temporaries in RFCs 0207 and
0209. This change uses that distinction for linearity too.

## Implementation

A separate implementation PR should compare the compiler and Lean on the
full types suite and run the driver pattern tests, including the case
where a copied field leaves its owner whole.

## Unresolved questions

None.
