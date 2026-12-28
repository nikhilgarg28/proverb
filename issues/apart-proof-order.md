# Which order do separation proofs follow in Core?

- **Kind:** decision
- **Status:** open
- **Blocks:** choosing the exact argument order in an `apart` list for a call or a hold
- **Rules:** `core.check.apart`, `elab.element`

## Question

[Chapter 13](../spec/13-core.md#checking-statements) requires an `apart`
proof for each relevant pair "in the order of the pairs". Which traversal
orders the pairs? For four exclusive element loans of one slice at distinct
symbolic indices `a, b, c, d`, write `ab` for a term of type `@(a !== b)`.
These two lists first disagree in position three.

| Traversal | Terms |
|---|---|
| First argument, then each later argument | `ab ac ad bc bd cd` |
| Each new argument against earlier arguments | `ab ac bc ad bd cd` |

Both check every pair once. A particular proof term for `ad` cannot in
general justify `bc`. A Core program with an explicit list can therefore
succeed under one traversal and fail under the other. A source example
with inferred proofs cannot tell them apart.

## Options

1. Use the first traversal, with the earlier argument on the left. For a
   new hold, compare it on the left against the active holds from oldest to
   newest. Use declaration order within each expanded tuple of places.
2. Use the second traversal, with the earlier argument on the left. For
   a new hold take existing holds in creation order on the left, and the
   new hold on the right. Use declaration order within each expanded tuple.
3. Give each proof explicit pair positions. Reject missing, duplicate and
   extraneous positions. This would change the Core representation.

I recommend the first option. The existing Lean `ApartAll` call judgment
already uses that traversal. The choice of orientation and order for live
holds needs confirmation as well. In all options skip pairs that are
structurally disjoint or shared on both sides. A prefix conflict still
cannot be repaired by a proof.

## Log

### 2026-12-28, PR #951

Found while grounding `core.check.apart` on #933. The English rule, the
[elaboration rule](../spec/14-elaboration.md) and
[RFC 0106](../design/rfcs/0106-whole-array-loans.md) do not distinguish
these traversals. The separation judgment can check an ordered list of
pairs and establish coverage and safety independently of this choice.
