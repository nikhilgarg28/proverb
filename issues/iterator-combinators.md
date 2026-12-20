# Which iterator combinators should std provide first?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0093 and the first std adapter implementations
- **Rules:** `std.iter.adapter`, `std.iter.callback`, `std.iter.needs`, `std.iter.consume`, `std.iter.sum`

## Question

Review [RFC 0093](../design/rfcs/0093-iterator-combinators.md) as a
library proposal. The following recommendations remain open.

| Choice | Recommendation | Other option and consequence |
|---|---|---|
| API footprint | Use six adapters and nine consumers as defaults on Iterator. Ship checked reductions and Map first. | An extension trait adds an import but isolates method collisions. |
| Callback ownership | Store Mapper and Predicate values. Use immediate closure types for consumers. | Storing every callback excludes ordinary caller-place updates in consumers. |
| Shared requirements | Relax Needs to ?Discard + Fungible and supply recursive pair evidence. | Keeping implicit Discard excludes linear Alive tokens. Audit any existing reliance on that bound. |
| Arithmetic | Sum in the item type. Require Abort for sum and count. Supply checked alternatives. | An Option-only API avoids extra authority but changes the common result type. A proven sum needs a prefix-bound contract. |
| Exhaustion | Specify pull order, spend a take unit per attempted pull and switch chain sides permanently on left None. | Fusing every adapter adds state and changes behavior after a resumable None. |
| Verification | Start with state preservation and ordinary method contracts. | Stronger user-visible value theorems need additional callback laws and a sequence model. |

## Log

### 2026-12-20, iterator discussion

The owner requested a third RFC covering the standard library surface
and implementation notes. RFC 0093 uses the existing range protocol
(D30) and retains proved arithmetic and explicit abort authority (D6).
It depends on RFC 0091 for closure literals. Receiver lending from
RFC 0092 is optional. No implicit capture conversion or general scope
entry syntax is requested.
