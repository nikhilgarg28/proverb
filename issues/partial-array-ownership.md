# May the standard library consume an array proved to contain only empty slots?

- **Kind:** decision
- **Status:** closed
- **Closed by:** Nikhil’s [approval of G0](https://github.com/nikhilgarg28/proverb/blob/6695028daa/design/decisions/forget-empty-is-trusted.md)
- **Rules:** `partial.slot.repeat`, `partial.drop`, `partial.finish`, `partial.slot.convert`, `mem.inline.forget`, `mod.std.trusted`

## Question

May std provide a trusted `forget_empty` that consumes an owned array of
slots when a proof establishes that every slot is `Uninit`? The operation
would emit no code. The [provisional rules](provisional-rules.md) include
`mem.inline.forget`. The [RFC 0216 decision](../design/decisions/rfc-0216-accepted.md)
authorizes `slot_image` for conversions only.

## What the accepted rules already cover

Both loops can use ordinary library code. Neither requires a new Core rule.

* For `[T::uninit(); N]`, start with `[Slot::Uninit; N]` of type
  `[Slot<Partial<T>>; N]` under RFC 0222. Call `T::uninit()` once per
  element and write its result into that slot. At length zero there
  are no calls. Finish the full array under RFC 0216 using the
  conversions from [#994](https://github.com/nikhilgarg28/proverb/pull/994).
* To consume an owned array, use the reverse conversion to view its
  elements as full slots when necessary. Take each known payload,
  leave an empty slot and end the payload by its own rules. The wrapper
  supplies an empty replacement even for handwritten partial types.
  At the end the array itself is still owned.

## Options

1. Authorize the trusted function. Core checks the call and the proof
   for every element as for any other function. The trust record and
   Lean model must account for why the empty array owns no payload.
2. Withhold that authority. The loops can still fill or drain borrowed
   storage, but ending an owned non-Discard array after draining it
   remains blocked.

## Log

### 2026-12-31, after #1132

Raised while implementing the two operations separately from #994.
See also [fieldless repeats](empty-slot-repeat-core.md) and
[array checking](partial-array-checking.md).

### 2026-12-31, PR #1168

The [RFC author's answer](https://github.com/nikhilgarg28/proverb/pull/1168#issuecomment-8251187033)
settled construction and extraction using the existing rules. Only the
authority to consume the empty array remains with Nikhil. A
[follow-up example](https://github.com/nikhilgarg28/proverb/pull/1168#issuecomment-8253002822)
proved fill and drain on a borrowed slice using snapshot facts and
`modified_at` on #1156. It used a local slot and a concrete payload.
It did not exercise the conversions or consume the array.

### 2026-12-31, G0

Nikhil chose option 1 for arrays of `std::partial::Slot` only. The
bodyless declaration records the assumption in the trust report.
`Proverb.Machine.forget_empty` proves that the join of the payload
stakes contributes nothing when every slot is `Uninit`. The link from
the source snapshot to those payloads remains trusted. Scope exit
uses the same call and proof obligation as an explicit end.
