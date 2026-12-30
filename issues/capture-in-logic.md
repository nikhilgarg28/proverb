# What does a name in logical code capture?

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0218; `v.len()` in contracts
- **Rules:** `logic.capture.written`, `logic.method.lookup`, `logic.capture`, `logic.fn.signature`

## Question

The owner chose on 2026-12-30 that a name in logical code always means its model, and asked for
[RFC 0218](../design/rfcs/0218-a-name-in-logic-is-its-model.md). These choices are left.

| # | Question | Options | Recommendation |
|---|---|---|---|
| C1 | The type and its model both have a method `m` that takes a plain name. Which does `x.m()` call? | (a) the type's; (b) rejected as ambiguous | (a): a type's own method comes first, as an inherent method comes before a trait's |
| C2 | The type has `m` taking a snapshot, and the model has `m` taking a plain name. What is `x.m()`? | (a) the model's; (b) rejected, asking for `snap!(x).m()` or `List::m(x)` | (b): today it calls the type's, so (a) would change what a program says without a word |
| C3 | How do std and users move? | (a) all at once, with a fix offered at each place; (b) a warning for a time, then the rejection | (a): the language is in alpha |

## Log

### 2026-12-30
Raised by the owner's questions on why `v.len()` is refused in a contract, and whether the rules of capture could be simpler.
