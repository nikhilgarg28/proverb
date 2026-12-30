# What does a name in logical code capture?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0218, accepted 2026-12-30
- **Blocks:** RFC 0218; `v.len()` in contracts
- **Rules:** `logic.capture.written`, `logic.method.lookup`, `logic.capture`, `logic.fn.signature`

## Question

The owner chose on 2026-12-30 that a name in logical code always means its model, and asked for
[RFC 0218](../design/rfcs/0218-a-name-in-logic-is-its-model.md). These choices were left.

| # | Question | Options | Answer |
|---|---|---|---|
| C1 | The type and its model both have a method `m` that takes a plain name. Which does `x.m()` call? | (a) the type's; (b) rejected as ambiguous | (a) |
| C2 | The type has `m` taking a snapshot, and the model has `m` taking a plain name. What is `x.m()`? | (a) the model's; (b) rejected | (a) |
| C3 | How do std and users move? | (a) all at once, with a fix offered at each place; (b) a warning for a time, then the rejection | (a) |

## Log

### 2026-12-30
Raised by the owner's questions on why `v.len()` is refused in a contract, and whether the rules of capture could be simpler.

The owner accepted RFC 0218 with these answers. The recommendation for C2 had
been (b), since (a) changes which method a call written today reaches. The
owner chose (a): the rule that a bare name is the model decides it.
