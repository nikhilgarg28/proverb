# Which method does a runtime receiver call in logic?

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0246 and its implementation
- **Rules:** `logic.method.lookup`, `logic.capture.written`, `logic.capture`, `logic.fn.signature`

## Question

Suppose `x: Meter`, its model is `View`, and both have a method named `read`.

```proverb-loose
trait Read { logic fn read(self: Snap<Self>) -> Nat; }
impl Read for Meter { logic fn read(self: Snap<Self>) -> Nat { 1 } }
impl View { logic fn read(self) -> Nat { 2 } }
```

[RFC 0218, C2](capture-in-logic.md) gives `x.read()` the value 2.
In a function with only `T: Read`, the call is rejected.
[Draft RFC 0246](../design/rfcs/0246-logic-method-order.md) selects the trait method in both cases. For Meter it returns 1.
The bound alone promises no particular result.

Nikhil answered **A1 and B1** together. C, D and E are open.
Bold options in those rows are recommendations.

| Choice | Options | Consequence |
|---|---|---|
| A (answered). What if the selected method on the runtime type takes a snapshot? | **A1. Capture it for `x.read()`.** A2. Reject and suggest `snap!(x).read()`. | Both replace C2. A1 makes a trait's method directly callable. A2 keeps the capture visible. |
| B (answered). What if `take` expects a snapshot? | **B1. Require `take(snap!(x))`.** B2. Allow `take(x)` to capture it too. | B1 preserves RFC 0218 for arguments, including `Read::read(x)`. B2 extends implicit capture beyond dot calls. |
| C. What does `model!(x).read()` search? | **C1. Model receivers on Meter, then View.** C2. View alone. C3. Both forms on Meter, then View. | C1 preserves explicit lookup and gives 2 here. C2 bypasses Meter even for a model receiver. C3 allows explicit `model!` to select a snapshot under A1. |
| D. What does `final!(x).read()` capture? | **D1. Let the method choose at exit.** D2. Always read the exit model. | D1 keeps entry and exit lookup alike. D2 retains the explicit `snap!(final!(x))` requirement. |
| E. What if Meter also has a model receiver named `read`? | **E1. Apply ordinary precedence across both forms.** E2. Prefer model receivers. E3. Prefer snapshot receivers. | E1 lets an inherent method win and reports ambiguity between two traits. E2 and E3 let receiver form override ordinary precedence. |

## Log

### 2027-01-01, request from Nikhil

Nikhil asked to reconsider C2 so logic methods declared on a type or in its
traits can take precedence over methods of its model. They have yet to
confirm the five choices above.

### 2027-01-01, review of PR #1324 and project chat at 19:16Z

Nikhil replied “Yes to both
A1 and formalism proposal”. A1 was presented with “arguments stay as today”,
so this answers A1 and B1. The formalism proposal concerns separate work.
C through E and acceptance of RFC 0246 remain open.
