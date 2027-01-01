# Which method does a runtime receiver call in logic?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0246, accepted 2027-01-01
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
[RFC 0246](../design/rfcs/0246-logic-method-order.md) selects the trait method in both cases. For Meter it returns 1.
The bound alone promises no particular result.

Nikhil chose **A1, B1, C1, D1, E1, F and G2**. Bold options are their answers.

| Choice | Options | Consequence |
|---|---|---|
| A (answered). What if the selected method on the runtime type takes a snapshot? | **A1. Capture it for `x.read()`.** A2. Reject and suggest `snap!(x).read()`. | Both replace C2. A1 makes a trait's method directly callable. A2 keeps the capture visible. |
| B (answered). What if `take` expects a snapshot? | **B1. Require `take(snap!(x))`.** B2. Allow `take(x)` to capture it too. | B1 preserves RFC 0218 for arguments, including `Read::read(x)`. B2 extends implicit capture beyond dot calls. |
| C (answered). What does `model!(x).read()` search? | **C1. Model receivers on Meter, then View.** C2. View alone. C3. Both forms on Meter, then View. | C1 preserves explicit lookup and gives 2 here. C2 bypasses Meter even for a model receiver. C3 allows explicit `model!` to select a snapshot under A1. |
| D (answered). What does `final!(x).read()` capture? | **D1. Let the method choose at exit.** D2. Always read the exit model. | D1 keeps entry and exit lookup alike. D2 retains the explicit `snap!(final!(x))` requirement. |
| E (answered). What if Meter also has a model receiver named `read`? | **E1. Apply ordinary precedence across both forms.** E2. Prefer model receivers. E3. Prefer snapshot receivers. | E1 lets an inherent method win and reports ambiguity between two traits. E2 and E3 let receiver form override ordinary precedence. |
| F (answered). Where is bare `self` allowed in a logic fn? | **Only where Self is known to be logical.** Otherwise write `self: ModelOf<Self>` or `self: Snap<Self>`. | Revises RFC 0080 D22 and RFC 0218. A trait needs `Logical` as a direct or inherited supertrait. |
| G (answered). What does `self.read()` find inside a method with `self: ModelOf<Self>`? | G1. Search model receivers on Meter first, then View. **G2. Search View alone, as the compiler does today.** | Both find View's method when Meter only has a snapshot method. G1 preserves calls between Meter's model methods when declarations become explicit. G2 can lose them or change the target. |

```proverb-loose
impl Meter {
    logic fn summary(self: ModelOf<Self>) -> Nat { self.read() }
}
```

In the example above, `self` already holds a View. Both options give 2.
They differ if Meter also supplies a model receiver named `read`.
With G1 it wins. With G2 one must name it as `Meter::read(self)`.
This question concerns method lookup inside the declaration, separately
from the capture at `x.summary()`.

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

### 2027-01-01, project chat at 19:20Z

Nikhil answered F with “Yes, agree with putting this in 246 instead of
rejection rule”. Require written receivers outside logical types and
logical-only traits. Migrate library and example declarations in the
build PR. This replaces the proposed rejection of `self.read()` inside
a method. The lookup probes raised G. RFC 0246 remains a draft.

### 2027-01-01, project chat at 19:30Z

Nikhil replied “Agree with your recommendations (not Astra's) for 246”
to the questions about G and acceptance. They chose G2 and accepted RFC
0246 with C1, D1, E1 and the three expectation changes in its migration
section. A1, B1 and F stand.
