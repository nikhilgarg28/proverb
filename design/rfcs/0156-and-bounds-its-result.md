# RFC 0156: `x & y` is at most each operand

- **Status:** accepted
- **Issue:** issues/and-bounds-its-result.md
- **Supersedes:** none

## Summary

A run-time `r = x & y` on unsigned integers gives one fact, `r <= x && r <= y`,
as a call gives what its `gives` says.

## Motivation

`xs[x % 16]` was accepted and `xs[x & 15]` was not. The second is how fast ring
buffers and hash tables compute an index, often as `h & (xs.len() - 1)`. The
only way to use it was a second test at run time.

## Design

The fact goes into scope where the operation runs, about the values that the
operands have there. `x &= y` gives it too.

It is **one** fact, so it takes one place among the facts in scope. `linear`
reads a conjunction as its parts (`logic.hole.linear.facts`).

**Signed integers get nothing.** `-1 & 5` is 5, which is more than `-1`.

**An `&` in a contract gives nothing**, because no operation ran. After
`let r = low(h)` with `gives(@(r === h & 7))`, `r <= 7` is not known. The
function can say `r <= 7` itself.

**A limit.** `linear` considers at most 64 facts, which counts the parts of a
conjunction. Each `&` of a variable adds two that mention it. So after about
30 of them on one variable, `linear` proves nothing more about that variable. Masks
of different values, or a chain of them as in a hash, don't add up like that.

## Rules

| Rule | Examples |
|---|---|
| `ops.result-facts` | `litmus/ops-int/and-bounds-its-result.accept.prvb`, `litmus/ops-int/and-gives-no-more.reject.prvb`, `litmus/ops-int/and-signed-gives-nothing.reject.prvb`, `litmus/ops-int/and-in-a-contract.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | One more fact after each unsigned run-time `&` |
| Ownership and permissions | None |
| Erasure and runtime behavior | None. The fact is erased |
| Modules, compilation and caching | No measurable change on std or on the 1,000-function benchmark |
| C interoperability | None |
| Diagnostics | None |
| Trust model and Lean model | Two lemmas in the prelude, `Nat.land_le_left` and `Nat.land_le_right`, proved in Lean and checked by the kernel. Nothing new is trusted |

## Alternatives

- **`linear` reads the bounds off any `&` it meets**, as it does for `x % 16`.
  That would also cover contracts and would not reach the limit above, but it
  is a special case in the proof search. The owner chose the rule that works as
  for any other procedure.
- **Two facts.** They take two places among the facts in scope instead of one.
- **A lemma in std.** Every masked index would need it written out.

## Prior art

Verus proves such bounds with a bit-vector solver, when a proof asks for it
(`by (bit_vector)`).

## Unresolved questions

None. `|` and `^` have no such bound that is as simple.
