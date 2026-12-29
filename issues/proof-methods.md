# Should proofs of declared propositions have inherent logic methods?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0182
- **Rules:** `logic.proof.method`, `logic.proof.member`, `logic.proof.lookup`, `logic.proof.result`, `logic.proof.apply`, `fn.method`, `mod.impl.package`, `logic.call.infer`

## Question

[RFC 0182](../design/rfcs/0182-proof-methods.md) would let a caller
write `sorted.prefix_lt(valid, small)`. The signature of the method
says which comparisons and bounds the caller must supply. Its proof
belongs to the library.

| Choice | Recommendation | Other option and consequence |
|---|---|---|
| How should authors group lemmas? | Write the proof type once in an inherent impl. Only the family owner may add methods. | Keep free lemmas. There is no new lookup, but completion at the proof cannot use the library's method list. |
| What determines the receiver? | Use a direct declared proposition and retain the result of a call in a simple immutable binding. | Require an explicit local annotation, which repeats the proposition after splitting a chain. Searching for equivalent propositions would make the available members depend on proof search. |
| Which operations should qualify? | Allow the same results as a free pure logic function. Keep uniform headers. | Requiring a proof result also excludes logical reads with a certified bound. Specializing headers is a separate question about overlap. |
| Should this also introduce a standard `Sorted` API? | Prototype the three methods on natural numbers and decide any std changes separately. | Adopting a general API now also commits to a collection representation and relation laws. |

This extends inherent impl targets. It keeps the owner's existing
choices about type-checker inference and equality obligations. It
requires no change to the decisions on method visibility, proof
irrelevance or receiver lending. It does not settle
[opening proposition arms](proposition-arm-unfolding.md) or
[constructor qualification](proposition-namespace-qualification.md).

## Log

### 2026-12-28, sorted search and slice examples

The proof impl parses. Checking the motivating program currently stops
at an unsupported form. The same proof written with free lemmas checks,
including the client that certifies an interior lower bound. Weakening
the strict left comparison fails inside the prefix proof.


### 2026-12-29, logical results

The free version of `h.value()` reads the list at the index in
`Valid(xs, i)`. The explicit equality with that read checked on
`6537054ed`. Reading the next slot with the same evidence and returning
a constant both failed with P0312. Returning a hidden witness from
`Present(x)` failed with P0232. These are different operations under the
existing elimination rules. The revised proposal therefore drops the
proof-only result restriction. No new elimination rule is needed.
