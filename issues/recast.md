# Should conversions between types be values that combine?

- **Kind:** decision
- **Status:** open
- **Blocks:** the revised text of RFC 0247, conversions of `Vec` and `Box` contents
- **Rules:** `reprchange.borrow`

## Question

[RFC 0258](../design/rfcs/0258-recast.md) is a draft. It makes a conversion from `A` to `B` a logical value, `Recast<A, B>`, that
holds a map and the proof that it agrees with the bytes. It would replace the functions of RFC 0187 and the contract of
`convert_at` in RFC 0247. Should it be completed with rules, examples and Lean proofs?

## Options

1. **Complete it (recommended).** Conversions chain, arrays regroup in the library, and mixed widths work. The checker and
   its Lean model change.
2. **Keep RFC 0187.** Nothing new to trust, and the cases above stay refused.

## Log

- 2027-01-02: written from a design discussion. Small programs tried the `Recast` struct; nothing of `bytes` is built.
- 2027-01-02: added conversion of whole runs of slots, and checks at run time as functions that return a `bool` and a fact, in
  place of conversions that check.
- 2027-01-02: added Rust's `Vec` and `Box`, `repr(Rust)` and a command that shows layouts (part 8). Proposed, not agreed. The
  trial programs are in `spikes/recast`.
