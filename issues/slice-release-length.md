# How should Core enforce fixed slice lengths at release?

- **Kind:** decision
- **Status:** closed
- **Closed by:** `design/decisions/check-slice-extents.md`
- **Blocks:** proving the final view of `BorrowMut<[T]> for [T; N]`
- **Rules:** `types.slice`, `core.check.accessor-def`, `fn.contract.release`, `core.check.release`

## Question

The owner [confirmed](../design/decisions/slice-length-at-release.md) that
a borrower cannot change a slice's length. Should Core track the extent
of each mutable slice loan as proposed in [RFC 0176](../design/rfcs/0176-slice-release-length.md)?
This choice concerns how proofs can rely on the existing guarantee.

A slice has a fixed length in every version of it under `types.slice`.
[Lean's return rule](../lean/Proverb/CoreSpec/Rules.lean) and the
[compiler](../compiler/crates/core/src/chapter13/check.rs) quantify over a
fresh snapshot for each mutable result. For a slice the snapshot proves
that its length fits in usize. It carries no relation to the old length.

For example, return the whole of a one-element array as a mutable slice.
The [array accessor](../std/array/api.prvb) promises that the final array
is the original with its range overwritten from the final slice. Core
can instantiate that slice with the empty snapshot. The array still has
one element, so its model cannot equal that empty list. The stronger
postcondition in [the borrowing proposal](https://github.com/nikhilgarg28/proverb/pull/938),
`final!(r) === Self::view(final!(self))`, cannot follow.

## Options

1. **Recommended.** Track each loan’s extent in the model. Make that fact
   available to explicit release proofs and check it on the caller side
   through reborrows and forwarding. Then prove the whole-range overwrite
   lemma with that premise. This keeps the existing BorrowMut contract.
2. Retain the current conservative quantification for proofs in Core. Support the
   shared array view and leave mutable access to `as_mut_slice` and
   `AsMut`, which do not require that stronger guarantee.

Neither option changes the [width of a slice length](../design/decisions/slice-lengths-are-usize.md)
or gives proof search a new trusted fact. The first extends the context of
[explicit release proofs](../design/decisions/accessor-release-proofs.md).

## Log

### 2026-12-27

The owner confirmed the fixed length of a borrowed slice. Both versions
of the identity accessor in the RFC examples currently fail with P0312.
The fresh review identified abstract associated types and the restriction
on joining holds. The proposal now covers both and includes a caller
that passes a subrange through a second call.

The owner accepted RFC 0176 and requested implementation in Lean and
Core. Check the extent of each individual loan before using its release
guarantees. A reborrow of a range preserves the length of that range.
