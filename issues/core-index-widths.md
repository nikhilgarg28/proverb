# Width of index operands in Core

- **Kind:** decision
- **Status:** open
- **Blocks:** agreement on the types of operands admitted by the Core element and range judgments
- **Rules:** `core.check.element`, `core.check.len`

## Question

On a 32-bit target, consider a whole array of three bytes and nonmoving
unsigned operands whose values are zero and three. The proof of
`0 <= 3 && 3 <= 3` is supplied. May both operands have type `u64`?
May both be `u8`? Should the same rule apply to an element read with a
proved in-bounds index? This question concerns handwritten Core.

[Chapter 13](../spec/13-core.md) requires the indicated bounds evidence.
Its length paragraph describes the upper bound as unsigned and fitting.
It does not state whether the operand type itself must fit. Either the
endpoint's own width, if small enough, or the bound against the
sequence length can give the required numerical fact. The latter also
works for a wide operand with a small value.

- [The declarative judgment](../lean/Proverb/CoreSpec/Context.lean)
  `PlaceOk.range` requires unsigned endpoints of the same type, with
  no width comparison. The [executable judgment](../lean/Proverb/CoreSpec/Exec.lean)
  `place` additionally requires the endpoint width to be at most
  `usize`. Its single-element branch has no such width guard.
- [The kernel](../lean/Proverb/CoreSpec/Kernel.lean) builds a proof
  from the endpoint type's maximum via `indexFits`. That construction
  requires the type maximum to fit even if this specific value does.
- [Source indexing](../spec/index.md) selects `Index<usize>` on
  built-in arrays and slices. The [target-width decision](../design/decisions/slice-lengths-are-usize.md)
  concerns stored lengths and layout. The [checked projection](../design/decisions/checked-element-projection.md)
  and [fixed-size accessors](../design/decisions/explicit-array-accessors.md)
  likewise do not specify the domain of arbitrary Core programs.

## Options

1. Keep the executable distinction, with equally typed unsigned
   endpoints no wider than the target and any unsigned element index.
   Amend the declarative judgment and state the distinction in Core.
2. Use the proved bounds for both forms and allow any unsigned width,
   keeping the same-type requirement for the endpoints. Derive the
   length witness from the base sequence and bounds.
3. Require `usize` for both forms. This aligns the inputs with source
   indexing but would restrict previously admitted Core programs.

## Log

### 2026-12-29, PRs #933 and #951

Found while reviewing the earlier
[range theorem](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/Subscript.lean).
This is a difference in premises. The numerical bound for an ordered
range is already independent of the endpoint type in the
[sequence proof](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/ViewRange.lean).
The [formal comparison](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/PartWidth.lean)
constructs the same three-element read with both endpoints fitting
and the type-width premise failing. No checker change or new admission
decision is made.
