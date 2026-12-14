# Checked views of held places

- **Kind:** decision
- **Status:** open
- **Blocks:** replacing the two trusted lending accessors with checked bodies and generalizing source-level views beyond the approved conversions
- **Rules:** `life.lend`, `life.lend.final`, `core.check.hold`, `ops.no-reinterpret`, `mem.retype`, `trust.base`

## Question

Should Proverb admit a checked view of a place through a designated
one-field wrapper? If so, should that view share a Core rule with lending
a full partial value? The existing trusted lending rule can ship independently.
This question concerns the conversion of the place. The lifetime rules still
govern the creation and termination of the reference.

## Options

1. Keep the two trusted accessors from chapter 10. Give both the same
   internal lowering that forwards the address of the evaluated place.
   Check their exact signatures and target layouts. This requires no new
   source operation. The meaning of each accessor still has to be trusted.
2. Admit one checked rule for a place already held by the caller. Require
   compiler-verified evidence for a designated wrapper or an existing
   structural initialization conversion. An ordinary standard accessor
   can request this rule with existing call syntax. Core must retain the
   original place and account for restoration on each exit.
3. Allow a trusted function to request an arbitrary reinterpretation.
   This needs a new trust decision. Equal size and alignment leave value
   validity, resource ownership and restoration to each author. Auditing
   one primitive would still require auditing each instantiation.

## What the second option would have to check

For a source A and view B, distinguish a representation check from an
authorization to use the view. Verify size, alignment, offsets and strides
including generic instances, the live payload, and preservation of holdings
and cleanup. A shared view needs a valid read of B from the source state.
For an exclusive view, every permitted final B must give back a valid A.
For the lossless cases below, prove both round trips on the admitted
domain. A general source-level implementation of these laws cannot confer
access to hidden fields or manufacture a permission.

| Source held by caller | View | Entry | On release of exclusive view |
|---|---|---|---|
| T | LendingMut of T | Authorized wrapper with one T field at offset zero | Restore the final field |
| Slot of T | T | Slot is Full | Restore Full of the final T |
| Array of slots | Array of T | Every element is Full | Restore per index, with the original identities |
| T | Slot of T | Can construct Full | Reject an unrestricted mutable view since the borrower can leave Empty |

The place is evaluated once. Keep the same root, path, address, access
mode and hold. An alias cannot be released separately. No new lifetime
or deed follows from the conversion. A zero-sized field still has an
identity. Logical fields may carry invariants or authority even where
the only physical field is T.

A consuming conversion needs no release but transfers ownership exactly
once. Changing the type recorded in a heap cell needs exclusive authority
over that identity and no outstanding loans. Splitting a shared stake, or
casting a pointer to the same address, grants neither operation.

## Checks before widening the rule

- Update through the wrapper and read the final T after normal return
  and early exits. Reject a competing borrow of the original place.
- Hold an indexed place, change the index variable and release to the
  original element. Check two distinct zero-sized slots at one address.
- Reject a private wrapper with a stronger invariant, a layout match
  carrying extra obligations, and a mutable view that can leave a hole.
- Compare the Lean and Rust judgments, including stale proofs after
  taking the payload, and check erased address identity on all backends.

## Log

### 2026-12-13, PR #233

Raised while comparing lending accessors with initialization loans.
The partial-value model proves release and element projection for an
existing conversion. It assumes the ordinary hold discipline. It neither
authorizes new wrappers nor grants a general reinterpretation operation.
