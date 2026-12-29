# Unsized referents in library type arguments

- **Kind:** decision
- **Status:** open
- **Blocks:** a single type argument check for library references to slices and text
- **Rules:** `life.types`, `types.static`, `types.param.type`, `types.slice`, `text.str`

## Question

May the parameter `T` of `Ref<k, T>` and `RefMut<k, T>` stand for
`[U]` and `str`? If so, where else may a parameter stand for one?

For a lifetime `k`, consider forming the type `Ref<k, [u8]>`. No
operation on the referent or proof of liveness is needed to ask this.

- [Chapter 10](../spec/10-lifetimes.md#types) explicitly permits exactly
  this type and declares `Ref` as a library struct. [Chapter 15](../spec/15-text.md)
  also uses `Ref<k, str>`. The [array library](../spec/array.md) and
  [projection signatures](../spec/lifetime-projections.md) use both
  shared and exclusive handles to slices.
- [RFC 0052's rule and amendment table](../spec/52-proposed-static-data.md)
  reject both written and inferred unsized arguments to other declarations
  (P0263). [RFC 0049](../spec/49-proposed-drop-contracts.md) adds
  `Merged`, but no reference declarations. The permission for the
  associated type `Deref::Target` in [RFC 0148](../spec/148-proposed-deref.md)
  does not address the argument needed to form the receiver. See also
  [the original S15 question](static-data.md).

The handle itself can be sized in both readings. Nothing here requires a
slice value to be storable, movable or copyable. A `?Discard` bound
changes the obligation to consume a value and does not say it is sized.

## Options

1. Enumerate the reference slots that admit an unsized referent, and
   the corresponding library impl and member positions. Audit functions
   such as projections that pass a referent through a further parameter.
   Keep the sized default for ordinary declarations.
2. Allow an explicit opt-out of the sized default on a parameter.
   Define which operations it permits and how overlap of impls is checked.
3. Keep the closed list from RFCs 0052 and 0049. Replace the affected
   signatures and examples with specialized handles or ordinary borrows.

## Log

### 2026-12-29, PRs #933 and #951

The [accepting example](../litmus/fn-accessor/shared-accessors-generic-records.accept.prvb)
passes `Ref<k, [u32]>` to `head`. The model separates admission of
the handle from checking an already supplied borrowed place. The
[companion rejection](../litmus/fn-accessor/shared-accessors-generic-records-variant-2.reject.prvb)
marks P0210 on a mutable borrow of a shared packet accessor. It cannot
decide this question about slice arguments.

[The Lean witness](https://github.com/nikhilgarg28/proverb/blob/spike-rule-derivations/lean/Reference/Validity/ViewReference.lean)
shows that no relation admitting the shared slice argument can also
satisfy the stated necessary condition on declarations. This is about
the two literal requirements, independently of either executable checker.
The existing [length decision](../design/decisions/slice-lengths-are-usize.md),
[element access](../design/decisions/checked-element-projection.md) and
[explicit array loans](../design/decisions/explicit-array-accessors.md)
apply after a slice is available. None resolves type argument admission.
