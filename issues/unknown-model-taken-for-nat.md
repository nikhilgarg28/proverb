# A type whose model isn't known passed for `Nat`

- **Kind:** soundness
- **Status:** closed
- **Closed by:** the fix in the core and its Lean model, 2026-12-31
- **Blocks:** nothing
- **Rules:** `core.check.trait`, `core.any.open`

The core and the Lean model had the same mistake, so the comparison of the two didn't show it.

A trait's laws depend on the model types of its arguments. Where the core found neither a model nor a snapshot type, it took `Nat`. That is right
for a type that never has one, such as a function: no proposition speaks about a value of it. It is wrong for an associated type that the core can't
resolve yet, since the type has a model once the type parameters are known. There were two such places:

- `open` of an `Any<|C: One<T::Item>| u32>` in a function over `T`: the bound was read with only `C` in scope, so `T::Item` had no meaning.
- `One<<<T as A>::X as B>::Y>`: the core has variables for the associated types of a parameter, but not for theirs.

With `trait One<M>`, whose law says that `M` has one value, and `T::Item = ()`, the law of `()` counted for all numbers and gave `0 === 1`.

## Log

### 2026-12-31, found and fixed

Found in the review of RFC 0220. The bounds are now read in the scope of the body, and a model that isn't known is not in the logic. Next to it: two `open`s in separate arms could bind one name, and the
declarations then gave each the bounds of both. A body's opened types now have different names.
