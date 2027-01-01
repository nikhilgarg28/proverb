# A type whose model isn't known passed for `Nat`

- **Kind:** soundness
- **Status:** closed
- **Closed by:** the fix in the core and its Lean model, 2026-12-31
- **Blocks:** nothing
- **Rules:** `core.check.trait`, `core.any.open`

The core and the Lean model had the same mistake, so the comparison of the two didn't show it.

A trait's laws depend on the model types of its arguments. Where the core found neither a model nor a snapshot type, it took `Nat`. A law
about the type then counted as one about numbers, while a generic function that names the type sees more of it. There were four ways to such a type:

- `open` of an `Any<|C: One<T::Item>| u32>` in a function over `T`: the bound was read with only `C` in scope, so `T::Item` had no meaning.
- `One<<<T as A>::X as B>::Y>`: the core has variables for the associated types of a parameter, but not for theirs.
- A type nested more than 64 deep, where the core stops reading. A function over `T` that names 40 levels around `T` still reads them.
- `Made<(T, No)>`, where nothing is of the type `No`: a function over `T` knows that the tuple has no values, but at a function pointer
  for `T` the tuple had no model, and `0` counted as a value of it.

With `trait One<M>`, whose law says that `M` has one value, and `T::Item = ()`, the law of `()` counted for all numbers and gave `0 === 1`.

## Log

### 2026-12-31, found and fixed

Found in the review of RFC 0220; the third way was found in the review of the fix. The bounds are now read in the scope of the body, and nothing
stands in for a model that the core doesn't have, not even for a function's. Such a type may still be the argument of an interface whose declaration
says nothing about it (`Kernel.idleParam`), so a struct that holds a function keeps its implementations. Next to it: two `open`s in separate arms could bind one name, and the
declarations then gave each the bounds of both. A body's opened types now have different names.
