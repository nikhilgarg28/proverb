# Two implementations for one type

- **Kind:** soundness
- **Status:** closed
- **Closed by:** the fix in the core and its Lean model, 2026-12-31
- **Blocks:** nothing
- **Rules:** `core.check.impl.founded`

Types are compared without the evidence in them, which is right only if a type has one implementation of a trait at most. So the core compares the heads of
implementations, and refuses an associated type in a head, since the comparison can't tell what it is.

The core and the Lean model looked for one only in some places. They missed it in a trait value type, and in what a type of the logic says of itself (`Snap<..>`, `ModelOf<..>`):

```
impl Named for Any<|S: Flag| -> (Ptr<S>, <u8 as Tr>::Out)>   // <u8 as Tr>::Out is bool
impl Named for Any<|S: Flag| -> (Ptr<S>, bool)>
```

Both are for one type. A struct with a proof about `T`'s implementation could be made with the one and read with the other, which gave `1 === 2`. The type checker refuses such a
head (P0236), so the program has to be written by hand in the core's form.

## Log

### 2026-12-31, found and fixed

Found in the second review of a draft about constants (RFC 0223, dropped). The search for associated types now goes into every part of a type (`Kernel.assocGoals`), for heads, for bounds and for
the associated types that an implementation gives.

The review of the fix found the same fault once more: heads were still compared as they are written, so `Snap<usize>` and `Snap<u64>`, one type to the logic, counted as two. That one can be
reached from Proverb source and has a record of its own (`heads-compared-as-written.md`), with a fix that builds on this one.
