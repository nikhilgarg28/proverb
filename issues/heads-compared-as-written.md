# Implementations' heads were compared as they are written

- **Kind:** soundness
- **Status:** closed
- **Closed by:** the fix in the type checker, the core and both Lean models, 2026-12-31
- **Blocks:** nothing
- **Rules:** `gen.impl.coherence`, `core.check.trait`

Two implementations of one trait may not be for one type. The type checker, the core and the core's Lean model compared the heads as they are written, although types are compared after
normalization. `Snap<usize>` and `Snap<u64>` are one type where an address has 64 bits, so each of them got an implementation of its own:

```
impl Named for Tag<Snap<usize>> { open logic fn id() -> Nat { 1 } }
impl Named for Tag<Snap<u64>> { open logic fn id() -> Nat { 2 } }
```

A struct made with the one and read with the other proves `1 === 2`, from ordinary source.

## Log

### 2026-12-31, found

Found in the review of the fix for `two-implementations-for-one-type.md`.

### 2026-12-31, fixed

Heads are normalized before they are compared. A pair of types of the logic is apart only where nothing can make its forms and its terms one: `Program.logicalMeet` in the model,
`overlap.rs` in the core, `share_a_type` in the type checker. The core refuses what it can't tell apart, the type checker reports what it can.

The same review found that a head could name `<S::Item::Item as Tr>::Out` for a type `S` that a trait value hides, which evidence can compute. Only what no evidence computes may stand
there now (`Kernel.isAbstract`).

One core program was recorded with the wrong result, two generic implementations that are both for `List<bool>` when their parameter is `bool`, and is refused now.

Left: `(T, S<Snap<T>>)` and `(W<U>, S<Snap<U>>)` count as overlapping although no type is both, since the check doesn't look for circles through `Snap`. And the type checker doesn't compare heads that are trait value types (`Any<..>`). Two for one type are refused by the core, with its less helpful message.
