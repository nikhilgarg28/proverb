# Implementations' heads were compared as they are written

- **Kind:** soundness
- **Status:** open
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
