# Source `store` leaves a block's bytes alone, and the Lean model's store writes them

- **Kind:** soundness
- **Status:** open
- **Blocks:** nothing
- **Rules:** `corp.trait`, `mach.model`

## Question

Can a `Corp` whose books speak of a block's bytes get out of step with the
model? A `View` shows `Block.bytes`, so the books may depend on them. The
condition that `store_at` asks for is proved with the memory of source's
`stored`, which changes records and no byte. The step in the Lean model writes
the encoding of the value. Books such as "the bytes are still those of a fresh
block" survive every step in source, and not the model's.

Either the bytes leave the `View`, or the trait asks that books do not depend
on them, or source's `stored` writes them.

## Log

### 2027-01-01, found in the review of RFC 0247

Read from the code. No program was found that proves something false with it,
and `Heap`'s books do not mention bytes. RFC 0247 states its own step with the
bytes unchanged, which is what happens there, so it does not add to this.
