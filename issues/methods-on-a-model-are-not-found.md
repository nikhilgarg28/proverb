# Methods written on `ModelOf<..>` are not found

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `types.logical.model`

## Goal

An inherent implementation written for `ModelOf<W>` is accepted, but a call on
the model does not find its methods.

```proverb
use std::logical::{Model, ModelOf, Nat, Snap};
#[derive(Logical)]
pub struct N { n: Nat }
struct W { g: Nat }
impl Model for W {
    type M = N;
    logic fn model(s: Snap<Self>) -> N { N { n: s.g } }
}
impl ModelOf<W> { logic fn size(self) -> Nat { self.n } }
fn f(w: &W) needs(@(0 <= model!(w).size())) {}
```

`proverb check` reports P0203, "`N` has no method `size`". Written as
`impl N`, the same method is found. Either the call finds it, or the block is
refused with a message that says to write it on the model type.

A trait implemented for `ModelOf<W>` has the same trouble: `model!(w).size()`
gives P0203, "no declared bound of `<W as Model>::M` supplies the method".

## Out of scope

Looking a method up on the model type when it is called on `W` itself.

## Verification

The program above is accepted, or refused at the `impl`.

## Log

### 2026-12-30, the LevelDB port's gaps
Found while answering whether logic methods could be written on model types.
Tried on `main` at 116e56edf7.
