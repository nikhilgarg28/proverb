# Logical order signatures

The [logical comparison rules](07-generics.md) define a total order up
to equivalence. These are the signatures of the checked implementations
in [std::logical](../std/logical.prvb). The proofs apply to models
independently of the runtime comparisons used by [slices](slice.md).

```
use std::logical::{Equiv, PartialEquiv, ModelOf};

pub trait TotalOrder: Equiv where ModelOf<Self>: PartialEquiv {
    logic fn le(a: Self, b: Self) -> Prop;

    logic fn le_refl(a: Self) -> @(Self::le(a, a));

    logic fn le_total(a: Self, b: Self) -> @(Self::le(a, b) || Self::le(b, a));

    logic fn le_trans(a: Self, b: Self, c: Self, ab: @(Self::le(a, b)), bc: @(Self::le(b, c))) -> @(
        Self::le(a, c)
    );

    logic fn le_antisym(a: Self, b: Self, ab: @(Self::le(a, b)), ba: @(Self::le(b, a))) -> @(
        a == b
    );

    logic fn le_of_equiv(a: Self, b: Self, eq: @(a == b)) -> @(Self::le(a, b) && Self::le(b, a));
}

impl TotalOrder for Nat    // le(a, b) is a <= b
impl TotalOrder for Int    // le(a, b) is a <= b
impl TotalOrder for bool   // false precedes true
```

For a logical type the model is the type itself. The explicit
`ModelOf<Self>` bound makes the equivalence operation available to the
laws. The two implications use that same operation. Given `a == b`,
`le_of_equiv` gives both inequalities. Given both inequalities, `le_antisym`
returns equivalence. This does not permit substitution by exact
equality (`===`).

## Numeric correspondence

The numeric carriers expose the meaning of `le` to a client that
cannot unfold another module's implementation. Both directions can
be used with symbolic operands.

```
impl Nat {
    pub logic fn order_le(a: Nat, b: Nat) -> @(<Nat as TotalOrder>::le(a, b) <==> a <= b);
}

impl Int {
    pub logic fn order_le(a: Int, b: Int) -> @(<Int as TotalOrder>::le(a, b) <==> a <= b);
}
```
