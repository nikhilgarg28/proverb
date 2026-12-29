# Logical order signatures

The [logical comparison rules](07-generics.md) define partial and total orders up
to equivalence. These are the signatures of the target interfaces
in [std::logical](../std/logical.prvb). The proofs apply to models
independently of the runtime comparisons used by [slices](slice.md).

```
use std::logical::{Equiv, PartialEquiv, ModelOf};

pub trait PartialOrder: PartialEquiv {
    logic fn le(a: Self, b: Self) -> Prop;

    logic fn le_trans(a: Self, b: Self, c: Self, ab: @(Self::le(a, b)), bc: @(Self::le(b, c))) -> @(
        Self::le(a, c)
    );

    logic fn le_antisym(a: Self, b: Self, ab: @(Self::le(a, b)), ba: @(Self::le(b, a))) -> @(
        a == b
    );

    logic fn le_of_equiv(a: Self, b: Self, eq: @(a == b)) -> @(Self::le(a, b) && Self::le(b, a));
}

pub trait TotalOrder: Equiv + PartialOrder {
    logic fn le_decidable(a: Self, b: Self) -> @(Self::le(a, b) || !Self::le(a, b));

    logic fn le_refl(a: Self) -> @(Self::le(a, a));

    logic fn le_total(a: Self, b: Self) -> @(Self::le(a, b) || Self::le(b, a));
}

impl PartialOrder for Nat
impl PartialOrder for Int
impl PartialOrder for bool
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
    pub logic fn order_le(a: Nat, b: Nat) -> @(<Nat as PartialOrder>::le(a, b) <==> a <= b);
}

impl Int {
    pub logic fn order_le(a: Int, b: Int) -> @(<Int as PartialOrder>::le(a, b) <==> a <= b);
}
```

## Tuple order

The [tuple implementations](../std/tuple.prvb) cover the arities
of [RFC 0064](../design/rfcs/0064-tuple-comparison-arity.md). All have
the signatures above at the indicated `Self`. For each arity from 3
through 12 every component has the same bound as the two shown here.

```
impl PartialOrder for ()
impl<A: ?Discard + PartialOrder> PartialOrder for (A,)
impl<A: ?Discard + PartialOrder, B: ?Discard + PartialOrder> PartialOrder for (A, B)
impl TotalOrder for ()
impl<A: ?Discard + TotalOrder> TotalOrder for (A,)
impl<A: ?Discard + TotalOrder, B: ?Discard + TotalOrder> TotalOrder for (A, B)
```

Unit compares equal to itself. A singleton uses its element's order.
For a pair, `le(a, b)` is

```
A::le(a.0, b.0) && (A::le(b.0, a.0) ==> B::le(a.1, b.1))
```

The second comparison matters precisely when the first components
are equivalent. A longer tuple uses the same rule with its prefix as
the first component and its last element as the second. This grouping
preserves the conjunction used for tuple equivalence.

The proposed `le_decidable` law gives a proof by cases for this
particular order. For example, `le_total(a, b)` gives at least one
direction. Even given the forward direction, the proof needs to
distinguish a tie from a strict comparison to determine whether the
second component matters. Implementations prove the cases. This law
provides no runtime value. Its [placement is open](../issues/logical-order-cases.md).

## Runtime comparison and model order

The [four outcomes](07-generics.md#gen.std.compare) specify the method
of `PartialOrd: PartialEq where ModelOf<Self>: PartialOrder`, including
the case of an unordered pair. The inherited relation supplies every
comparison in the total contract as well. Given facts from calls on the
same operands, `std::cmp::compare_agreement` proves the two results agree.
The proof takes the existing results and their postconditions, so it
executes neither comparison.

```proverb
use std::cmp::{Ord, Ordering, compare_agreement};

fn agreement<T: ?Discard + Ord>(a: &T, b: &T) -> (r: (Option<Ordering>, Ordering))
    gives(@(r.0 === Some(r.1)))
{
    let p # hp = a.partial_cmp(&b);
    let c # hc = a.cmp(&b);
    let same = compare_agreement<T>(model!(a), model!(b), p, c, hp, hc);
    (p, c)
}
```

The [runtime order trait](07-generics.md) requires an order on the
model. A caller can use its laws without making a runtime comparison.
The proof that `cmp` returns the direction of that order is a separate
obligation.

```
pub trait Ord: Eq + PartialOrd where ModelOf<Self>: TotalOrder {
    fn cmp(&self, other: &Self) -> (r: Ordering)
        gives(@(match r {
            Ordering::Less =>
                <ModelOf<Self> as PartialOrder>::le(self, other)
                    && !<ModelOf<Self> as PartialOrder>::le(other, self)
                    && !(self == other),
            Ordering::Equal =>
                self == other
                    && <ModelOf<Self> as PartialOrder>::le(self, other)
                    && <ModelOf<Self> as PartialOrder>::le(other, self),
            Ordering::Greater =>
                <ModelOf<Self> as PartialOrder>::le(other, self)
                    && !<ModelOf<Self> as PartialOrder>::le(self, other)
                    && !(self == other),
        }));
}
```

The three arms spell out the [runtime contract](07-generics.md#gen.std).
In the equal arm a client can use either inequality directly. The
strict arms each rule out the reverse inequality and equivalence.
The fields of two equivalent values may differ. In particular, a search
hit need only be equivalent to its key. No arm gives exact equality of
the operands.

For example, an implementation that swaps `Less` and `Greater` can
still recognize every tie. It fails the direction proof for every
strict pair. The implementation must establish the corresponding
arm on every return path.

## Order on option and result models

```
impl<T: ?Discard + PartialOrd> PartialOrder for ModelOf<Option<T>>
impl<T: ?Discard + PartialOrd, E: ?Discard + PartialOrd> PartialOrder for ModelOf<Result<T, E>>
impl<T: ?Discard + Ord> TotalOrder for ModelOf<Option<T>>
impl<T: ?Discard + Ord, E: ?Discard + Ord> TotalOrder for ModelOf<Result<T, E>>
```

The implementations compare variants
first, following the same order as Rust.

| Left | Right | When the left is less than or equal to the right |
| --- | --- | --- |
| `None` | any option | Always |
| `Some(x)` | `None` | Never |
| `Some(x)` | `Some(y)` | The payload order gives `le(x, y)` |
| `Ok(x)` | `Err(y)` | Always |
| `Err(x)` | `Ok(y)` | Never |
| `Ok(x)` | `Ok(y)` | The success order gives `le(x, y)` |
| `Err(x)` | `Err(y)` | The error order gives `le(x, y)` |

The laws operate on models, so comparing a pair never consumes its
payloads. For example, antisymmetry on two `Ok` values needs both
directions of the success comparison and yields equivalence of the
results. For an `Ok` and an `Err`, one direction is impossible.
