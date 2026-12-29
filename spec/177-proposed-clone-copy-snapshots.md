# 177. Copy clones preserve their snapshots

[RFC 0177](../design/rfcs/0177-clone-copy-snapshots.md) extends chapter 7
using the method conditions of [chapter 183](183-guarded-methods.md).

r[gen.std.clone.copy]
Every normal return of `Clone::clone` gives identity of the result's
model with the input model and evidence of the implementation's
`is_clone` relation on their snapshots, in input then result order.
These are two proofs about the same call. Both are required even when
the type can never be Copy.

```proverb
pub trait Clone: Model {
    logic fn is_clone(x: Snap<Self>, r: Snap<Self>) -> Prop {
        true
    }

    fn clone(&self) -> (r: Self)
        gives(@(r === self), @(Self::is_clone(snap!(self), snap!(r))));

    logic fn copy_exact<x: Snap<Self>, r: Snap<Self>>(
        h: @(Self::is_clone(x, r)),
    ) -> @(r === x)
    where Self: Copy;
}
```

For any two snapshots related by `is_clone`, the implementation must
prove their identity under `Self: Copy`. It may omit this law only
under `gen.trait.omission`. A supplied law repeats the condition,
including on a concrete Copy type. An abstract caller with the two
bounds can apply the law to the second proof. Model identity alone
does not suffice. Neither trait implies the other.

Handwritten and generated implementations restate the full contract.
The default imposes no representation constraint by itself. It grants
no exception to `logic.unfold.defaults`. An implementation relying on
the body to establish its postcondition must supply the predicate
it opens. The same rule applies to a trivial body.

Where provided, the free helper `std::clone::clone_from<T: Clone>`
gives `@(final!(dest) === source)` and
`@(T::is_clone(snap!(source), snap!(final!(dest))))`. The second
proof concerns the final destination after the mutable call ends.
