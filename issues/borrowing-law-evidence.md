# A generic caller cannot forward a borrowing law through its explicit trait bound

- **Kind:** task
- **Status:** closed
- **Closed by:** checked proof arguments for laws depending on trait parameters
- **Blocks:** generic calls of equality compatibility laws in std borrowing
- **Rules:** `gen.trait.laws`, `core.check.trait`, `elab.evidence`

## Current API

[RFC 0183](../design/rfcs/0183-guarded-methods.md) puts the five laws on
`Borrow` itself. For example, `K: Borrow<Q> + Hash` and `Q: Hash` suffice to call
`<K as Borrow<Q>>::preserves_trace(x)`. An implementation repeats each
method's conditions. The examples below record the former API and the
original compiler limitation.

## Reproduction

Save this ordinary trait example as `law.prvb` and run `proverb check law.prvb`.
It needs neither the proposed `whenever` syntax nor a borrowing library.

```proverb
use std::logical::{ModelOf, Equiv};
pub trait Borrow<Q: ?Discard + Model>: Model {
    logic fn view(x: ModelOf<Self>) -> ModelOf<Q>;
}

pub trait BorrowEq<Q: ?Discard + Eq>: Eq + Borrow<Q> where ModelOf<Self>: Equiv, ModelOf<Q>: Equiv {
    logic fn preserves(a: ModelOf<Self>, b: ModelOf<Self>, h: @(a == b)) -> @(
        Self::view(a) == Self::view(b)
    );
}

logic fn use_law<Q: Eq, K: BorrowEq<Q>>(a: ModelOf<K>, b: ModelOf<K>, h: @(a == b))
    -> @(<K as Borrow<Q>>::view(a) == <K as Borrow<Q>>::view(b))
    where ModelOf<K>: Equiv, ModelOf<Q>: Equiv
{
    <K as BorrowEq<Q>>::preserves(a, b, h)
}
```

The call of `preserves` fails with P0312 even though the result states
the same proposition with `Self` replaced by `K`. Removing `use_law`
makes the declarations check. Removing the model bounds on `BorrowEq`
as well gives P0300, although they follow from the two `Eq` bounds.

## Required behavior

Check that the interface, call and expected proposition use the same
evidence after substitution. The example should check through Core.
Check the implied model requirements separately. Preserve rejection
of an attempted proof of the converse using only `preserves`, and of a
call that lacks the declared `BorrowEq<Q>` bound. Do not add a trusted
law, treat arbitrary equality dictionaries as identical or infer
`BorrowEq` from `Borrow` and `Eq`.

## Log

### 2026-12-27, PR #920

Reproduced all three outcomes with a driver built at `1a01af3` after
the [review](https://github.com/nikhilgarg28/proverb/pull/920#issuecomment-8109735255).
The related [library PR](https://github.com/nikhilgarg28/proverb/pull/913)
uses the repeated model bounds.

### 2026-12-27, std borrowing with RFC 0173

With the conditional declarations in `std::borrow`, save this as
`trace_law.prvb` and run `proverb check trace_law.prvb`.

```proverb
use std::borrow::{Borrow, BorrowHash};
use std::logical::ModelOf;
use std::hash::Hash;

logic fn trace_law<Q: Hash, K: BorrowHash<Q>>(x: ModelOf<K>) -> @(
    K::trace(x) === Q::trace(K::view(x))
) {
    <K as BorrowHash<Q>>::preserves_trace(x)
}
```

At `2ca1d76fe` the call fails with P0312. Binding the proof to a local
and returning `_` also fails with P0312. The checker accepts the law
implementations for singleton tuples and rejects a missing provider.
The [runtime client](../compiler/crates/testkit/tests/source-runs/borrow.prvb)
can call both `hash` and `borrow` through the same bound. Include this
forwarding case in the fix alongside `preserves`.

### 2026-12-27, proof arguments for generic laws

The interface for a law over two models can require a dictionary for
the trait argument as well as dictionaries for the receiver. Core's
ordinary interface parameters carry supertrait dictionaries of the
receiver. Elaborating the law as an erased proof argument after those
dictionaries lets the caller supply the selected implementation or
forward an existing proof. The declaration determines its proposition.

Both examples now check. The ordinary trait example also checks with
the implied model bounds omitted. The regression tests retain P0312
for the converse and P0203 for the missing bound. The standard client
exercises both directions of equality and order, the trace law, and a
second generic call instantiated at a concrete integer type.
