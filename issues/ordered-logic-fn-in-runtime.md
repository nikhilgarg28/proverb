# A runtime function cannot restate a fact about its own `Ord` bound

- **Kind:** task
- **Status:** open
- **Rules:** `logic.fn`

## Goal

A library can name a predicate over the order of its elements once and use
the name in the contracts and locals of its runtime functions.

## What happens now

The type of `_same` is the type of `u`, yet the check fails with P0200, "the
term does not have the expected logical type":

```proverb
use std::logical::{Model, ModelOf, TotalOrder};

logic fn below<T: ?Discard + Model + Ord>(x: Snap<T>, y: Snap<T>) -> Prop {
    <ModelOf<T> as TotalOrder>::le(T::model(x), T::model(y))
}

fn keep<T: ?Discard + Model + Ord>(s: &T, u: @(below<T>(snap!(s), snap!(s)))) {
    let _same: @(below<T>(snap!(s), snap!(s))) = u;
}
```

The same `let` works between logic fns. Writing
`logic fn below<T: ?Discard + Model>(..) where ModelOf<T>: TotalOrder`
instead stops with P0300.

`std/slice/slice.prvb` and `std/slice/sort.prvb` therefore pass the order as
a closure, written out in full at each use.

## Required behavior

The program above checks. The local's type and the parameter's type name the
same evidence for `T: Ord`.

## How it is verified

The program above becomes an accepted litmus example, with a rejected one
that names a different predicate.

## Log

### 2026-12-23, the heapsort for unstable slice sorts

Met while writing its contracts.
