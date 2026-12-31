# An own `PartialEquiv` on a model, proved by opening it, ends in P0907

- **Kind:** task
- **Status:** open
- **Rules:** `logic.hole`

## Problem

This correct program ends in an internal error, P0907 "let value does not have
its annotated type":

```proverb
use std::proof::Goal;
use std::logical::{ModelOf, PartialEquiv};
#[derive(Copy, Model)]
struct Par { n: u8, tag: u8 }
logic fn tr(x: u8, y: u8, z: u8, h: @(x === y), k: @(y === z)) -> @(x === z) { _ }
impl PartialEquiv for ModelOf<Par> {
    logic fn equiv(a: Self, b: Self) -> Prop { a.n === b.n }
    logic fn symm(a: Self, b: Self, h: @(a == b)) -> @(b == a) { prove!(_) by |g: Goal| g.open(names!(<Self as PartialEquiv>::equiv)).check() }
    logic fn trans(a: Self, b: Self, c: Self, h: @(a == b), k: @(b == c)) -> @(a == c) {
        let e: @(a.n === b.n) = h;
        let g: @(b.n === c.n) = k;
        let r: @(a.n === c.n) = tr(a.n, b.n, c.n, e, g);
        r
    }
}
```

## Goal

The program is accepted, or refused with an error that says what to change.

## Log

### 2026-12-31, filed

Found in the review of PR 1172. The error is on `trans`. It fails in the same way before that change.
