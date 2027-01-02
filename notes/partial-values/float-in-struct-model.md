# A float inside a struct or enum is read by its bits in proofs

Found on 2027-01-01 (Pacific) in the thread on partial values, on main at 39c9d12608. Nobody is fixing it yet: Nikhil said on 2026-12-25 that floats belong to someone else.

## The rule
`types.float.model` in `spec/60-proposed-floats.md` (RFC 0060): the snapshot of a float is its bits, and all NaNs have one model. `a === b` in a contract compares models. The model of a struct or enum is made from the models of its parts.

## What happens
For an `f32` alone the checker follows the rule. For an `f32` inside a struct or an enum it compares the bits.

Accepted, but should be refused, since the two fields can be NaNs with different bits:

```proverb
struct P { x: f32 }
fn p(a: P, b: P) needs(@(a === b)) gives(@(snap!(a.x) === snap!(b.x))) {}
fn main() {}
```

Accepted for the same reason:

```proverb
fn bits(x: Option<f32>, y: Option<f32>, a: f32, b: f32)
    needs(@(snap!(x) === Option::Some(snap!(a))), @(snap!(y) === Option::Some(snap!(b))), @(x === y))
    gives(@(snap!(a) === snap!(b))) {}
fn main() {}
```

Refused with P0312, but should be accepted:

```proverb
struct P { x: f32 }
fn q(a: P, b: P) needs(@(a === b)) gives(@(a.x === b.x)) {}
fn main() {}
```

```proverb
fn c(a: f32, b: f32) needs(@(a === b)) {
    let x = Option::Some(a);
    let y = Option::Some(b);
    let e: @(x === y) = _;
}
fn main() {}
```

The last one is accepted when `f32` is replaced by a parameter `T: Copy`.

## Generic code at `f32`
A fact that a generic function proves about `Option<T>` can't be used at `f32`. The caller reads the same equation in the other way, and the two don't match:

```proverb
fn same_opt<T>(x: &Option<T>, y: &Option<T>, a: &T, b: &T)
    needs(@(snap!(x) === Option::Some(snap!(a))), @(snap!(y) === Option::Some(snap!(b))), @(a === b))
    gives(@(x === y)) {}                       // accepted
fn use_it(x: &Option<f32>, y: &Option<f32>, a: &f32, b: &f32)
    needs(@(snap!(x) === Option::Some(snap!(a))), @(snap!(y) === Option::Some(snap!(b))), @(a === b))
    gives(@(x === y)) { same_opt(x, y, a, b); } // refused with P0312
fn main() {}
```

## Can it prove something false?
I don't know of a way. If a caller could take the generic fact above and read it by the bits, two different NaNs would have equal bits. In the forms that I tried, which are `same_opt` above, the same with a generic struct `W<T>`, and `Some(a) === Some(b)`, the checker refuses. In the draft for `finish` (PR 1360) it also refuses a trait implementation whose associated type is `Slot<f32>`, with P0200. This is a handful of trials, not a proof. A trait with an associated type and the conversions of RFC 0187 deserve more of them.

## The cause
The kernel reads the parts of a type through their models only where it thinks that a part has its own model. That test looks for structs with a `Model` implementation and misses floats, whose model the kernel has built in (`floatModel`).

- Rust: `holds_own` and `composed_model` in `compiler/crates/core/src/chapter13/kernel.rs`, `declares_own` in `founded.rs`, and `holds_own_model` in `lower.rs`
- Lean: `Program.holdsOwn`, `composedModel` and `Shape.holdsOwnModel` in `lean/Proverb/CoreSpec/Kernel.lean`
- The elaborator has its own copies: `own_holders` and `note_holder` in `compiler/crates/elab/src/from_typed.rs`, and `core_holds_own` in `from_typed/logic.rs`

I read this from the code and haven't tried a fix. PR 1349 changes `Kernel.lean` too, so a fix has to join with it.

## What waits for it
`Partible` for `f32` and `f64` with its conversion (piece D of partial values, PR 1360).
