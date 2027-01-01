# Two places that an accessor returns can't be lent on as one tuple to a generic function

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `values.place.tuple`

## Problem

`both` returns two places, and lending them on to a function that is generic over the tuple's type ends in the internal
error P0907 (`core.check.call`, "the place passed for t is not whole"):

```rust
trait Tick {
    fn peek(&self) -> u32;
}

impl Tick for u32 {
    fn peek(&self) -> u32 {
        self
    }
}

impl<A: Tick, B: Tick> Tick for (A, B) {
    fn peek(&self) -> u32 {
        self.0.peek().wrapping_add(self.1.peek())
    }
}

struct S {
    a: u32,
    b: u32,
}

impl S {
    fn both(&self) -> (&u32, &u32) {
        (self.a, self.b)
    }
}

fn g<T: Tick>(t: &T) -> u32 {
    t.peek()
}

fn main() -> u32 {
    let s = S { a: 40, b: 2 };
    g(&s.both())
}
```

It should return 42. The program is refused, so nothing wrong runs.

## Log

- 2026-12-31: found in the review of the pull request that builds `PrimitiveCell`, `Cell` and `Atomic`. It does not
  come from cells: main at 45dac836da does the same.
