# A method cannot reuse a codec proof from its own needs clause

- **Kind:** task
- **Status:** open
- **Impact:** Heap exposes `convert_at<R, T, U>(a, g, p, old)` as a free function.

## Reproduction

The example below passed type checking and failed proof checking on the
first binding in the method. The diagnostic was P0200. The same failure
occurred with a small standard crate containing just the representation
module, with no Heap or allocator.

```proverb
use std::mem::representation::{Encode, Decode};

struct Cell<T: ?Discard> {
    value: T,
}

impl<T: ?Discard> Cell<T> {
    fn restore<R: ?Discard, U: ?Discard + Decode<R>>(self, old: Snap<T>) -> Self
    where T: Encode<R>
        needs(ok: @(U::accepts(T::encoded(old))))
    {
        let accepted: @(U::accepts(T::encoded(old))) = ok;
        self
    }
}

fn main() {}
```

The binding repeats the proposition of `ok` exactly. It should need no
unfolding, search or extra premise. Check how the signature and the body
select the `Encode<R>` dictionary supplied by the method's where clause.
A free function declaring `T: ?Discard + Encode<R>` alongside the other
type parameters can pass this evidence to the decoder.

Keep the five obligations on the free function when adding method syntax.
The positive control and each missing-premise case live in
`compiler/crates/testkit/tests/source_execution.rs`.

## Log

### 2026-12-22, PR #359

Reduced the failure to the method above. Kept the free function so clients
can use the conversion while method evidence is investigated.
