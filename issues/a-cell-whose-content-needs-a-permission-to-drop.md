# A cell can't be dropped where its content's `drop` needs a permission

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `cell.holds`, `values.drop.contract`

## Problem

`Option<Guard>` is dropped at the end of its scope with the permission that `Guard`'s `drop` asks for. A
`Cell<Guard>` is refused there with P0311, "this value cannot be discarded":

```rust
use std::cell::Cell;

struct Guard {}

impl Drop for Guard {
    type Needs = Globals;
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Self::Needs, &mut Self::NeedsMut) gives(Self::Gives) {}
}

fn main() -> u32 needs(Globals) {
    let _c = Cell::new(Guard {});
    42
}
```

By `cell.holds` a cell is cleaned up as its content is, so this should pass. It refuses a correct program and accepts no
wrong one. `into_inner` takes the content out, which is then dropped as usual. A content whose `drop` needs nothing
works.

## Log

- 2026-12-31: found in the review of the pull request that builds `PrimitiveCell`, `Cell` and `Atomic`.
