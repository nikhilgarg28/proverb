# What a match on a union in place tells about its value

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0140 (`core.asm.select`), accepted 2026-12-25, and its build
- **Blocks:** contracts of functions that read a union by `&`, or one that is not `Copy`
- **Rules:** `core.check.select`, `ops.union`

## Question

A `match` on an enum tells each arm what the value is: in the arm `Set(v)`,
`s === Set(v)` holds. A `match` on a union by value tells the same, through
`select o as V(x..) using t as h`. A match on a union in place does not:
`select p as V using t` only makes the payload usable, and the logic knows
nothing about it. So this function is refused, although it is right, and the
same function on an enum is accepted:

```
union Slot { Empty, Full(u32) }

fn read(s: &Slot) -> (v: u32)
    needs(@(matches!(s, Slot::Full(_))))
    gives(@(s === Slot::Full(v)))
{
    match s { Slot::Full(v) => v, Slot::Empty => unreachable(_) }
}
```

| # | Question | Options | Recommended |
|---|---|---|---|
| U1 | Should `select` of a place give the payload's names and `h: @(p === V(y..))`, as `case` on a place does? | (a) Yes: `select p as V using t as h; s`. (b) No, as today | (a). The fact already follows from `t`, so nothing new is trusted. A union then differs from an enum only in that its variant needs a proof. It changes the core syntax, both checkers and their exchange format |

A `Copy` union matched without a binding by reference does not need this: it
is copied and selected by value.

## Log

### 2026-12-25
Raised while building asm code (RFC 0121). A register is a `Copy` union that is
read by value, so that work does not wait for an answer.

### 2026-12-31
RFC 0140 already took option (a) as `core.asm.select`, which Nikhil accepted
on 2026-12-25. They confirmed the choice for slots (RFC 0216) on 2026-12-31. Both
core checkers and the elaborator now follow it, so the function above is
accepted.

### 2026-12-31, RFC 0216 Step 5

This also blocks the result contracts of `std::partial::Slot::get` and
`get_mut`. In job 827 the shared accessor below reached the return and
failed P0312 on the equality. The exclusive loan also needs the equality
for the restored slot. RFC 0216 accepts the API. The choice of how to
express the payload fact in Core is still U1 above.

```proverb-loose
use std::heap::Slot;

fn get<T: ?Discard + ?Send>(s: &Slot<T>) -> (x: &T)
    needs(@(matches!(s, Slot::Init(_))))
    gives(@(s === Slot::Init(x)))
{
    match &s {
        Slot::Init(v) => v,
        Slot::Uninit => unreachable(_),
    }
}
```
