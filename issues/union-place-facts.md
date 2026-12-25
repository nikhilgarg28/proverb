# What a match on a union in place tells about its value

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, on a decision card, 2026-12-25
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

### 2026-12-25, later
Asm code does need it. In a block no copy of a register can be made, so
`mov(&mut rax, rcx)` reads what `rcx` holds in place, and without the fact
nothing is known of `rax` after it. Asked of the owner on a decision card.
The build of asm code goes on with (a), in the Lean model and the compiler:
`select p as V using t as h; s` gives the names of the payload's fields and
`h: @(p === V(y..))`, by the premise that `case` on a place has. If the answer
is (b), that part is taken back. With (a), `core.check.select` and the
syntax of `select` in chapter 13, and `elab` in chapter 14, need the new
form.

### 2026-12-25, the owner's answer
"Yes, same as an enum", which is (a). The build stays as it is. The text of
`core.check.select`, `select` in chapter 13 and `elab` in chapter 14 follow in
a design change of their own.
