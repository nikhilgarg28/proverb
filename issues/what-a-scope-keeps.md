# May a `using` block pass a value from its start to its end?

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0215, accepted 2026-12-30
- **Blocks:** the lock block of `Mutex`
- **Rules:** `ops.using.kept`

## Question

Is [RFC 0215](../design/rfcs/0215-what-a-scope-keeps.md) accepted? Taking a lock gives a right that has to be handed back
when the lock is released. Today a scope has no place for it between `enter` and `exit`. The RFC gives the traits `During`
and `DuringMut` a type `Kept` for such a value.

**Recommendation:** accept it. It needs no new trust, and a scope that keeps nothing writes `()`.

## Log

- 2026-12-30: the owner chose the type `Kept` over two trusted functions in std that would hide the right and bring it
  back ("Yes, add `Kept` to the scope traits").
- 2026-12-30: the owner accepted RFC 0215 ("Accept it").
