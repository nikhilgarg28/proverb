# Does a `using` block have one lifetime, and is it the only way to make one?

- **Kind:** decision
- **Status:** open
- **Blocks:** nothing
- **Rules:** `ops.using.period`, `ops.using.period.one`, `ops.using.period.key`, `ops.using.period.only`, `life.block`, `core.check.enter.key`

## Question

`using (a.lend(), b.lend_mut())` makes a lifetime for each place. Can the whole
block have one? And should a lifetime be made in any other way than by
`using`?

## Options for one lifetime

1. The places that one head lends share a lifetime. A key type has its own
   `begin` and `end`, and `lend` only makes the reference
   ([RFC 0145](../design/rfcs/0145-one-lifetime-per-block.md)).
2. A group of places is lent, `(&a, &mut b).lend()`, as `life.lend.several` says today.
3. A lifetime for each place, as today.

## Log

### 2026-12-25, raised by the owner

The owner asked whether one `using` can have a single lifetime when it lends a tuple, "and
basically have lifetime be associated with using block", and whether the library
should expose new lifetimes only through `using`.

### 2026-12-25, agreed in substance

The owner agreed to both. The message they answered showed option 2 as the
spelling. Writing the rules led to option 1, which keeps today's spelling, so
the spelling is still to be confirmed.

### 2026-12-25, adversarial review

A review by a separate agent found that the first draft's rule for Core let a place
lent with `&mut` be read while it was lent. It proposed that a lent place is
released only with the proof that its lifetime is over. The RFC now does that, and
Core needs no new statement.

### 2026-12-25, decided

The owner chose option 1, and `using` as the only way to make a lifetime
([decision](../design/decisions/rfc-0145-accepted.md)). The issue stays open
until it is built.
