# How does a stored closure use a permission?

- **Kind:** decision
- **Status:** open
- **Blocks:** the last step of RFC 0123, after which a closure lists everything it uses
- **Rules:** `syntax.closure.needs`, `fn.closure.needs`, `fn.closure.needs.about`, `fn.closure.needs.method`, `fn.closure.needs.type`, `fn.closure.needs.lent`

## Question

`map` and `filter` store their closure, and a stored value can't hold a
borrow. A capture list's `&Alive<k>` or `&Abort` is held
([RFC 0123](../design/rfcs/0123-closures-list-what-they-use.md)). How does a
closure given to `map` read through a `Ref`, or assert?

## Options

1. The closure says what each call has to supply, `|x| needs(&Alive<k>) { .. }`,
   as a function does ([RFC 0133](../design/rfcs/0133-closures-with-needs.md)).
2. The compiler keeps inferring it from the body, as today.
3. `next` takes what the closure borrows as ordinary parameters. This also
   covers borrowed data, and every iterator has to write them.
4. As 1, written in the capture list: `[r, needs &Alive<k>] |x| ..`.

## Log

### 2026-12-25, raised

The owner chose that `&` in a capture list means one thing, held for as long as
the closure lives, for data and permissions. That leaves stored closures
without a way to use a permission.

### 2026-12-25, extra parameters

The owner kept the rule that `needs` takes only `Fungible` types, so borrowed
data would need ordinary parameters on `Iterator::next`. The owner found that "a bit
wonky". Lending the data first, `using n.lend_mut() as r`, works today and
leaves `Iterator` alone.

### 2026-12-25, an RFC for `needs` on closures

The owner asked for this RFC, with an adversarial review that also looks for
simpler ways to reach the same goal.

### 2026-12-25, adversarial review

A review by a separate agent compared nine designs and chose option 1, with one
change: a closure with `needs` may also be passed to a function that only calls it. The RFC now says that. It
also led to option 4.

### 2026-12-25, decided

The owner chose option 1, with the block after the closure's parameters
([decision](../design/decisions/rfc-0133-accepted.md)). The issue stays open
until it is built.
