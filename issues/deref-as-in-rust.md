# Following a type to its value as Rust does

- **Kind:** decision
- **Status:** open
- **Blocks:** writing `*x`, and the spelling of [RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192)
- **Rules:** `ops.deref.star`, `ops.deref.written`, `ops.deref.auto`, `ops.deref.coerce`, `ops.deref.trait.shows`

## Question

Should Proverb accept [RFC 0229](../design/rfcs/0229-deref-as-in-rust.md)? It follows a type to its value as Rust does, in place of
the way of Zig that [RFC 0148](../design/rfcs/0148-deref.md) has.

## Options

1. **All of it.** *Recommended:* `*x`, a dot and an index that follow any number of types, and `&b` followed at an argument.
2. **All but the argument.** `width(&b)` for a box stays an error, and is written `width(&*b)`. A call then shows which of the two is lent.

## Log

### 2026-12-31, asked for

The owner, on the draft of RFC 0227: "First of all, we should move over to rust syntax for pointer dereference and broader deref trait - so it reads more like
rust. No point in keeping separate spelling."
