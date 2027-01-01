# Following a type to its value as Rust does

- **Kind:** decision
- **Status:** closed
- **Closed by:** `design/decisions/rfc-0229-accepted.md`
- **Blocks:** writing `*x`, and the spelling of [RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192)
- **Rules:** `ops.deref.star`, `ops.deref.written`, `ops.deref.auto`, `ops.deref.coerce`, `ops.deref.limit`, `ops.deref.trait.shows`

## Question

Should Proverb accept [RFC 0229](../design/rfcs/0229-deref-as-in-rust.md)? It follows a type to its value as Rust does, in place of
the way of Zig that [RFC 0148](../design/rfcs/0148-deref.md) has.

## Options

1. **All of it.** *Recommended:* `*x`, a dot and an index that follow any number of types, and `&b` followed at an argument.
2. **All but the argument.** `width(&b)` for a box stays an error, and is written `width(&*b)`. A call then shows which of the two is lent.

A second question: should arithmetic follow a reference to a built-in number, so that `r + 1` works for an `r: &u32`? *Recommended:* yes, as in Rust. The result is a value, and the proof that it doesn't overflow is about what `r`
leads to. The alternative is an error that names `*r + 1`.

## Log

### 2026-12-31, asked for

The owner, on the draft of RFC 0227: "First of all, we should move over to rust syntax for pointer dereference and broader deref trait - so it reads more like
rust. No point in keeping separate spelling."

### 2026-12-31, review by a fresh session

It found no way to prove something false, and eight points. An implementation without a contract couldn't be built under the accepted rules. A reference's own method hid that of its value, unlike in Rust. What an argument is followed to
had no order. The search might not end. The list of decided examples that change was incomplete. The dependency on RFC 0227 was understated, and most examples wrote `Box` in a way that `std` doesn't have. All are changed in the
text. Nobody has reviewed these changes.

### 2026-12-31, a deep review with RFC 0227

A fresh session read both RFCs. For this one it found that an assignment wasn't among the places where a reference is followed, though Rust's usual list cursor needs it, and that neither text said what operators do with references. The first is changed
in the text. The second is split: comparisons are in RFC 0227, and arithmetic is the second question above. Nobody has reviewed these changes.

A second look found that a `let` may keep what a computed value leads to, as in `let p: &Point = &make();`, since the value now lasts to the end of the block, as in Rust. The example `computed-in-a-let` changed from refused to accepted.

### 2027-01-01, the owner makes both choices

"All look good", to a list with the alternatives: an argument is followed, and arithmetic takes the number that a reference leads to ([decision](../design/decisions/deref-as-in-rust.md)). The second is now the rule `ops.deref.operand`, for one shared reference to a built-in number, as in Rust. Accepting the RFC is still open.

A session that didn't write the new rule read it. It left out the other operand, so an operator that a type implements for `&u32` would have been missed. The rule now asks that both operands are built-in. No example shows this, since an implementation of an operator needs several model traits.

### 2027-01-01, accepted

"Yes I do, start the impl." The owner accepted this RFC and RFC 0227, and the rewriting of about 1,900 decided programs to the new syntax.
