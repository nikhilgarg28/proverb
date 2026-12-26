# Can a closure borrow, shared, whatever else its body uses?

- **Kind:** decision
- **Status:** open
- **Blocks:** nothing
- **Rules:** `fn.capture.all`, `syntax.capture.entry`

## Question

[RFC 0123](../design/rfcs/0123-closures-list-what-they-use.md) has a closure
list everything it uses. The owner wants a catch-all for shared mode later:
`[&] |x| ..` borrows, shared, whatever else the body uses. What an entry takes
by `&mut` or by value is still listed, as in `[&, &mut sum]`.

It isn't part of RFC 0123. `[&]` is a parse error there, so adding it later
changes no program.

## To decide

1. **Do facts come along?** Under RFC 0123 a fact is listed. With `[&]` the
   body could know the facts around it that are about unchanged variables, or
   they could still be listed. The first is what makes `[&]` short for a body
   that indexes. It also hides which facts the closure depends on.
2. **Which permissions?** One would be borrowed for each call in the body that
   needs one shared and doesn't find it in the closure.
3. **Copied values.** `[&]` borrows a `u32` that `[n]` would copy, so such a
   closure can't be stored, and `n` can't change while the closure lives.

## Prior art

C++ has `[&]` and `[=]`. Mojo (`{imm}`) and Carbon have a catch-all as well.
Those two are from memory and not checked against their documents.

## Log

### 2026-12-25, raised

The owner asked for this issue while settling the form of RFC 0123.
