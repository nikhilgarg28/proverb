# Which logical argument does a transport proof replace?

- **Kind:** decision
- **Status:** open
- **Blocks:** a unique result type or justified rejection for repeated arguments in `t by h`
- **Rules:** `logic.transport`, `logic.eq.replace`

## Question

Given `t: Pair<n, n>` and `h: @(n === m)`, what is the type of
`let u = t by h;`? Replacing either occurrence is sound. The two results
`Pair<m, n>` and `Pair<n, m>` are different types, even under the proof.
The [example](../litmus/perm-struct/transport-repeated.open.prvb) has
no expected result type at the transport.

[Chapter 80](../spec/80-proposed-permissions-as-structs.md) says that each
proof replaces one logical argument. [RFC 0120](../design/rfcs/0120-remove-rewrite.md)
requires identity and restricts replacement to the value's own type
arguments. Neither specifies a position when the same term occurs twice.

## Options

1. Use the expected result type to identify changed positions. Without
   one, accept only a unique resulting type. Require a separate proof
   for each changed position, so two uses of `h` can produce
   `Pair<m, m>`. A type annotation can select either single change.
2. Use the first matching position in declaration order, once per
   argument. A single `h` produces `Pair<m, n>`. An annotation asking for
   just the second change cannot select it.
3. Replace all matching positions with one proof. A single `h` produces
   `Pair<m, m>`. This changes the one-argument wording and prevents a
   single change unless another selection mechanism is introduced.

The first two preserve [RFC 0080](../design/decisions/rfc-0080-accepted.md)
and [RFC 0120](../design/decisions/rfc-0120-accepted.md). The third amends
RFC 0080. All keep transport explicit, preserve the value and require
proof of identity for every change. None permits rewriting nested types
or changing an index based on an address comparison.

## Log

### 2026-12-28, grounding review for PR #933

The two derivations differ only in the selected position. They prevent
a proof of uniqueness for the unannotated expression. The proof of an
already selected replacement and the check against a stated result type
can proceed independently of this choice.
