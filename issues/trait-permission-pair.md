# Must a user trait declare both borrowed permission types?

- **Kind:** decision
- **Status:** open
- **Blocks:** the declaration rule for user traits with one borrowed associated type and the expected outcome of the existing Task example
- **Rules:** `gen.trait.perm.modes`, `gen.trait.perm`, `fn.closure.needs.type`

## Question

May a user declare a trait like the one in
[the accepted Task case](../litmus-packages/closure-needs/exclusive-by-the-trait.accept.json)?

```proverb-loose
trait Task {
    type N: ?Discard + Fungible;
    fn run(&mut self) -> u32 needs(&mut Self::N);
}
```

[RFC 0133](../design/rfcs/0133-closures-with-needs.md) assigns a closure
entry to the unique associated type that the method takes in its mode.
The example uses that rule with just `N`. [RFC 0049](../design/rfcs/0049-drop-contracts.md)
says every trait of this kind has the same two types. Both require
borrow mode and exact signature agreement once a method is declared.

## Options

1. Require the pair for the library interfaces named by RFC 0049.
   Keep ordinary user trait declarations general. Authors can adopt the
   same pair for generic composition or use one associated type for a
   fixed mode. The Task example stands. This narrows the scope of
   [the two-type decision](../design/decisions/borrowed-permissions-are-stated-in-two-types.md).
2. Require the pair on every such trait, including Task. This preserves
   the universal reading of [RFC 0049 as accepted](../design/decisions/rfc-0049-accepted.md).
   It requires changing the [RFC 0133 example](../design/decisions/rfc-0133-accepted.md)
   to declare both types and carry the empty shared entry through the
   generic caller. A lone `&mut Self::N` would be rejected.

I recommend the first option. It keeps the standard interfaces uniform
and lets the existing mode check handle user-defined operations.

## Log

### 2026-12-28, PR #933

The declaration question is independent of the behavior of a method
that has the pair. PR #905 still includes the Task example. The other
[exclusive closure case](../litmus-packages/closure-needs/exclusive.reject.json)
calls `sum`, whose own shared `Abort` conflicts with the adapter's
exclusive loan. That rejection alone cannot identify the rule for
accepting a closure at `map`. Neither example has been changed.

### 2026-12-28, checking the generic callers on PR #933

Two other accepted examples need attention under **either** answer for
user traits. Both use the standard library's `Mapper`. Its method
`apply` borrows `&Self::Needs` and `&mut Self::NeedsMut` under
[RFC 0049](../spec/49-proposed-drop-contracts.md). In a generic body,
the shared projection tells us nothing about the mutable one.

- [A bound naming Abort](../litmus-packages/closure-needs/needs-given-by-bound.accept.json)
  fixes `Needs = Abort`. Both closures at the call site can satisfy that
  bound, even the one that needs nothing. Inside `once`, however, the
  generic call to `f.apply(1)` lacks a source for `&mut F::NeedsMut`.
- [Forwarding a generic mapper](../litmus-packages/closure-needs/generic-forward.accept.json)
  omits the same requirement both on `through` and on the closure that
  invokes `f`. The closure needs to declare what it forwards.

The examples remain unchanged in [#905](https://github.com/nikhilgarg28/proverb/pull/905).
The [Mapper declaration in #906](https://github.com/nikhilgarg28/proverb/blob/06e58653f4670210335f76260e95cade0c4cf2c6/std/iter/api.prvb)
has both entries and no default. I recommend adding `NeedsMut = ()`
to the otherwise fixed bound in `once`, and forwarding
`&mut F::NeedsMut` through both headers in the second example. This keeps
the results and exercises both ways to supply the missing requirement.
The examples still carry their original expectations pending permission
to migrate them.
