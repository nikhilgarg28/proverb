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
