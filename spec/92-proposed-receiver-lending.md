# 92. Proposed automatic receiver lending

[Draft RFC 0092](../design/rfcs/0092-receiver-lending.md) adds a fallback
to [dot lookup](06-operations.md#dereference). It depends on the
[block form of using](32-proposed-using-blocks.md) and the canonical
lending accessors. The draft introduces no expression for entering a scope.

## Selection

r[ops.receiver.lend]
For a runtime method call `p.m(args)`, try ordinary receiver lookup first,
including the full existing `Deref` or `DerefMut` search. Match the
written receiver type of a method, including a wrapped `self`. A method
requiring a handle is not a direct match on its owner. Only if no
receiver matches, try the shared lending accessor on the original place,
then the exclusive one on a writable place. A receiver temporary is
materialized once under ordinary temporary rules. No lending search
starts on intermediate dereference targets.

For each attempt select the canonical `Lend::lend` or `LendMut::lend_mut`
by declaration identity. The accessor returns a place of a type S that
implements `Scope`. Under a fresh rigid `k: S::Key`, perform ordinary
method lookup on `S::Inside<k>` with further lending disabled. Include
methods declared on an owner with that exact receiver type. Use only
visible members and declared generic evidence. A missing conversion or
receiver match advances the search. The first matching tier wins.
Ambiguity within a tier is an error. Check argument types, moves, holds,
permissions, proofs and scope exit for that selection. Failure never
selects a later tier. A second written dot starts a new lookup.

r[ops.receiver.only]
This adjustment applies only to a method receiver. It does not project
fields, supply arguments, enter an arbitrary scope, convert `&p` in a
value position, initialize a capture or change a function address.
Qualified calls have explicit arguments. The compiler recognizes the
two lending protocols and `Scope`, with no knowledge of any particular
inside type, key or token. To choose a different extent or force a
conversion, write `using p.lend() as r { ... }` or its mutable form.

## Elaboration

r[elab.receiver.order]
Evaluate the receiver once at its ordinary evaluation point. Keep its
place, including evaluated projections, or bind the temporary. Enter
the selected scope before evaluating the method arguments. Substitute
the inside binding as receiver. Bind it mutably when the selected call
requires exclusive access, as in `using x.lend_mut() as mut r { ... }`.
Preserve earlier evaluated operands,
including their modes and pending cleanup, without evaluating them
again. Never hoist entry out of a conditionally executed operand, branch,
loop iteration or callback invocation. Nest overlapping scopes in order
of entry. Discharge the most recently entered one first.

r[elab.receiver.extent]
Start with the selected call. If its result or outstanding dependent
state needs the fresh key, extend through the next enclosing consumer in
the same expression. Close at the first complete consumer for which the
result, outstanding places, proofs, obligations and surviving bindings
are independent of the key and dependent temporaries can be cleaned up.
A consumer includes the continuations of pattern bindings it introduces.
A place result carries its loan through the last access in its consumer,
including assignment and restoration even for a plain scalar. For example,
`x.deref_mut() = 4u32` becomes
`using x.lend_mut() as mut r { r.deref_mut() = 4u32; }`. Nested
loans close in stack order. Decide boundaries on typed terms before
erasure. Never extend a loan to repair a later failed proof, overlap or
cleanup. A stored key in an outer place is an escape. Extending the loan cannot
make that storage legal.

A `let` initializer ends before the binding is available. A statement,
return operand, branch-local result or closure result cannot export a
fresh loan. For a loan created in the scrutinee, `match` and `if let`
include their arms when the pattern needs the key. For a loan needed by
the head of a `for`, the consumer includes the iterator's lifetime, body
and loop exits including `else`. A condition evaluated repeatedly acquires
its loans afresh on each evaluation. No inferred loan spans subsequent
statements. An existing caller-supplied key remains subject to its own
scope.

r[elab.receiver.exit]
Insert the ordinary `using` cleanup on success and each exiting `?`,
`return`, `break` and `continue`. Drop dependent temporaries before
returning the pinned permission and releasing the hold. Continue a
loop without exiting a scope that still owns its iterator. Apply
the ordinary exit checks to every path, including zero iterations.
A result containing an item tied to the fresh key cannot escape even
when wrapped in an option or hidden behind a callable.

## Existing rules

The fallback follows `ops.deref.dot` and uses `fn.method.receiver`.
It preserves the meaning of a borrowed argument, all existing `for`
heads and the in-place iterator case. There is no implicit scope entry
on a value merely because its type implements `Scope`. Only an inserted
or written `using` calls the scope protocol.
