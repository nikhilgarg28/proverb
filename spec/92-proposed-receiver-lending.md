# 92. Explicit receiver lending

[RFC 0092](../design/rfcs/0092-receiver-lending.md) uses the
[block form of using](32-proposed-using-blocks.md) and the canonical
lending accessors. The key and capability belong to the written block.

## Selection

r[ops.receiver.lend]
Resolve `p.m(args)` on the written receiver using ordinary method and
dereference lookup. A missing method is an error. Never look for a method
on the inside of a lending scope on behalf of the caller. To call such a
method, write `using p.lend() as r { r.m(args) }` or
`using p.lend_mut() as mut r { r.m(args) }` on a writable place.
A direct method taking `&self` or `&mut self` keeps its ordinary meaning.

r[ops.receiver.only]
A receiver hold supplies no implicit conversion to a scoped handle.
Arguments, fields, captures and loop heads never trigger lending either.
The two accessor traits and their scopes follow `life.lend`. Neither
a method name nor an expected result type requests scope entry.

## Elaboration

r[elab.receiver.order]
Evaluate a lending block where it is written, including in an argument
or callback. Evaluate the place once on entry. Finish cleanup before
evaluating a later sibling operand. A loan around the entire call holds
the owner throughout evaluation of all arguments.

r[elab.receiver.extent]
The lexical block determines the extent of the loan. A chain or loop
using a handle must fit inside that block. No result carrying its fresh
key may escape, even into a binding used only in the next statement.

r[elab.receiver.exit]
Apply ordinary scope cleanup on each exit. Consume the pinned capability
before releasing the hold. After exclusive lending the owner contains
the final value. Facts about its original value cannot be reused without
proof. An inner loop's `continue` or `break` leaves a surrounding scope
open until control exits the block.
