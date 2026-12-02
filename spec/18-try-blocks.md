# 18. Try blocks and their library protocol (proposed)

These rules and the marked revisions in chapter 6 are proposed by
[RFC 0002](../design/rfcs/0002-try-blocks.md). They are not accepted or
implemented. The declaration schema, laws and examples are in that RFC.

## Blocks and types

r[ops.try.block]
`try` is reserved. `try { body }` evaluates immediately as a value expression.
Normal completion wraps its tail with the destination carrier's
`Try::from_output`; a missing tail supplies `()`. An early propagation uses
`Try::from_residual`. Each constructor is called once on its selected path.
Neither path catches an abort or undoes prior effects.

r[ops.try.target]
A try block requires an expected carrier type from its surrounding type
annotation or declaration. That type implements the designated
`std::ops::Try`; its Output is the expected type of the tail. Inferring a
carrier by reversing an associated-type projection, examining variant names
or choosing an implementation from operands is not permitted. Absent an
expected carrier type, the block is rejected with a request for an annotation.

r[ops.try.residual]
For `e?`, the operand and destination implement Try and have the same
Residual type. Their Output types may differ. Definitional reduction and
ordinary logical-index equality apply; no implicit error conversion does.
Distinct nominal residual types are distinct propagation families even if
structurally equal. Sharing one residual type explicitly permits interoperation.

r[ops.try.control]
Within a function or closure body, `?` targets its innermost enclosing try
block, or that body's return destination if there is no such block. A nested
function or closure starts a new destination context. A try block changes
no target of return, break or continue; those exits bypass success wrapping.

## The interface

r[ops.try.interface]
Only an explicit coherent implementation of the designated `std::ops::Try`
permits a type to be an operand or destination of propagation. It declares
Output, Residual, a pure total snapshot view, and the by-value methods
branch, from_output and from_residual with the contracts in RFC 0002.
The methods require no additional ambient permissions or stronger
preconditions and grant no extra ambient permissions. The same requirements
apply to standard and user-defined types; matching member names is insufficient.

r[gen.assoc.discard]
An associated type declaration may be marked `?Discard`, permitting linear
instantiations and requiring generic uses to treat it as potentially linear.
Without that marker it requires Discard as an ordinary type parameter does.
Try permits linear Self and marks both Output and Residual this way. This
adds no type-parameterized associated type or reverse implementation search.

r[ops.try.laws]
Try::branch must return a branch whose tag and payload snapshot agree with
view of its input snapshot. Try::from_output and Try::from_residual must
return a carrier whose view is respectively Continue or Break of the input
snapshot. Implementations prove these postconditions by ordinary body
checking. The resulting round-trip laws hold for returning executions;
no snapshot fact supplies a permission, termination guarantee or new trust.

r[ops.try.standard]
Option<T> implements Try with Output T and a distinct NoneResidual;
Some continues and None breaks. Result<T,E> implements it with Output T
and ResultResidual<E>, an owning wrapper of E; Ok continues and Err breaks.
The constructors reverse these mappings. The wrappers have different nominal
identities, so absence is never silently converted to an error. Checked pure
Option::try_view and Result::try_view lemmas publish the respective mapping
equations; clients use them without unfolding file-opaque view bodies.

## Exits and joins

r[ops.try.cleanup]
Propagation evaluates its operand once and calls branch once. A breaking
payload is moved into the destination constructor before cleanup; the result
is retained for transfer. Normal completion similarly constructs the carrier
from its tail before cleanup. Both leave exactly the crossed scopes,
performing existing drops, Scope::exit calls and hold releases in reverse
declaration order. Each exit must have its required token, each released
borrowed place must be whole, and no local lifetime key may escape in either
payload. Scopes surrounding the destination remain active.

r[ops.try.join]
A try block's reaching exits satisfy the ordinary place and permission join
rules. Outer linear values may remain live only in a compatible state on
every reaching path; conditional outer moves acquire no new correlation
with the result's tag. Branch-specific facts survive only through existing
join/contract mechanisms. Linear obligations may instead be carried in a
result payload, without duplicating them or transferring a pinned scope token.
