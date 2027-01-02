# 90. Proposed specialization and lowering validation

Draft [RFC 0090](../design/rfcs/0090-lowering-validation.md). This
chapter would supplement the generic compilation rules in chapter 17.

r[lowering.dispatch]
Before publishing executable code or reusable lowered code, the compiler
must validate that each generic dispatch operation it emits realizes the
application selected by checked Core in the current instance. This includes
the target of every generic call, even with no bounds, and the evidence
supplied by an ordinary call to a bounded generic function.
A mismatch is a compiler failure. It cannot change the source verdict.

## What constitutes a match

Start with the checked declaration and site, its ordered type and evidence
substitution, and the member if any. Use declaration identities and
ordinary type arguments, including the receiver and the member's own
arguments. Resolve an associated type through its checked evidence.
Apply `elab.generic.identity` before discarding logical information.
Preserve the selected implementation, its substitution and its ordered
runtime requirements. Equal layouts, logical images or table types alone
cannot establish a match.

Check the actual destination declaration, ordered substitution, strategy
permitted at this use, calling convention and argument modes. Bind the
entry to the checked body or authorized template for that instance,
including at roots, exports and function addresses. For a trait value,
check the static tables and record at construction. The payload and
each binder's record and tables must originate from the same opening
and corresponding position of that value (`gen.any.compile`).

For an abstract application, the operand must originate from the formal
bound for that receiver, trait and arguments, following checked supertrait
projections. Number distinct formal applications before substituting
actual types. A shared body's formal positions remain fixed even when
two positions receive the same actual evidence. Repeated paths to the
same application may share a position when their runtime evidence agrees.

For a concrete application, a direct entry must name the selected member
instance, including a selected default. A table must supply that instance
in the declared member position. An adapter or generic thunk must bind
the same fixed arguments and forward the remaining arguments in order.
Check each forwarding edge against the destination's formal requirements
under the call substitution. A projected operation must use the required
table and declared entry. Checking which associated layout or drop entry
is selected does not establish its implementation's correctness.

Validate actual operands and their final bindings, including table
initializers and relocations. A record of the intended operation alone
is insufficient. Missing, duplicate or unused choices for required
positions, unknown origins and unresolved references prevent publication.
The compiler may reuse validation only while the validated operations
and all inputs to their checks remain unchanged. A changed link must
validate the new bindings before use.

## Boundary examples

In `direct.accept.prvb`, both targets have the same type. Binding the
call of `first<bool>` to the checked body of `second<bool>` fails even
when the linker and planner agree on a label for the wrong body.

In `forward.accept.prvb`, take the formal tables in declaration order.
The following are alternatives for the same valid source program.

| Candidate | Verdict |
|---|---|
| Shared `forward` passes table 1 to `second` | Accept |
| It passes table 0 with the same runtime layout | Reject the lowering |
| A specialized call resolves to the `Read<u64>` implementation for `bool` | Accept |
| The correct symbolic call is relocated to the `Read<u32>` implementation | Reject the link |

In `substitute.accept.prvb`, the first call supplies the two distinct
tables in formal order. The second may supply the same table twice.
Removing either argument from the shared calling convention fails validation.
