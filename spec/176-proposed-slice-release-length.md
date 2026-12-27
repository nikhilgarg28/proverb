# Proposed 176. The length of a mutable slice at release

Proposed by [RFC 0176](../design/rfcs/0176-slice-release-length.md).

r[core.check.slice-extent]
For each place of type `[T]` borrowed exclusively, record the length
of its snapshot at loan creation. This natural number is the extent of
that loan. A reborrow of the same place preserves its extent. A subrange
has its own extent, the upper bound minus the lower bound, computed at
loan creation. Forwarding a hold preserves the extent of each individual
component, including when components change order.

Every transition that replaces the contents of a live slice place must
establish that its length equals the recorded extent. This includes
writes through a subplace, joins and loop back edges, mutable arguments
on return, and restoration through child holds. Each path proves this
before it forgets the previous contents. A call may use that equality
for a fresh final snapshot of a mutable slice argument because each
definition must establish it at every normal return. This requirement
also applies to trait implementations and external implementations at
their existing trust boundary. It introduces no new trusted declaration.

For an abstract borrowed type, including an associated type, quantify
over an extent observation with its type arguments. At application it
is the snapshot length for a slice and the constant zero for other
types. Forward it unchanged through projections and reborrows. Prove
preservation for arbitrary such observations before generalizing.
An implementation cannot assume an observation is constant until the
type is known to exclude slices. Check the same observation on both
sides of trait dispatch after associated type substitution.

For an accessor result of type `&mut [T]`, the fresh snapshot in
[accessor restoration](13-core.md) ranges over all slices of the
returned extent. The accessor proof context contains the equality
between the length of that snapshot and the length at yield. The
[release proof](04-functions.md) can use that equality in the scope of
its snapshot binder. At the corresponding release, Core checks this
premise against the actual final contents before using the accessor's
final guarantees or restoring its parents. The caller supplies no new
source argument.

The equality is local to the loan. It implies neither preservation of
elements nor any relation to the length of a different slice. It adds
no constraint on replacing a sized value containing a slice handle.
