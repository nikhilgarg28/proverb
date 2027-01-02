# One `Needs` with a lifetime (RFC 0245, accepted)

2027-01-02

Traits such as `Iterator`, `Allocator` and `Drop` previously separated
`Needs` and `NeedsMut`. They now express both modes in a single type,
for example `type Needs<'a> = (&'a Heap, &'a mut Suspend);`. Calls
reborrow tuples of references and permission groups. The same permission
can still serve successive exclusive sides of a `Merged`. The
[chapter 245](../spec/245-proposed-one-needs.md) migration follows RFC 0227.
