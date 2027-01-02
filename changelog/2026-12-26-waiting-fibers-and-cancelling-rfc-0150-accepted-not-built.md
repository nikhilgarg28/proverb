# Waiting, fibers and cancelling (RFC 0150, accepted, not built)

2026-12-26

- A function that may wait lists `&mut Suspend`, the same one for threads and fibers (`perm.suspend`).
- Fibers, groups, pools, cancelling and a fair `select` are a library ([chapter 150](../spec/150-proposed-waiting-and-fibers.md)).
- What enters or leaves a `using` block may need permissions (`ops.using.needs`).
