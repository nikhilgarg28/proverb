p='/home/user/rfc0049/issues/drop-needs-and-gives.md'
s=open(p).read()
a="with it `NeedsMut` on `Iterator` and the closure traits (`gen.trait.perm.modes`) |"
assert s.count(a)==1
s=s.replace(a,"with it `NeedsMut` on `Iterator`, the closure traits and `Allocator` (`gen.trait.perm.modes`, `mem.alloc.needs`) |")
s=s.rstrip('\n')+"""

### 2026-12-26, an allocator's own needs

The text of 2026-12-26 had left `Allocator` out of the traits with the two types, against the decision of 2026-12-10, because `Malloc` and an arena need nothing beside themselves. The owner asked what becomes of an allocator that does need something. The decision of 2026-12-10 stands: `mem.alloc.needs`, with six examples. `Vec` and `Box` pass these needs on.

[RFC 0152](../design/rfcs/0152-arenas-over-any-allocator.md) had argued against an inner allocator in the trait, because generic code would list one permission more for each arena inside an arena. With the two types it lists two entries at any depth. An arena still owns the allocator of its pages.

Without having asked the owner, the derive now writes a side of a `Merged` as its parts, so that a struct with a vector over `Malloc` needs `Malloc` and not `(Malloc, ())`.
"""
open(p,'w').write(s)
p='/home/user/rfc0049/design/decisions/borrowed-permissions-are-stated-in-two-types.md'
s=open(p).read()
s=s.replace("`gen.trait.perm.modes`, `values.drop.contract` (proposed)","`gen.trait.perm.modes`, `mem.alloc.needs`, `values.drop.contract` (proposed)")
s=s.replace("# A trait that leaves borrowed permissions to its implementations states them","# A trait that leaves borrowed permissions to its implementations, `Allocator` included, states them")
open(p,'w').write(s)
