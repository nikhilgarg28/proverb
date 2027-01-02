# Allocators

2026-11-29

- **The block token names its allocator.** `Block(a, n)` became
  `Block(by, a, n)`, a library permission over an authoritative map held by
  the allocator. This replaces the earlier patch that made `free` refuse an
  empty block: authority to free is now an entry in one allocator's map.
  (`mem.alloc.*`)
- **Memory has a byte-level view.** Addresses count bytes, `size_of` and
  `align_of` are constants, and two trusted steps convert between
  uninitialized bytes and uninitialized cells. (`mem.layout`, `mem.retype`)
- **Allocation goes through an `Allocator<by>` interface.** The typed
  primitives `alloc`, `alloc_array`, `free` and `free_array` are gone; the
  trusted base is C's `aligned_alloc` and `free`. (`mem.alloc.interface`,
  `mem.alloc.sys`)
- **Containers take their allocator per call and are linear.** The vector
  example is now `VecIn<a, T>`. (`mem.containers`)
- **Everyday containers are wrappers.** `Vec<T>` wraps `VecIn<SYS, T>`,
  takes no allocator, aborts on failure and implements `Drop`.
  (`mem.containers.sys`)
- **A structure in an arena can be released without a walk.** `Held<T>` is
  the permissions a value holds, `held(x)` obtains it, the trusted step
  `abandon` gives up a cell's value without reading it, and a type opts in
  by implementing `Dissolve`. (`types.logical.held`, `mem.abandon`,
  `mem.containers.release`)
- **Interfaces may take a logical parameter.** (`gen.interface.logical`)
- `UninitCells<T>(a, s)` describes a set of cells that is not an interval.
