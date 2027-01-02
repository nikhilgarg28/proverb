# A sequential machine model, Corps, and the Heap (RFC 0082, accepted, being built)

2026-12-19

- Memory is described by a machine model in a new `foundation` crate: layer 0
  is raw byte blocks, layer 1 is typed memory with ghost records, proved once
  in Proverb logic. A Corp owns blocks and proves each access against its own
  books; std's `Heap` is an ordinary Corp whose cell permission is
  `Grant<T, a, f>`, used only through `p.via(&g)` and `p.via_mut(&mut g)`.
- Every assignment installs the new value and then drops the old one
  (`mach.assign`).
- The permission struct `Deed` is named `Share`; the rules that name it are
  reworded, with their meaning unchanged.
- The range permission for `Vec` (Q4) stays open. Phase 1 builds in the
  order of the RFC's plan; until each step lands, the current chapters stay
  in force.
