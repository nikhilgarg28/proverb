# A claim to heap memory cannot be let go (RFC 0116, accepted, being built)

2026-12-24

- `trait Corp` loses the law `books_drop`, that the books hold with a stake
  missing (`corp.trait`). With it, a program could exchange the claim to a full
  heap cell for a claim to nothing, and lose the value in the cell.
- The Heap's books account for all of its live memory, so no exchange gives up
  a value stored there.
- Retiring a block faults unless the records left in it are copyable
  (`mach.model`), and a declaration that takes a block back has to make sure of
  that (`env.birth`).
- A program can still lose a linear value through a Corp it writes itself:
  [issue](../issues/a-corp-can-lose-a-linear-value.md).
