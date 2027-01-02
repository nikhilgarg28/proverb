# A Corp says who owns each stored value (RFC 0118)

2026-12-25

- `trait Corp` gets `owns` and three laws, and a store of a value that may not be
  lost asks that no other claim owns a part of the place (`corp.owns`). A program
  can then no longer lose such a value through a Corp it writes itself.
- A place that several claims own, like the inside of a lock, can't take such a
  value until a later RFC. std has no such type.
