# Chapters 3, 13 and 14 say when an assignment drops (RFC 0082)

2026-12-23

- An assignment puts the new value in place and then drops the old one, for
  a local and a field as for an element. That was decided with RFC 0082
  (`mach.assign`) and is what the compiler does; `values.open.assign`,
  `core.check.assign`, `core.check.replace` and the elaboration table still
  said the old value is dropped first.
- The table now has the case of a place with a field moved out.
