# Named results are one dependent tuple (RFC 0077, accepted, being built)

2026-12-23

- A function's named results are the parts of one dependent tuple in every
  function, logical parts included, and its body returns all of them
  (`fn.result.logical`, `fn.contract.return`). The exception for `std`'s
  keys is gone, so any type can implement `Scope` or `ScopeMut` with a key
  of its own.
- An implementation names its parameters, results and indices as it likes.
  None is taken for a name of the trait's member (`core.check.trait`), and a
  Core signature binds each name once (`core.syntax.functions`).
