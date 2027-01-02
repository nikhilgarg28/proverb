# What `needs` and `gives` are

2026-12-25

- Chapter 4 says that they are sugar for a longer parameter and result list, and
  that `Fungible` is the only extra requirement on an entry. No rule changes. The
  rules that differ are in `issues/contracts-differ-from-parameters.md`.
- RFC 0135 (accepted, being built) makes five of the rules that differ behave as they do
  for parameters and results: what a call gives leaves a block, an `if` and a `match`;
  `final!` is allowed in a result's type; a result list may hold places and values; a
  function with entries has a function pointer, whose type has the same `needs` and
  `gives`; and an entry has no condition. `main`
  keeps taking the root permissions only through `needs`.
