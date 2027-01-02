# Scopes entered exclusively (RFC 0087, accepted, being built)

2026-12-22

- `std::lifetime::ScopeMut` is a second scope trait whose `enter` and
  `exit` take `&mut self`. `LendingMut` implements it, not `Scope`, so one
  exclusive loan cannot be entered twice at once (`ops.using.exclusive`,
  `core.check.enter.exclusive`). A head of several places enters each by
  its own trait (`ops.using.head`). An entry uses the held place as an
  argument is used, so an earlier hold of it excludes the entry
  (`core.check.enter`).
