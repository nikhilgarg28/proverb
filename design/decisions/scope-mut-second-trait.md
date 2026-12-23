# Nikhil: a scope that needs exclusive access implements a second trait, `ScopeMut`, whose `enter` and `exit` take `&mut self`; `LendingMut` implements it, and a tuple head may mix both

- **Aliases:** —
- **Date (UTC):** 2026-12-22 17:56Z
- **Rules or area:** `ops.using`, `ops.using.head`, `ops.using.exclusive`; ch10 `life.lend`; Core `core.check.enter`, `core.check.enter.exclusive`; `std::lifetime::ScopeMut`
- **Source:** thread "Build using blocks and Lend end to end" (card). The options were: a second trait `ScopeMut` (chosen); one `Scope` with an associated borrow mode (needs borrow modes in the language); only `x.lend_mut()` written directly in the head (a special case for lending).
- **Serves:** soundness: with `Scope::enter(&self)`, a stored `LendingMut` could be entered twice, giving two live `RefMut`s to one place
- **Recorded in:** RFC 0087, S8 in `issues/scope-entered-and-held.md`; Build PR #307
- **Audit:** —
