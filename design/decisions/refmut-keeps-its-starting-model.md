# Nikhil: `RefMut<k, T>` has a model: the model of its referent when it was made (a logical field, like `Ref`'s `captured`), so `LendingMut`'s `entered` says the reference began as the lent place

- **Aliases:** —
- **Date (UTC):** 2026-12-19 06:33Z
- **Rules or area:** ch10 `life.lend`, `life.shared-model`; `std::lifetime::RefMut`, `begin_mutable`, `LendingMut::entered`
- **Source:** thread "Build using blocks and Lend end to end" (card, after a pros/cons reply). The options were: RefMut keeps the model it began with (chosen); Scope gets a `Seen<k>` logical type each scope picks (rejected: one more associated type on every scope, and `lend_mut` would state nothing); drop `entered` for now (rejected). A current-value model was withdrawn earlier: it breaks once the body writes through the reference.
- **Serves:** one `entered` rule for shared and exclusive scopes; sound because the model is fixed at creation. The current value is still read through `deref_mut`, and the value at exit is `life.lend.final`.
- **Recorded in:** Build PR for `using` blocks on the M1 line (#307)
- **Audit:** —
