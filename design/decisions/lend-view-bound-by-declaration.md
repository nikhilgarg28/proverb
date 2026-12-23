# PROVISIONAL (agent): the run time of std's trusted `Lend::lend` and `LendMut::lend_mut` is the held place's own address, selected by the declaration (a bodyless function of `std::lifetime` taking `&T` and yielding `&Lending<T>`, or `&mut T` and `&mut LendingMut<T>`), never by the caller's syntax

- **Aliases:** —
- **Date (UTC):** 2026-12-19
- **Rules or area:** ch10 `life.lend`; erasure's run-time bindings of `std::lifetime`
- **Source:** thread "Build using blocks and Lend end to end"
- **Serves:** —
- **Recorded in:** Build PR for `using` blocks on the M1 line
- **Audit:** —
