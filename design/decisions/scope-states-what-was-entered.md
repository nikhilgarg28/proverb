# Nikhil: `Scope` states what entering gives: a logical member `entered`, which `enter` gives as a fact; `Lending`'s says the reference reads the lent place, and the built-in tuple scope's is the conjunction of its parts'

- **Aliases:** —
- **Date (UTC):** 2026-12-19 05:11Z
- **Rules or area:** RFC 0030 `ops.using`, `gen.scope.tuple`; ch10 `life.lend`, `life.shared-model`; `std::lifetime::Scope`; Core `core.check.enter.tuple`
- **Source:** thread "Build using blocks and Lend end to end" (card). The options were: Scope states it (chosen); an impl's `enter` may give more than the trait's (rejected: an impl restates the trait's contract exactly); leave the fact out (rejected).
- **Serves:** a `using` body can prove facts about what it entered (`using n.lend() as r { prove!(r.get() === n) }`) in generic and concrete code alike, and the fact stays nameable
- **Recorded in:** Build PR for `using` blocks on the M1 line
- **Audit:** —
