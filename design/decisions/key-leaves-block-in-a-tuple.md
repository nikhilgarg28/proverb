# Agent, on Nikhil's deferral: the key of a `using` block may leave it as a part of a dependent tuple, whose type does not name it; what is held at the key does not

- **Aliases:** —
- **Date (UTC):** 2026-12-23
- **Rules or area:** `fn.result.logical`, `ops.using.key`
- **Source:** thread "Build using blocks and Lend end to end", under the same deferral (2026-12-23 02:22Z), after the review of RFC 0077. The options were: (a) allow it (chosen), since every read of a loan needs `Alive<k>`, which only `exit` takes; (b) refuse it, which needs a rule against functions that repack a key, as `rename` does.
- **Serves:** one rule for dependent tuples, in a block and outside it
- **Recorded in:** RFC 0077, L6 in `issues/logical-results-from-bodies.md`
- **Audit:** —
