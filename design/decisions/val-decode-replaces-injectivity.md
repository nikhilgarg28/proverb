# The trusted part of `Val` is a decode and its law, not injectivity: `Val::decode(d, v)` reads a value of a storable type back from `v` (default `d`), `Val::decode_of` says decoding `Val::of(x)` gives `x`, and `Val::of_inj` becomes a lemma proved from them. Typed loads read their value through `decode`

- **Aliases:** —
- **Date (UTC):** 2026-12-19 22:15Z
- **Rules or area:** `logic.val`, Core logic (kernel memory prelude)
- **Source:** project thread "Build the sequential machine model up to Heap" (decision card "Typed loads need to read a value back from Val. Add a trusted decode?", option "Swap of_inj for decode + decode_of")
- **Serves:** —
- **Recorded in:** RFC 0085
- **Audit:** —
- **Superseded by:** [typed-claim-direction](typed-claim-direction.md)
