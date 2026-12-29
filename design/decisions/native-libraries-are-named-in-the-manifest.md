# A package names the native libraries it links in its manifest, one `[native.<name>]` table each, not on the import block and not only on the command line

- **Aliases:** —
- **Date (UTC):** 2026-12-23 16:29Z
- **Rules or area:** ch17 `pkg.native.providers`
- **Source:** project thread "Migrate large C++ codebases gradually" (card, choice I8 of RFC 0115). On 2026-12-26 03:34Z the owner picked "Yes, this one rule now" on the card "Let packages name the C library they link before RFC 0115 is accepted?", so the table and its key `link` are built ahead of the RFC, which stays proposed
- **Serves:** —
- **Recorded in:** RFC 0115 (proposed), rule `pkg.native.link`. Until the RFC is accepted, its other keys (`kind = "static"`, `search`, `headers`) are errors
- **Audit:** —
