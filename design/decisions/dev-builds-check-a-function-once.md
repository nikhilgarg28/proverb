# A dev build checks each function once, while its proofs are found; a release build and std check it again with all of them written in

- **Aliases:** —
- **Date (UTC):** 2026-12-26 15:31Z
- **Rules or area:** `elab.hole`, `trusted.core-checker`; the profiles of the compiler
- **Source:** project thread "Redesign the term store for speed", decision card, 12-26 15:31Z
- **Serves:** P3, P5
- **Recorded in:** `design/TRUST.md` (`trusted.core-checker`)
- **Audit:** A4, RUST-8, RUST-9; the owner chose it over checking twice in every build. The one check covers every proof where it is used. A compiler bug that writes a proof into another place than it was found for shows only in a release build
