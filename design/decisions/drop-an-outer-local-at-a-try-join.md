# A try exit may drop a whole outer local that another exit consumed, if the drop is permitted there

- **Aliases:** —
- **Date (UTC):** 2026-12-30
- **Rules or area:** `ops.try.join`, `values.drop.discard`, `values.drop.call`
- **Source:** https://github.com/nikhilgarg28/proverb/pull/1030#issuecomment-8212730120
- **Serves:** P1
- **Recorded in:** RFC 0206
- **Audit:** Nikhil chose ordinary join cleanup for try exits and retained the existing restrictions on drops.
