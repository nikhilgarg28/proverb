# A fact that every path out of a construct has is known after it, and no other

- **Aliases:** —
- **Date (UTC):** 2026-12-26 07:02Z, 07:07Z
- **Rules or area:** `logic.facts.exits`, `logic.facts.loop-exit`, `ops.loop.named`, `ops.match.while-let`, `elab.join`
- **Source:** project thread "Fix gaps in proving index bounds": "I think we should commit to the rule that facts that leave every exit should be known out of it. In the while case, we should know !(a || b) though we don't need to expand it yet"; "It should only be known if every path preserves the fact"
- **Serves:** P1
- **Recorded in:** spec, RFC 0155
- **Audit:** settles A3 for loop exits
