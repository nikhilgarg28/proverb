# What `x & y` tells the code after it

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-26, in the project thread "Fix gaps in proving index bounds" (RFC 0156)
- **Blocks:** the build that accepts `xs[h & 15]` for an array of 16
- **Rules:** `ops.result-facts`

## Question

How does a proof learn that `x & 15` is at most 15?

1. `linear` reads it off any `&` it meets, as it does for `x % 16`.
2. **Each run-time `&` gives it as a fact, as a call does** (chosen, as one
   fact).
3. A lemma in std, which the program names.

## Log

### 2026-12-26, project thread "Fix gaps in proving index bounds"
The owner: "shouldn't we have & return facts about output being <= both
operands? Yes, it adds more facts in the scope but that's the right thing to
do, no?" Then: "let's have x & y give a single fact: @(r <= x && r <= y)".
