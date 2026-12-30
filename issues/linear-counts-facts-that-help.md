# Which facts count towards the limits of `linear`

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-26, choosing to count only facts that can help (RFC 0165)
- **Blocks:** the build that accepts 32 and more masks of one variable
- **Rules:** `logic.hole.linear.facts`

## Question

Should a fact that can't help any proof count towards the limit of 64?

1. **No, count only facts that can help** (chosen).
2. Yes, as before. With RFC 0156, code with 32 or more masks of one variable
   can't prove bounds on it without extra steps.

## Log

### 2026-12-26, project thread "Fix gaps in proving index bounds"
The owner chose the first on a decision card that gave the results on the
repository's programs and the cost for std.
