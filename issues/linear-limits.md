# The limits of `linear` on facts and atoms

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-24, choosing 64 of each (RFC 0122, PR #627)
- **Blocks:** the build that raises the limits
- **Rules:** `logic.hole.linear.facts`

## Question

Raise the limits of 32 facts and 32 atoms, so that long functions check?

1. **Raise both to 64** (chosen).
2. Count only the atoms left once equations are solved. Named steps stop
   counting, but the limit can't be read off the source, and a goal that fails
   in 60 steps can take 50 to 300 ms.
3. Keep 32. Longer code needs its proofs written with `by`, or a split into
   smaller functions.

## Log

### 2026-12-24, project thread "Fix gaps in proving index bounds"
Three routines written one machine instruction at a time passed the limits.
The owner chose 64 of each on a decision card that listed the costs in
RFC 0122.
