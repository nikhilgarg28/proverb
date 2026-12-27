# How is a function that may wait compiled?

- **Kind:** decision
- **Status:** closed
- **Closed by:** `design/decisions/functions-that-may-wait-are-cut.md`
- **Blocks:** the build of fibers (RFC 0150, step 3)
- **Rules:** `fiber.cut`, `fiber.cut.which`, `fiber.frame`, `fiber.frame.grow`, `fiber.frame.write`, `fiber.frame.lent`, `fiber.frame.check`, `fiber.trace`

## Question

Is a function that may wait cut in pieces after each call that may wait ([RFC 0175](../design/rfcs/0175-memory-of-a-waiting-fiber.md))? Or does it keep ordinary calls, and
a wait copies the return address of every frame? Or does each fiber get a stack of its own?

## Recommendation

Cut the functions. In the trial it had the shortest wait and the least memory, and it is the only one of the three that works in plain C without assembly.

## Log

### 2026-12-27, the trial

The numbers are in the RFC under "Measurements". The older design is the one of 2026-12-08 (PRs 108, 111 and 124).

### 2026-12-27, decided

The owner chose cutting, after a comparison with the older design. The byte counts of the first trial were too high, more so for the older design, and are corrected in the RFC. The text of RFC 0175 is a separate step.
- 2026-12-27: the owner accepted RFC 0175.
