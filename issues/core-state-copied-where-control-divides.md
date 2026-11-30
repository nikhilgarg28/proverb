# The core checker copies its state where control divides

- **Kind:** decision
- **Status:** open
- **Rules:** none; this is about [the compile-time record](../design/performance.md)

## Question

The compile-time record says of every stage: "State is not copied. The checker's symbolic state is changed in place, with a log to undo to a branch point." The rewritten core checker changes its state in place, and copies it at an `if`, at each arm of a `case`, and twice at a loop. It keeps no undo log for the state. (Its proof search does keep one, and moves between branches by undoing.)

Either the checker is changed to match the record, or the record's sentence is changed to say what is required.

## What is known

- Where two branches meet, the rule compares both end states, so one of them has to exist beside the other. An undo log alone saves one copy of two. To save both, the join would have to look only at what either branch touched, which is a different way of computing the join than the model's, which walks both states position by position.
- On the generated programs with short functions, copying and dropping the state is 3.4% of the instructions the checker executes (`Sym::clone` and its drop, counted by valgrind on `small`).
- The cost of a copy grows with the number of live locals and permissions, not with the length of the function. It would matter for a function with thousands of live locals; there the cost of finding a local by name is larger and comes first ([core-lookups-scan-the-live-locals](core-lookups-scan-the-live-locals.md)).

## Options

- **A.** Keep the copies; reword the record to "state is changed in place and copied only where control divides". Costs nothing now.
- **B.** Joins over what the branches touched, with an undo log. Removes the copies and makes a join cost what the branches did. The checker's join then no longer reads like the model's, and its agreement with the model rests on the comparison alone.
- **C.** Decide when a later stage has the same shape of problem, with a measurement from real programs.

## Log

### 2026-11-30, the core checker rewrite

Raised by the rewrite, which took A's implementation without the owner having chosen it.
