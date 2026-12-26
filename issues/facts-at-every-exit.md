# What is known after a loop

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-26, in the project thread "Fix gaps in proving index bounds" (RFC 0155)
- **Blocks:** the build that lets the code after `while a && b` know its condition is false
- **Rules:** `logic.facts.exits`, `logic.facts.loop-exit`, `ops.loop.named`, `ops.match.while-let`, `elab.join`, `elab.table`

## Question

What does the code after a `while` loop know of its condition? Three owner
decisions disagreed: nothing (2026-12-09), the facts that all exits share
(decision 11, 2026-12-15), and nothing for `&&` and `||` (2026-12-15).
Chapters 5 and 40 disagreed too, and the compiler followed the second and
third.

1. Nothing. Only the body, the `else` block and the `gives` know it.
2. **That it is false, for every condition, if every exit has the fact**
   (chosen).
3. As the compiler did: known after `while a`, not after `while a && b`.

## Log

### 2026-12-26, project thread "Fix gaps in proving index bounds"
The owner asked whether facts that every exit path has in common are known
after every construct, and was shown that they are, with compound `while`
conditions the one exception. The owner: "I think we should commit to the
rule that facts that leave every exit should be known out of it. In the while
case, we should know !(a || b) though we don't need to expand it yet - future
search can infer things out of it".

Then, on a loop with an `else`: "yes it should be known in else but if else
itself modifies a or b, it should not be known outside. It should only be
known if every path preserves the fact." And on a `for`: "for loop i variable
is private to scope so facts about it can't leak anyway?" So what a range says
of its variable is not carried over to a copy of it.
