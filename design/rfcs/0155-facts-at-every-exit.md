# RFC 0155: what every path out of a construct knows is known after it

- **Status:** accepted
- **Issue:** issues/facts-at-every-exit.md
- **Supersedes:** none

## Summary

After an `if`, a `match`, a loop or any other construct, a fact is known if
every path that arrives there has it. For a `while`, that includes the
negation of its whole condition: `!(a || b)` after `while a || b`.

RFC 0040 said that nothing about a loop's condition is known after the loop.
Chapter 5 said that it is known if no `break` leaves the loop. This RFC
replaces both statements. The rest of RFC 0040 stays.

## Motivation

The compiler already did this for `if`, `match`, `loop`, `for`, `while let`
and `while a`. It did not for a compound condition, so of these two loops only
the second told the code after it anything:

```proverb-loose
while i < n && b { i = i + 1; }
loop { if !(i < n && b) { break; } i = i + 1; }
```

Not even the `else` block of the first knew that its condition was false. So a
search could not use what it had found:

```proverb-loose
while i < xs.len() && xs[i] != k { i = i + 1; }
if i < xs.len() { prove!(xs[i] === k); }        // refused before, accepted now
```

## Design

**Which paths count.** Every path that arrives after the construct: each
branch that ends, and each exit of a loop. A path that returns or aborts does
not arrive.

**What a path has.** What its conditions and patterns came to, and what it
knew before. Writing a place loses the facts about it, in an `else` block too:

```proverb-loose
while a || b { a = b; } else { a = true; }
// !(a || b) is known at the start of the `else`, and not here
```

**When two paths have the same fact.** If each has the same proposition. One
path with `n < 5` and one with `!(n >= 5)` have none in common, because
finding that these agree would be a search at every merge.

**The negation is one fact.** `!(a || b)` is not split into `!a` and `!b`
where it is put in scope. What `_` derives from it is up to the rules for
holes (`logic.hole`), which this RFC does not change.

**What does not leave.** A fact that names something out of scope after the
construct, such as a `for` loop's variable. And a fact that a statement inside
a block establishes, which ends with its block (owner decision of 2026-12-15).
What a `for` knows of its variable is such a fact, so `at = i; break;` does not
carry `i < n` over to `at`. A `gives` or a kept proof does.

## Rules

| Rule | Examples |
|---|---|
| `logic.facts.exits` | `litmus/logic-facts/exits-common.accept.prvb`, `litmus/logic-facts/exits-break-lacks-fact.reject.prvb`, `litmus/logic-facts/exits-else-writes.reject.prvb`, `litmus/logic-facts/exits-else-writes-other.accept.prvb`, `litmus/logic-facts/exits-range-fact.reject.prvb`, `litmus/logic-facts/exits-same-proposition.reject.prvb`, `litmus-packages/loop-exits/exit-fact-kept.accept.json` |
| `logic.facts.loop-exit` | `litmus/logic-facts/compound-while-exit.accept.prvb`, `litmus/logic-facts/compound-while-exit.reject.prvb`, `litmus/ops-loop/compound-loop-exit-variant-5.accept.prvb`, `litmus/ops-loop/compound-loop-exit-variant-9.accept.prvb` |
| `ops.loop.named` | `litmus-packages/loop-exits/named-condition-after.reject.json` |
| `ops.match.while-let` | `litmus-packages/loop-exits/while-let-exit.accept.json` |
| `ops.for.place` | `litmus-packages/loop-exits/for-place-step-after-loop.reject.json` |
| `elab.join` | `litmus/logic-facts/exits-common.accept.prvb`, `litmus/logic-facts/exits-same-proposition.reject.prvb` |
| `elab.table` | `litmus/logic-facts/compound-while-exit.accept.prvb` |
| `elab.loop.writes` | `litmus/logic-facts/exits-else-writes.reject.prvb`, `litmus/logic-facts/exits-else-writes-other.accept.prvb` |

The last five rules only refer to `logic.facts.exits` instead of stating their
own version, in their text or in the list of revised rules at the end of their
chapter.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | One more fact after a loop with a compound condition, and in its `else` block |
| Ownership and permissions | None. Permissions are not facts |
| Erasure and runtime behavior | None |
| Modules, compilation and caching | Each such loop costs about 0.06 ms more to check. Elaborating the 1,000-function benchmark takes 0.1% more instructions |
| C interoperability | None |
| Diagnostics | None |
| Trust model and Lean model | None. The facts are ordinary parameters of a loop's exit, which Core checks as before |

## Alternatives

- **Nothing is known after a loop**, as RFC 0040 said. That is simple too, but
  then a loop differs from an `if`, and every loop that uses its exit needs a
  `gives`.
- **What the compiler did**, with `&&` and `||` as an exception. The exception
  existed because the compiler once had no single fact for a compound
  condition. It has one since the change that gave `if a && b` its facts.
- **Also carry range facts over to a copy of the variable.** The owner decided
  against it: the variable is private to the loop.

## Prior art

Dafny and Verus know the negated condition after a `while` with no `break`,
whatever its form.

## Unresolved questions

None. A link `let p = e` in a chain, as in `while let Some(x) = o && b`, states
no proposition today, after an `if` as after a loop. `matches!(o, Some(_)) && b`
does.
