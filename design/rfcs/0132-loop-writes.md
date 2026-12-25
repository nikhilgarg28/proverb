# RFC 0132: A loop forgets only what a path back to its top writes

- **Status:** draft
- **Issue:** issues/loop-forgets-writes-that-leave.md
- **Supersedes:** none

## Summary

A loop forgets the facts about each place that its body writes, also where
the write is on a path that leaves the loop. This RFC counts only the writes
on a path that comes back to the loop's top. More programs check, and none
that checks today is rejected. No rule of the core changes, and nothing is
added to the trust model.

It is not implemented on `main`. A local prototype has the rule and gives
the stated outcome on every example below.

## Motivation

```
while i < 10 {
    let mut j = 0;
    while j < 5 {
        if v[i] == j { i = i + 1; return i; }
        j = j + 1;
    }
    i = i + 1;
}
```

`v[i]` is rejected today: "cannot prove that `v[i]` is in bounds". The inner
loop holds a write of `i`, so it forgets `i < 10`. But the write is followed by
`return`, so every pass of the inner loop starts with the `i` it was entered
with. The message gives no hint that a line further on is the cause. Moving
the sum into the `return` avoids it here, `return i + 1;`. Where the write
goes through `&mut`, as to a buffer or a counter that the caller reads, there
is no such way out, and the program has to carry the fact through the loop
in a kept binding.

## Design

The top of a loop is where each pass starts. What held before the loop holds
at the top of every pass if nothing changes it between two arrivals there.
So only a path from the top back to the top matters. A path that ends in
`return`, `?` or `break` does not arrive at the top again.

At an exit two things may have changed a place: earlier passes, which are
paths back, and the way from the top to this exit. The code after the loop,
and an `else` block, know what neither of them touched.

A merge after an `if` or a `match` already works this way: an arm that
returns forgets nothing after it.

The labels of asm code have the same rule in a more general form (RFC 0121,
`asm.label.facts`): a label knows what held at the last point that every path
to it passes, but for what is changed on a path from there to the label. For
the top of a loop that point is the end of the line above. Asm code needs
the general form, since a jump may go anywhere. A loop has one way in, so its
rule can speak of the top alone.

## Rules

| Rule | Examples |
|---|---|
| `elab.loop.writes` | `litmus-packages/loop-writes/break-after-write.accept.json`, `litmus-packages/loop-writes/break-exit.reject.json`, `litmus-packages/loop-writes/condition-writes.reject.json`, `litmus-packages/loop-writes/continue-after-write.reject.json`, `litmus-packages/loop-writes/else-after-write.accept.json`, `litmus-packages/loop-writes/false-branch.reject.json`, `litmus-packages/loop-writes/for-return.accept.json`, `litmus-packages/loop-writes/inner-loop-writes.reject.json`, `litmus-packages/loop-writes/kept-binding-on-leaving-path.reject.json`, `litmus-packages/loop-writes/never-repeats.accept.json`, `litmus-packages/loop-writes/repeat-after-write.reject.json`, `litmus-packages/loop-writes/return-after-write.accept.json` |

Chapter 132 also states how `ops.loop.gives` reads, and `elab.join` as RFC
0125 revises it. Their text is changed when this RFC is accepted.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | More facts are known at the top of a loop, at its exits and after it. Kept bindings are proved where they are today. |
| Ownership and permissions | None. Which places are whole or moved out follows `values.open.loop` and `values.open.join` as before. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | The elaborator keeps a set of written places for each path in place of one for the loop. The build measures it with `xtask bench`. |
| C interoperability | None. |
| Diagnostics | Fewer errors. No new one. |
| Trust model and Lean model | The core takes the list of places from the elaborator and compares all others at each jump to the top and to the exit (`core.check.loop`). A list that is too short is rejected, not trusted. |
| RFC 0125 (proposed) | It says which places a write counts for, a field and not the whole struct. This RFC says which paths count. The two are independent, and change the same code. |
| RFC 0097 (proposed) | A `break` or `continue` of an outer loop leaves the inner one, so it needs no further rule. |

## Alternatives

- **Keep today's rule.** It is simple to say, "a loop forgets what its body
  writes", and it costs the programs above.
- **The general rule of asm labels for loops too.** One text would serve both,
  but a reader of ordinary code would have to learn of branch points to
  understand a `while`.
- **Evaluate conditions**, so that `if false { m = 9; }` does not count. What
  is known would then depend on how well the compiler simplifies.

## Prior art

A compiler's
SSA form has the finer rule: a variable gets a new name at the loop's head
only if some definition of it reaches the head along a back edge. How other verifiers
treat such a path was not looked up.

## Unresolved questions

Whether to take the rule at all is on
[loop-forgets-writes-that-leave](../../issues/loop-forgets-writes-that-leave.md),
which recommends it, and blocks the build.

Implementation, after acceptance and after the build of RFC 0125 (pull request
665): the written sets in elaboration, in one build PR. Verification: the
cases above as tests of the package, a run test of a loop that writes and
returns, the comparisons with the Lean model, which checks the same core
programs, and `xtask bench` for the elaborator.

What has been run: the 12 cases, on `main` of 2026-12-25 and on the prototype,
which is `main` of 2026-12-24 with the rule and with labels. The prototype
gives every stated outcome. `main` rejects the 5 accepted cases, and rejects
the others as stated. In Lean, the general rule is proved for any control-flow
graph in pull request 686, which is not merged. That proof is of asm labels
and does not mention loops; that a loop's top is a label with the line above
as its branch point is argued here, not proved.
